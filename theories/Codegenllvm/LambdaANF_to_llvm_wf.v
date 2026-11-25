(** * Well-formedness of the LLVM code produced by [LambdaANF_to_llvm]

    Milestone 1 (properties of the code generator alone), for every function
    body produced by [translate_exp_to_block]:
    - block labels are pairwise distinct (Vellvm's [wf_ocfg_bid]);
    - every branch target is a block of the same function
      ([outputs] included in [inputs], Vellvm's [Scope] notions).
 *)


From Coq Require Import List ZArith Lia Strings.String Strings.Ascii DecimalNat.
Import ListNotations.
From ExtLib Require Import Monads.
From MetaCoq.Utils Require Import MCString bytestring.
From CertiCoq.LambdaANF Require Import cps toplevel.
From CertiCoq.Common Require Import Common compM.
From CertiCoq.Codegenllvm Require Import LambdaANF_to_llvm.
From Vellvm.Syntax Require Import LLVMAst Scope.

Open Scope Z_scope.

(** ** Fresh names *)

(* the name [fresh_id] produces from counter value [n] *)
Definition tname (n : Z) : raw_id :=
  Name (("t" ++ nat_to_str (Z.to_nat n))%string).

(* MetaCoq proves this in EWcbvEvalNamed; restated to avoid that dependency *)
Lemma string_of_uint_inj n1 n2 :
  MCString.string_of_uint n1 = MCString.string_of_uint n2 -> n1 = n2.
Proof.
  revert n2; induction n1; intros []; cbn; intros Heq; f_equal; try congruence.
  all: inversion Heq; eauto.
Qed.

Lemma string_of_nat_inj n1 n2 :
  MCString.string_of_nat n1 = MCString.string_of_nat n2 -> n1 = n2.
Proof.
  intros H % string_of_uint_inj.
  eapply (f_equal Nat.of_uint) in H.
  now rewrite !DecimalNat.Unsigned.of_to in H.
Qed.

Lemma bs_of_to_string (b : bytestring.string) :
  bytestring.String.of_string (bytestring.String.to_string b) = b.
Proof.
  induction b; cbn; [reflexivity|].
  now rewrite Ascii.byte_of_ascii_of_byte, IHb.
Qed.

Lemma nat_to_str_inj n m : nat_to_str n = nat_to_str m -> n = m.
Proof.
  unfold nat_to_str; intros H.
  apply (f_equal bytestring.String.of_string) in H.
  rewrite !bs_of_to_string in H.
  now apply string_of_nat_inj.
Qed.

Lemma tname_inj n m : 0 <= n -> 0 <= m -> tname n = tname m -> n = m.
Proof.
  unfold tname; intros Hn Hm H; inversion H as [H1].
  apply nat_to_str_inj in H1; lia.
Qed.

Lemma tname_entry n : tname n <> Name "entry".
Proof. unfold tname; cbn; congruence. Qed.

(** ** The code-generation monad *)

Notation genR A := (error (A * cg_code * list (block typ) * Z)).

Lemma bind_genM {A B} (m : genM A) (f : A -> genM B) :
  @ExtLib.Structures.Monad.bind genM Monad_genM A B m f = gen_bind m f.
Proof. reflexivity. Qed.

Lemma ret_genM {A} (a : A) : @ExtLib.Structures.Monad.ret genM Monad_genM A a = gen_ret a.
Proof. reflexivity. Qed.

Lemma gen_bind_inv {A B} (m : genM A) (f : A -> genM B) s b c bs s' :
  gen_bind m f s = Ret (b, c, bs, s') ->
  exists a c1 bs1 s1 c2 bs2,
    m s = Ret (a, c1, bs1, s1) /\ f a s1 = Ret (b, c2, bs2, s') /\
    c = (c1 ++ c2)%list /\ bs = (bs1 ++ bs2)%list.
Proof.
  unfold gen_bind.
  destruct (m s) as [|[[[a c1] bs1] s1]]; [discriminate|].
  destruct (f a s1) as [|[[[b' c2] bs2] s2]] eqn:Hf; [discriminate|].
  intros H; inversion H; subst.
  do 6 eexists; eauto.
Qed.

(** A computation that emits no blocks and does not decrease the counter. *)
Definition no_blocks {A} (m : genM A) : Prop :=
  forall s a c bs s', m s = Ret (a, c, bs, s') -> bs = [] /\ s <= s'.

Lemma no_blocks_ret {A} (a : A) : no_blocks (@ExtLib.Structures.Monad.ret genM Monad_genM A a).
Proof. intros s ? ? ? ? H; cbn in H; inversion H; split; [reflexivity|lia]. Qed.

Lemma no_blocks_bind {A B} (m : genM A) (f : A -> genM B) :
  no_blocks m -> (forall a, no_blocks (f a)) ->
  no_blocks (@ExtLib.Structures.Monad.bind genM Monad_genM A B m f).
Proof.
  intros Hm Hf s b c bs s' H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  apply Hm in H1 as [-> ?]; apply Hf in H2 as [-> ?]; split; [reflexivity|lia].
Qed.

Lemma no_blocks_fresh_id : no_blocks fresh_id.
Proof. intros s ? ? ? ? H; inversion H; split; [reflexivity|lia]. Qed.

Lemma no_blocks_fresh_void : no_blocks fresh_void.
Proof. intros s ? ? ? ? H; inversion H; split; [reflexivity|lia]. Qed.

Lemma no_blocks_emit i : no_blocks (emit i).
Proof. intros s ? ? ? ? H; inversion H; split; [reflexivity|lia]. Qed.

Lemma no_blocks_gen_fail {A} msg : no_blocks (@gen_fail A msg).
Proof. intros s ? ? ? ? H; discriminate. Qed.

Lemma no_blocks_lift_err {A} (e : error A) : no_blocks (lift_err e).
Proof. intros s ? ? ? ? H; destruct e; inversion H; split; [reflexivity|lia]. Qed.

#[local] Hint Resolve no_blocks_ret no_blocks_fresh_id no_blocks_fresh_void
  no_blocks_emit no_blocks_gen_fail no_blocks_lift_err : nb.

Ltac nb := repeat (first [ apply no_blocks_bind; [|intro] | eauto with nb ]).

Lemma no_blocks_emit_op op : no_blocks (emit_op op).
Proof. unfold emit_op; nb. Qed.
Lemma no_blocks_bind_var_op x op : no_blocks (bind_var_op x op).
Proof. apply no_blocks_emit. Qed.
Lemma no_blocks_gen_alloc n : no_blocks (gen_alloc n).
Proof. unfold gen_alloc; nb; apply no_blocks_emit_op. Qed.
Lemma no_blocks_gen_store p v : no_blocks (gen_store p v).
Proof. unfold gen_store; nb. Qed.
Lemma no_blocks_gen_gep p i : no_blocks (gen_gep p i).
Proof. apply no_blocks_emit_op. Qed.
Lemma no_blocks_gen_operand fs y : no_blocks (gen_operand fs y).
Proof. unfold gen_operand; destruct is_fname; nb; apply no_blocks_emit_op. Qed.
Lemma no_blocks_store_fields fs p i ys : no_blocks (store_fields fs p i ys).
Proof.
  revert i; induction ys; intros; cbn; nb;
    eauto using no_blocks_gen_gep, no_blocks_gen_operand, no_blocks_gen_store.
Qed.
Lemma no_blocks_gen_args fs ys : no_blocks (gen_args fs ys).
Proof. induction ys; cbn; nb; eauto using no_blocks_gen_operand. Qed.
Lemma no_blocks_gen_callee fs f n : no_blocks (gen_callee fs f n).
Proof. unfold gen_callee; destruct is_fname; nb; apply no_blocks_emit_op. Qed.

#[local] Hint Resolve no_blocks_emit_op no_blocks_bind_var_op no_blocks_gen_alloc
  no_blocks_gen_store no_blocks_gen_gep no_blocks_gen_operand no_blocks_store_fields
  no_blocks_gen_args no_blocks_gen_callee : nb.

Lemma capture_inv {A} (m : genM A) s p c bs s' :
  capture m s = Ret (p, c, bs, s') ->
  exists a code, p = (code, a) /\ c = [] /\ m s = Ret (a, code, bs, s').
Proof.
  unfold capture; destruct (m s) as [|[[[a code] bs1] s1]]; intros H; inversion H; subst.
  eauto.
Qed.

(** ** Block-label invariants *)

From Vellvm Require Import Numeric.Coqlib Syntax.ScopeTheory.

(* every label of [bs] was drawn from the counter range [lo, hi) *)
Definition labels_in (bs : list (block typ)) (lo hi : Z) : Prop :=
  forall l, In l (inputs bs) -> exists n, lo <= n < hi /\ l = tname n.

Definition closed (bs : list (block typ)) : Prop := incl (outputs bs) (inputs bs).

Definition blocks_ok (bs : list (block typ)) (lo hi : Z) : Prop :=
  labels_in bs lo hi /\ NoDup (inputs bs).

Lemma labels_in_weaken bs lo hi lo' hi' :
  labels_in bs lo hi -> lo' <= lo -> hi <= hi' -> labels_in bs lo' hi'.
Proof. intros H ? ? l Hl; destruct (H l Hl) as (n & ? & ->); exists n; split; [lia|auto]. Qed.

Lemma labels_in_app bs1 bs2 lo mid hi :
  labels_in bs1 lo mid -> labels_in bs2 mid hi -> lo <= mid -> mid <= hi ->
  labels_in (bs1 ++ bs2) lo hi.
Proof.
  intros H1 H2 ? ? l Hl; rewrite inputs_app in Hl; apply in_app_or in Hl as [Hl|Hl];
    [destruct (H1 l Hl) as (n & ? & ->) | destruct (H2 l Hl) as (n & ? & ->)];
    exists n; split; auto; lia.
Qed.

Lemma nodup_app_ranges bs1 bs2 lo mid hi :
  0 <= lo -> blocks_ok bs1 lo mid -> blocks_ok bs2 mid hi ->
  NoDup (inputs (bs1 ++ bs2)).
Proof.
  intros ? [L1 N1] [L2 N2]; rewrite inputs_app; apply NoDup_app; auto.
  intros l Hl1 Hl2.
  destruct (L1 l Hl1) as (n & ? & ->), (L2 _ Hl2) as (m & ? & Hm).
  apply tname_inj in Hm; lia.
Qed.

Lemma blocks_ok_app bs1 bs2 lo mid hi :
  0 <= lo -> lo <= mid -> mid <= hi ->
  blocks_ok bs1 lo mid -> blocks_ok bs2 mid hi -> blocks_ok (bs1 ++ bs2) lo hi.
Proof.
  intros ? ? ? B1 B2; split.
  - eapply labels_in_app; [apply B1|apply B2|lia|lia].
  - eapply nodup_app_ranges; eauto.
Qed.

Lemma blocks_ok_nil lo hi : blocks_ok [] lo hi.
Proof. split; [intros l []|constructor]. Qed.

Lemma closed_app bs1 bs2 : closed bs1 -> closed bs2 -> closed (bs1 ++ bs2).
Proof.
  unfold closed, incl; intros H1 H2 l; rewrite outputs_app, inputs_app, !in_app_iff.
  intuition.
Qed.

(** What we prove about each translated expression [e], run from counter [s]:
    the blocks it emits have fresh, distinct labels, their branches stay
    inside them, and the final terminator only jumps to them. *)
Definition k_ok (k : genM (terminator typ)) : Prop :=
  forall s term c bs s', 0 <= s -> k s = Ret (term, c, bs, s') ->
    s <= s' /\ blocks_ok bs s s' /\ closed bs /\ incl (terminator_outputs term) (inputs bs).

Lemma k_ok_prefix {A} (m : genM A) (f : A -> genM (terminator typ)) :
  no_blocks m -> (forall a, k_ok (f a)) ->
  k_ok (@ExtLib.Structures.Monad.bind genM Monad_genM A _ m f).
Proof.
  intros Hm Hf s term c bs s' Hs H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  apply Hm in H1 as [-> ?]; apply Hf in H2 as (? & [L N] & ? & ?); [|lia].
  cbn; repeat split; auto; [lia|]; eapply labels_in_weaken; eauto; lia.
Qed.

Lemma k_ok_ret t : terminator_outputs t = [] -> k_ok (@ExtLib.Structures.Monad.ret genM Monad_genM _ t).
Proof.
  intros Ht s term c bs s' ? H; cbn in H; inversion H; subst; clear H.
  split; [lia|]; split; [apply blocks_ok_nil|]; split.
  - intros l Hl; cbn in Hl; destruct Hl.
  - intros l Hl; rewrite Ht in Hl; destruct Hl.
Qed.

Lemma k_ok_fail msg : k_ok (gen_fail msg).
Proof. intros s ? ? ? ? ? H; discriminate. Qed.

Ltac k_ok_step :=
  first [ apply k_ok_fail
        | apply k_ok_ret; reflexivity
        | apply k_ok_prefix; [solve [nb; eauto with nb] | intro] ].

(** The case-arm generator of [translate_exp], copied verbatim so it can be
    reasoned about on its own (it is convertible with the local [fix]). *)
Import MonadNotation.
Open Scope monad_scope.

Definition gen_arms_of (cenv : ctor_env) (penv : prim_env) (fnames : list var) :=
  fix gen_arms (arms : list (ctor_tag * cps.exp))
      : genM (list (ctor_rep * block_id)) :=
      match arms with
      | [] => ExtLib.Structures.Monad.ret []
      | (ct, ei) :: rest =>
          rep <- lift_err (get_ctor_rep cenv ct) ;;
          lbl <- fresh_id ;;
          cap <- capture (translate_exp cenv penv fnames ei) ;;
          let '(code, term) := cap in
          emit_block (mk_block lbl [] code term None) ;;
          rest' <- gen_arms rest ;;
          ExtLib.Structures.Monad.ret ((rep, lbl) :: rest')
      end.

Ltac binv H H1 H2 :=
  rewrite bind_genM in H;
  apply gen_bind_inv in H as (? & ? & ? & ? & ? & ? & H1 & H2 & ? & ?); subst;
  cbv beta in H2.

Lemma gen_arms_ok cenv penv fnames arms :
  Forall (fun p => k_ok (translate_exp cenv penv fnames (snd p))) arms ->
  forall s cl c bs s', 0 <= s ->
  gen_arms_of cenv penv fnames arms s = Ret (cl, c, bs, s') ->
  s <= s' /\ blocks_ok bs s s' /\ closed bs /\
  (forall rep l, In (rep, l) cl -> In l (inputs bs)).
Proof.
  induction arms as [|[ct ei] rest IH]; intros HF s cl c bs s' Hs H.
  - cbn in H; inversion H; subst; clear H.
    split; [lia|]; split; [apply blocks_ok_nil|]; split.
    + intros l Hl; cbn in Hl; destruct Hl.
    + intros ? ? [].
  - inversion HF as [|? ? Hei Hrest]; subst; cbn [snd] in Hei.
    cbn [gen_arms_of] in H.
    binv H M1 K1. destruct (get_ctor_rep cenv ct); cbn in M1; inversion M1; subst.
    binv K1 M2 K2. cbn in M2; inversion M2; subst.
    binv K2 M3 K3. apply capture_inv in M3 as (term & code & -> & -> & HE).
    cbv beta iota in K3.
    binv K3 M4 K4. cbn in M4; inversion M4; subst.
    apply Hei in HE as (? & BE & CE & TE); [|lia].
    binv K4 M5 K5. apply IH in M5 as (? & BR & CR & INR); auto; [|lia].
    cbn in K5; inversion K5; subst.
    change (Name (String "t" (nat_to_str (Z.to_nat x2)))) with (tname x2) in *.
    set (blk := {| blk_id := tname x2; blk_phis := []; blk_code := code;
                   blk_term := term; blk_comments := None |}).
    rewrite !app_nil_l, ?app_nil_r, app_assoc.
    (* arm's own blocks, then the arm block labelled [tname x2] *)
    assert (BA : blocks_ok (x3 ++ [blk]) x2 x8).
    { destruct BE as [L N]; split.
      - intros l Hl; rewrite inputs_app in Hl; apply in_app_or in Hl as [Hl|[<-|[]]].
        + destruct (L l Hl) as (n & ? & ->); exists n; split; auto; lia.
        + exists x2; split; [lia|reflexivity].
      - rewrite inputs_app; apply NoDup_app; [auto|repeat constructor; intros []|].
        intros l Hl [<-|[]]; destruct (L _ Hl) as (n & ? & Hn).
        apply tname_inj in Hn; lia. }
    assert (CA : closed (x3 ++ [blk])).
    { unfold closed, incl; intros l; rewrite outputs_app, inputs_app, !in_app_iff.
      cbn; unfold successors; cbn; rewrite ?app_nil_r; intuition. }
    split; [lia|]; split; [|split].
    + apply blocks_ok_app with (mid := x8); auto; lia.
    + apply closed_app; auto.
    + intros rep l [Heq|Hin]; rewrite !inputs_app, !in_app_iff.
      * inversion Heq; subst; cbn; auto.
      * eauto.
Qed.

Lemma in_switch_targets (F : ctor_rep * block_id -> list (tint_literal * block_id)) cl l :
  (forall rl p, In p (F rl) -> snd p = snd rl) ->
  In l (map snd (flat_map F cl)) -> exists rep, In (rep, l) cl.
Proof.
  intros HF Hl; apply in_map_iff in Hl as (p & <- & Hp).
  apply in_flat_map in Hp as ([rep l] & Hin & Hp).
  apply HF in Hp; cbn in Hp; subst; eauto.
Qed.

Lemma ecase_ok cenv penv fnames y arms :
  Forall (fun p => k_ok (translate_exp cenv penv fnames (snd p))) arms ->
  k_ok (translate_exp cenv penv fnames (Ecase y arms)).
Proof.
  intros HF s term c bs s' Hs H.
  cbn [translate_exp] in H.
  binv H M K.
  eapply gen_arms_ok in M as (Hs1 & BA & CA & INA); eauto.
  cbn in K; inversion K; subst; clear K.
  change (Name (String "t" (nat_to_str (Z.to_nat x2)))) with (tname x2) in *.
  change (Name (String "t" (nat_to_str (Z.to_nat (x2 + 1))))) with (tname (x2 + 1)) in *.
  change (Name (String "t" (nat_to_str (Z.to_nat (x2 + 1 + 1))))) with (tname (x2 + 1 + 1)) in *.
  (* a switch target is either the default block or an arm label *)
  assert (TGT : forall (F : ctor_rep * block_id -> list (tint_literal * block_id)) (l : block_id),
                  (forall rl p, In p (F rl) -> snd p = snd rl) ->
                  In l (map snd (flat_map F x)) -> In l (inputs x1)).
  { intros F l HFp Hl; eapply in_switch_targets in Hl as (rep & Hin); eauto. }
  assert (SW : forall (rl : ctor_rep * block_id) (p : tint_literal * block_id),
      In p ((fun rl : ctor_rep * block_id => let (y0, l) := rl in
             match y0 with rep_enum o => [switch_case o l] | rep_boxed _ _ => [] end) rl) ->
      snd p = snd rl).
  { intros [[] ?] p Hp; cbn in Hp; first [destruct Hp as [<-|[]]; reflexivity | destruct Hp]. }
  assert (SW' : forall (rl : ctor_rep * block_id) (p : tint_literal * block_id),
      In p ((fun rl : ctor_rep * block_id => let (y0, l) := rl in
             match y0 with rep_enum _ => [] | rep_boxed o _ => [switch_case o l] end) rl) ->
      snd p = snd rl).
  { intros [[] ?] p Hp; cbn in Hp; first [destruct Hp as [<-|[]]; reflexivity | destruct Hp]. }
  split; [lia|]; split; [|split].
  - apply blocks_ok_app with (mid := x2); auto; try lia.
    split.
    + intros l Hl; cbn in Hl.
      destruct Hl as [<-|[<-|[<-|[]]]]; eexists; (split; [|reflexivity]); lia.
    + cbn; repeat constructor; cbn;
        intros Hin; repeat destruct Hin as [Hin|Hin];
        try (apply tname_inj in Hin; lia); contradiction.
  - unfold closed, incl; intros l Hl; rewrite outputs_app, inputs_app, in_app_iff in *.
    destruct Hl as [Hl|Hl]; [left; apply CA; auto|].
    unfold outputs, successors in Hl; cbn in Hl.
    repeat rewrite in_app_iff in Hl; cbn in Hl.
    repeat destruct Hl as [Hl|Hl];
      first [ subst l; right; cbn; tauto
            | left; eapply TGT; [|exact Hl]; assumption
            | contradiction ].
  - intros l Hl; cbn in Hl; rewrite inputs_app, in_app_iff; right; cbn.
    destruct Hl as [<-|[<-|[]]]; tauto.
Qed.

Ltac gen_ok :=
  repeat (cbv beta zeta;
          first [ match goal with H : k_ok ?k /\ _ |- k_ok ?k => exact (proj1 H) end
                | k_ok_step
                | match goal with
                  | |- k_ok (match ?x with _ => _ end) => destruct x
                  | |- k_ok ((match ?x with _ => _ end) _) => destruct x
                  | |- k_ok (if ?x then _ else _) => destruct x
                  end ]).

Theorem translate_exp_ok cenv penv fnames e :
  k_ok (translate_exp cenv penv fnames e).
Proof.
  enough (H : k_ok (translate_exp cenv penv fnames e) /\
              match e with
              | Ecase _ arms => Forall (fun p => k_ok (translate_exp cenv penv fnames (snd p))) arms
              | _ => True
              end) by apply H.
  revert e; apply exp_ind'.
  - intros x t ys e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros v; split; [apply ecase_ok; constructor | constructor].
  - intros v l c e IHe IHl.
    assert (F : Forall (fun p => k_ok (translate_exp cenv penv fnames (snd p))) ((c, e) :: l))
      by (constructor; [apply IHe | apply IHl]).
    split; [apply ecase_ok, F | exact F].
  - intros x t n y e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros x f ft ys e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros fds e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros f t ys; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros x p e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros x p ys e IH; split; [|exact I]; cbn [translate_exp]; gen_ok.
  - intros x; split; [|exact I]; cbn [translate_exp]; gen_ok.
Qed.

(** ** Main results *)

Lemma NoDup_list_norepet {A} (l : list A) : NoDup l -> list_norepet l.
Proof. induction 1; constructor; auto. Qed.

(** The control-flow graph of every translated function body: labels are
    distinct, and every branch targets a block of the same function. *)
Definition cfg_wf (body : block typ * list (block typ)) : Prop :=
  let '(entry, blks) := body in
  wf_ocfg_bid (entry :: blks) /\ incl (outputs (entry :: blks)) (inputs (entry :: blks)).

Theorem translate_exp_to_block_wf cenv penv fnames e body :
  translate_exp_to_block cenv penv fnames e = Ret body -> cfg_wf body.
Proof.
  unfold translate_exp_to_block.
  destruct (translate_exp cenv penv fnames e 0) as [|[[[term code] bs] s']] eqn:H;
    intros Hr; inversion Hr; subst; clear Hr.
  apply translate_exp_ok in H as (? & [L N] & C & T); [|lia].
  split.
  - apply NoDup_list_norepet; rewrite inputs_cons; constructor; auto; cbn.
    intros Hin; destruct (L _ Hin) as (n & ? & Hn); symmetry in Hn; now apply tname_entry in Hn.
  - intros l; rewrite outputs_cons, inputs_cons, in_app_iff; cbn.
    intros [Hl|Hl]; right; [apply T | apply C]; auto.
Qed.

Lemma translate_fundefs_wf cenv penv fnames fds tles :
  translate_fundefs cenv penv fnames fds = Ret tles ->
  forall d, In (TLE_Definition d) tles -> cfg_wf (df_instrs d).
Proof.
  revert tles; induction fds as [f t params body fds' IH|]; intros tles H d Hin; cbn in H.
  - destruct (translate_exp_to_block cenv penv fnames body) as [|instrs] eqn:Hb; [discriminate|].
    destruct (translate_fundefs cenv penv fnames fds') as [|rest] eqn:Hr; [discriminate|].
    inversion H; subst; clear H.
    destruct Hin as [Heq|Hin].
    + inversion Heq; subst; cbn; eapply translate_exp_to_block_wf; eauto.
    + eapply IH; eauto.
  - inversion H; subst; destruct Hin.
Qed.

Lemma prim_decls_no_defs penv d : ~ In (TLE_Definition d) (prim_decls penv).
Proof.
  unfold prim_decls; intros Hin; apply in_map_iff in Hin as ([k [[[? ?] ?] ?]] & Heq & _).
  discriminate.
Qed.

(** Milestone 1: every function definition in a translated program has a
    well-formed control-flow graph. *)
Ltac prog_nonfun H Hin :=
  match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
    let Hb := fresh "Hb" in
    destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb; try rewrite Hb in H;
    [discriminate|]
  end;
  inversion H; subst; clear H;
  destruct Hin as [Heq|Hin]; [discriminate|];
  apply in_app_or in Hin as [Hin|[Heq|[]]];
  [ now apply prim_decls_no_defs in Hin
  | inversion Heq; subst; cbn; eapply translate_exp_to_block_wf; eauto].

Theorem translate_program_wf cenv penv prog tles :
  translate_program cenv penv prog = Ret tles ->
  forall d, In (TLE_Definition d) tles -> cfg_wf (df_instrs d).
Proof.
  unfold translate_program; intros H d Hin.
  destruct prog; [ prog_nonfun H Hin | prog_nonfun H Hin | prog_nonfun H Hin | prog_nonfun H Hin | | prog_nonfun H Hin | prog_nonfun H Hin | prog_nonfun H Hin | prog_nonfun H Hin ].
  match type of H with context [translate_fundefs ?a ?b ?c ?d] =>
    destruct (translate_fundefs a b c d) as [|fdefs] eqn:Hf end; try rewrite Hf in H; [discriminate|].
  match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
    destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb end; try rewrite Hb in H; [discriminate|].
  inversion H; subst; clear H.
  destruct Hin as [Heq|Hin]; [discriminate|].
  apply in_app_or in Hin as [Hin|Hin]; [now apply prim_decls_no_defs in Hin|].
  apply in_app_or in Hin as [Hin|[Heq|[]]].
  - eapply translate_fundefs_wf; eauto.
  - inversion Heq; subst; cbn; eapply translate_exp_to_block_wf; eauto.
Qed.

(** * Milestone 1b: temporaries are defined once

    LLVM block labels and instruction results share one local namespace.
    The generator names both with the counter ([tname n] = "%t<n>"), and source
    variables with "%v<x>". We prove that, inside each function, no "%t" name is
    defined twice (as a label or as an instruction result). *)

From Coq Require Import Permutation.

Definition is_t (id : raw_id) : bool :=
  match id with
  | Name (String c _) => Ascii.eqb c "t"%char
  | _ => false
  end.

Lemma is_t_tname n : is_t (tname n) = true.
Proof. reflexivity. Qed.

Lemma is_t_var x : is_t (var_to_id x) = false.
Proof. reflexivity. Qed.

Definition code_defs (c : cg_code) : list raw_id :=
  flat_map (fun ii => match fst ii with IId id => [id] | IVoid _ => [] end) c.

Definition block_defs (b : block typ) : list raw_id := blk_id b :: code_defs (blk_code b).

Definition defs_of (c : cg_code) (bs : list (block typ)) : list raw_id :=
  code_defs c ++ flat_map block_defs bs.

(* every "%t" name in [l] comes from the counter range [lo, hi), and none repeats *)
Definition t_ok (l : list raw_id) (lo hi : Z) : Prop :=
  (forall id, In id l -> is_t id = true -> exists n, lo <= n < hi /\ id = tname n) /\
  NoDup (filter is_t l).

Lemma Permutation_filter' {A} (f : A -> bool) l l' :
  Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  induction 1; cbn; auto.
  - destruct (f x); auto.
  - destruct (f x), (f y); auto; constructor.
  - eapply perm_trans; eauto.
Qed.

Lemma t_ok_perm l l' lo hi : t_ok l lo hi -> Permutation l l' -> t_ok l' lo hi.
Proof.
  intros [I N] P; split.
  - intros id Hin; apply I; eapply Permutation_in; [symmetry|]; eauto.
  - eapply Permutation_NoDup; [apply Permutation_filter'|]; eauto.
Qed.

Lemma t_ok_app l1 l2 lo mid hi :
  0 <= lo -> lo <= mid -> mid <= hi ->
  t_ok l1 lo mid -> t_ok l2 mid hi -> t_ok (l1 ++ l2) lo hi.
Proof.
  intros ? ? ? [I1 N1] [I2 N2]; split.
  - intros id Hin Ht; apply in_app_or in Hin as [Hin|Hin];
      [destruct (I1 _ Hin Ht) as (n & ? & ->) | destruct (I2 _ Hin Ht) as (n & ? & ->)];
      exists n; split; auto; lia.
  - rewrite filter_app; apply NoDup_app; auto.
    intros id F1 F2; apply filter_In in F1 as [G1 T1]; apply filter_In in F2 as [G2 _].
    destruct (I1 _ G1 T1) as (n & ? & ->), (I2 _ G2 eq_refl) as (m & ? & Hm).
    apply tname_inj in Hm; lia.
Qed.

Lemma t_ok_nil lo hi : t_ok [] lo hi.
Proof. split; [intros ? []|constructor]. Qed.

Lemma t_ok_weaken l lo hi lo' hi' : t_ok l lo hi -> lo' <= lo -> hi <= hi' -> t_ok l lo' hi'.
Proof.
  intros [I N] ? ?; split; auto.
  intros id Hin Ht; destruct (I _ Hin Ht) as (n & ? & ->); exists n; split; auto; lia.
Qed.

Lemma code_defs_app c1 c2 : code_defs (c1 ++ c2) = code_defs c1 ++ code_defs c2.
Proof. apply flat_map_app. Qed.

Lemma blocks_defs_app (b1 b2 : list (block typ)) :
  flat_map block_defs (b1 ++ b2) = flat_map block_defs b1 ++ flat_map block_defs b2.
Proof. apply flat_map_app. Qed.

Lemma defs_of_app c1 c2 b1 b2 :
  Permutation (defs_of c1 b1 ++ defs_of c2 b2) (defs_of (c1 ++ c2) (b1 ++ b2)).
Proof.
  unfold defs_of; rewrite code_defs_app, blocks_defs_app, <- !app_assoc.
  apply Permutation_app_head, Permutation_app_swap_app.
Qed.

Definition ids_ok {A} (m : genM A) : Prop :=
  forall s a c bs s', 0 <= s -> m s = Ret (a, c, bs, s') ->
    s <= s' /\ t_ok (defs_of c bs) s s'.

Lemma ids_ok_bind {A B} (m : genM A) (f : A -> genM B) :
  ids_ok m -> (forall a, ids_ok (f a)) ->
  ids_ok (@ExtLib.Structures.Monad.bind genM Monad_genM A B m f).
Proof.
  intros Hm Hf s b c bs s' Hs H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  apply Hm in H1 as [? T1]; auto; apply Hf in H2 as [? T2]; [|lia].
  split; [lia|]; eapply t_ok_perm; [|apply defs_of_app].
  eapply t_ok_app; eauto; lia.
Qed.

Lemma ids_ok_ret {A} (a : A) : ids_ok (@ExtLib.Structures.Monad.ret genM Monad_genM A a).
Proof. intros s ? ? ? ? ? H; cbn in H; inversion H; split; [lia|apply t_ok_nil]. Qed.

Lemma ids_ok_fail {A} msg : ids_ok (@gen_fail A msg).
Proof. intros s ? ? ? ? ? H; discriminate. Qed.

Lemma ids_ok_lift_err {A} (e : error A) : ids_ok (lift_err e).
Proof. intros s ? ? ? ? ? H; destruct e; inversion H; split; [lia|apply t_ok_nil]. Qed.

Lemma ids_ok_fresh_id : ids_ok fresh_id.
Proof. intros s ? ? ? ? ? H; inversion H; split; [lia|apply t_ok_nil]. Qed.

Lemma ids_ok_fresh_void : ids_ok fresh_void.
Proof. intros s ? ? ? ? ? H; inversion H; split; [lia|apply t_ok_nil]. Qed.

Lemma ids_ok_emit_void n i : ids_ok (emit (IVoid n, i)).
Proof. intros s ? ? ? ? ? H; inversion H; split; [lia|apply t_ok_nil]. Qed.

Lemma ids_ok_emit_var x i : ids_ok (emit (IId (var_to_id x), i)).
Proof.
  intros s ? ? ? ? ? H; inversion H; subst; split; [lia|split].
  - intros id [<-|[]] Ht; rewrite is_t_var in Ht; discriminate.
  - cbn; constructor.
Qed.

(* allocate a fresh "%t" name and define it by one instruction *)
Lemma ids_ok_fresh_emit {A} (mk : raw_id -> instr typ) (r : raw_id -> A) :
  ids_ok (@ExtLib.Structures.Monad.bind genM Monad_genM _ _ fresh_id (fun id =>
          @ExtLib.Structures.Monad.bind genM Monad_genM _ _ (emit (IId id, mk id)) (fun _ =>
          @ExtLib.Structures.Monad.ret genM Monad_genM _ (r id)))).
Proof.
  intros s ? ? ? ? ? H; cbn in H; inversion H; subst; split; [lia|split].
  - intros id [<-|[]] _; exists s; split; [lia|reflexivity].
  - cbn; repeat constructor; intros [].
Qed.

#[local] Hint Resolve ids_ok_ret ids_ok_fail ids_ok_lift_err ids_ok_fresh_id
  ids_ok_fresh_void ids_ok_emit_void ids_ok_emit_var : ids.

Ltac ids_step :=
  cbv beta zeta;
  first [ match goal with H : ids_ok ?k /\ _ |- ids_ok ?k => exact (proj1 H) end
        | solve [eauto with ids]
        | apply ids_ok_fresh_emit
        | apply ids_ok_bind; [|intro]
        | match goal with
          | |- ids_ok (match ?x with _ => _ end) => destruct x
          | |- ids_ok ((match ?x with _ => _ end) _) => destruct x
          | |- ids_ok (if ?x then _ else _) => destruct x
          end ].

Ltac ids_solve := repeat ids_step.

Lemma ids_ok_emit_op op : ids_ok (emit_op op).
Proof. apply ids_ok_fresh_emit. Qed.
Lemma ids_ok_gen_alloc n : ids_ok (gen_alloc n).
Proof. unfold gen_alloc; ids_solve; apply ids_ok_emit_op. Qed.
Lemma ids_ok_gen_store p v : ids_ok (gen_store p v).
Proof. unfold gen_store; ids_solve. Qed.
Lemma ids_ok_gen_gep p i : ids_ok (gen_gep p i).
Proof. apply ids_ok_emit_op. Qed.
Lemma ids_ok_gen_operand fs y : ids_ok (gen_operand fs y).
Proof. unfold gen_operand; ids_solve; apply ids_ok_emit_op. Qed.
Lemma ids_ok_bind_var_op x op : ids_ok (bind_var_op x op).
Proof. apply ids_ok_emit_var. Qed.

#[local] Hint Resolve ids_ok_emit_op ids_ok_gen_alloc ids_ok_gen_store ids_ok_gen_gep
  ids_ok_gen_operand ids_ok_bind_var_op : ids.

Lemma ids_ok_store_fields fs p i ys : ids_ok (store_fields fs p i ys).
Proof. revert i; induction ys; intros; cbn; ids_solve. Qed.
Lemma ids_ok_gen_args fs ys : ids_ok (gen_args fs ys).
Proof. induction ys; cbn; ids_solve. Qed.
Lemma ids_ok_gen_callee fs f n : ids_ok (gen_callee fs f n).
Proof. unfold gen_callee; ids_solve. Qed.

#[local] Hint Resolve ids_ok_store_fields ids_ok_gen_args ids_ok_gen_callee : ids.

Lemma gen_arms_ids cenv penv fnames arms :
  Forall (fun p => ids_ok (translate_exp cenv penv fnames (snd p))) arms ->
  forall s cl c bs s', 0 <= s ->
  gen_arms_of cenv penv fnames arms s = Ret (cl, c, bs, s') ->
  c = [] /\ s <= s' /\ t_ok (flat_map block_defs bs) s s'.
Proof.
  induction arms as [|[ct ei] rest IH]; intros HF s cl c bs s' Hs H.
  - cbn in H; inversion H; subst; split; [|split]; [reflexivity|lia|apply t_ok_nil].
  - inversion HF as [|? ? Hei Hrest]; subst; cbn [snd] in Hei.
    cbn [gen_arms_of] in H.
    binv H M1 K1. destruct (get_ctor_rep cenv ct); cbn in M1; inversion M1; subst.
    binv K1 M2 K2. cbn in M2; inversion M2; subst.
    binv K2 M3 K3. apply capture_inv in M3 as (term & code & -> & -> & HE).
    cbv beta iota in K3.
    binv K3 M4 K4. cbn in M4; inversion M4; subst.
    apply Hei in HE as (? & TE); [|lia].
    binv K4 M5 K5. apply IH in M5 as (-> & ? & TR); auto; [|lia].
    cbn in K5; inversion K5; subst.
    split; [reflexivity|split; [lia|]].
    rewrite !app_nil_l, ?app_nil_r, !blocks_defs_app; cbn [flat_map block_defs blk_id blk_code].
    rewrite app_nil_r, app_assoc.
    apply t_ok_app with (mid := x8); auto; try lia.
    eapply t_ok_perm; [|apply Permutation_app_comm].
    unfold block_defs at 1; cbn [blk_id blk_code].
    change (?a :: ?l) with ([a] ++ l); rewrite <- app_assoc.
    apply t_ok_app with (mid := x2 + 1); try lia.
    + split; [intros id [<-|[]] _; exists x2; split; [lia|reflexivity] | repeat constructor; intros []].
    + unfold defs_of in TE; exact TE.
Qed.

Lemma ecase_ids cenv penv fnames y arms :
  Forall (fun p => ids_ok (translate_exp cenv penv fnames (snd p))) arms ->
  ids_ok (translate_exp cenv penv fnames (Ecase y arms)).
Proof.
  intros HF s term c bs s' Hs H.
  cbn [translate_exp] in H.
  binv H M K.
  eapply gen_arms_ids in M as (-> & Hs1 & TA); eauto.
  cbn in K; inversion K; subst; clear K.
  split; [lia|].
  unfold defs_of; rewrite blocks_defs_app; cbn [code_defs app].
  (* the arms' names come first in the counter; the ten dispatch names after *)
  eapply t_ok_perm; [|apply Permutation_app_swap_app].
  apply t_ok_app with (mid := x2); auto; try lia.
  cbn; split.
  - intros id Hin _; repeat destruct Hin as [<-|Hin]; try contradiction;
      eexists; (split; [|reflexivity]); lia.
  - repeat constructor; intros Hin; repeat destruct Hin as [Hin|Hin]; try contradiction;
      apply tname_inj in Hin; lia.
Qed.

Theorem translate_exp_ids cenv penv fnames e :
  ids_ok (translate_exp cenv penv fnames e).
Proof.
  enough (H : ids_ok (translate_exp cenv penv fnames e) /\
              match e with
              | Ecase _ arms => Forall (fun p => ids_ok (translate_exp cenv penv fnames (snd p))) arms
              | _ => True
              end) by apply H.
  revert e; apply exp_ind'.
  - intros x t ys e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros v; split; [apply ecase_ids; constructor | constructor].
  - intros v l c e IHe IHl.
    assert (F : Forall (fun p => ids_ok (translate_exp cenv penv fnames (snd p))) ((c, e) :: l))
      by (constructor; [apply IHe | apply IHl]).
    split; [apply ecase_ids, F | exact F].
  - intros x t n y e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros x f ft ys e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros fds e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros f t ys; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros x p e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros x p ys e IH; split; [|exact I]; cbn [translate_exp]; ids_solve.
  - intros x; split; [|exact I]; cbn [translate_exp]; ids_solve.
Qed.

(** No "%t" name (block label or instruction result) is defined twice in a
    function body. *)
Definition t_unique (body : block typ * list (block typ)) : Prop :=
  let '(entry, blks) := body in NoDup (filter is_t (flat_map block_defs (entry :: blks))).

Theorem translate_exp_to_block_t_unique cenv penv fnames e body :
  translate_exp_to_block cenv penv fnames e = Ret body -> t_unique body.
Proof.
  unfold translate_exp_to_block.
  destruct (translate_exp cenv penv fnames e 0) as [|[[[term code] bs] s']] eqn:H;
    intros Hr; inversion Hr; subst; clear Hr.
  apply translate_exp_ids in H as (_ & _ & N); [|lia].
  unfold t_unique; cbn [flat_map block_defs blk_id blk_code app].
  change (filter is_t (Name "entry" :: ?l)) with (filter is_t l).
  exact N.
Qed.

(** Every function body in a translated program comes from [translate_exp_to_block]. *)
Lemma translate_fundefs_bodies cenv penv fnames fds tles :
  translate_fundefs cenv penv fnames fds = Ret tles ->
  forall d, In (TLE_Definition d) tles ->
  exists e, translate_exp_to_block cenv penv fnames e = Ret (df_instrs d).
Proof.
  revert tles; induction fds as [f t params body fds' IH|]; intros tles H d Hin; cbn in H.
  - destruct (translate_exp_to_block cenv penv fnames body) as [|instrs] eqn:Hb; [discriminate|].
    destruct (translate_fundefs cenv penv fnames fds') as [|rest] eqn:Hr; [discriminate|].
    inversion H; subst; clear H.
    destruct Hin as [Heq|Hin]; [inversion Heq; subst; eauto | eapply IH; eauto].
  - inversion H; subst; destruct Hin.
Qed.

Ltac prog_body H Hin :=
  match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
    let Hb := fresh "Hb" in
    destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb; try rewrite Hb in H;
    [discriminate|]
  end;
  inversion H; subst; clear H;
  destruct Hin as [Heq|Hin]; [discriminate|];
  apply in_app_or in Hin as [Hin|[Heq|[]]];
  [ now apply prim_decls_no_defs in Hin | inversion Heq; subst; cbn; eauto ].

Lemma translate_program_bodies cenv penv prog tles :
  translate_program cenv penv prog = Ret tles ->
  forall d, In (TLE_Definition d) tles ->
  exists fnames e, translate_exp_to_block cenv penv fnames e = Ret (df_instrs d).
Proof.
  unfold translate_program; intros H d Hin.
  destruct prog; [ prog_body H Hin | prog_body H Hin | prog_body H Hin | prog_body H Hin
                 | | prog_body H Hin | prog_body H Hin | prog_body H Hin | prog_body H Hin ].
  match type of H with context [translate_fundefs ?a ?b ?c ?d] =>
    destruct (translate_fundefs a b c d) as [|fdefs] eqn:Hf end; try rewrite Hf in H; [discriminate|].
  match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
    destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb end; try rewrite Hb in H; [discriminate|].
  inversion H; subst; clear H.
  destruct Hin as [Heq|Hin]; [discriminate|].
  apply in_app_or in Hin as [Hin|Hin]; [now apply prim_decls_no_defs in Hin|].
  apply in_app_or in Hin as [Hin|[Heq|[]]].
  - eapply translate_fundefs_bodies in Hf as [e He]; eauto.
  - inversion Heq; subst; cbn; eauto.
Qed.

(** Milestone 1b: in every function of a translated program, each "%t"
    temporary (label or value) is defined exactly once. *)
Theorem translate_program_t_unique cenv penv prog tles :
  translate_program cenv penv prog = Ret tles ->
  forall d, In (TLE_Definition d) tles -> t_unique (df_instrs d).
Proof.
  intros H d Hin.
  destruct (translate_program_bodies _ _ _ _ H d Hin) as (fnames & e & He).
  eapply translate_exp_to_block_t_unique; eauto.
Qed.

(** * Milestone 1c: source variables are defined once

    Every "%v<x>" name defined in a function is a parameter or the binder of a
    LambdaANF variable [x]. Assuming CertiCoq's [unique_bindings] invariant of
    the input program, no "%v" name is defined twice. *)

From CertiCoq.LambdaANF Require identifiers Ensembles_util.
From Coq Require Import DecimalPos.

Lemma pos_to_str_inj p q : pos_to_str p = pos_to_str q -> p = q.
Proof.
  unfold pos_to_str; intros H.
  apply (f_equal bytestring.String.of_string) in H; rewrite !bs_of_to_string in H.
  apply string_of_uint_inj in H.
  apply (f_equal Pos.of_uint) in H; rewrite !DecimalPos.Unsigned.of_to in H.
  now inversion H.
Qed.

Lemma var_to_id_inj x y : var_to_id x = var_to_id y -> x = y.
Proof. unfold var_to_id; intros H; inversion H; now apply pos_to_str_inj. Qed.

Definition is_v (id : raw_id) : bool :=
  match id with
  | Name (String c _) => Ascii.eqb c "v"%char
  | _ => false
  end.

Lemma is_v_var x : is_v (var_to_id x) = true.
Proof. reflexivity. Qed.

(* the "%v" definitions among the code and blocks emitted by a computation *)
Definition vl (c : cg_code) (bs : list (block typ)) : list raw_id := filter is_v (defs_of c bs).

Lemma vl_app c1 c2 b1 b2 : Permutation (vl c1 b1 ++ vl c2 b2) (vl (c1 ++ c2) (b1 ++ b2)).
Proof. unfold vl; rewrite <- filter_app; apply Permutation_filter', defs_of_app. Qed.

(* emits no "%v" definition *)
Definition nov {A} (m : genM A) : Prop :=
  forall s a c bs s', m s = Ret (a, c, bs, s') -> vl c bs = [].

(* every "%v" definition binds a variable of [S], and none repeats *)
Definition vok {A} (S : var -> Prop) (m : genM A) : Prop :=
  forall s a c bs s', m s = Ret (a, c, bs, s') ->
    (forall id, In id (vl c bs) -> exists x, S x /\ id = var_to_id x) /\ NoDup (vl c bs).

Lemma nov_bind {A B} (m : genM A) (f : A -> genM B) :
  nov m -> (forall a, nov (f a)) -> nov (@ExtLib.Structures.Monad.bind genM Monad_genM A B m f).
Proof.
  intros Hm Hf s b c bs s' H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  pose proof (vl_app c1 c2 bs1 bs2) as P; rewrite (Hm _ _ _ _ _ H1), (Hf _ _ _ _ _ _ H2) in P.
  now apply Permutation_nil in P.
Qed.

Lemma nov_ret {A} (a : A) : nov (@ExtLib.Structures.Monad.ret genM Monad_genM A a).
Proof. intros s ? ? ? ? H; cbn in H; inversion H; reflexivity. Qed.
Lemma nov_fail {A} msg : nov (@gen_fail A msg).
Proof. intros s ? ? ? ? H; discriminate. Qed.
Lemma nov_lift_err {A} (e : error A) : nov (lift_err e).
Proof. intros s ? ? ? ? H; destruct e; inversion H; reflexivity. Qed.
Lemma nov_fresh_id : nov fresh_id.
Proof. intros s ? ? ? ? H; inversion H; reflexivity. Qed.
Lemma nov_fresh_void : nov fresh_void.
Proof. intros s ? ? ? ? H; inversion H; reflexivity. Qed.
Lemma nov_emit_void n i : nov (emit (IVoid n, i)).
Proof. intros s ? ? ? ? H; inversion H; reflexivity. Qed.
Lemma nov_fresh_emit {A} (mk : raw_id -> instr typ) (r : raw_id -> A) :
  nov (@ExtLib.Structures.Monad.bind genM Monad_genM _ _ fresh_id (fun id =>
       @ExtLib.Structures.Monad.bind genM Monad_genM _ _ (emit (IId id, mk id)) (fun _ =>
       @ExtLib.Structures.Monad.ret genM Monad_genM _ (r id)))).
Proof. intros s ? ? ? ? H; cbn in H; inversion H; reflexivity. Qed.

#[local] Hint Resolve nov_ret nov_fail nov_lift_err nov_fresh_id nov_fresh_void nov_emit_void : nov.

Ltac nov_solve :=
  repeat (cbv beta zeta;
          first [ solve [eauto with nov]
                | apply nov_fresh_emit
                | apply nov_bind; [|intro]
                | match goal with
                  | |- nov (match ?x with _ => _ end) => destruct x
                  | |- nov (if ?x then _ else _) => destruct x
                  end ]).

Lemma nov_emit_op op : nov (emit_op op).
Proof. apply nov_fresh_emit. Qed.
Lemma nov_gen_alloc n : nov (gen_alloc n).
Proof. unfold gen_alloc; nov_solve; apply nov_emit_op. Qed.
Lemma nov_gen_store p v : nov (gen_store p v).
Proof. unfold gen_store; nov_solve. Qed.
Lemma nov_gen_gep p i : nov (gen_gep p i).
Proof. apply nov_emit_op. Qed.
Lemma nov_gen_operand fs y : nov (gen_operand fs y).
Proof. unfold gen_operand; nov_solve; apply nov_emit_op. Qed.
#[local] Hint Resolve nov_emit_op nov_gen_alloc nov_gen_store nov_gen_gep nov_gen_operand : nov.
Lemma nov_store_fields fs p i ys : nov (store_fields fs p i ys).
Proof. revert i; induction ys; intros; cbn; nov_solve. Qed.
Lemma nov_gen_args fs ys : nov (gen_args fs ys).
Proof. induction ys; cbn; nov_solve. Qed.
Lemma nov_gen_callee fs f n : nov (gen_callee fs f n).
Proof. unfold gen_callee; nov_solve. Qed.
#[local] Hint Resolve nov_store_fields nov_gen_args nov_gen_callee : nov.

Lemma vok_nov {A} S (m : genM A) : nov m -> vok S m.
Proof.
  intros H s a c bs s' Hm; rewrite (H _ _ _ _ _ Hm); split; [intros ? []|constructor].
Qed.

Lemma vok_prefix {A B} S (m : genM A) (f : A -> genM B) :
  nov m -> (forall a, vok S (f a)) -> vok S (@ExtLib.Structures.Monad.bind genM Monad_genM A B m f).
Proof.
  intros Hm Hf s b c bs s' H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  pose proof (vl_app c1 c2 bs1 bs2) as P; rewrite (Hm _ _ _ _ _ H1) in P; cbn in P.
  apply Hf in H2 as [I N]; split.
  - intros id Hin; apply I; eapply Permutation_in; [symmetry|]; eauto.
  - eapply Permutation_NoDup; eauto.
Qed.

(* define source variable [x], then continue with [k] *)
Lemma vok_bind_var {B} (S S' : var -> Prop) x i (k : genM B) :
  ~ S' x -> vok S' k -> (forall y, y = x \/ S' y -> S y) ->
  vok S (@ExtLib.Structures.Monad.bind genM Monad_genM _ B (emit (IId (var_to_id x), i)) (fun _ => k)).
Proof.
  intros Hx Hk HS s b c bs s' H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  inversion H1; subst; clear H1.
  pose proof (vl_app [(IId (var_to_id x), i)] c2 [] bs2) as P; cbn in P.
  apply Hk in H2 as [I N]; split.
  - intros id Hin; eapply Permutation_in in Hin; [|symmetry; exact P].
    destruct Hin as [<-|Hin]; [exists x; split; auto|].
    destruct (I _ Hin) as (y & ? & ->); exists y; split; auto.
  - eapply Permutation_NoDup; [exact P|]; constructor; auto.
    intros Hin; destruct (I _ Hin) as (y & ? & Hy); apply var_to_id_inj in Hy; subst; auto.
Qed.

Definition vfacts (S : var -> Prop) (L : list raw_id) : Prop :=
  (forall id, In id L -> exists x, S x /\ id = var_to_id x) /\ NoDup L.

Lemma vfacts_perm S L L' : vfacts S L -> Permutation L L' -> vfacts S L'.
Proof.
  intros [I N] P; split; [intros id Hin; apply I; eapply Permutation_in; [symmetry|]; eauto
                         | eapply Permutation_NoDup; eauto].
Qed.

Lemma vfacts_app (S1 S2 S : var -> Prop) L1 L2 :
  vfacts S1 L1 -> vfacts S2 L2 -> (forall x, S1 x -> S2 x -> False) ->
  (forall x, S1 x \/ S2 x -> S x) -> vfacts S (L1 ++ L2).
Proof.
  intros [I1 N1] [I2 N2] D HS; split.
  - intros id Hin; apply in_app_or in Hin as [Hin|Hin];
      [destruct (I1 _ Hin) as (x & ? & ->) | destruct (I2 _ Hin) as (x & ? & ->)]; eauto.
  - apply NoDup_app; auto; intros id H1 H2.
    destruct (I1 _ H1) as (x & ? & ->), (I2 _ H2) as (y & ? & Hy).
    apply var_to_id_inj in Hy; subst; eauto.
Qed.

Lemma disjoint_elim {A} (S1 S2 : Ensembles.Ensemble A) x :
  Ensembles.Disjoint A S1 S2 -> S1 x -> S2 x -> False.
Proof. intros [D] H1 H2; apply (D x); constructor; auto. Qed.

(* the "%v" definitions of case arms: those of the arm bodies *)
Lemma gen_arms_vok cenv penv fnames y arms :
  Forall (fun p => identifiers.unique_bindings (snd p) ->
                   vok (identifiers.bound_var (snd p)) (translate_exp cenv penv fnames (snd p))) arms ->
  identifiers.unique_bindings (Ecase y arms) ->
  vok (identifiers.bound_var (Ecase y arms)) (gen_arms_of cenv penv fnames arms).
Proof.
  induction arms as [|[ct ei] rest IH]; intros HF HU s cl c bs s' H.
  - cbn in H; inversion H; subst; split; [intros ? []|constructor].
  - inversion HF as [|? ? Hei Hrest]; subst; cbn [snd] in Hei.
    inversion HU; subst.
    match goal with
    | H1 : identifiers.unique_bindings (Ecase _ rest), H2 : identifiers.unique_bindings ei,
      H3 : Ensembles.Disjoint _ _ _ |- _ => rename H1 into HUr, H2 into HUe, H3 into HD
    end.
    cbn [gen_arms_of] in H.
    binv H M1 K1. destruct (get_ctor_rep cenv ct); cbn in M1; inversion M1; subst.
    binv K1 M2 K2. cbn in M2; inversion M2; subst.
    binv K2 M3 K3. apply capture_inv in M3 as (term & code & -> & -> & HE).
    cbv beta iota in K3.
    binv K3 M4 K4. cbn in M4; inversion M4; subst.
    apply (Hei HUe) in HE.
    binv K4 M5 K5. apply (IH Hrest HUr) in M5.
    cbn in K5; inversion K5; subst.
    eapply vfacts_perm.
    + eapply vfacts_app; [exact HE | exact M5 | |].
      * intros z H1 H2; eapply disjoint_elim; eauto.
      * intros z [Hx|Hx].
        -- econstructor; [exact Hx | left; reflexivity].
        -- inversion Hx; subst; econstructor; [eassumption | right; eassumption].
    + unfold vl, defs_of.
      rewrite !app_nil_l, ?app_nil_r, !blocks_defs_app, !filter_app.
      cbn [flat_map block_defs blk_id blk_code app filter is_v tname String.append].
      rewrite ?filter_app, <- !app_assoc, app_nil_r.
      (* A ++ B ++ C ++ D  ~  C ++ B ++ A ++ D *)
      etransitivity; [apply Permutation_app_head, Permutation_app_swap_app|].
      etransitivity; [apply Permutation_app_swap_app|].
      apply Permutation_app_head, Permutation_app_swap_app.
Qed.

Lemma ecase_vok cenv penv fnames y arms :
  Forall (fun p => identifiers.unique_bindings (snd p) ->
                   vok (identifiers.bound_var (snd p)) (translate_exp cenv penv fnames (snd p))) arms ->
  identifiers.unique_bindings (Ecase y arms) ->
  vok (identifiers.bound_var (Ecase y arms)) (translate_exp cenv penv fnames (Ecase y arms)).
Proof.
  intros HF HU s term c bs s' H.
  cbn [translate_exp] in H.
  binv H M K.
  eapply gen_arms_vok in M; eauto.
  cbn in K; inversion K; subst; clear K.
  eapply vfacts_perm; [exact M|].
  (* the dispatch code and blocks only define "%t" names *)
  unfold vl, defs_of; rewrite code_defs_app, blocks_defs_app, !filter_app; cbn.
  rewrite ?app_nil_r; apply Permutation_refl.
Qed.

Ltac vok_steps :=
  repeat (cbv beta zeta;
          first [ apply vok_nov; solve [nov_solve]
                | apply vok_prefix; [solve [nov_solve] | intro]
                | match goal with
                  | |- vok _ (match ?x with _ => _ end) => destruct x
                  | |- vok _ ((match ?x with _ => _ end) _) => destruct x
                  | |- vok _ (if ?x then _ else _) => destruct x
                  end ]).

Ltac vok_bind C1 C2 :=
  try unfold bind_var_op;
  eapply vok_bind_var;
  [ eassumption
  | match goal with
    | IH : (identifiers.unique_bindings ?e' -> _) /\ _, HUe : identifiers.unique_bindings ?e' |- _ =>
        exact (proj1 IH HUe)
    end
  | intros ? [->|?]; [apply C1 | apply C2; assumption] ].

Theorem translate_exp_vok cenv penv fnames e :
  identifiers.unique_bindings e ->
  vok (identifiers.bound_var e) (translate_exp cenv penv fnames e).
Proof.
  enough (H : (identifiers.unique_bindings e ->
               vok (identifiers.bound_var e) (translate_exp cenv penv fnames e)) /\
              match e with
              | Ecase _ arms =>
                  Forall (fun p => identifiers.unique_bindings (snd p) ->
                    vok (identifiers.bound_var (snd p)) (translate_exp cenv penv fnames (snd p))) arms
              | _ => True
              end) by apply H.
  revert e; apply exp_ind'.
  - intros x t ys e IH; split; [|exact I]; intros HU; inversion HU; subst.
    cbn [translate_exp]; vok_steps;
      vok_bind identifiers.Bound_Econstr1 identifiers.Bound_Econstr2.
  - intros v; split; [intros HU; apply ecase_vok; auto | constructor].
  - intros v l c e IHe IHl.
    assert (F : Forall (fun p => identifiers.unique_bindings (snd p) ->
                  vok (identifiers.bound_var (snd p)) (translate_exp cenv penv fnames (snd p)))
                ((c, e) :: l)) by (constructor; [apply IHe | apply IHl]).
    split; [intros HU; apply ecase_vok; auto | exact F].
  - intros x t n y e IH; split; [|exact I]; intros HU; inversion HU; subst.
    cbn [translate_exp]; vok_steps;
      vok_bind identifiers.Bound_Eproj1 identifiers.Bound_Eproj2.
  - intros x f ft ys e IH; split; [|exact I]; intros HU; inversion HU; subst.
    cbn [translate_exp]; vok_steps;
      vok_bind identifiers.Bound_Eletapp1 identifiers.Bound_Eletapp2.
  - intros fds e IH; split; [|exact I]; intros HU; cbn [translate_exp]; vok_steps.
  - intros f t ys; split; [|exact I]; intros HU; cbn [translate_exp]; vok_steps.
  - intros x p e IH; split; [|exact I]; intros HU; inversion HU; subst.
    cbn [translate_exp]; vok_steps;
      vok_bind identifiers.Bound_Eprim_val1 identifiers.Bound_Eprim_val2.
  - intros x p ys e IH; split; [|exact I]; intros HU; inversion HU; subst.
    cbn [translate_exp]; vok_steps;
      vok_bind identifiers.Bound_Eprim1 identifiers.Bound_Eprim2.
  - intros x; split; [|exact I]; intros HU; cbn [translate_exp]; vok_steps.
Qed.

(** No "%v" name is defined twice in a function: parameters and the variables
    bound in the body are pairwise distinct. *)
Definition v_unique (args : list raw_id) (body : block typ * list (block typ)) : Prop :=
  let '(entry, blks) := body in NoDup (args ++ filter is_v (flat_map block_defs (entry :: blks))).

Theorem translate_exp_to_block_v_unique cenv penv fnames params e body :
  NoDup params ->
  (forall x, In x params -> identifiers.bound_var e x -> False) ->
  identifiers.unique_bindings e ->
  translate_exp_to_block cenv penv fnames e = Ret body ->
  v_unique (map var_to_id params) body.
Proof.
  intros Hp Hd HU; unfold translate_exp_to_block.
  destruct (translate_exp cenv penv fnames e 0) as [|[[[term code] bs] s']] eqn:H;
    intros Hr; inversion Hr; subst; clear Hr.
  apply (translate_exp_vok cenv penv fnames e HU) in H as [I N].
  unfold v_unique; cbn [flat_map block_defs blk_id blk_code app].
  change (filter is_v (Name "entry" :: ?l)) with (filter is_v l).
  apply NoDup_app; auto.
  - apply FinFun.Injective_map_NoDup; auto; intros ? ? ?; now apply var_to_id_inj.
  - intros id H1 H2; apply in_map_iff in H1 as (x & <- & Hx).
    destruct (I _ H2) as (y & Hy & Heq); apply var_to_id_inj in Heq; subst; eauto.
Qed.

Lemma translate_fundefs_v_unique cenv penv fnames fds tles :
  identifiers.unique_bindings_fundefs fds ->
  translate_fundefs cenv penv fnames fds = Ret tles ->
  forall d, In (TLE_Definition d) tles -> v_unique (df_args d) (df_instrs d).
Proof.
  revert tles; induction fds as [f t params body fds' IH|]; intros tles HU H d Hin; cbn in H.
  - inversion HU; subst.
    match goal with
    | H1 : Ensembles.Disjoint _ (identifiers.bound_var body) (Ensembles_util.FromList params) |- _ => rename H1 into Hd1
    end.
    destruct (translate_exp_to_block cenv penv fnames body) as [|instrs] eqn:Hb; [discriminate|].
    destruct (translate_fundefs cenv penv fnames fds') as [|rest] eqn:Hr; [discriminate|].
    inversion H; subst; clear H.
    destruct Hin as [Heq|Hin]; [|eapply IH; eauto].
    inversion Heq; subst; cbn.
    eapply translate_exp_to_block_v_unique; eauto.
    intros x Hx Hb'; eapply disjoint_elim; [exact Hd1 | exact Hb' | exact Hx].
  - inversion H; subst; destruct Hin.
Qed.

(** Milestone 1c: if the input program has unique bindings (an invariant
    CertiCoq's earlier passes establish), then in every translated function no
    "%v" name (parameter or bound variable) is defined twice. *)
Theorem translate_program_v_unique cenv penv prog tles :
  identifiers.unique_bindings prog ->
  translate_program cenv penv prog = Ret tles ->
  forall d, In (TLE_Definition d) tles -> v_unique (df_args d) (df_instrs d).
Proof.
  unfold translate_program; intros HU H d Hin.
  destruct prog;
    try (match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
           destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb; try rewrite Hb in H;
           [discriminate|] end;
         inversion H; subst; clear H;
         destruct Hin as [Heq|Hin]; [discriminate|];
         apply in_app_or in Hin as [Hin|[Heq|[]]];
         [ now apply prim_decls_no_defs in Hin
         | inversion Heq; subst; cbn;
           apply (translate_exp_to_block_v_unique _ _ _ [] _ _ (NoDup_nil _) (fun _ H _ => H) HU Hb) ];
         fail).
  inversion HU; subst.
  match type of H with context [translate_fundefs ?a ?b ?c ?d] =>
    destruct (translate_fundefs a b c d) as [|fdefs] eqn:Hf end; try rewrite Hf in H; [discriminate|].
  match type of H with context [translate_exp_to_block ?a ?b ?c ?d] =>
    destruct (translate_exp_to_block a b c d) as [|instrs] eqn:Hb end; try rewrite Hb in H; [discriminate|].
  inversion H; subst; clear H.
  destruct Hin as [Heq|Hin]; [discriminate|].
  apply in_app_or in Hin as [Hin|Hin]; [now apply prim_decls_no_defs in Hin|].
  apply in_app_or in Hin as [Hin|[Heq|[]]].
  - eapply translate_fundefs_v_unique; eauto.
  - inversion Heq; subst; cbn.
    exact (translate_exp_to_block_v_unique _ _ _ [] _ _ (NoDup_nil _) (fun _ H _ => H) H2 Hb).
Qed.

(** * Milestone 1d: every global name used by the code is declared

    The generated code only uses a few instruction and operand shapes; every
    operand is a local, an integer, or a global in [G]. For a translated
    program, [G] is the list of names its top-level entities declare or define
    ("malloc", the primitives in [prim_env], the program's functions, main). *)

Section Globals.

Variable G : list raw_id.

Definition atom_g (e : LLVMAst.exp typ) : Prop :=
  match e with
  | EXP_Ident (ID_Global g) => In g G
  | EXP_Ident (ID_Local _) => True
  | EXP_Integer _ => True
  | _ => False
  end.

Definition op_g (e : LLVMAst.exp typ) : Prop :=
  match e with
  | OP_IBinop _ _ a b => atom_g a /\ atom_g b
  | OP_ICmp _ _ a b => atom_g a /\ atom_g b
  | OP_Conversion _ _ a _ => atom_g a
  | OP_GetElementPtr _ p idx => atom_g (snd p) /\ Forall (fun te => atom_g (snd te)) idx
  | _ => False
  end.

Definition instr_g (i : instr typ) : Prop :=
  match i with
  | INSTR_Op op => op_g op
  | INSTR_Call f args _ => atom_g (snd f) /\ Forall (fun a => atom_g (snd (fst a))) args
  | INSTR_Load _ p _ => atom_g (snd p)
  | INSTR_Store v p _ => atom_g (snd v) /\ atom_g (snd p)
  | _ => False
  end.

Definition term_g (t : terminator typ) : Prop :=
  match t with
  | TERM_Ret v => atom_g (snd v)
  | TERM_Br v _ _ => atom_g (snd v)
  | TERM_Switch v _ _ => atom_g (snd v)
  | TERM_Unreachable => True
  | _ => False
  end.

Definition code_g (c : cg_code) : Prop := Forall (fun i => instr_g (snd i)) c.

Definition block_g (b : block typ) : Prop :=
  blk_phis b = [] /\ code_g (blk_code b) /\ term_g (blk_term b).

Definition gok {A} (P : A -> Prop) (m : genM A) : Prop :=
  forall s a c bs s', m s = Ret (a, c, bs, s') -> P a /\ code_g c /\ Forall block_g bs.

Lemma gok_bind {A B} (P : A -> Prop) (Q : B -> Prop) (m : genM A) (f : A -> genM B) :
  gok P m -> (forall a, P a -> gok Q (f a)) ->
  gok Q (@ExtLib.Structures.Monad.bind genM Monad_genM A B m f).
Proof.
  intros Hm Hf s b c bs s' H; rewrite bind_genM in H.
  apply gen_bind_inv in H as (a & c1 & bs1 & s1 & c2 & bs2 & H1 & H2 & -> & ->).
  apply Hm in H1 as (Pa & C1 & B1); apply (Hf a Pa) in H2 as (Qb & C2 & B2).
  split; [exact Qb|]; split; apply Forall_app; auto.
Qed.

Lemma gok_ret {A} (P : A -> Prop) (a : A) :
  P a -> gok P (@ExtLib.Structures.Monad.ret genM Monad_genM A a).
Proof. intros Ha s ? ? ? ? H; cbn in H; inversion H; subst; repeat constructor; auto. Qed.

Lemma gok_ret_eq {A} (a : A) : gok (fun x => x = a) (@ExtLib.Structures.Monad.ret genM Monad_genM A a).
Proof. apply gok_ret; reflexivity. Qed.

Lemma gok_fail {A} (P : A -> Prop) msg : gok P (gen_fail msg).
Proof. intros s ? ? ? ? H; discriminate. Qed.

Lemma gok_lift_err {A} (e : error A) : gok (fun _ => True) (lift_err e).
Proof. intros s ? ? ? ? H; destruct e; inversion H; subst; repeat constructor. Qed.

Lemma gok_fresh_id : gok (fun _ => True) fresh_id.
Proof. intros s ? ? ? ? H; inversion H; repeat constructor. Qed.

Lemma gok_fresh_void : gok (fun _ => True) fresh_void.
Proof. intros s ? ? ? ? H; inversion H; repeat constructor. Qed.

Lemma gok_emit i : instr_g (snd i) -> gok (fun _ => True) (emit i).
Proof. intros Hi s ? ? ? ? H; inversion H; subst; repeat constructor; auto. Qed.

Lemma gok_emit_block b : block_g b -> gok (fun _ => True) (emit_block b).
Proof. intros Hb s ? ? ? ? H; inversion H; subst; split; [exact I|split; [constructor|constructor; [exact Hb|constructor]]]. Qed.

Lemma gok_capture {A} (P : A -> Prop) (m : genM A) :
  gok P m -> gok (fun p => code_g (fst p) /\ P (snd p)) (capture m).
Proof.
  intros Hm s a c bs s' H; unfold capture in H.
  destruct (m s) as [|[[[a0 c0] b0] s0]] eqn:E; [discriminate|].
  inversion H; subst; apply Hm in E as (? & ? & ?); repeat split; auto; constructor.
Qed.

Ltac gauto :=
  cbv beta; repeat match goal with H : _ /\ _ |- _ => destruct H end; cbn [fst snd] in *;
  cbn [snd fst instr_g op_g term_g code_g block_g blk_phis blk_code blk_term malloc_fn var_operand];
  repeat first [ assumption | exact I | reflexivity | split | constructor
               | progress cbn [atom_g]; eauto ].

Ltac gstep :=
  cbv beta zeta;
  match goal with
  | |- gok _ (@ExtLib.Structures.Monad.bind _ _ _ _ _ _) =>
      eapply gok_bind; [|let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; try subst a]
  | |- gok ?P (@ExtLib.Structures.Monad.ret _ _ (LLVMAst.exp typ) _) => is_evar P; apply (gok_ret atom_g); gauto
  | |- gok ?P (@ExtLib.Structures.Monad.ret _ _ _ _) => is_evar P; apply (gok_ret (fun _ => True)); exact I
  | |- gok _ (@ExtLib.Structures.Monad.ret _ _ _ _) => apply gok_ret; gauto
  | |- gok _ (gen_fail _) => apply gok_fail
  | |- gok _ (lift_err _) => apply gok_lift_err
  | |- gok _ fresh_id => apply gok_fresh_id
  | |- gok _ fresh_void => apply gok_fresh_void
  | |- gok _ (emit _) => apply gok_emit; gauto
  | |- gok _ (emit_block _) => apply gok_emit_block; gauto
  | |- gok _ (match ?x with _ => _ end) => destruct x eqn:?
  | |- gok _ ((match ?x with _ => _ end) _) => destruct x eqn:?
  | |- gok _ (if ?x then _ else _) => destruct x eqn:?
  end; try subst.

Lemma gok_emit_op op : op_g op -> gok atom_g (emit_op op).
Proof. intros Hop; unfold emit_op; repeat gstep. Qed.

Lemma gok_bind_var_op x op : op_g op -> gok (fun _ => True) (bind_var_op x op).
Proof. intros Hop; unfold bind_var_op; repeat gstep. Qed.

Lemma gok_gen_gep p i : atom_g p -> gok atom_g (gen_gep p i).
Proof. intros Hp; apply gok_emit_op; gauto. Qed.

Lemma gok_gen_store p v : atom_g p -> atom_g (snd v) -> gok (fun _ => True) (gen_store p v).
Proof. destruct v; intros Hp Hv; unfold gen_store; repeat gstep. Qed.

Hypothesis Hmalloc : In (Name "malloc") G.

Lemma gok_gen_alloc n : gok atom_g (gen_alloc n).
Proof.
  unfold gen_alloc; repeat gstep.
  apply gok_emit_op; gauto.
Qed.

Variable fnames : list var.
Hypothesis Hfn : forall f, is_fname fnames f = true -> In (var_to_id f) G.

Lemma gok_gen_operand y : gok (fun v => atom_g (snd v)) (gen_operand fnames y).
Proof.
  unfold gen_operand; repeat gstep.
  - apply gok_emit_op; gauto.
  - exact Ha.
Qed.

Lemma gok_store_fields p i ys : atom_g p -> gok (fun _ => True) (store_fields fnames p i ys).
Proof.
  revert i; induction ys as [|y ys IH]; intros i Hp; cbn [store_fields];
    repeat first [ gstep | apply gok_gen_gep; exact Hp | apply gok_gen_operand
                 | apply gok_gen_store; assumption | apply IH; exact Hp ].
Qed.

Lemma gok_gen_args ys : gok (Forall (fun a => atom_g (snd (fst a)))) (gen_args fnames ys).
Proof.
  induction ys as [|y ys IH]; cbn [gen_args];
    repeat first [ gstep | apply gok_gen_operand | apply IH ].
Qed.

Lemma gok_gen_callee f n : gok (fun v => atom_g (snd v)) (gen_callee fnames f n).
Proof.
  unfold gen_callee; repeat gstep.
  - apply gok_emit_op; gauto.
  - exact Ha.
Qed.


Variable penv : prim_env.
Hypothesis Hprim : forall p a cname b ar, M.get p penv = Some (a, cname, b, ar) ->
  In (Name (bytestring.String.to_string cname)) G.

Ltac gstep2 :=
  first
  [ gstep
  | match goal with
    | |- gok _ (bind_var_op _ _) => apply gok_bind_var_op; gauto
    | |- gok _ (emit_op _) => apply gok_emit_op; gauto
    | |- gok _ (gen_gep _ _) => apply gok_gen_gep; gauto
    | |- gok _ (gen_store _ _) => apply gok_gen_store; gauto
    | |- gok _ (store_fields _ _ _ _) => apply gok_store_fields; gauto
    | |- gok _ (gen_operand _ _) => apply gok_gen_operand
    | |- gok _ (gen_args _ _) => apply gok_gen_args
    | |- gok _ (gen_callee _ _ _) => apply gok_gen_callee
    | |- gok _ (gen_alloc _) => apply gok_gen_alloc
    | |- gok _ (capture _) => apply gok_capture
    | H : gok _ ?k /\ _ |- gok _ ?k => eapply (proj1 H)
    | |- gok _ _ => solve [eauto]
    end ].

Lemma gen_arms_gok cenv arms :
  Forall (fun p => gok term_g (translate_exp cenv penv fnames (snd p))) arms ->
  gok (fun _ => True) (gen_arms_of cenv penv fnames arms).
Proof.
  induction arms as [|[ct ei] rest IH]; intros HF; cbn [gen_arms_of]; [repeat gstep2|].
  inversion HF as [|? ? Hei Hrest]; subst; cbn [snd] in Hei.
  repeat gstep2.
Qed.

Lemma ecase_gok cenv y arms :
  Forall (fun p => gok term_g (translate_exp cenv penv fnames (snd p))) arms ->
  gok term_g (translate_exp cenv penv fnames (Ecase y arms)).
Proof.
  intros HF; cbn [translate_exp].
  eapply gok_bind; [apply (gen_arms_gok cenv arms HF) | intros cl _].
  repeat gstep2.
Qed.

Theorem translate_exp_gok cenv e : gok term_g (translate_exp cenv penv fnames e).
Proof.
  enough (H : gok term_g (translate_exp cenv penv fnames e) /\
              match e with
              | Ecase _ arms => Forall (fun p => gok term_g (translate_exp cenv penv fnames (snd p))) arms
              | _ => True
              end) by apply H.
  revert e; apply exp_ind'.
  - intros x t ys e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros v; split; [apply ecase_gok; constructor | constructor].
  - intros v l c e IHe IHl.
    assert (F : Forall (fun p => gok term_g (translate_exp cenv penv fnames (snd p))) ((c, e) :: l))
      by (constructor; [apply IHe | apply IHl]).
    split; [apply ecase_gok, F | exact F].
  - intros x t n y e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros x f ft ys e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros fds e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros f t ys; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros x p e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros x p ys e IH; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
  - intros x; split; [|exact I]; cbn [translate_exp]; repeat gstep2.
Qed.

Lemma translate_exp_to_block_gok cenv e body :
  translate_exp_to_block cenv penv fnames e = Ret body ->
  Forall block_g (fst body :: snd body).
Proof.
  unfold translate_exp_to_block; intros H.
  destruct (translate_exp cenv penv fnames e 0) as [|[[[term code] blks] s']] eqn:E; [discriminate|].
  inversion H; subst; clear H.
  apply translate_exp_gok in E as (Ht & Hc & Hb).
  constructor; [repeat split; auto | exact Hb].
Qed.

End Globals.

(** The names declared or defined by a list of top-level entities. *)
Definition tle_names (tles : list (toplevel_entity typ (block typ * list (block typ)))) : list raw_id :=
  flat_map (fun t => match t with
                     | TLE_Declaration d => [dc_name d]
                     | TLE_Definition d => [dc_name (df_prototype d)]
                     | _ => []
                     end) tles.

Lemma tle_names_incl l l' : incl l l' -> incl (tle_names l) (tle_names l').
Proof.
  intros Hi x Hx; unfold tle_names in *.
  apply in_flat_map in Hx as (y & Hy & Hx'); apply in_flat_map; eauto.
Qed.

Fixpoint fd_names (fds : fundefs) : list var :=
  match fds with
  | Fnil => []
  | Fcons f _ _ _ fds' => f :: fd_names fds'
  end.

Lemma collect_fd_names fds e : collect_function_vars (Efun fds e) = fd_names fds.
Proof. induction fds as [f t ps b fds' IH|]; cbn in *; [rewrite IH|]; reflexivity. Qed.

Lemma translate_fundefs_names cenv penv fnames fds tl :
  translate_fundefs cenv penv fnames fds = Ret tl -> tle_names tl = map var_to_id (fd_names fds).
Proof.
  revert tl; induction fds as [f t params body fds' IH|]; intros tl H; cbn in H.
  - destruct (translate_exp_to_block cenv penv fnames body) eqn:Hb; [discriminate|].
    destruct (translate_fundefs cenv penv fnames fds') as [|rest] eqn:Hr; [discriminate|].
    inversion H; subst; clear H.
    change (tle_names (?a :: ?l)) with (tle_names [a] ++ tle_names l).
    rewrite (IH rest eq_refl); reflexivity.
  - inversion H; reflexivity.
Qed.

Lemma prim_decls_names penv p a cname b ar :
  M.get p penv = Some (a, cname, b, ar) ->
  In (Name (bytestring.String.to_string cname)) (tle_names (prim_decls penv)).
Proof.
  intros H; apply M.elements_correct in H.
  unfold prim_decls, tle_names; apply in_flat_map.
  eexists; split; [apply in_map_iff; exists (p, (a, cname, b, ar)); split; [reflexivity | exact H] | left; reflexivity].
Qed.

Lemma is_fname_in fnames f : is_fname fnames f = true -> In f fnames.
Proof.
  unfold is_fname; intros H; apply existsb_exists in H as (g & Hg & E).
  apply Pos.eqb_eq in E; subst; exact Hg.
Qed.

Definition body_g (G : list raw_id) (body : block typ * list (block typ)) : Prop :=
  Forall (block_g G) (fst body :: snd body).

(** Milestone 1d: every global name used in a translated function (callee or
    function-pointer operand) is declared or defined by the program itself:
    malloc, a primitive from [prim_env], or one of the program's functions.
    The code also uses only the instruction and operand forms [block_g] allows. *)
Theorem translate_program_globals cenv penv prog tles :
  translate_program cenv penv prog = Ret tles ->
  forall d, In (TLE_Definition d) tles -> body_g (tle_names tles) (df_instrs d).
Proof.
  intros H d Hin; unfold translate_program in H.
  destruct prog;
    repeat match type of H with
           | context [translate_fundefs ?a ?b ?c ?d] =>
               let E := fresh "Ef" in
               destruct (translate_fundefs a b c d) eqn:E; try rewrite E in H; [discriminate|]
           | context [translate_exp_to_block ?a ?b ?c ?d] =>
               let E := fresh "Eb" in
               destruct (translate_exp_to_block a b c d) eqn:E; try rewrite E in H; [discriminate|]
           end;
    cbv beta iota zeta in H; injection H as Ht;
    (assert (Hm : In (Name "malloc") (tle_names tles))
       by (rewrite <- Ht; apply in_flat_map; exists (TLE_Declaration malloc_decl);
           split; left; reflexivity));
    (assert (Hp : forall p a cname b ar, M.get p penv = Some (a, cname, b, ar) ->
                  In (Name (bytestring.String.to_string cname)) (tle_names tles))
       by (intros ? ? ? ? ? Hg; apply (tle_names_incl (prim_decls penv));
           [rewrite <- Ht; intros y Hy; right; apply in_or_app; left; exact Hy
           | eapply prim_decls_names; eauto]));
    rewrite <- Ht in Hin; destruct Hin as [Heq|Hin]; try discriminate;
    apply in_app_or in Hin as [Hin|Hin]; try (now apply prim_decls_no_defs in Hin).
  all: try (destruct Hin as [Heq|[]]; inversion Heq; subst; cbn [df_instrs mk_main_def];
            eapply translate_exp_to_block_gok; eauto; intros g Hg; cbn in Hg; discriminate).
  (* Efun: the program's own functions *)
  assert (Hfn : forall g, is_fname (collect_function_vars (Efun f prog)) g = true ->
                In (var_to_id g) (tle_names tles)).
  { intros g Hg; apply is_fname_in in Hg; rewrite collect_fd_names in Hg.
    apply (tle_names_incl l); [rewrite <- Ht; intros y Hy; right; apply in_or_app; right;
                               apply in_or_app; left; exact Hy|].
    erewrite translate_fundefs_names by eassumption; apply in_map; exact Hg. }
  apply in_app_or in Hin as [Hin|[Heq|[]]].
  - eapply translate_fundefs_bodies in Ef as [e He]; [|exact Hin].
    eapply translate_exp_to_block_gok; eauto.
  - inversion Heq; subst; cbn [df_instrs mk_main_def].
    eapply translate_exp_to_block_gok; eauto.
Qed.
