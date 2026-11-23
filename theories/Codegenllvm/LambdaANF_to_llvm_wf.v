(** * Well-formedness of the LLVM code produced by [LambdaANF_to_llvm]

    Milestone 1 (properties of the code generator alone), for every function
    body produced by [translate_exp_to_block]:
    - block labels are pairwise distinct (Vellvm's [wf_ocfg_bid]);
    - every branch target is a block of the same function
      ([outputs] included in [inputs], Vellvm's [Scope] notions).
 *)

Unset Universe Checking. (* as in LambdaANF_to_llvm.v *)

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
