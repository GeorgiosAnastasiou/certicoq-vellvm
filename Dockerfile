# CertiCoq + Vellvm (LLVM backend), reproducible build.
# Versions mirror the working opam switch snapshot in ./certicoq-vellvm20.
#   podman build --build-arg JOBS=2 -t certicoq-vellvm .     (docker works the same)

FROM docker.io/coqorg/coq:8.20.1-ocaml-4.14.2-flambda AS deps

ARG JOBS=2
ENV OPAMJOBS=${JOBS}

# clang/llvm: conf-clang, and llc/lli to check and run generated .ll files
RUN sudo apt-get update \
 && sudo apt-get install -y --no-install-recommends clang llvm libgmp-dev pkg-config \
 && sudo rm -rf /var/lib/apt/lists/*

RUN opam update -y \
 && opam install -y \
      coq-ceres.0.4.1 coq-compcert.3.13.1 coq-equations.1.3.1+8.20 coq-ext-lib.0.12.2 \
      coq-flocq.4.2.1 coq-itree.5.2.1 coq-mathcomp-ssreflect.2.4.0 \
      coq-metacoq-erasure-plugin.1.3.4+8.20 coq-metacoq-safechecker-plugin.1.3.4+8.20 \
      coq-paco.4.2.3 coq-quickchick.2.0.4 coq-simple-io.1.11.0 \
      cppo.1.8.0 menhir.20240715 qcheck.0.26 stdlib-shims.0.3.0 \
 && opam clean -a -c -s --logs

# Vellvm, same upstream commit as the local switch ("Updates for paco 4.2.3")
RUN opam pin add -y -n coq-vellvm.dev \
      "git+https://github.com/vellvm/vellvm.git#40037b26e4ac933c79fa41fcce06675382b5f8a0" \
 && opam install -y coq-vellvm \
 && opam clean -a -c -s --logs

# ---------------------------------------------------------------------------
FROM deps AS final

ARG JOBS=2
ARG REF=vellvm_ll
ARG REPO=https://github.com/GeorgiosAnastasiou/certicoq-vellvm.git

# Cache-buster: changes whenever the branch moves on GitHub, so a new push is
# picked up by a plain rebuild while the dependency layers above stay cached.
ADD https://api.github.com/repos/GeorgiosAnastasiou/certicoq-vellvm/git/refs/heads/${REF} /tmp/ref.json

RUN git clone --branch ${REF} --depth 1 ${REPO} /home/coq/certicoq-vellvm
WORKDIR /home/coq/certicoq-vellvm

# `make all` first: from a clean tree `make plugins` alone builds theories twice
# under -j and then fails on theories/ExtractionVanilla/extraction.vo.
# podman (OCI format) ignores the base image's login SHELL, so load opam env explicitly.
RUN eval $(opam env) \
 && ./configure.sh \
 && make -j${JOBS} all \
 && make -j${JOBS} plugins \
 && make -C libraries install \
 && make -C theories install \
 && make -C runtime install \
 && make -C plugin install \
 && make -C cplugin install

# Smoke test: the LLVM backend's output must be accepted by llc.
RUN eval $(opam env) \
 && cd "$(mktemp -d)" \
 && cp /home/coq/certicoq-vellvm/veltesting/test1.v . \
 && coqc test1.v \
 && llc test1.forty_two.ll -o /dev/null \
 && echo "LLVM smoke test OK"
