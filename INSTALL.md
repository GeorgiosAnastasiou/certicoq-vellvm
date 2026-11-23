# Installing CertiCoq

## Get the code

Fetch the code:

```console
$ git clone git@github.com:CertiCoq/certicoq.git
```

Fetch the dependencies:

```console
$ git submodule update --init
```


## Install using opam (preferred)

First, pin the dependencies:

```console
$ opam pin -n -y submodules/metacoq
```

Next, pin CertiCoq:

```console
$ opam pin -n -y .
```

You can now install CertiCoq:

```console
$ opam install coq-certicoq
```

Alternatively, if you only want to install the dependencies, you can run:

```console
$ opam install coq-certicoq --deps-only
```

## Build & install manually

### Dependencies

If possible, install the dependencies using the opam instructions given above.

If that is not an option, you can instead use these "manual" instructions. Note that this approach will only work *if* your installation path for Coq is writable without root privileges.

Make sure that you do not have any of the dependencies installed already. From the `certicoq/` directory, run:

```console
$ make submodules
```


### Building the compiler

Once the dependencies are installed (either via opam or by the manual method), you can build the Coq theory by running

```console
$ make all
```

The plugin, which depends on the Coq theory, can be built by running

```console
$ make plugin
```

To install the theory & plugin, simply run

```console
$ make install
```


## Testing the installation

You can test the installation using the including benchmark suite:

```console
$ make -C benchmarks all
```

## Docker / Podman

The `Dockerfile` builds the `vellvm_ll` branch from GitHub with pinned dependencies
(Coq 8.20.1, MetaCoq 1.3.4, CompCert 3.13.1, Vellvm `40037b26`, LLVM 14) and checks
that the LLVM backend's output for `veltesting/test1.v` is accepted by `llc`.
`docker` works the same as `podman` in the commands below.

Build the image (`--build-arg REF=<branch>` builds another branch; `JOBS` sets parallelism):

```console
$ podman build --build-arg JOBS=2 -t certicoq-vellvm .
```

Open a shell in it (CertiCoq is installed, `From CertiCoq.Plugin Require Import CertiCoq.` works anywhere):

```console
$ podman run --rm -it certicoq-vellvm
```

Build your local checkout with the image's toolchain (`:Z` is needed on SELinux systems such as Fedora;
`--userns=keep-id` keeps build outputs owned by your user; `make all` must run before `make plugins`):

```console
$ podman run --rm -it --userns=keep-id -v "$PWD":/home/coq/work:Z -w /home/coq/work certicoq-vellvm bash -lc './configure.sh && make -j2 all && make -j2 plugins'
```
