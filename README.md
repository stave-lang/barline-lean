# barline-lean

An independent checker for [Lean](https://lean-lang.org) 4.37.1 proofs, written in [Stave](https://github.com/stave-lang/stave), with an experimental `lean` and `lake`.

**Status: pre-alpha, an experiment.** Do not rely on it alone: check important proofs with the original Lean too. It is not affiliated with the Lean project.

## What it does

- **Checks exports.** `--export` reads a file of [`lean4export`](https://github.com/leanprover/lean4export) 3.1.0 and type-checks every declaration with its own kernel.
- **Compiles Lean files** (experimental). It elaborates `.lean` files, runs tactics such as `simp`, `omega`, `grind`, and `rw`, and reads and writes `.olean` files.
- **Builds packages** (experimental). `lake build`, `clean`, `exe`, and `env` for packages with a `lakefile.toml`.

## Install

Programs for Linux on x86-64 and AArch64 are on the [releases page](https://github.com/stave-lang/barline-lean/releases).

To build it yourself, you need Stave [v0.1.0-alpha.8](https://github.com/stave-lang/stave/releases/tag/v0.1.0-alpha.8).

```sh
stave build . --release --target x86_64-linux -o barline-lean    # or aarch64-linux
```

## Use

```sh
# Check an export, and refuse every axiom but these three
./barline-lean --export mod.ndjson --permitted-axioms propext,Classical.choice,Quot.sound --jobs 8

# Compile a file or build a package. Both need the library files of an installed Lean 4.37.1
export LEAN_SYSROOT=/path/to/lean
./barline-lean file.lean -o file.olean
./barline-lean lake --dir mypkg build
```

On an Intel i7-10700F, checking Lean's `Std` with everything below it (100,375 declarations) took 6.8 s with 8 threads and 34 s with one. `leanchecker --fresh Std` took 62 s there. This was measured with a build by Stave alpha.7.

## Known limits

- **Many Lean files do not compile yet.** Of 1,369 files of proofs in Stave's `formal/`, 1,019 do, including all 326 of the IR proof libraries. `simproc_decl`, `elab`, `macro_rules`, `trace_state`, and most uses of `run_cmd` are missing, and `simp`, `omega`, and unification fail on some proofs that Lean accepts.
- **A few tactics accept more than Lean.** `congr` closes some goals that Lean leaves open. The kernel still checks the finished proof.
- **Lean cannot always build on modules that barline-lean wrote.** `simp` lemmas, instances, and macros are missing in them. `lake` of the original Lean builds such modules again.
- **Error messages differ from Lean's**, and there are no linters.
- **The kernel is tested, not proved.** `formal/` has Lean proofs about the compiled code of 48 small functions, such as hashing and UTF-8 decoding. They say nothing about the type checker, the evaluator, or the elaborator.

## Test

`stave test .` runs the unit tests. The gates compare barline-lean with the original Lean, in both directions:

```sh
sh tests/verify_against_lean.sh --barline ./barline-lean --lean-bin /path/to/lean/bin
```

A proof that barline-lean accepts and Lean's kernel refuses is the most serious kind of bug. Please report one with the smallest file that shows it.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
