# Reproducing the verification

[Verification](../VERIFICATION.md) describes the mathematical checks. This
guide covers obtaining the inputs, planning a build and repeating it on
GitHub Actions. Use a trusted checkout of [tomabou/math](https://github.com/tomabou/math)
or an extracted GitHub archive. From its root run

```sh
cd graphic-matroid-parity
```

This is the project root for all the commands below. Keep the original
line endings and the hidden `.github` directory here, which contains
the dependency helper. The workflow for Actions lives separately under
`.github/workflows` at the repository root. Review the scripts before execution.
The SHA-256 inventory compares proof sources with the included list. Its
scope excludes the documentation and GitHub infrastructure, including the
optional bootstrap script.

## First build on Linux

Use a current Linux distribution with Bash, Git, Python 3.11 or newer,
curl 7.81 or newer, GNU tar, Zstandard and a recent
[elan](https://github.com/leanprover/elan). Ensure that `lean` and `lake`
resolve through elan. Start in a clean directory with a writable home
and cache. From the project root run

```sh
bash replay.sh --check-files
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake --version
python3 -B .github/fetch_pins.py
LEAN_NUM_THREADS=2 bash replay.sh
```

The first line checks the local sources against `sources.sha256` and
validates the package metadata. No Lean process runs in that step.
The toolchain should identify Lean 4.34.1. The [optional Python
helper](../.github/fetch_pins.py) reads the ten Git dependencies in
[the Lake manifest](../lake-manifest.json). For each missing dependency
it fetches the exact commit at depth one and installs a detached checkout
under `.lake/packages`. Use `python3 -B .github/fetch_pins.py --plan` to see
the URLs and commits without fetching. The helper checks existing
directories for the expected origin, commit and clean Git status. Use a
fresh tree if those checks fail. The helper compares the origin URL after
Git expands it. If a mirror or local URL rewrite changes the result,
try ordinary Lake dependency resolution in a fresh checkout.

Omitting the Python line uses ordinary Lake dependency resolution. This
also works if a server disallows direct shallow fetches by commit ID.
Lake's first invocation in the launcher materializes missing checkouts by
ordinary Git clone, which may need substantially more space and network
traffic. An existing checkout already at the pinned commit can be shallow.
The depth of the main repository is independent of the depth of these
dependencies. Each dependency needs its own Git metadata for the
verification script. Lake can clean or replace an existing dependency
when changing revisions. Keep local work in a separate tree.

Preserve the supplied lockfile. `lake update` resolves dependency versions
again and may trigger a download of the entire mathlib cache. The launcher
uses the lockfile directly. It runs `lake exe cache get` with the names of
the imported mathlib modules so that mathlib can retrieve their transitive
dependencies. The rest of the project, including the UMP library, still
requires a build. Allow access to GitHub release assets, Git repositories
and the [mathlib cache](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Cache/README.md).
Use the default cache sources in a clean environment.

## Building the two documents

The [English paper](../paper/paper.tex) is one source file. In an empty directory, name a copy `main.tex` and run `pdflatex -no-shell-escape -halt-on-error main.tex` three times. Its figures and bibliography are included. The submission archive contains just this source.

The illustrated [Japanese guide](guide-ja.pdf) has its own [XeLaTeX source](guide-ja.tex), including the diagrams. Use a recent TeX Live installation with Latin Modern and the regular and bold Noto Sans CJK JP and Noto Serif CJK JP fonts. In a separate empty directory, name a copy `guide.tex` and run `xelatex -no-shell-escape -halt-on-error guide.tex` twice. The [Markdown version](guide-ja.md) links directly to the Lean code. Both documents can be read or compiled without running Lean.

To reproduce the dates in the builds, export `SOURCE_DATE_EPOCH=1798358400` and `FORCE_SOURCE_DATE=1` before running TeX. Job names can affect the PDF identifiers. Different TeX distributions and fonts can change the rendering.

## Resource planning

Allow at least 25 GiB of free disk and 16 GiB of RAM for an initial attempt.
More headroom is useful for a full replay, ordinary Git clones or additional
threads. The following estimates are for one Linux build with shallow
dependency checkouts, uncompressed Lake setup files and 4 KiB filesystem
blocks.

| Component | GiB |
| --- | ---: |
| Project build products | 6.5 |
| mathlib build directory including the cache executable | 6.6 |
| UMP and OAI build products | 1.9 |
| Other dependency build products | 0.3 |
| Installed Lean toolchain | 2.9 |
| Compressed mathlib cache | 0.4 |

These estimates exclude peak working space, sources, Git history and
toolchain downloads. The default launcher requests a subset of the full
mathlib cache. Allow time for an overnight run. On a busy host, the
[clean compilation](records/library.txt) of the 3,259 project modules
with external libraries already built took about 9 hours and 26 minutes.
With dependencies and project objects already available, the
[verification run](records/fresh.txt) including the full kernel replay
took about 3 hours and 43 minutes. These times include competition with
other jobs and will vary with the processor, storage, available memory
and cache reuse.

A failed run may be resumed by repeating the launch command. To limit
parallelism, set `LEAN_NUM_THREADS=1`. A failed cache retrieval can be
retried or skipped with `bash replay.sh --no-cache`. Skipping the download
may require building mathlib from source, which takes substantially longer.
The flag permits reuse of existing objects and does not disable all network
access.

To elaborate the project sources again, start in a clean checkout without
`.lake` and run `LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=2 bash replay.sh`.
This disables Lake's shared artifact cache. The pinned mathlib download
still runs unless `--no-cache` is given. Independently, add `--fresh` to
replay the entire import closure from an empty kernel environment.

## GitHub Actions

The [workflow](https://github.com/tomabou/math/blob/main/.github/workflows/graphic-matroid-parity.yml)
checks the inventory on pushes and pull requests that change
`graphic-matroid-parity/` or the workflow itself. Each job checks out
`tomabou/math` and runs shell commands inside `graphic-matroid-parity/`.
Run the proof job manually on a trusted release ref. In **Actions**,
select **Verify graphic matroid parity**, then
**Run workflow**. Supply the label of an isolated Linux x86-64 runner,
choose **project** or **fresh**, and set the Lean thread count. Use a
current Actions runner supporting Node.js 24 and the system tools above,
including `sha256sum`. The job checks the SHA-256 digest of the Linux
Lean archive and installs it in the runner's temporary directory. It needs
no preinstalled elan or administrator privileges.

If the temporary directory and checkout use different filesystems, check
both before starting. The workflow runs Lean from `$RUNNER_TEMP`, so that
filesystem must allow execution. As a starting estimate, allow 5 GiB
there for the download, toolchain and cache. Allow another 20 GiB on
the `$GITHUB_WORKSPACE` filesystem for sources, builds and working space.

Consult the current [runner specifications](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
and [job limits](https://docs.github.com/en/actions/reference/limits).
The standard `ubuntu-24.04` runner advertises a 14 GB disk. GitHub-hosted
jobs have a six-hour limit even on larger machines. For long runs use an
ephemeral self-hosted runner with adequate resources. The manual proof
job sets a 24-hour timeout, subject to the platform limit. Keep untrusted
branches and pull requests away from any runner that has access to secrets
or persistent private data.
