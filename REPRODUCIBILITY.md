# Reproducing the Lean checks

[Daniel Kanaan, Hexagon 2612.11503v1](https://hexagonmath.org/2612.11503v1) · Section 9 · Lean and Mathlib 4.19.0 · [Guide en français](README.fr.md)

## 1. Obtain the exact supplement

Save [the named ZIP](https://github.com/cedredany-cyber/winter-stability/releases/download/v1.0.0/Kanaan-Winter-Stabilite-Lean-v1.zip) and [SHA256SUMS.txt](SHA256SUMS.txt) in the same clean directory. Compare the following digest independently with page 10 of the [PDF](https://hexagonmath.org/pdf/2612.11503v1).

```text
0f346feebf3accd8f97a81575169f6b979df2e3fbf35ec465c6b28956f6c77fc  Kanaan-Winter-Stabilite-Lean-v1.zip
```

Alternatively, unpack the [Hexagon sources](https://hexagonmath.org/src/2612.11503v1/files) in a fresh directory and run `python3 -IB anc/restore.py` from the directory containing `anc`. The archive is stored without compression so the restoration script can check the exact ZIP digest.

## 2. Verify and extract

Run each command in order and stop if a check fails. The examples use a POSIX shell and GNU tools.

```sh
sha256sum -c SHA256SUMS.txt
unzip Kanaan-Winter-Stabilite-Lean-v1.zip -d winter-stability-v1
cd winter-stability-v1
sha256sum -c SHA256SUMS
```

## 3. Replay the checks

Use Python 3.10 or later with assertions enabled, Git, elan, Lean 4.19.0 and Mathlib v4.19.0. From the extracted directory, check each command before proceeding.

```sh
cd Preuves
lake update
python3 -IB ../ComparerVersions.py
lake exe cache get
lake env python3 -IB -u Angles/VerifierAngles.py > ../replay.log
cd ..
diff -u Journal.log replay.log
```

Check the dependency revisions against `Versions.json` before compilation. The verifier compiles 53 modules in a clean temporary directory, checks axiom reports for 165 distinct results, then runs `Signatures.lean`. The recorded reports use only `propext`, `Classical.choice` and `Quot.sound`. Investigate any differences. Toolchain identification and line wrapping can vary across platforms.

| Claim | Lean declaration |
| --- | --- |
| From half-planes to the ordered boundary | `AutoWinter.halfplanes` |
| Defect from face angles | `AutoWinter.Cycle.defect_eq` |
| Theorem 1 | `AutoWinter.optimal_inputs` |
| Sharpness of both bounds | `AutoWinter.both_limits` |
| Limit criteria in Section 8 | `WinterLaw.Pyramid.relative_iff`, `WinterLaw.Pyramid.absolute_iff` |

For the separate numerical diagnostics, run `python3 checks.py` with Python 3.12 and mpmath 1.3.0 and compare with `checks.log`. Those 3,150 cases play no role in the formal proof.

## 4. Interpret the result

File hashes identify the exact inputs. A successful Lean run checks the formal statements with the stated dependencies. Readers should compare the definitions and hypotheses with Section 9 of the paper. Priority claims and the correspondence between the mathematical text and the encoding require separate assessment.
