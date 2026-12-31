# Sharp bounds for the angular defect of a pyramid with a prescribed number of sides

[Hexagon 2612.11503v1](https://hexagonmath.org/2612.11503v1) · [PDF](2612.11503v1.pdf) · [Source ZIP](2612.11503v1.zip) · [BibTeX](2612.11503v1.bib) · [SHA-256](SHA256-HEXAGON.txt)

The PDF and source archive reproduce the public Hexagon files. The [record](https://hexagonmath.org/2612.11503v1) documents AI use, human review and distribution terms (HEX NOAI 1.0). No additional licence is granted for these files. Run `sha256sum -c SHA256-HEXAGON.txt` from this directory to verify both files.

**Daniel Kanaan** · [ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345) · [Français](README.fr.md)

How accurately does the height predict the angular defect at a pyramid’s apex? The apex projects to an interior point of the convex base. Let $h>0$ be the height, $r$ the distance from that point to the boundary, $A$ the area of the polar base with that point as origin and $T$ the full angle $2\pi$ minus the sum of the lateral face angles at the apex. Write $x=h/r$ and $S=\sqrt{1+x^2}$. Then

$$\frac{2}{S(1+S)} < \frac{T}{Ah^2} < \frac{1}{\cosh^3(\operatorname{arsinh}(x)/3)}.$$

For every fixed $x>0$ and every prescribed number of sides $n\ge 3$, the two bounds are the infimum and supremum. Each can be approached separately. Neither is attained.

## Paper and citation

Daniel Kanaan. *Sharp bounds for the angular defect of a pyramid with a prescribed number of sides*. [Hexagon 2612.11503v1](https://hexagonmath.org/2612.11503v1), 29 December 2026. [PDF](https://hexagonmath.org/pdf/2612.11503v1) · [Sources](https://hexagonmath.org/src/2612.11503v1/files) · [Citation](CITATION.cff).

Cite the paper for the result. For computational work, identify the Lean supplement v1.0.0, its [SHA-256 digest](SHA256SUMS.txt) and any modifications.

## Lean proof archive

Download [**Kanaan-Winter-Stabilite-Lean-v1.zip**](https://github.com/cedredany-cyber/winter-stability/releases/download/v1.0.0/Kanaan-Winter-Stabilite-Lean-v1.zip) from [release v1.0.0](https://github.com/cedredany-cyber/winter-stability/releases/tag/v1.0.0). GitHub’s automatic source archives contain only this guide and its metadata. Compare the named ZIP with the digest on page 10 of the paper. Follow the [verification instructions](REPRODUCIBILITY.md) with Lean and Mathlib 4.19.0. You can also reconstruct the archive from the Hexagon sources.

Start with `AutoWinter.optimal_inputs` and `AutoWinter.both_limits` in `Preuves/Angles/FaceOptimal.lean`. The recorded run compiled 53 proof modules and checked axiom dependencies for 165 named results.

## Contributions and terms

Daniel Kanaan directed the work. He asked how the shape of the base affects the approximation, required sharp bounds at fixed side count and requested a proof from half-planes to face angles. Under his direction, OpenAI’s ChatGPT and Codex developed the mathematical arguments, wrote the Lean proofs and verification scripts, ran the checks, searched the literature and prepared the manuscript. These checks were part of the same research process. No independent review is claimed.

The Hexagon deposit carries [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). This guide grants no additional licence to the paper or proofs. Lean and Mathlib retain their own terms.

[Earlier work on convex polytopes](https://github.com/cedredany-cyber/winter-polytopes) · [Spatial rigidity](https://github.com/cedredany-cyber/spatial-rigidity-v4) · [All preprints](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
