# Sharp bounds for angular defect at fixed side count

Lean 4.36.0 adaptation of Daniel Kanaan's [Hexagon 2612.11503v1](https://hexagonmath.org/2612.11503v1), Theorem 1 and Corollary 4. The article and the original [Lean 4.19.0 supplement](https://github.com/cedredany-cyber/winter-stability/releases/tag/v1.0.0) remain separate.

Let the base be a bounded intersection of finitely many closed half-planes in the plane. The apex projects to the marked interior point, translated to the origin. Write $h>0$ for height, $r$ for distance from that point to the boundary, $A$ for the area of the polar about that point, and $T$ for $2\pi$ minus the sum of the apex angles in the lateral faces. Put $x=h/r$ and $S=\sqrt{1+x^2}$. The theorem gives

$$
\frac{2}{S(1+S)} < \frac{T}{Ah^2} < \frac{1}{\cosh^3(\operatorname{arsinh}(x)/3)}.
$$

For every fixed $x>0$ and every fixed integer $n\geq 3$, the left side is the infimum and the right side is the supremum among bases with exactly $n$ geometric sides. Each endpoint can be approached separately. Repeating a half-plane does not change $n$, which counts supporting lines containing two distinct contact points.

## Formal statements

The standalone [Challenge](Challenge.lean) imports only Mathlib modules. Its five deliberate proof holes delimit the tasks in [comparator.json](comparator.json). The [Solution](Solution.lean) imports the ported proof modules and proves statements with the same names.

| Statement in `WinterSharp` | Mathematical scope | Original proof references |
| --- | --- | --- |
| `face_formula` | Closed enumeration of vertices, supporting lines and the identity between face angles, parametric area of the apex normals and a polar integral | `AutoWinter.halfplanes`, `AutoWinter.Cycle.defect_eq`, `WinterLaw.Pyramid.angular_integral` |
| `sharp` | Strict inequalities and greatest lower and least upper bounds at fixed side count and scale | `AutoWinter.input_eq`, `AutoWinter.optimal_inputs` |
| `approximate` | Existence of separate approximations to both endpoints within any positive tolerance | `AutoWinter.both_limits` |
| `relative` | $T/(Ah^2)\to1$ iff $h/r\to0$ for sequences of such polygons | `WinterLaw.Pyramid.relative_iff` |
| `absolute` | If $h\to0$ and the diameters are uniformly bounded, then $Ah^2-T=O(h^4)$ iff $r$ eventually has a positive lower bound | `WinterLaw.Pyramid.absolute_iff` |

The formal area uses Lebesgue measure in slope coordinates and the norm of the cross product of the partial derivatives. The vertex construction uses classical choice. The supplemental differential-geometric discussion, numerical illustrations and comparisons with other papers are outside the selected statements.

## Reproduction

The project pins Lean and Mathlib v4.36.0. With the required dependencies available, run `lake build Challenge Solution`. The output for `Solution` includes the axiom dependencies of the five target declarations. A successful build alone does not establish a successful Comparator or Palomar verification.

The original supplement's SHA-256 is `0f346feebf3accd8f97a81575169f6b979df2e3fbf35ec465c6b28956f6c77fc`. This adaptation changes the module structure, adjusts proofs to the current Mathlib API and adds the statement and implementation modules. Daniel Kanaan directed the original project. OpenAI's ChatGPT and Codex developed the proofs, verification scripts and manuscript under his direction and prepared this adaptation.

## Licence for the port

© 2026 Daniel Kanaan. His original contributions to the source code and documentation of this port on the `palomar` branch are licensed under [CC BY-NC-SA 4.0](LICENSE). Credit Daniel Kanaan, cite the source, identify your changes, respect the noncommercial restriction and distribute adaptations under the same licence. The Hexagon paper and the original release keep their respective terms. Lean, Mathlib and third-party material retain their own licences.
