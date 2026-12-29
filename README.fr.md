# Bornes optimales du défaut angulaire d’une pyramide à nombre de côtés fixé

**Daniel Kanaan** · [ORCID 0009-0006-5641-1345](https://orcid.org/0009-0006-5641-1345) · [English](README.md)

Avec quelle précision la hauteur permet-elle d’estimer le défaut angulaire au sommet d’une pyramide ? Le sommet se projette en un point intérieur à la base convexe. On note $h>0$ la hauteur, $r$ la distance de ce point au bord et $A$ l’aire de la base polaire en prenant ce point pour origine. Le défaut $T$ est égal à $2\pi$ diminué de la somme des angles des faces latérales au sommet. Posons $x=h/r$ et $S=\sqrt{1+x^2}$. On obtient

$$\frac{2}{S(1+S)} < \frac{T}{Ah^2} < \frac{1}{\cosh^3(\operatorname{arsinh}(x)/3)}.$$

Pour chaque $x>0$ et chaque nombre de côtés fixé $n\ge 3$, ces deux valeurs sont les bornes inférieure et supérieure optimales. On peut les approcher séparément, sans jamais les atteindre.

## Article et citation

Daniel Kanaan. *Sharp bounds for the angular defect of a pyramid with a prescribed number of sides*. [Hexagon 2612.11503v1](https://hexagonmath.org/2612.11503v1), 29 décembre 2026. [PDF](https://hexagonmath.org/pdf/2612.11503v1) · [Sources](https://hexagonmath.org/src/2612.11503v1/files) · [Citation](CITATION.cff).

Pour citer le résultat, utiliser l’article. Pour rendre compte d’une vérification, préciser aussi la version v1.0.0 du supplément Lean, son [empreinte SHA-256](SHA256SUMS.txt) et toute modification.

## Archive des preuves Lean

Télécharger [**Kanaan-Winter-Stabilite-Lean-v1.zip**](https://github.com/cedredany-cyber/winter-stability/releases/download/v1.0.0/Kanaan-Winter-Stabilite-Lean-v1.zip) dans la [version v1.0.0](https://github.com/cedredany-cyber/winter-stability/releases/tag/v1.0.0). Les archives de code créées automatiquement par GitHub contiennent uniquement la documentation et ses métadonnées. Comparer l’empreinte du ZIP nommé ci-dessus à celle de la page 10 de l’article. Suivre le [guide de vérification](REPRODUCIBILITY.md) avec Lean et Mathlib 4.19.0. Les sources Hexagon permettent aussi de reconstituer cette archive.

Les déclarations `AutoWinter.optimal_inputs` et `AutoWinter.both_limits` se trouvent dans `Preuves/Angles/FaceOptimal.lean`. La vérification consignée a compilé 53 modules de preuve et contrôlé les dépendances axiomatiques de 165 résultats.

## Contributions et droits

Daniel Kanaan a dirigé la recherche. Il a posé la question du rôle de la forme de la base et demandé les bornes optimales à nombre de côtés fixé, ainsi qu’une preuve allant des demi-plans aux angles des faces. Sous sa direction, ChatGPT et Codex d’OpenAI ont élaboré les arguments mathématiques, écrit les preuves Lean et les scripts, exécuté les vérifications, recherché les antériorités et rédigé le manuscrit. Ces contrôles font partie du travail de recherche. Aucune expertise indépendante n’est revendiquée.

Le dépôt sur Hexagon porte la licence [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). Cette notice n’accorde aucune licence supplémentaire sur l’article ou les preuves. Lean et Mathlib conservent leurs conditions propres.

[Premier travail sur les polytopes convexes](https://github.com/cedredany-cyber/winter-polytopes) · [Rigidité spatiale](https://github.com/cedredany-cyber/spatial-rigidity-v4) · [Toutes les prépublications](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
