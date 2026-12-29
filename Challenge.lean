module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sharp angular defect bounds at fixed side count

Daniel Kanaan, Hexagon 2612.11503v1, Theorem 1 and Corollary 4.
A polygon is supplied as half-planes. The height is above the origin.
Normal area is a parametric integral, evaluated in slope coordinates.
The infimum and supremum statements do not assert that all intermediate
values occur or that an endpoint is attained.

The local instance lemmas record the ordinary numeric and measure
instances under the names generated in the corresponding proof modules.
They use the standard instances, without any further assumptions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace WinterLaw
/-- Euclidean plane of the base. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A bounded intersection of half-planes, with the origin strictly inside
and the apex at positive height above it. The compared statements require
the indexing type to be finite and nonempty. Redundant entries are allowed. -/
structure Polygon (ι : Type) where
  normal : ι → Plane
  offset : ι → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  positive : ∀ i, 0 < offset i
  bounded : Bornology.IsBounded {z : Plane | ∀ i, @inner ℝ Plane _ (normal i) z ≤ offset i}
  h : ℝ
  hp : 0 < h
end WinterLaw

open WinterLaw

/-- Supporting lines with two distinct contact points. The constant 1
fixes the rescaling, so each geometric side is counted once. -/
def FixedWinter.edges (B : Set Plane) : Set Plane :=
  {v | (∀ z ∈ B, ⟪v,z⟫ ≤ 1) ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ⟪v,a⟫ = 1 ∧ ⟪v,b⟫ = 1}

namespace ChartWinter
/-- Cartesian coordinates for the surface parametrization. -/
abbrev Triple := ℝ × ℝ × ℝ

/-- Cross product of two vectors in three Cartesian coordinates. -/
def cross (u v : Triple) : Triple :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Squared Euclidean length in Cartesian coordinates. -/
def normSq (u : Triple) : ℝ := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2
end ChartWinter

namespace WinterLaw
/-- Rewrite a horizontal component and a height as three coordinates. -/
def Pyramid.coords (w : Plane × ℝ) : ChartWinter.Triple := (w.1 0, w.1 1, w.2)

/-- The upper unit hemisphere parametrized by slope. -/
def north (v : Plane) : Plane × ℝ :=
  let c := (Real.sqrt (1 + ‖v‖^2))⁻¹
  (c • v,c)

@[local instance 2100] theorem northCoord._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

/-- Slope parametrization in Cartesian coordinates. -/
def northCoord (a b : ℝ) : ChartWinter.Triple :=
  Pyramid.coords (north !₂[a,b])

@[local instance 2100] theorem surfaceDensity._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (1+1) :=
  @Nat.instNeZeroSucc 1

/-- Area element, the length of the cross product of the two partial derivatives. -/
def surfaceDensity (v : Plane) : ℝ :=
  Real.sqrt (ChartWinter.normSq (ChartWinter.cross
    (deriv (fun a => northCoord a (v 1)) (v 0))
    (deriv (fun b => northCoord (v 0) b) (v 1))))

/-- Area of a set of upper normals in the slope chart, using Lebesgue measure. -/
def upperArea (N : Set (Plane × ℝ)) : ℝ :=
  ∫ v in north ⁻¹' N, surfaceDensity v
end WinterLaw

/-- Ambient Euclidean three-space used for face angles. -/
abbrev FaceWinter.Space := EuclideanSpace ℝ (Fin 3)

section
@[local instance 2100] theorem FaceWinter.base._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

/-- Cartesian coordinates of a base point with direction (a,b) and radius h/d. -/
def FaceWinter.base (h a b d : ℝ) : FaceWinter.Space := !₂[h/d*a,h/d*b,0]

/-- Apex above the marked point. -/
def FaceWinter.apex (h : ℝ) : FaceWinter.Space := !₂[0,0,h]

end

namespace AutoWinter
@[local instance 2100] theorem flat._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

@[local instance 2100] theorem flat._proof_2 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (1+1) :=
  @Nat.instNeZeroSucc 1

/-- Embed a base point at height zero. -/
def flat (v : Plane) : FaceWinter.Space := !₂[v 0,v 1,0]

/-- Full angle minus the n consecutive Euclidean face angles at the apex. -/
def faceSum (h : ℝ) (n : ℕ) (v : ℕ → Plane) : ℝ :=
  2*Real.pi - ∑ k : Fin n, EuclideanGeometry.angle
    (flat (v k.val)) (FaceWinter.apex h) (flat (v (k.val+1)))
end AutoWinter

open WinterLaw Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace WinterSharp
variable {ι : Type}

section
@[local instance 2100] theorem base._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

-- Standard Euclidean scalar product, spelling out the usual p = 2 instance.
local notation "planeInner" => @Inner.inner ℝ Plane
  (@InnerProductSpace.toInner ℝ Plane _
    (@PiLp.seminormedAddCommGroup 2 (Fin 2) (fun _ => ℝ) _ _
      (fun i => @NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup)) _)

/-- The intersection of the input half-planes. -/
def base (g : Polygon ι) : Set Plane :=
  {z | ∀ i, planeInner (g.normal i) z ≤ g.offset i}

/-- Distance from the marked foot of the apex to the boundary. -/
def radius (g : Polygon ι) : ℝ := Metric.infDist (0 : Plane) (frontier (base g))

/-- Polar of the base with the marked point as origin. -/
def polar (g : Polygon ι) : Set Plane :=
  {u | ∀ z ∈ base g, planeInner u z ≤ 1}

/-- Scalar product expressed in horizontal and vertical coordinates. -/
def dot (w a : Plane × ℝ) : ℝ := planeInner w.1 a.1 + w.2*a.2

/-- Area of the supporting unit normals of the convex hull at the apex. -/
def mass (g : Polygon ι) : ℝ :=
  let q : Plane × ℝ := (0,g.h)
  let body := convexHull ℝ (insert q ((fun z : Plane => (z,(0:ℝ))) '' base g))
  upperArea {w | ‖w.1‖^2 + w.2^2 = 1 ∧ ∀ z ∈ body, dot w z ≤ dot w q}

-- Coordinate instances of the plane used by Lebesgue measure.
local notation "twoLp" => @OfNat.ofNat ENNReal (nat_lit 2)
  (@instOfNatAtLeastTwo ENNReal (nat_lit 2) _ PiLp.innerProductSpace._proof_1)
local notation "line" => (fun (x : Fin 2) => ℝ)
local notation "lineNorm" => (fun (i : Fin 2) => Real.normedAddCommGroup)
local notation "lineSemi" => (fun (i : Fin 2) =>
  @NormedAddCommGroup.toSeminormedAddCommGroup (line i) (lineNorm i))
local notation "lineGroup" => (fun (i : Fin 2) =>
  @SeminormedAddCommGroup.toAddCommGroup (line i) (lineSemi i))
local notation "normedReal" =>
  (@DenselyNormedField.toNormedField ℝ (@RCLike.toDenselyNormedField ℝ Real.instRCLike))
local notation "lineSpace" => (fun (i : Fin 2) =>
  @InnerProductSpace.toNormedSpace ℝ (line i) Real.instRCLike
    (@NormedAddCommGroup.toSeminormedAddCommGroup (line i) (lineNorm i))
    ((fun (i : Fin 2) => @RCLike.toInnerProductSpaceReal ℝ Real.instRCLike) i))
local notation "lineModule" => (fun (i : Fin 2) =>
  @NormedSpace.toModule ℝ (line i) normedReal (lineSemi i) (lineSpace i))
local notation "lineMetric" => (fun (i : Fin 2) =>
  @SeminormedAddCommGroup.toPseudoMetricSpace (line i) (lineSemi i))
local notation "lineUniform" => (fun (i : Fin 2) =>
  @PseudoEMetricSpace.toUniformSpace (line i)
    (@PseudoMetricSpace.toPseudoEMetricSpace (line i) (lineMetric i)))

@[local instance 2100] theorem quadratic._proof_1 : type_of% WinterLaw.upperArea._proof_1 :=
  @WithLp.instModuleFinite twoLp ℝ ((i : Fin 2) → line i)
    (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing))
    (@Pi.addCommGroup (Fin 2) line lineGroup)
    (@Pi.module (Fin 2) line ℝ
      (@CommSemiring.toSemiring ℝ (@Semifield.toCommSemiring ℝ
        (@Field.toSemifield ℝ (@NormedField.toField ℝ normedReal))))
      (fun (i : Fin 2) => @AddCommGroup.toAddCommMonoid (line i)
        (@SeminormedAddCommGroup.toAddCommGroup (line i) (lineSemi i))) lineModule)
    (@FiniteDimensional.finiteDimensional_pi' ℝ Real.instDivisionRing (Fin 2)
      (@Finite.of_fintype (Fin 2) (Fin.fintype 2)) line lineGroup lineModule
      (fun (i : Fin 2) => @FiniteDimensional.rclike_to_real ℝ Real.instRCLike))

@[local instance 2100] theorem quadratic._proof_2 : type_of% WinterLaw.upperArea._proof_2 :=
  @PiLp.borelSpace twoLp (Fin 2) line (@instCountableFin 2)
    (fun (a : Fin 2) => Real.measurableSpace)
    (fun (i : Fin 2) => @UniformSpace.toTopologicalSpace (line i) (lineUniform i))
    (fun (i : Fin 2) => Real.borelSpace) (fun (i : Fin 2) => instSecondCountableTopologyReal)

/-- Polar area times height squared. -/
def quadratic (g : Polygon ι) : ℝ := volume.real (polar g) * g.h^2

/-- All ratios at prescribed side count and height-to-boundary-distance ratio.
The face formula below identifies the numerator with the apex defect. -/
def values (n : ℕ) (x : ℝ) : Set ℝ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : Polygon ι),
    (FixedWinter.edges (base g)).ncard = n ∧ g.h / radius g = x ∧ mass g / quadratic g = m}

/-- Lower envelope. -/
def lower (x : ℝ) : ℝ := 2 / (Real.sqrt (1+x^2) * (1+Real.sqrt (1+x^2)))

/-- Upper envelope. -/
def upper (x : ℝ) : ℝ := 1 / Real.cosh (Real.arsinh x / 3)^3

end

/-- Starting with the half-planes, there is a closed enumeration of distinct
vertices generating the base. Every listed step lies on a supporting line.
The angle defect equals the area of the normal image and its polar integral. -/
theorem face_formula [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    let n := (FixedWinter.edges (base g)).ncard
    ∃ V : ℕ → Plane, V n = V 0 ∧ Function.Injective (fun k : Fin n => V k.val) ∧
      base g = convexHull ℝ (range fun k : Fin n => V k.val) ∧
      (∀ k : Fin n, ∃ u ∈ FixedWinter.edges (base g),
        ⟪u,V k.val⟫ = 1 ∧ ⟪u,V (k.val+1)⟫ = 1) ∧
      AutoWinter.faceSum g.h n V = mass g ∧
      mass g = g.h^2 * ∫ u in polar g,
        1 / ((1+g.h^2*‖u‖^2) * Real.sqrt (1+g.h^2*‖u‖^2)) := by
  sorry

/-- At each fixed number of geometric sides and scale, the bounds are strict
and are the infimum and supremum of the same set. -/
theorem sharp {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    values n x ⊆ Ioo (lower x) (upper x) ∧
    IsGLB (values n x) (lower x) ∧ IsLUB (values n x) (upper x) := by
  sorry

/-- Both bounds can be approached separately with the side count and scale fixed. -/
theorem approximate {n : ℕ} (hn : 3 ≤ n) {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    (∃ m ∈ values n x, m < lower x + ε) ∧
    (∃ m ∈ values n x, upper x - ε < m) := by
  sorry

/-- Relative convergence for a sequence of polygons with varying side count. -/
theorem relative {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (g : ∀ n, Polygon (I n)) :
    Tendsto (fun n => mass (g n) / quadratic (g n)) atTop (𝓝 1) ↔
    Tendsto (fun n => (g n).h / radius (g n)) atTop (𝓝 0) := by
  sorry

/-- Fourth-order absolute error for heights tending to zero and bounded diameters. -/
theorem absolute {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (g : ∀ n, Polygon (I n)) (lim : Tendsto (fun n => (g n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (base (g n)) ≤ D) :
    ((fun n => quadratic (g n) - mass (g n)) =O[atTop] (fun n => (g n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ radius (g n)) := by
  sorry

end WinterSharp
