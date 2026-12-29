module

public import WinterStability.FaceOptimal

/-!
# Sharp angular defect bounds at fixed side count

Daniel Kanaan, Hexagon 2612.11503v1, Theorem 1 and Corollary 4.
A polygon is supplied as half-planes. The height is above the origin.
Normal area is a parametric integral, evaluated in slope coordinates.
The infimum and supremum statements do not assert that all intermediate
values occur or that an endpoint is attained.
-/

@[expose] public section
noncomputable section

open WinterLaw Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace WinterSharp
variable {ι : Type}

/-- The intersection of the input half-planes. -/
def base (g : Polygon ι) : Set Plane :=
  {z | ∀ i, ⟪g.normal i,z⟫ ≤ g.offset i}

/-- Distance from the marked foot of the apex to the boundary. -/
def radius (g : Polygon ι) : ℝ := Metric.infDist (0 : Plane) (frontier (base g))

/-- Polar of the base with the marked point as origin. -/
def polar (g : Polygon ι) : Set Plane :=
  {u | ∀ z ∈ base g, ⟪u,z⟫ ≤ 1}

/-- Scalar product expressed in horizontal and vertical coordinates. -/
def dot (w a : Plane × ℝ) : ℝ := ⟪w.1,a.1⟫ + w.2*a.2

/-- Area of the supporting unit normals of the convex hull at the apex. -/
def mass (g : Polygon ι) : ℝ :=
  let q : Plane × ℝ := (0,g.h)
  let body := convexHull ℝ (insert q ((fun z : Plane => (z,(0:ℝ))) '' base g))
  upperArea {w | ‖w.1‖^2 + w.2^2 = 1 ∧ ∀ z ∈ body, dot w z ≤ dot w q}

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

private theorem match_values (n : ℕ) (x : ℝ) :
    values n x = AutoWinter.inputValues n x := by
  ext m
  constructor
  · rintro ⟨ι,fi,ne,g,hc,hx,hm⟩
    refine ⟨ι,fi,ne,g,hc,hx,?_⟩
    have hc' : (FixedWinter.edges g.toPyramid.B).ncard = n := hc
    change AutoWinter.faceSum g.toPyramid.h n _ / (g.toPyramid.A * g.h ^ 2) = m
    rw [(AutoWinter.conversion _ (AutoWinter.raw g) hc').2.2.2]
    exact hm
  · rintro ⟨ι,fi,ne,g,hc,hx,hm⟩
    change AutoWinter.faceSum g.toPyramid.h n _ / (g.toPyramid.A * g.h ^ 2) = m at hm
    rw [(AutoWinter.conversion _ (AutoWinter.raw g) hc).2.2.2] at hm
    exact ⟨ι,fi,ne,g,hc,hx,hm⟩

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
  let p := g.toPyramid
  let h := AutoWinter.raw g
  let c := AutoWinter.convertBase p h
  obtain ⟨hclose,hinj,hhull,hdef⟩ := AutoWinter.halfplanes g
  refine ⟨c.vertex,hclose,hinj,hhull,?_,hdef,p.angular_integral⟩
  intro k
  let i := (c.σ^[k.val]) c.first
  have he : FixedWinter.edges p.B = (AutoWinter.reduced p h : Set Plane) := by
    obtain ⟨hs,ha,_⟩ := AutoWinter.reduced_spec p h
    exact (congrArg FixedWinter.edges hs).trans (FixedWinter.edges_eq ha)
  have hi : (i : Plane) ∈ FixedWinter.edges p.B := by rw [he]; exact i.property
  refine ⟨i,hi,(c.contact i i).mpr (Or.inl rfl),?_⟩
  unfold AutoWinter.Cycle.vertex
  rw [Function.iterate_succ_apply']
  exact (c.contact i (c.σ i)).mpr (Or.inr rfl)

/-- At each fixed number of geometric sides and scale, the bounds are strict
and are the infimum and supremum of the same set. -/
theorem sharp {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    values n x ⊆ Ioo (lower x) (upper x) ∧
    IsGLB (values n x) (lower x) ∧ IsLUB (values n x) (upper x) := by
  rw [match_values]
  exact AutoWinter.optimal_inputs hn hx

/-- Both bounds can be approached separately with the side count and scale fixed. -/
theorem approximate {n : ℕ} (hn : 3 ≤ n) {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    (∃ m ∈ values n x, m < lower x + ε) ∧
    (∃ m ∈ values n x, upper x - ε < m) := by
  rw [match_values]
  exact AutoWinter.both_limits hn hx he

/-- Relative convergence for a sequence of polygons with varying side count. -/
theorem relative {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (g : ∀ n, Polygon (I n)) :
    Tendsto (fun n => mass (g n) / quadratic (g n)) atTop (𝓝 1) ↔
    Tendsto (fun n => (g n).h / radius (g n)) atTop (𝓝 0) := by
  exact Pyramid.relative_iff (fun n => (g n).toPyramid)

/-- Fourth-order absolute error for heights tending to zero and bounded diameters. -/
theorem absolute {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (g : ∀ n, Polygon (I n)) (lim : Tendsto (fun n => (g n).h) atTop (𝓝 0))
    {D : ℝ} (hD : 0 < D) (diam : ∀ n, Metric.diam (base (g n)) ≤ D) :
    ((fun n => quadratic (g n) - mass (g n)) =O[atTop] (fun n => (g n).h^4)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ radius (g n)) := by
  exact Pyramid.absolute_iff (fun n => (g n).toPyramid) lim hD diam

end WinterSharp

#print axioms WinterSharp.face_formula
#print axioms WinterSharp.sharp
#print axioms WinterSharp.approximate
#print axioms WinterSharp.relative
#print axioms WinterSharp.absolute
