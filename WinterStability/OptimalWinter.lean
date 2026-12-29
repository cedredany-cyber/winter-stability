module

public import WinterStability.UpperWinter
public import WinterStability.LowerWinter
public import WinterStability.SharpUpper
public import WinterStability.SharpLower
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

/-! Strict bounds and sharpness on the actual normal-area defects of all
finite half-plane polygons at fixed height / distance to the boundary. -/
noncomputable section
set_option maxHeartbeats 1300000
open WinterLaw ConeWinter Set
namespace OptimalWinter

def ceilingW (x : ℝ) : ℝ := 1 / Real.cosh (Real.arsinh x / 3) ^ 3

theorem cube_parameter (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c^3 = ExtremumWinter.S x + x ∧ 8/(c+1/c)^3 = ceilingW x := by
  refine ⟨Real.exp (Real.arsinh x/3), Real.exp_pos _, ?_, ?_⟩
  · rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ) * (Real.arsinh x/3) = Real.arsinh x by
      push_cast; ring,Real.exp_arsinh,add_comm]
    rfl
  · rw [ceilingW,Real.cosh_eq, Real.exp_neg, div_pow, one_div, div_div_eq_mul_div, one_mul]
    norm_num

def scale (p : Pyramid) := p.h / Metric.infDist (0 : Plane) (frontier p.B)

def ratio (p : Pyramid) := p.angularDefect / (p.A * p.h^2)

theorem scale_eq (p : Pyramid) : scale p = p.X := by
  rw [scale,← p.radius_eq]
  rfl

theorem ratio_eq (p : Pyramid) : ratio p = p.M := by
  rw [ratio,p.angular_integral]
  rfl

theorem strict {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    floorW (scale g.toPyramid) < ratio g.toPyramid ∧
    ratio g.toPyramid < ceilingW (scale g.toPyramid) := by
  rw [scale_eq,ratio_eq]
  obtain ⟨c,hc,he,hv⟩ := cube_parameter g.toPyramid.X
  rw [← hv]
  exact ⟨lower g, upper g.toPyramid hc he⟩

def feasible (x : ℝ) : Set ℝ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : Polygon ι),
    scale g.toPyramid = x ∧ ratio g.toPyramid = m}

theorem feasible_interior (x : ℝ) : feasible x ⊆ Ioo (floorW x) (ceilingW x) := by
  rintro m ⟨ι,fi,ne,g,rfl,rfl⟩
  exact strict g

theorem lower_sharp {x : ℝ} (hx : 0 < x) : IsGLB (feasible x) (floorW x) := by
  refine ⟨fun _ h => (feasible_interior x h).1.le,?_⟩
  intro b hb
  by_contra! h
  obtain ⟨ι,fi,ne,g,hg,hr,hm⟩ := SharpExamples.lower_polygon hx (sub_pos.mpr h)
  have he : g.toPyramid.M ∈ feasible x := by
    refine ⟨ι,fi,ne,g,?_,ratio_eq _⟩
    rw [scale_eq,Pyramid.X,hr,div_one]
    exact hg
  change g.toPyramid.M < floorW x + (b - floorW x) at hm
  linarith [show b ≤ g.toPyramid.M from hb he]

theorem upper_sharp {x : ℝ} (hx : 0 < x) : IsLUB (feasible x) (ceilingW x) := by
  refine ⟨fun _ h => (feasible_interior x h).2.le,?_⟩
  intro b hb
  by_contra! h
  obtain ⟨c,hc,he,hv⟩ := cube_parameter x
  obtain ⟨g,hg,hr,hm⟩ := SharpExamples.upper_polygon hx hc he (sub_pos.mpr h)
  have hf : g.toPyramid.M ∈ feasible x := by
    refine ⟨Fin 3,inferInstance,inferInstance,g,?_,ratio_eq _⟩
    rw [scale_eq,Pyramid.X,hr,div_one]
    exact hg
  rw [hv] at hm
  linarith [show g.toPyramid.M ≤ b from hb hf]

theorem optimal {x : ℝ} (hx : 0 < x) :
    feasible x ⊆ Ioo (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))))
      (1/Real.cosh (Real.arsinh x/3)^3) ∧
    IsGLB (feasible x) (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))) ∧
    IsLUB (feasible x) (1/Real.cosh (Real.arsinh x/3)^3) :=
  ⟨feasible_interior x, lower_sharp hx, upper_sharp hx⟩

end OptimalWinter
#print axioms OptimalWinter.cube_parameter
#print axioms OptimalWinter.strict
#print axioms OptimalWinter.lower_sharp
#print axioms OptimalWinter.upper_sharp
#print axioms OptimalWinter.optimal
