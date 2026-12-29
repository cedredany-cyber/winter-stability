module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The spherical normal chart for a pyramid, in real coordinates.
Area in this chart is computed with the Euclidean length of the cross
product of the two actual partial derivatives. The norm on the product
type used to define differentiability is not used to compute area.
-/

noncomputable section

namespace ChartWinter

abbrev Triple := ℝ × ℝ × ℝ

def sq (h a b : ℝ) : ℝ := 1 + h ^ 2 * (a ^ 2 + b ^ 2)

def scale (h a b : ℝ) : ℝ := (Real.sqrt (sq h a b))⁻¹

def chart (h a b : ℝ) : Triple :=
  (h * a * scale h a b, h * b * scale h a b, scale h a b)

def cross (u v : Triple) : Triple :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def normSq (u : Triple) : ℝ := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

def areaVector (h a b : ℝ) : Triple :=
  cross (deriv (fun x => chart h x b) a) (deriv (fun y => chart h a y) b)

def areaDensity (h a b : ℝ) : ℝ := Real.sqrt (normSq (areaVector h a b))

theorem sq_pos (h a b : ℝ) : 0 < sq h a b := by
  unfold sq
  positivity

theorem scale_pos (h a b : ℝ) : 0 < scale h a b :=
  inv_pos.mpr (Real.sqrt_pos.mpr (sq_pos h a b))

theorem normalized (h a b : ℝ) : sq h a b * scale h a b ^ 2 = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (sq_pos h a b).le, mul_inv_cancel₀ (sq_pos h a b).ne']

theorem unit_normal (h a b : ℝ) : normSq (chart h a b) = 1 := by
  calc
    _ = sq h a b * scale h a b ^ 2 := by simp only [normSq, chart, sq]; ring
    _ = 1 := normalized h a b

theorem upper (h a b : ℝ) : 0 < (chart h a b).2.2 := scale_pos h a b

private theorem invSqrt_deriv {f : ℝ → ℝ} {x h : ℝ}
    (hf : HasDerivAt f (h ^ 2 * (2 * x)) x) (hpos : 0 < f x) :
    HasDerivAt (fun t => (Real.sqrt (f t))⁻¹)
      (-h ^ 2 * x * ((Real.sqrt (f x))⁻¹) ^ 3) x := by
  have hn := (Real.sqrt_pos.mpr hpos).ne'
  have H := (hf.sqrt hpos.ne').inv hn
  have he : -(h ^ 2 * (2 * x) / (2 * Real.sqrt (f x))) / Real.sqrt (f x) ^ 2 =
      -h ^ 2 * x * ((Real.sqrt (f x))⁻¹) ^ 3 := by
    generalize Real.sqrt (f x) = y at hn ⊢
    field_simp <;> ring
  rw [← he]
  exact H

theorem scale_a (h a b : ℝ) :
    HasDerivAt (fun x => scale h x b) (-h ^ 2 * a * scale h a b ^ 3) a := by
  have d2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    simpa using (hasDerivAt_id' a).fun_pow 2
  have ds : HasDerivAt (fun x => sq h x b) (h ^ 2 * (2 * a)) a :=
    HasDerivAt.const_add 1 (HasDerivAt.const_mul (h ^ 2) (HasDerivAt.add_const (b ^ 2) d2))
  exact invSqrt_deriv ds (sq_pos h a b)

theorem scale_b (h a b : ℝ) :
    HasDerivAt (fun y => scale h a y) (-h ^ 2 * b * scale h a b ^ 3) b := by
  have d2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_id' b).fun_pow 2
  have ds : HasDerivAt (fun y => sq h a y) (h ^ 2 * (2 * b)) b :=
    HasDerivAt.const_add 1 (HasDerivAt.const_mul (h ^ 2) (HasDerivAt.const_add (a ^ 2) d2))
  exact invSqrt_deriv ds (sq_pos h a b)

theorem partial_a (h a b : ℝ) :
    HasDerivAt (fun x => chart h x b)
      (h * scale h a b + h * a * (-h ^ 2 * a * scale h a b ^ 3),
       h * b * (-h ^ 2 * a * scale h a b ^ 3), -h ^ 2 * a * scale h a b ^ 3) a := by
  have dh : HasDerivAt (fun x : ℝ => h * x) h a := by
    simpa using (hasDerivAt_id' a).const_mul h
  have dk := scale_a h a b
  exact (dh.mul dk).prodMk ((dk.const_mul (h * b)).prodMk dk)

theorem partial_b (h a b : ℝ) :
    HasDerivAt (fun y => chart h a y)
      (h * a * (-h ^ 2 * b * scale h a b ^ 3),
       h * scale h a b + h * b * (-h ^ 2 * b * scale h a b ^ 3),
       -h ^ 2 * b * scale h a b ^ 3) b := by
  have dh : HasDerivAt (fun y : ℝ => h * y) h b := by
    simpa using (hasDerivAt_id' b).const_mul h
  have dk := scale_b h a b
  exact (dk.const_mul (h * a)).prodMk ((dh.mul dk).prodMk dk)

theorem vector_formula (h a b : ℝ) :
    areaVector h a b =
      (h ^ 3 * a * scale h a b ^ 4, h ^ 3 * b * scale h a b ^ 4,
       h ^ 2 * scale h a b ^ 4) := by
  rw [areaVector, (partial_a h a b).deriv, (partial_b h a b).deriv]
  simp only [cross, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  calc
    _ = h ^ 2 * scale h a b ^ 4 +
        h ^ 2 * scale h a b ^ 2 * (1 - sq h a b * scale h a b ^ 2) := by
      unfold sq
      ring
    _ = _ := by rw [normalized, sub_self, mul_zero, add_zero]

theorem norm_formula (h a b : ℝ) :
    normSq (areaVector h a b) = (h ^ 2 * scale h a b ^ 3) ^ 2 := by
  calc
    _ = (h ^ 2 * scale h a b ^ 3) ^ 2 * (sq h a b * scale h a b ^ 2) := by
      rw [vector_formula]
      simp only [normSq, sq]
      ring
    _ = _ := by rw [normalized, mul_one]

theorem jacobian (h a b : ℝ) :
    areaDensity h a b = h^2 * (1 / ((1+h^2*(a^2+b^2)) * Real.sqrt (1+h^2*(a^2+b^2)))) := by
  have hk := scale_pos h a b
  rw [areaDensity, norm_formula, Real.sqrt_sq (by positivity)]
  have he : scale h a b ^ 3 = 1 / (sq h a b * Real.sqrt (sq h a b)) := by
    rw [scale, inv_pow, pow_succ, Real.sq_sqrt (sq_pos h a b).le, one_div]
  rw [he]
  rfl

end ChartWinter

#print axioms ChartWinter.unit_normal
#print axioms ChartWinter.upper
#print axioms ChartWinter.partial_a
#print axioms ChartWinter.partial_b
#print axioms ChartWinter.vector_formula
#print axioms ChartWinter.jacobian
