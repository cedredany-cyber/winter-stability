module

public import WinterStability.WinterLaw
public import WinterStability.ExtremumWinter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact integration on projected rays. A single rationalized primitive works
when the projected segment is constant and also when its initial point is zero. -/
namespace RayWinter
noncomputable section
open WinterLaw
set_option maxHeartbeats 800000

lemma deriv_algebra {z S t B c F : ℝ} (hz : 0 < z) (hp : 0 < S*z+B)
    (hF : t*F = z^2-B) (hc : t*c = B-S^2) :
    (2*(2*t)*(z*(S*z+B)) - 2*t^2*(F/z*(S*z+B)+z*(S*(F/z)+c))) /
      (z*(S*z+B))^2 = 2*t*(1/(z^2*z)) := by
  have H : 2*z^2*(S*z+B) - t*(F*(S*z+B)+S*z*F+c*z^2) = (S*z+B)^2 := by
    calc
      _ = 2*z^2*(S*z+B) - (t*F*(S*z+B)+S*z*(t*F)+t*c*z^2) := by ring
      _ = _ := by rw [hF,hc]; ring
  generalize S*z+B = q at H hp ⊢
  field_simp
  linear_combination t * H

def Z (y b d t : ℝ) := Real.sqrt (1+y*(b+d*t)^2)
def B (y b d t : ℝ) := 1+y*b*(b+d*t)
def primitive (y b d t : ℝ) :=
  2*t^2 / (Z y b d t * (Real.sqrt (1+y*b^2) * Z y b d t + B y b d t))

lemma pos {y : ℝ} (hy : 0 ≤ y) (b d t : ℝ) :
    0 < Real.sqrt (1+y*b^2) * Z y b d t + B y b d t := by
  let S := Real.sqrt (1+y*b^2)
  have hS : S^2 = 1+y*b^2 := Real.sq_sqrt (by positivity)
  have hZ : (Z y b d t)^2 = 1+y*(b+d*t)^2 := Real.sq_sqrt (by positivity)
  have h : -(y*b*(b+d*t)) < S * Z y b d t := by
    by_contra! h
    have H := pow_le_pow_left₀ (by unfold S Z; positivity) h 2
    rw [mul_pow S,hS,hZ] at H
    nlinarith only [H, show 0 ≤ y*b^2 by positivity, show 0 ≤ y*(b+d*t)^2 by positivity]
  unfold B
  change 0 < S * Z y b d t + _
  linarith

lemma deriv_primitive {y : ℝ} (hy : 0 ≤ y) (b d t : ℝ) :
    HasDerivAt (primitive y b d) (2*t*weight (y*(b+d*t)^2)) t := by
  let F := y*(b+d*t)*d
  let S := Real.sqrt (1+y*b^2)
  have ha : HasDerivAt (fun v => b+d*v) d t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).const_add b
  have hz : 0 < Z y b d t := by unfold Z; positivity
  have hp := pos hy b d t
  have hZ : (Z y b d t)^2 = 1+y*(b+d*t)^2 := Real.sq_sqrt (by positivity)
  have hS : S^2 = 1+y*b^2 := Real.sq_sqrt (by positivity)
  have hd : HasDerivAt (Z y b d) (F / Z y b d t) t := by
    have H := (((ha.fun_pow 2).const_mul y).const_add 1).sqrt (by dsimp; positivity)
    convert! H using 1
    unfold F Z
    norm_num
    ring
  have hB : HasDerivAt (B y b d) (y*b*d) t :=
    (ha.const_mul (y*b)).const_add 1
  have hn : HasDerivAt (fun v : ℝ => 2*v^2) (2*(2*t)) t := by
    simpa using ((hasDerivAt_id' t).fun_pow 2).const_mul (2 : ℝ)
  have hD := hd.mul ((hd.const_mul S).add hB)
  have hF : t*F = (Z y b d t)^2-B y b d t := by rw [hZ]; unfold F B; ring
  have hc : t*(y*b*d) = B y b d t-S^2 := by rw [hS]; unfold B; ring
  have he := deriv_algebra (S := S) hz hp hF hc
  rw [hZ] at he
  rw [show 2*t*weight (y*(b+d*t)^2) = _ from he.symm]
  exact hn.div hD (mul_pos hz hp).ne'


theorem integral {y : ℝ} (hy : 0 ≤ y) (b d : ℝ) :
    (∫ t in (0:ℝ)..1, 2*t * weight (y*(b+d*t)^2)) =
     2 / (Real.sqrt (1+y*(b+d)^2) *
       (Real.sqrt (1+y*b^2) * Real.sqrt (1+y*(b+d)^2) + (1+y*b*(b+d)))) := by
  have H : Continuous (fun t : ℝ => 2*t * weight (y*(b+d*t)^2)) := by
    unfold weight
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => deriv_primitive hy b d t) (H.intervalIntegrable _ _)]
  simp [primitive, Z, B]

theorem upper {x : ℝ} (_hx : 0 < x) (a : ℝ) :
    (∫ t in (0:ℝ)..1, 2*t * WinterLaw.weight ((x * (1-(1+a)*t))^2)) =
      ExtremumWinter.J x a := by
  simp_rw [mul_pow x, sub_eq_add_neg, ← neg_mul]
  rw [integral (sq_nonneg x) 1 (-(1+a))]
  unfold ExtremumWinter.J ExtremumWinter.D ExtremumWinter.S ExtremumWinter.Z
  rw [show (1:ℝ) + -(1+a) = -a by ring, neg_sq]
  ring

theorem lower {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in (0:ℝ)..1, 2*t * WinterLaw.weight (t^2 * y)) =
     2/(Real.sqrt (1+y)*(1+Real.sqrt (1+y))) := by
  have H := integral hy 0 1
  simp only [one_mul, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    Real.sqrt_one, one_pow, mul_one] at H
  simp_rw [mul_comm _ y, H]
  ring

end
end RayWinter

#print axioms RayWinter.integral
#print axioms RayWinter.upper
#print axioms RayWinter.lower
