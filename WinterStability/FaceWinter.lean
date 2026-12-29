module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace FaceWinter
open Real
set_option maxHeartbeats 1500000

def bearing (d y : ℝ) : ℝ := Real.arctan (y/d)
def tilt (d y : ℝ) : ℝ := Real.arctan (y/(d * Real.sqrt (1+(d^2+y^2))))

theorem bearing_deriv {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (bearing d) (d / (d^2+y^2)) y := by
  have hb := ((hasDerivAt_id' y).div_const d).arctan
  convert! hb using 1
  field_simp <;> ring

lemma core {d y r : ℝ} (hd : 0 < d) (hr : 0 < r) (he : r^2 = 1+(d^2+y^2)) :
    1 / (1 + (y/(d*r))^2) * ((1 * (d*r) - y * (d * (y / r))) / (d*r)^2)
      = d / (r * (d^2+y^2)) := by
  have aux : 1 + (y/(d*r))^2 = ((1+d^2)*(d^2+y^2))/(d*r)^2 := by
    field_simp
    linear_combination d^2 * he
  rw [aux]
  field_simp
  linear_combination he

theorem tilt_deriv {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (tilt d) (d / (Real.sqrt (1+(d^2+y^2)) * (d^2+y^2))) y := by
  let r := Real.sqrt (1+(d^2+y^2))
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = 1+(d^2+y^2) := Real.sq_sqrt (by positivity)
  have hy : HasDerivAt (fun z : ℝ => 1+(d^2+z^2)) (2*y) y := by
    simpa using (((hasDerivAt_id' y).fun_pow 2).const_add (d^2)).const_add 1
  have hh : HasDerivAt (fun z : ℝ => Real.sqrt (1+(d^2+z^2))) (y / r) y := by
    convert! hy.sqrt (by dsimp; positivity) using 1
    unfold r
    field_simp <;> ring
  have ht := ((hasDerivAt_id' y).div (hh.const_mul d) (by exact (mul_pos hd hr).ne')).arctan
  rw [← core hd hr he]
  exact ht

theorem primitive {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (fun z => bearing d z - tilt d z)
        (d / (Real.sqrt (1 + (d^2+y^2)) * (1 + Real.sqrt (1 + (d^2+y^2))))) y := by
  have h := (bearing_deriv hd y).sub (tilt_deriv hd y)
  convert! h using 1
  generalize he : Real.sqrt (1+(d^2+y^2)) = r
  have hr : 0 < r := by rw [← he]; positivity
  have hs : r^2 = 1+(d^2+y^2) := by rw [← he,Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination -hs

theorem sector_integral {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    (∫ y in u..v, d / (Real.sqrt (1 + (d^2+y^2)) * (1 + Real.sqrt (1 + (d^2+y^2))))) =
      (bearing d v - bearing d u) - (tilt d v - tilt d u) := by
  have h : Continuous (fun y : ℝ => d / (Real.sqrt (1 + (d^2+y^2)) *
      (1 + Real.sqrt (1 + (d^2+y^2))))) := by fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitive hd z)
    (h.intervalIntegrable _ _)]
  ring
end FaceWinter
#print axioms FaceWinter.sector_integral
