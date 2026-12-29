module

public import WinterStability.RayWinter
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

noncomputable section
open MeasureTheory Set WinterLaw
namespace DiskWinter
theorem disk (x : ℝ) :
    (∫ z in Metric.closedBall (0 : Plane) 1, WinterLaw.weight (x^2 * ‖z‖^2)) =
    volume.real (Metric.closedBall (0 : Plane) 1) *
        (2 / (Real.sqrt (1 + x^2) * (1 + Real.sqrt (1 + x^2)))) := by
  let f := fun t : ℝ => weight (t^2 * x^2)
  have he : (Metric.closedBall (0 : Plane) 1).indicator (fun z => weight (x^2 * ‖z‖^2)) =
      fun z => (Iic (1:ℝ)).indicator f ‖z‖ := by
    ext z
    simp [Set.indicator,Metric.mem_closedBall,f,mul_comm (x^2)]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, he,
      integral_fun_norm_addHaar volume ((Iic (1:ℝ)).indicator f),
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball, ← RayWinter.lower (sq_nonneg x)]
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul,
    Nat.reduceSub,pow_one,Nat.cast_ofNat]
  have hi : (fun t => t * (Iic (1:ℝ)).indicator f t) =
      (Iic (1:ℝ)).indicator (fun t => t*f t) := by
    ext t
    by_cases h : t ≤ 1 <;> simp [h,Set.indicator]
  rw [hi,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_assoc (2:ℝ) _ (weight _),integral_const_mul]
  unfold f
  ring
end DiskWinter
#print axioms DiskWinter.disk
