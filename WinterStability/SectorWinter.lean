module

public import WinterStability.RayWinter
public import WinterStability.WinterHull
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! One oriented half-open sector of the slope polygon. -/
namespace SectorWinter
noncomputable section
open WinterLaw MeasureTheory Set
set_option maxHeartbeats 1000000

def point (a b d y : ℝ) : Plane := !₂[a*d-b*y,b*d+a*y]

def triangle (a b d u v : ℝ) : Set Plane :=
  {z | ∃ t ∈ Ioc (0:ℝ) 1, ∃ y ∈ Ioc u v, t • point a b d y = z}

def sectorMap (a b d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 * (a*d-b*p.1), p.2 * (b*d+a*p.1))

def D (a b d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![-(p.2*b), a*d-b*p.1; p.2*a, b*d+a*p.1])

theorem deriv (a b d : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sectorMap a b d) (D a b d p) p := by
  unfold D
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hf : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hs : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
    (hs.mul ((hf.const_mul b).const_sub (a*d)))
    (hs.mul ((hf.const_mul a).const_add (b*d))) using 2 <;>
  simp [smul_smul, smul_neg, neg_smul _ (ContinuousLinearMap.fst ℝ ℝ ℝ)]

theorem det {a b d : ℝ} (hab : a^2+b^2=1) (p : ℝ × ℝ) :
    (D a b d p).det = -(d * p.2) := by
  unfold D
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination -(d * p.2) * hab

theorem inj {a b d u v : ℝ} (hab : a^2+b^2=1) (hd : 0<d) :
    InjOn (sectorMap a b d) (Ioc u v ×ˢ Ioc (0:ℝ) 1) := by
  have ht (p : ℝ × ℝ) : a * (sectorMap a b d p).1 + b * (sectorMap a b d p).2 = p.2*d := by
    unfold sectorMap
    dsimp
    linear_combination p.2*d * hab
  have hy (p : ℝ × ℝ) : a * (sectorMap a b d p).2 - b * (sectorMap a b d p).1 = p.2*p.1 := by
    unfold sectorMap
    dsimp
    linear_combination p.2*p.1 * hab
  intro p hp q _ he
  have he2 : p.2=q.2 := mul_right_cancel₀ hd.ne' (by rw [←ht, he, ht])
  have he1 : p.1=q.1 := mul_left_cancel₀ (ne_of_gt hp.2.1) (by rw [←hy, he, hy, he2])
  exact Prod.ext he1 he2

def co : (ℝ × ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma covol : MeasurePreserving co volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)

lemma co_map (a b d : ℝ) (p : ℝ × ℝ) :
    co (sectorMap a b d p) = p.2 • point a b d p.1 := by
  ext i
  fin_cases i <;> rfl

lemma squared {a b : ℝ} (d : ℝ) (hab : a^2+b^2=1) (p : ℝ × ℝ) :
    ‖co (sectorMap a b d p)‖^2 = p.2^2 * (d^2 + p.1^2) := by
  rw [co_map,Pyramid.plane_sq]
  change (p.2 * (a*d-b*p.1))^2 + (p.2 * (b*d+a*p.1))^2 = _
  linear_combination p.2^2 * (d^2+p.1^2) * hab

lemma image (a b d u v : ℝ) :
    triangle a b d u v = co '' (sectorMap a b d '' (Ioc u v ×ˢ Ioc (0:ℝ) 1)) := by
  ext z
  constructor
  · rintro ⟨t,ht,y,hy,rfl⟩
    exact ⟨_,⟨(y,t),⟨hy,ht⟩,rfl⟩,co_map a b d (y,t)⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p.2,hp.2,p.1,hp.1,(co_map a b d p).symm⟩

lemma measurable {a b d u v : ℝ} (hab : a^2+b^2=1) (hd : 0<d) :
    MeasurableSet (triangle a b d u v) := by
  rw [image]
  apply co.measurableEmbedding.measurableSet_image'
  exact (measurableSet_Ioc.prod measurableSet_Ioc).image_of_continuousOn_injOn
    (fun p _ => (deriv a b d p).continuousAt.continuousWithinAt) (inj hab hd)

lemma radial (d y : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, (d*t) * weight (t^2 * (d^2+y^2))) =
      d / (Real.sqrt (1 + (d^2+y^2)) * (1 + Real.sqrt (1+(d^2+y^2)))) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ t in (0:ℝ)..1, d/2 * (2*t * weight (t^2 * (d^2+y^2))) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, RayWinter.lower (by positivity)]
      ring

theorem integral {a b d u v : ℝ} (hab : a^2+b^2=1) (hd : 0<d) (huv : u ≤ v) :
    (∫ z in triangle a b d u v, WinterLaw.weight (‖z‖^2)) =
     ∫ y in u..v, d / (Real.sqrt (1 + (d^2+y^2)) * (1 + Real.sqrt (1+(d^2+y^2)))) := by
  let g (p : ℝ × ℝ) := d*p.2 * weight (p.2^2 * (d^2+p.1^2))
  have hs : MeasurableSet (Ioc u v ×ˢ Ioc (0:ℝ) 1) := measurableSet_Ioc.prod measurableSet_Ioc
  have hc : Continuous g := by
    unfold g weight
    fun_prop (disch := intros; positivity)
  have hi : IntegrableOn g (Ioc u v ×ˢ Ioc (0:ℝ) 1) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [image, covol.setIntegral_image_emb co.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun p _ => (deriv a b d p).hasFDerivWithinAt) (inj hab hd)]
  calc
    _ = ∫ p in Ioc u v ×ˢ Ioc (0:ℝ) 1, g p ∂volume.prod volume := by
      apply setIntegral_congr_fun (μ := volume) hs
      intro p hp
      have hpt : 0 < p.2 := hp.2.1
      dsimp only [g]
      rw [det hab, abs_neg, abs_of_pos (mul_pos hd hpt), smul_eq_mul, squared d hab]
    _ = _ := by
      rw [setIntegral_prod g hi, intervalIntegral.integral_of_le huv]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y _
      exact radial d y

end
end SectorWinter
#print axioms SectorWinter.deriv
#print axioms SectorWinter.det
#print axioms SectorWinter.inj
#print axioms SectorWinter.measurable
#print axioms SectorWinter.integral
