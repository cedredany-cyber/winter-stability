module

public import WinterStability.WinterLaw

@[expose] public section

/- The genuine unit normals are determined by their slope.
   The vertical component is positive, since the base contains a disk.
   The Lebesgue area of the slope chart and its spherical Jacobian
   are separate matters. -/
noncomputable section
namespace WinterLaw.Pyramid
variable (p : Pyramid)

/-- Unit vectors whose support plane at (0,h) contains the base on its lower side. -/
def normals : Set (Plane × ℝ) :=
  {w | ‖w.1‖^2 + w.2^2 = 1 ∧ ∀ z ∈ p.B, @inner ℝ Plane _ w.1 z ≤ p.h*w.2}

/-- The radius appearing in the model really is the largest admissible radius. -/
theorem disk_iff (s : ℝ) :
    Metric.closedBall (0 : Plane) s ⊆ p.B ↔ s ≤ p.r := by
  constructor
  · intro hs
    by_cases h : s ≤ 0
    · exact h.trans p.rp.le
    obtain ⟨n, hn, hn'⟩ := p.support
    have hz : s • n ∈ Metric.closedBall (0 : Plane) s := by
      simp [Metric.mem_closedBall, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_not_ge h), hn]
    have := hn' _ (hs hz)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at this
    exact this
  · intro h
    exact (Metric.closedBall_subset_closedBall h).trans p.disk

theorem vertical_pos {w : Plane × ℝ} (hw : w ∈ p.normals) : 0 < w.2 := by
  obtain ⟨hunit, hin⟩ := hw
  by_cases hv : w.1 = 0
  · have h := hin 0 (p.disk (Metric.mem_closedBall_self p.rp.le))
    rw [inner_zero_right] at h
    rw [hv, norm_zero] at hunit
    have ht : 0 ≤ w.2 := nonneg_of_mul_nonneg_right h p.hp
    exact lt_of_le_of_ne ht (by intro h0; rw [← h0] at hunit; norm_num at hunit)
  · have hn := norm_pos_iff.mpr hv
    have h := hin ((p.r/‖w.1‖) • w.1) (p.disk (by
      simp [Metric.mem_closedBall, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos p.rp hn), abs_of_pos p.rp, div_mul_cancel₀ _ hn.ne']))
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact pos_of_mul_pos_right
      ((mul_pos (div_pos p.rp hn) (pow_pos hn 2)).trans_le h) p.hp.le

def den (u : Plane) : ℝ := Real.sqrt (1 + p.h^2 * ‖u‖^2)

theorem den_pos (u : Plane) : 0 < p.den u := by
  unfold den
  exact Real.sqrt_pos.mpr (by positivity)

def chart (u : Plane) : Plane × ℝ :=
  ((p.h / p.den u) • u, 1 / p.den u)

def unchart (w : Plane × ℝ) : Plane := (p.h * w.2)⁻¹ • w.1

theorem unchart_chart (u : Plane) : p.unchart (p.chart u) = u := by
  have hd := p.den_pos u
  have hh := p.hp
  change (p.h * (1 / p.den u))⁻¹ • ((p.h / p.den u) • u) = u
  rw [smul_smul, mul_one_div, inv_mul_cancel₀ (div_pos hh hd).ne',
    one_smul]

theorem chart_unit (u : Plane) : ‖(p.chart u).1‖^2 + (p.chart u).2^2 = 1 := by
  have hd := p.den_pos u
  have hd2 : (p.den u)^2 = 1 + p.h^2*‖u‖^2 := Real.sq_sqrt (by positivity)
  change ‖(p.h / p.den u) • u‖^2 + (1 / p.den u)^2 = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos p.hp hd)]
  field_simp
  nlinarith

theorem chart_maps : Set.MapsTo p.chart p.E p.normals := by
  intro u hu
  refine ⟨p.chart_unit u, ?_⟩
  intro z hz
  change @inner ℝ Plane _ ((p.h/p.den u) • u) z ≤ p.h * (1/p.den u)
  have he := (p.normal u).mp hu z hz
  rw [real_inner_smul_left] at he
  rw [real_inner_smul_left, div_mul_eq_mul_div, mul_one_div]
  exact div_le_div_of_nonneg_right he (p.den_pos u).le

theorem unchart_maps : Set.MapsTo p.unchart p.normals p.E := by
  intro w hw
  apply (p.normal _).mpr
  intro z hz
  have ht := p.vertical_pos hw
  rw [unchart, real_inner_smul_left, real_inner_smul_left]
  have h : (p.h*w.2)⁻¹ * @inner ℝ Plane _ w.1 z ≤ 1 :=
    (inv_mul_le_iff₀ (mul_pos p.hp ht)).mpr (by simpa using hw.2 z hz)
  exact (mul_le_mul_of_nonneg_left h p.hp.le).trans (mul_one p.h).le

theorem chart_unchart {w : Plane × ℝ} (hw : w ∈ p.normals) :
    p.chart (p.unchart w) = w := by
  have ht := p.vertical_pos hw
  have ha := mul_pos p.hp ht
  have hv : (p.h*w.2) • p.unchart w = w.1 := by
    rw [unchart, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hd : p.den (p.unchart w) = w.2⁻¹ := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (inv_pos.mpr ht).le).mpr
    have hu := hw.1
    rw [← hv, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hu
    field_simp
    nlinarith
  apply Prod.ext
  · change (p.h / p.den (p.unchart w)) • p.unchart w = w.1
    rw [hd, div_inv_eq_mul]
    exact hv
  · change 1 / p.den (p.unchart w) = w.2
    rw [hd, one_div, inv_inv]

theorem chart_bijOn : Set.BijOn p.chart p.E p.normals := by
  refine ⟨p.chart_maps, ?_, ?_⟩
  · intro u _ v _ h
    rw [← p.unchart_chart u, ← p.unchart_chart v, h]
  · intro w hw
    exact ⟨p.unchart w, p.unchart_maps hw, p.chart_unchart hw⟩

theorem chart_mem_iff (u : Plane) : p.chart u ∈ p.normals ↔ u ∈ p.E := by
  constructor
  · intro hu
    have := p.unchart_maps hu
    rw [p.unchart_chart] at this
    exact this
  · exact fun hu => p.chart_maps hu

theorem image_chart : p.chart '' p.E = p.normals := by
  exact p.chart_bijOn.image_eq

#print axioms disk_iff
#print axioms vertical_pos
#print axioms den_pos
#print axioms unchart_chart
#print axioms chart_unit
#print axioms chart_maps
#print axioms unchart_maps
#print axioms chart_unchart
#print axioms chart_bijOn
#print axioms chart_mem_iff
#print axioms image_chart

end WinterLaw.Pyramid
end
