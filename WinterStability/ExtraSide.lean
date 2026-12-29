module

public import WinterStability.FixedDefs

@[expose] public section

/-! Adding one genuinely new half-plane close to a normal of largest norm.
The contact witnesses for all other normals persist simultaneously. -/
noncomputable section
open WinterLaw Filter Set Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 900000
namespace FixedWinter

/-- Move a nonzero vector on its circle while keeping any neighborhood condition. -/
private lemma move_on_circle {v : Plane} {P : Plane → Prop}
    (hp : 0 < ‖v‖) (hP : ∀ᶠ z in 𝓝 v, P z) :
    ∃ z, z ≠ v ∧ ‖z‖ = ‖v‖ ∧ P z := by
  let w : Plane := !₂[-v 1, v 0]
  have hw : ⟪v,w⟫ = 0 := by
    rw [SharpExamples.inner2]
    change v 0 * (-v 1) + v 1 * v 0 = 0
    ring
  have hw' : 0 < ‖w‖ ^ 2 := by
    rw [Pyramid.plane_sq]
    change 0 < (-v 1)^2 + (v 0)^2
    rw [neg_sq, add_comm, ← Pyramid.plane_sq]
    exact pow_pos hp _
  let f (t : ℝ) := v + t • w
  have f0 : f 0 = v := by simp [f]
  have cf : ContinuousAt f 0 := by unfold f; fun_prop
  let g (t : ℝ) := (‖v‖ / ‖f t‖) • f t
  have cg : ContinuousAt g 0 := by
    have hne : ‖f 0‖ ≠ 0 := by rw [f0]; exact hp.ne'
    exact (continuousAt_const.div cf.norm hne).smul cf
  have g0 : g 0 = v := by
    unfold g
    rw [f0, div_self hp.ne', one_smul]
  have hg : Tendsto g (𝓝[>] 0) (𝓝 v) := by
    rw [← g0]
    exact cg.continuousWithinAt
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ‖f t‖ :=
    cf.norm.continuousWithinAt.eventually (lt_mem_nhds (show 0 < ‖f 0‖ by rw [f0]; exact hp))
  obtain ⟨t, hgt, hft, ht⟩ := ((hg.eventually hP).and (hf.and eventually_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht
  refine ⟨g t, ?_, ?_, hgt⟩
  · have hpos : 0 < ⟪g t,w⟫ := by
      rw [show g t = (‖v‖ / ‖f t‖) • (v + t • w) by rfl, real_inner_smul_left,
        inner_add_left, hw, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_add]
      exact mul_pos (div_pos hp hft) (mul_pos ht' hw')
    intro he
    rw [he, hw] at hpos
    exact lt_irrefl _ hpos
  · unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp hft), div_mul_cancel₀ _ hft.ne']

/-- A point of largest norm has its own strict contact witness. -/
private lemma contact_max {s : Finset Plane} {v : Plane} (hp : 0 < ‖v‖)
    (hm : ∀ u ∈ s, ‖u‖ ≤ ‖v‖) :
    ∃ w : Plane, ⟪v,w⟫ = 1 ∧ ∀ u ∈ s, u ≠ v → ⟪u,w⟫ < 1 := by
  refine ⟨(1 / ‖v‖^2) • v, ?_, ?_⟩
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_pos hp 2).ne']
  · intro u hu hne
    have H : 0 < ‖u-v‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    rw [norm_sub_sq_real] at H
    rw [real_inner_smul_right, one_div, inv_mul_lt_iff₀ (pow_pos hp 2), mul_one]
    linarith [pow_le_pow_left₀ (norm_nonneg u) (hm u hu) 2]

/-- Insert one side without losing any old side, and preserve the largest norm. -/
theorem extra {s : Finset Plane} {v : Plane} {δ : ℝ} (ha : active s) (hv : v ∈ s)
    (hp : 0 < ‖v‖) (hm : ∀ u ∈ s, ‖u‖ ≤ ‖v‖) (hd : 0 < δ) :
    ∃ z : Plane, z ∉ s ∧ ‖z‖ = ‖v‖ ∧ ‖z-v‖ < δ ∧ active (insert z s) := by
  classical
  let Q (u z : Plane) := u ≠ v → ∃ w : Plane, ⟪u,w⟫ = 1 ∧
    (∀ y ∈ s, y ≠ u → ⟪y,w⟫ < 1) ∧ ⟪z,w⟫ < 1
  have hQ : ∀ᶠ z in 𝓝 v, ∀ u ∈ (↑s : Set Plane), Q u z := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro u hu
    by_cases h : u = v
    · exact Eventually.of_forall (fun _ hne => (hne h).elim)
    obtain ⟨w, hw, H⟩ := ha u hu
    have hc : ContinuousAt (fun z : Plane => ⟪z,w⟫) v := by fun_prop
    have hl : ∀ᶠ z in 𝓝 v, ⟪z,w⟫ < 1 :=
      hc.eventually (gt_mem_nhds (H v hv (Ne.symm h)))
    exact hl.mono (fun _ hz _ => ⟨w, hw, H, hz⟩)
  have hc : ∀ᶠ z in 𝓝 v, ‖z-v‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm_sub] using
      (show ∀ᶠ z in 𝓝 v, z ∈ Metric.ball v δ from Metric.ball_mem_nhds _ hd)
  obtain ⟨z, hne, hn, hzw, hz⟩ := move_on_circle hp (hQ.and hc)
  have hnew : z ∉ s := by
    intro h
    obtain ⟨w, he, _, hlt⟩ := hzw z h hne
    exact (ne_of_lt hlt) he
  have hm' : ∀ u ∈ insert z s, ‖u‖ ≤ ‖v‖ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hn.le
    · exact hm _ hu'
  refine ⟨z,hnew,hn,hz,?_⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with he | hu'
  · subst u
    exact contact_max (hp.trans_eq hn.symm) (fun y hy => (hm' y hy).trans_eq hn.symm)
  by_cases h : u = v
  · subst u
    exact contact_max hp hm'
  obtain ⟨w, hw, H, hlt⟩ := hzw u hu' h
  refine ⟨w, hw, ?_⟩
  intro y hy hyu
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hlt
  · exact H _ hy' hyu

end FixedWinter
#print axioms FixedWinter.extra
