module

public import WinterStability.FixedDefs
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

noncomputable section
open WinterLaw Filter Set Topology
open scoped RealInnerProductSpace
namespace FixedWinter

/-- All points of a supporting contact set are boundary points. -/
theorem side_frontier {s : Finset Plane} {v z : Plane} (hv : v ∈ s)
    (hz : z ∈ region s) (he : ⟪v,z⟫ = 1) : z ∈ frontier (region s) := by
  refine ⟨subset_closure hz, ?_⟩
  intro hi
  have hc : ContinuousAt (fun t : ℝ => z + t • z) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => z + t • z) (𝓝[>] 0) (𝓝 z) := by
    have hct : Tendsto (fun t : ℝ => z + t • z) (𝓝[>] 0) (𝓝 (z + (0:ℝ) • z)) :=
      hc.continuousWithinAt
    rw [zero_smul, add_zero] at hct
    exact hct
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), z + t • z ∈ region s :=
    ht (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t, hmem, hp⟩ := (hb.and eventually_mem_nhdsWithin).exists
  have ht' : 0 < t := hp
  have ha := hmem v hv
  rw [inner_add_right, real_inner_smul_right, he] at ha
  linarith

/-- A strict contact for one half-plane extends to a nondegenerate segment.
    Each other inequality is strict on the entire segment. -/
theorem side_segment {s : Finset Plane} (hs : active s) {v : Plane} (hv : v ∈ s) :
    ∃ a b : Plane, a ≠ b ∧ ∀ z ∈ segment ℝ a b, z ∈ region s ∧ ⟪v,z⟫ = 1 ∧
      ∀ u ∈ s, u ≠ v → ⟪u,z⟫ < 1 := by
  obtain ⟨w, hw, hrest⟩ := hs v hv
  let d : Plane := !₂[-v 1, v 0]
  have orth : ⟪v,d⟫ = 0 := by
    rw [SharpExamples.inner2]
    change v 0 * (-v 1) + v 1 * v 0 = 0
    ring
  have hd : d ≠ 0 := by
    have nd : 0 < ‖d‖^2 := by
      rw [Pyramid.plane_sq]
      change 0 < (-v 1)^2 + (v 0)^2
      rw [neg_sq, add_comm, ← Pyramid.plane_sq]
      exact pow_pos (normal_pos hs hv) _
    intro he
    simp [he] at nd
  have keep : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ (↑s : Set Plane),
      u ≠ v → ⟪u,w + t • d⟫ < 1 := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro u hu
    by_cases h : u = v
    · exact Eventually.of_forall (fun _ hne => (hne h).elim)
    have hc : ContinuousAt (fun t : ℝ => ⟪u,w + t • d⟫) 0 := by fun_prop
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪u,w + t • d⟫ < 1 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds
        (show ⟪u,w + (0:ℝ) • d⟫ < 1 by simpa using hrest u hu h))
    exact ht.mono (fun _ hz _ => hz)
  obtain ⟨t, hkeep, hp⟩ := (keep.and eventually_mem_nhdsWithin).exists
  have ht : 0 < t := hp
  let b := w + t • d
  have hne : w ≠ b := by
    intro he
    have hh : t • d = 0 := add_left_cancel (show w + t • d = w + 0 by rw [add_zero]; exact he.symm)
    exact smul_ne_zero ht.ne' hd hh
  have hb : ⟪v,b⟫ = 1 := by
    unfold b
    rw [inner_add_right, real_inner_smul_right, orth, hw, mul_zero, add_zero]
  refine ⟨w, b, hne, ?_⟩
  rintro _ ⟨a, c, ha, hc, hac, rfl⟩
  have he : ⟪v,a • w + c • b⟫ = 1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hw, hb, mul_one, mul_one, hac]
  have other : ∀ u ∈ s, u ≠ v → ⟪u,a • w + c • b⟫ < 1 := by
    intro u hu hne'
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    let m := max ⟪u,w⟫ ⟪u,b⟫
    have hm : m < 1 := max_lt (hrest _ hu hne') (hkeep _ hu hne')
    calc
      _ ≤ a * m + c * m := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
      _ = m := by rw [← add_mul, hac, one_mul]
      _ < 1 := hm
  refine ⟨?_, he, other⟩
  intro u hu
  by_cases h : u = v
  · rw [h, he]
  exact (other u hu h).le

end FixedWinter
#print axioms FixedWinter.side_frontier
#print axioms FixedWinter.side_segment
