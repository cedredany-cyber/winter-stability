module

public import WinterStability.FixedDefs

@[expose] public section

/-! Any active presentation is contained in every presentation of the same
intersection of half-planes, so its cardinality is intrinsic. -/
noncomputable section
open WinterLaw Filter Set Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 900000
namespace FixedWinter

private theorem preserve_strict {s : Finset Plane} (w d : Plane) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ (↑s : Set Plane), ⟪u,w⟫ < 1 → ⟪u,w + t • d⟫ < 1 := by
  apply (eventually_all_finite s.finite_toSet).mpr
  intro u _
  by_cases h : ⟪u,w⟫ < 1
  · have hc : ContinuousAt (fun t : ℝ => ⟪u,w + t • d⟫) 0 := by fun_prop
    have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪u,w + t • d⟫ < 1 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds (show ⟪u,w + (0:ℝ) • d⟫ < 1 by simpa using h))
    exact hl.mono (fun _ hz _ => hz)
  · exact Eventually.of_forall (fun _ hu => (h hu).elim)

/-- Every active normal is present even in a redundant presentation. -/
theorem active_subset {s t : Finset Plane} (hs : active s) (h : region s = region t) :
    s ⊆ t := by
  intro v hv
  obtain ⟨w, hw, hrest⟩ := hs v hv
  have hw' : w ∈ region s := by
    intro u hu
    by_cases hne : u = v
    · exact hne.symm ▸ hw.le
    exact (hrest u hu hne).le
  have hwt : w ∈ region t := h ▸ hw'
  have hex : ∃ u ∈ t, ⟪u,w⟫ = 1 := by
    by_contra hn
    obtain ⟨a, ha, hag⟩ := ((preserve_strict (s := t) w w).and eventually_mem_nhdsWithin).exists
    have hag' : 0 < a := hag
    have hh : w + a • w ∈ region t := by
      intro u hu
      exact (ha u hu (lt_of_le_of_ne (hwt u hu) (fun he => hn ⟨u,hu,he⟩))).le
    rw [← h] at hh
    have hh' := hh v hv
    rw [inner_add_right, real_inner_smul_right, hw] at hh'
    linarith
  obtain ⟨u,hu,he⟩ := hex
  by_cases huv : u = v
  · exact huv ▸ hu
  let d := u-v - ⟪v,u-v⟫ • w
  have hd : ⟪v,d⟫ = 0 := by
    unfold d
    rw [inner_sub_right, real_inner_smul_right, hw, mul_one, sub_self]
  have hpos : 0 < ⟪u,d⟫ := by
    have H : 0 < ⟪u-v,d⟫ := by
      unfold d
      rw [inner_sub_right, real_inner_smul_right, inner_sub_left u v w, he, hw,
        sub_self, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) _
    rw [inner_sub_left, hd, sub_zero] at H
    exact H
  obtain ⟨a, ha, hag⟩ := ((preserve_strict (s := s) w d).and eventually_mem_nhdsWithin).exists
  have hag' : 0 < a := hag
  have hh : w + a • d ∈ region s := by
    intro y hy
    by_cases hne : y = v
    · rw [hne, inner_add_right, real_inner_smul_right, hd, hw, mul_zero, add_zero]
    exact (ha y hy (hrest y hy hne)).le
  rw [h] at hh
  have hh' := hh u hu
  rw [inner_add_right, real_inner_smul_right, he] at hh'
  exfalso
  linarith [mul_pos hag' hpos]

theorem active_unique {s t : Finset Plane} (hs : active s) (ht : active t)
    (h : region s = region t) : s = t :=
  Finset.Subset.antisymm (active_subset hs h) (active_subset ht h.symm)

/-- The number of sides cannot depend on the chosen active presentation. -/
theorem sides_unique {p : Pyramid} {m n : ℕ} (hm : sides p m) (hn : sides p n) : m = n := by
  obtain ⟨s,hsm,hB,hs⟩ := hm
  obtain ⟨t,htn,hB',ht⟩ := hn
  rw [← hsm, ← htn, active_unique hs ht (hB.symm.trans hB')]

end FixedWinter
#print axioms FixedWinter.active_subset
#print axioms FixedWinter.active_unique
#print axioms FixedWinter.sides_unique
