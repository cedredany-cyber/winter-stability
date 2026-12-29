module

public import WinterStability.FixedOptimal

@[expose] public section

/-! Count the distinct supporting lines meeting the base at two distinct
points. Starting from an arbitrary finite description, discard redundancies. -/
noncomputable section
open WinterLaw Set Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
namespace FixedWinter

def edges (B : Set Plane) : Set Plane :=
  {v | (∀ z ∈ B, ⟪v,z⟫ ≤ 1) ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ⟪v,a⟫ = 1 ∧ ⟪v,b⟫ = 1}

private theorem through_two {a b u v : Plane} (hab : a ≠ b)
    (ua : ⟪u,a⟫ = 1) (ub : ⟪u,b⟫ = 1) (va : ⟪v,a⟫ = 1) (vb : ⟪v,b⟫ = 1) :
    u = v := by
  rw [SharpExamples.inner2] at ua ub va vb
  have det : a 0*b 1 - a 1*b 0 ≠ 0 := by
    intro he
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0
      linear_combination (b 0)*ua - (a 0)*ub + (u 1)*he
    · change a 1 = b 1
      linear_combination (b 1)*ua - (a 1)*ub - (u 0)*he
  ext i
  apply mul_right_cancel₀ det
  fin_cases i
  · change u 0*(a 0*b 1 - a 1*b 0) = v 0*(a 0*b 1 - a 1*b 0)
    linear_combination (b 1)*ua - (a 1)*ub - (b 1)*va + (a 1)*vb
  · change u 1*(a 0*b 1 - a 1*b 0) = v 1*(a 0*b 1 - a 1*b 0)
    linear_combination (a 0)*ub - (b 0)*ua - (a 0)*vb + (b 0)*va

theorem edges_eq {s : Finset Plane} (hs : active s) : edges (region s) = (s : Set Plane) := by
  ext v
  constructor
  · rintro ⟨hv,a,ha,b,hb,hab,va,vb⟩
    let m := (1/2 : ℝ) • (a+b)
    have mid (u : Plane) : ⟪u,m⟫ = (⟪u,a⟫ + ⟪u,b⟫)/2 := by
      unfold m
      rw [real_inner_smul_right,inner_add_right]
      ring
    by_contra h
    have slack (u : Plane) (hu : u ∈ (s : Set Plane)) : ⟪u,m⟫ < 1 := by
      rw [mid]
      by_contra! h'
      have ua := ha u hu
      have ub := hb u hu
      have e : u = v := through_two hab (by linarith) (by linarith) va vb
      exact h (e ▸ hu)
    have keep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ (s : Set Plane), ⟪u,m + t • m⟫ < 1 := by
      apply (eventually_all_finite s.finite_toSet).mpr
      intro u hu
      have hc : ContinuousAt (fun t : ℝ => ⟪u,m + t • m⟫) 0 := by fun_prop
      exact hc.continuousWithinAt.eventually (gt_mem_nhds
        (show ⟪u,m + (0:ℝ) • m⟫ < 1 by simpa using slack u hu))
    obtain ⟨t,ht,ht'⟩ := (keep.and eventually_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht'
    have hm := hv (m + t • m) (fun u hu => (ht u hu).le)
    have et : ⟪v,t • m⟫ = t * ⟪v,m⟫ := real_inner_smul_right _ _ _
    rw [inner_add_right,et,mid,va,vb] at hm
    linarith
  · intro hv
    obtain ⟨a,b,hab,h⟩ := side_segment hs hv
    have ha := h a (left_mem_segment ℝ a b)
    have hb := h b (right_mem_segment ℝ a b)
    exact ⟨fun _ hw => hw v hv,a,ha.1,b,hb.1,hab,ha.2.1,hb.2.1⟩


theorem irredundant (s : Finset Plane) :
    ∃ t : Finset Plane, region s = region t ∧ active t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : active s
    · exact ⟨s,rfl,h⟩
    unfold active at h
    push Not at h
    obtain ⟨v,hv,hn⟩ := h
    have same : region s = region (s.erase v) := by
      ext w
      constructor
      · exact fun hw u hu => hw u (Finset.mem_of_mem_erase hu)
      intro hw u hu
      by_cases hne : u = v
      · subst u
        by_contra! hgt
        have hp : 0 < ⟪v,w⟫ := by linarith
        obtain ⟨a,ha,han,hac⟩ := hn (⟪v,w⟫⁻¹ • w)
          (by rw [real_inner_smul_right,inv_mul_cancel₀ hp.ne'])
        rw [real_inner_smul_right,le_inv_mul_iff₀ hp,mul_one] at hac
        linarith [hw a (Finset.mem_erase.mpr ⟨han,ha⟩)]
      exact hw u (Finset.mem_erase.mpr ⟨hne,hu⟩)
    obtain ⟨t,ht,ht'⟩ := ih _ (Finset.erase_ssubset hv)
    exact ⟨t,same.trans ht,ht'⟩

/-- The Geometric definition allows redundant (even vacuous) inequalities. -/
theorem count_iff {p : Pyramid} {n : ℕ} : sides p n ↔
    (∃ s : Finset Plane, p.B = region s) ∧ (edges p.B).ncard = n := by
  constructor
  · rintro ⟨s,hc,hB,ha⟩
    exact ⟨⟨s,hB⟩,by rw [hB,edges_eq ha,Set.ncard_coe_finset,hc]⟩
  · rintro ⟨⟨s,hs⟩,hc⟩
    obtain ⟨t,h,ha⟩ := irredundant s
    rw [hs,h,edges_eq ha,Set.ncard_coe_finset] at hc
    exact ⟨t,hc,hs.trans h,ha⟩

/-- No prescribed presentation and no assumption on the number of constraints. -/
def geometricValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {m | ∃ p : Pyramid, (∃ s : Finset Plane, p.B = region s) ∧
    (edges p.B).ncard = n ∧ OptimalWinter.scale p = x ∧ OptimalWinter.ratio p = m}

theorem values_eq (n : ℕ) (x : ℝ) : geometricValues n x = values n x := by
  ext m
  constructor
  · rintro ⟨p,h,hc,hx,hm⟩
    exact ⟨p,count_iff.mpr ⟨h,hc⟩,hx,hm⟩
  · rintro ⟨p,hp,hx,hm⟩
    obtain ⟨h,hc⟩ := count_iff.mp hp
    exact ⟨p,h,hc,hx,hm⟩

theorem geometric_optimal {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    geometricValues n x ⊆ Ioo (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))))
      (1/Real.cosh (Real.arsinh x/3)^3) ∧
    IsGLB (geometricValues n x) (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))) ∧
    IsLUB (geometricValues n x) (1/Real.cosh (Real.arsinh x/3)^3) := by
  rw [values_eq]
  exact optimal hn hx

end FixedWinter
#print axioms FixedWinter.edges_eq
#print axioms FixedWinter.irredundant
#print axioms FixedWinter.count_iff
#print axioms FixedWinter.values_eq
#print axioms FixedWinter.geometric_optimal
