module

public import WinterStability.AutoDefs

@[expose] public section

/-! A successor permutation with a single angular cut gives an actual ordered
list, starting at that cut. The first return time is the cardinality. -/
noncomputable section
namespace AutoWinter
open Real Set Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ)
  (σ : Equiv.Perm ι) (first : ι)
  (order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Ioo (φ i) (φ i+π))

include order

/-- A second orbit would have a least angle. Its predecessor would have a
strictly smaller angle in that same orbit, a contradiction. -/
theorem period_card : minimalPeriod σ first = Fintype.card ι := by
  classical
  have reached : ∀ i, ∃ n : ℕ, (σ^[n]) first = i := by
    intro i
    by_contra hi
    let bad := Finset.univ.filter (fun a : ι => ¬ ∃ n : ℕ, (σ^[n]) first = a)
    have hne : bad.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨a, ha, least⟩ := Finset.exists_min_image bad φ hne
    have missed := (Finset.mem_filter.mp ha).2
    have pred : σ.symm a ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rintro ⟨n,hn⟩
      apply missed
      exact ⟨n.succ, by rw [iterate_succ_apply', hn, σ.apply_symm_apply]⟩
    have ane : a ≠ first := by
      intro h
      exact missed ⟨0,h.symm⟩
    have lt := (order (σ.symm a)).1
    rw [σ.apply_symm_apply, if_neg ane, add_zero] at lt
    exact not_lt.mpr (least _ pred) lt
  have pos := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts first)
  let f : Fin (minimalPeriod σ first) → ι := fun i => (σ^[i.val]) first
  have inj : Injective f := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h)
  have sur : Surjective f := by
    intro i
    obtain ⟨n,hn⟩ := reached i
    refine ⟨⟨n % minimalPeriod σ first, Nat.mod_lt _ pos⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans hn
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

/-- The last listed normal has the first one as successor. -/
theorem listing_closed : (σ^[Fintype.card ι]) first = first := by
  rw [← period_card φ σ first order]
  exact iterate_minimalPeriod

/-- The iterate enumeration is bijective and its angles increase strictly. -/
theorem listing :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      (∀ j, e j = (σ^[j.val]) first) ∧ StrictMono (φ ∘ e) := by
  have hper := period_card φ σ first order
  let f : Fin (Fintype.card ι) → ι := fun i => (σ^[i.val]) first
  have mono : StrictMonoOn (fun n : ℕ => φ ((σ^[n]) first)) (Iio (Fintype.card ι)) := by
    apply strictMonoOn_of_lt_succ ordConnected_Iio
    intro n _ _ hn
    have hlt : n.succ < minimalPeriod σ first := by rw [hper]; exact hn
    have hne : σ ((σ^[n]) first) ≠ first := by
      rw [← iterate_succ_apply' σ n first]
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod n.succ_ne_zero hlt
    have lt := (order ((σ^[n]) first)).1
    rw [if_neg hne,add_zero] at lt
    change φ ((σ^[n]) first) < φ ((σ^[n.succ]) first)
    rwa [iterate_succ_apply']
  have inc : StrictMono (φ ∘ f) := fun i j h => mono i.isLt j.isLt h
  have inj : Injective f := fun _ _ h => inc.injective (congrArg φ h)
  have sur : Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,Fintype.card_fin _⟩ |>.2
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl, inc⟩

end AutoWinter

#print axioms AutoWinter.period_card
#print axioms AutoWinter.listing_closed
#print axioms AutoWinter.listing
