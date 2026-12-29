module

public import WinterStability.FixedDefs

@[expose] public section

/-! The three inequalities defining the triangular examples are all active.
This proof does not impose a choice of scale. -/
noncomputable section
open WinterLaw
open scoped RealInnerProductSpace
namespace FixedWinter

theorem triangle {p : Pyramid} {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (hB : p.B = SharpExamples.base a e) : sides p 3 := by
  classical
  let A : Plane := !₂[1,0]
  let B : Plane := !₂[-a,e]
  let C : Plane := !₂[-a,-e]
  have hAB : A ≠ B := by
    intro h
    have H : (1:ℝ) = -a := congrArg (fun z : Plane => z 0) h
    linarith
  have hAC : A ≠ C := by
    intro h
    have H : (1:ℝ) = -a := congrArg (fun z : Plane => z 0) h
    linarith
  have hBC : B ≠ C := by
    intro h
    have H : e = -e := congrArg (fun z : Plane => z 1) h
    linarith
  have aVal (w : Plane) : ⟪A,w⟫ = w 0 := by
    rw [SharpExamples.inner2]
    change 1 * w 0 + 0 * w 1 = w 0
    simp
  have bVal (w : Plane) : ⟪B,w⟫ = -a * w 0 + e * w 1 := SharpExamples.inner2 B w
  have cVal (w : Plane) : ⟪C,w⟫ = -a * w 0 + -e * w 1 := SharpExamples.inner2 C w
  let s : Finset Plane := {A,B,C}
  have mem (u : Plane) : u ∈ s ↔ u = A ∨ u = B ∨ u = C := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨s, ?_, ?_, ?_⟩
  · have h₁ : A ∉ ({B,C} : Finset Plane) := by simp [hAB, hAC]
    have h₂ : B ∉ ({C} : Finset Plane) := by simp [hBC]
    unfold s
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_singleton]
  · rw [hB]
    ext w
    change (w 0 ≤ 1 ∧ -a * w 0 + e * |w 1| ≤ 1) ↔ ∀ u ∈ s, ⟪u,w⟫ ≤ 1
    constructor
    · rintro ⟨hw,h⟩ u hu
      rcases (mem u).mp hu with rfl | rfl | rfl
      · rwa [aVal]
      · rw [bVal]
        nlinarith [le_abs_self (w 1)]
      · rw [cVal]
        nlinarith [neg_le_abs (w 1)]
    · intro h
      have h₁ := h A ((mem A).mpr (Or.inl rfl))
      have h₂ := h B ((mem B).mpr (Or.inr (Or.inl rfl)))
      have h₃ := h C ((mem C).mpr (Or.inr (Or.inr rfl)))
      rw [aVal] at h₁
      rw [bVal] at h₂
      rw [cVal] at h₃
      refine ⟨h₁, ?_⟩
      rcases le_total 0 (w 1) with hw | hw
      · rwa [abs_of_nonneg hw]
      · rwa [abs_of_nonpos hw, mul_neg, ← neg_mul]
  · intro u hu
    rcases (mem u).mp hu with h | h | h <;> subst u
    · refine ⟨A, aVal A, ?_⟩
      intro y hy hn
      rcases (mem y).mp hy with h | h | h <;> subst y
      · exact (hn rfl).elim
      · rw [bVal]
        change -a * 1 + e * 0 < 1
        linarith
      · rw [cVal]
        change -a * 1 + -e * 0 < 1
        linarith
    · refine ⟨!₂[0,1/e], ?_, ?_⟩
      · rw [bVal]
        change -a * 0 + e * (1/e) = 1
        rw [mul_zero, zero_add, mul_div_cancel₀ _ he.ne']
      intro y hy hn
      rcases (mem y).mp hy with h | h | h <;> subst y
      · rw [aVal]
        exact zero_lt_one
      · exact (hn rfl).elim
      · rw [cVal]
        change -a * 0 + -e * (1/e) < 1
        rw [mul_zero, zero_add, neg_mul, mul_div_cancel₀ _ he.ne']
        norm_num
    · refine ⟨!₂[0,-(1/e)], ?_, ?_⟩
      · rw [cVal]
        change -a * 0 + -e * -(1/e) = 1
        rw [mul_zero, zero_add, neg_mul_neg, mul_div_cancel₀ _ he.ne']
      intro y hy hn
      rcases (mem y).mp hy with h | h | h <;> subst y
      · rw [aVal]
        exact zero_lt_one
      · rw [bVal]
        change -a * 0 + e * -(1/e) < 1
        rw [mul_zero, zero_add, mul_neg, mul_div_cancel₀ _ he.ne']
        norm_num
      · exact (hn rfl).elim

end FixedWinter
#print axioms FixedWinter.triangle
