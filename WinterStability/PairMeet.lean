module

public import WinterStability.AutoDefs

@[expose] public section

/-! Intersect successive support lines by Cramer's rule. The open angular
gap and the strict contacts show that no third constraint is tight. -/
noncomputable section
open WinterLaw FixedWinter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
namespace AutoWinter

def crossing (u v : Plane) : Plane :=
  !₂[(v 1 - u 1) / det u v, (u 0 - v 0) / det u v]

private theorem split_inner (u v k a : Plane) :
    det u v * ⟪k,a⟫ = det k v * ⟪u,a⟫ + det u k * ⟪v,a⟫ := by
  simp only [SharpExamples.inner2,det]
  ring

theorem crossing_eq {u v : Plane} (hd : 0 < det u v) :
    ⟪u,crossing u v⟫ = 1 ∧ ⟪v,crossing u v⟫ = 1 := by
  have formula (k : Plane) :
      ⟪k,crossing u v⟫ = (k 0 * (v 1-u 1) + k 1 * (u 0-v 0)) / det u v := by
    rw [SharpExamples.inner2]
    change k 0 * ((v 1-u 1) / det u v) + k 1 * ((u 0-v 0) / det u v) = _
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  rw [formula,formula,div_eq_iff hd.ne',div_eq_iff hd.ne']
  unfold det
  constructor <;> ring

theorem crossing_strict {s : Finset Plane} (ha : active s) {u v : Plane}
    (hu : u ∈ s) (hv : v ∈ s) (hd : 0 < det u v)
    (gap : ∀ k ∈ s, ¬ (0 < det u k ∧ 0 < det k v)) :
    ∀ k ∈ s, k ≠ u → k ≠ v → ⟪k,crossing u v⟫ < 1 := by
  have huv : u ≠ v := by
    rintro rfl
    unfold det at hd
    linarith
  obtain ⟨a,hua,ha'⟩ := ha u hu
  obtain ⟨b,hvb,hb'⟩ := ha v hv
  obtain ⟨h0,h1⟩ := crossing_eq hd
  intro k hk hku hkv
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [split_inner,h0,h1,mul_one,mul_one]
  by_cases h : 0 < det u k
  · have H : det k v ≤ 0 := le_of_not_gt (fun h' => gap k hk ⟨h,h'⟩)
    have hu' := mul_le_mul_of_nonpos_left (hb' u hu huv).le H
    have hk' := mul_lt_mul_of_pos_left (hb' k hk hkv) hd
    rw [split_inner,hvb] at hk'
    linarith only [hu',hk']
  · have hv' := mul_le_mul_of_nonpos_left (ha' v hv huv.symm).le (le_of_not_gt h)
    have hk' := mul_lt_mul_of_pos_left (ha' k hk hku) hd
    rw [split_inner,hua] at hk'
    linarith only [hv',hk']

theorem crossing_mem {s : Finset Plane} (ha : active s) {u v : Plane}
    (hu : u ∈ s) (hv : v ∈ s) (hd : 0 < det u v)
    (gap : ∀ k ∈ s, ¬ (0 < det u k ∧ 0 < det k v)) :
    crossing u v ∈ region s := by
  obtain ⟨h0,h1⟩ := crossing_eq hd
  have hs := crossing_strict ha hu hv hd gap
  intro k hk
  by_cases hu' : k = u
  · rw [hu',h0]
  by_cases hv' : k = v
  · rw [hv',h1]
  exact (hs k hk hu' hv').le

theorem meet {s : Finset Plane} (ha : active s) {u v : Plane}
    (hu : u ∈ s) (hv : v ∈ s) (hd : 0 < det u v)
    (gap : ∀ k ∈ s, ¬ (0 < det u k ∧ 0 < det k v)) :
    ∃ w ∈ region s, ⟪u,w⟫ = 1 ∧ ⟪v,w⟫ = 1 ∧
      ∀ k ∈ s, k ≠ u → k ≠ v → ⟪k,w⟫ < 1 :=
  ⟨crossing u v,crossing_mem ha hu hv hd gap,(crossing_eq hd).1,
    (crossing_eq hd).2,crossing_strict ha hu hv hd gap⟩

theorem side_pos {u a b : Plane} (ha : ⟪u,a⟫ = 1) (hb : ⟪u,b⟫ = 1)
    {v : Plane} (hv : ⟪v,b⟫ = 1) (hs : ⟪v,a⟫ < 1) (hd : 0 < det u v) :
    0 < det a b := by
  have h : det a b * det u v = ⟪u,a⟫ * ⟪v,b⟫ - ⟪u,b⟫ * ⟪v,a⟫ := by
    simp only [SharpExamples.inner2,det]
    ring
  apply pos_of_mul_pos_left _ hd.le
  rw [h,ha,hb,hv,one_mul,one_mul]
  exact sub_pos.mpr hs

end AutoWinter
#print axioms AutoWinter.crossing_eq
#print axioms AutoWinter.crossing_strict
#print axioms AutoWinter.crossing_mem
#print axioms AutoWinter.meet
#print axioms AutoWinter.side_pos
