module

public import WinterStability.SharpExamples

@[expose] public section

/-! A side is certified by a point lying on just its supporting line.
All halfplanes have right hand side 1 since the origin is interior. -/
noncomputable section
open WinterLaw
namespace FixedWinter

def active (s : Finset Plane) : Prop :=
  ∀ v ∈ s, ∃ w : Plane, @inner ℝ Plane _ v w = 1 ∧
    ∀ u ∈ s, u ≠ v → @inner ℝ Plane _ u w < 1

def region (s : Finset Plane) : Set Plane :=
  {w | ∀ v ∈ s, @inner ℝ Plane _ v w ≤ 1}

def sides (p : Pyramid) (n : ℕ) : Prop :=
  ∃ s : Finset Plane, s.card = n ∧ p.B = region s ∧ active s

theorem normal_pos {s : Finset Plane} (hs : active s) {v : Plane} (hv : v ∈ s) :
    0 < ‖v‖ := by
  obtain ⟨w,hw,_⟩ := hs _ hv
  apply norm_pos_iff.mpr
  intro h
  simp [h] at hw

end FixedWinter
#print axioms FixedWinter.normal_pos
