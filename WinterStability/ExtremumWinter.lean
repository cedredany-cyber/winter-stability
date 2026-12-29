module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Algebraic optimization of the projected segment average.
The fan decomposition and the integral formula for J are separate arguments. -/

namespace ExtremumWinter
noncomputable section

def S (x : ℝ) : ℝ := Real.sqrt (1 + x^2)
def Z (x a : ℝ) : ℝ := Real.sqrt (1 + x^2*a^2)
def p (x a : ℝ) : ℝ := Z x a + a*x
def D (x a : ℝ) : ℝ := Z x a * (Z x a * S x + 1 - x^2*a)
def J (x a : ℝ) : ℝ := 2 / D x a

theorem p_pos (x a : ℝ) : 0 < p x a := by
  have he : Z x a ^ 2 = 1 + x^2*a^2 := Real.sq_sqrt (by positivity)
  have hz : 0 ≤ Z x a := Real.sqrt_nonneg _
  have h : -(a*x) < Z x a := by
    by_contra! h
    have hh := pow_le_pow_left₀ hz h 2
    rw [he] at hh
    nlinarith
  unfold p
  linarith

theorem square_certificate {x a c : ℝ} (hc : 0 < c) (h : c^3 = S x + x) :
    4 * D x a = (c + 1/c)^3 + (p x a - c)^2 *
      ((2 * p x a + c) / (p x a)^2 + (p x a + 2*c) / (p x a * c^3)) := by
  have hp := p_pos x a
  have hinv : 1 / c^3 = S x - x := by
    apply (div_eq_iff (by positivity : c^3 ≠ 0)).2
    rw [h]
    have hs : S x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)
    nlinarith
  have pinv : 1 / p x a = Z x a - a*x := by
    apply (div_eq_iff hp.ne').2
    unfold p
    have hz : Z x a ^ 2 = 1 + x^2*a^2 := Real.sq_sqrt (by positivity)
    nlinarith
  calc
    4 * D x a = (p x a + 1 / p x a) *
        (2 + c^3 * (1 / p x a) + p x a * (1 / c^3)) := by
      rw [pinv, hinv, h]
      unfold p D
      ring
    _ = _ := by
      field_simp <;> ring

theorem maximum {x c : ℝ} (_hx : 0 < x) (hc : 0 < c) (h : c^3 = S x + x)
    (a : ℝ) :
    0 < J x a ∧ J x a ≤ 8 / (c + 1/c)^3 ∧
    (J x a = 8 / (c + 1/c)^3 ↔ p x a = c) := by
  have hp := p_pos x a
  have hm := square_certificate (a := a) hc h
  let k := (2 * p x a + c) / (p x a)^2 + (p x a + 2*c) / (p x a * c^3)
  have hk : 0 < k := by unfold k; positivity
  change 4 * D x a = (c + 1/c)^3 + (p x a - c)^2 * k at hm
  have hu : 0 < (c + 1/c)^3 := by positivity
  have hb : (c + 1/c)^3 ≤ 4 * D x a := by
    rw [hm]
    exact le_add_of_nonneg_right (by positivity)
  have hd : 0 < D x a := by linarith
  unfold J
  refine ⟨by positivity, (div_le_div_iff₀ hd hu).2 (by linarith), ?_⟩
  rw [div_eq_div_iff hd.ne' hu.ne']
  constructor
  · intro he
    have hz : (p x a - c)^2 * k = 0 := by
      apply add_left_cancel (a := (c + 1/c)^3)
      rw [← hm, add_zero]
      linarith only [he]
    have ht := (mul_eq_zero.mp hz).resolve_right hk.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · intro he
    rw [he, sub_self] at hm
    linarith

def t (c : ℝ) : ℝ := 1 / (c^2 + 1 + 1/c^2)

theorem equality_parameter {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c^3 = S x + x) :
    0 < t c ∧ t c < 1/3 ∧ 3 * t c + 4 * x^2 * (t c)^3 = 1 ∧
    ∀ a : ℝ, J x a = 8 / (c + 1/c)^3 ↔ a = t c := by
  have inv : 1 / c^3 = S x - x := by
    apply (div_eq_iff (by positivity : c^3 ≠ 0)).2
    rw [h]
    have hs : S x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)
    nlinarith
  have triple : 2*x = c^3 - 1 / c^3 := by rw [inv, h]; ring
  have ht : 0 < t c := by unfold t; positivity
  have he : 3 * t c + 4 * x^2 * (t c)^3 = 1 := by
    unfold t
    rw [show 4 * x^2 = (2*x)^2 by ring, triple]
    field_simp <;> ring
  have hlt : t c < 1/3 := by
    have hh : 0 < 4 * x^2 * (t c)^3 := by positivity
    linarith
  refine ⟨ht, hlt, he, ?_⟩
  intro a
  rw [(maximum hx hc h a).2.2]
  have hp := p_pos x a
  have pinv : 1 / p x a = Z x a - a*x := by
    apply (div_eq_iff hp.ne').2
    unfold p
    have hz : Z x a ^ 2 = 1 + x^2*a^2 := Real.sq_sqrt (by positivity)
    nlinarith
  have pdiff : p x a - 1 / p x a = 2*x*a := by
    rw [pinv]
    unfold p
    ring
  have cdiff : c - 1/c = 2*x*t c := by
    unfold t
    rw [triple]
    field_simp <;> ring
  constructor
  · intro hpc
    rw [hpc, cdiff] at pdiff
    exact mul_left_cancel₀ (by positivity : 2*x ≠ 0) pdiff.symm
  · intro hat
    rw [← hat] at cdiff
    rw [← cdiff] at pdiff
    rcases lt_trichotomy (p x a) c with hlt' | heq | hgt
    · linarith only [pdiff, hlt', one_div_lt_one_div_of_lt hp hlt']
    · exact heq
    · linarith only [pdiff, hgt, one_div_lt_one_div_of_lt hc hgt]

end
end ExtremumWinter

#print axioms ExtremumWinter.p_pos
#print axioms ExtremumWinter.square_certificate
#print axioms ExtremumWinter.maximum
#print axioms ExtremumWinter.equality_parameter
