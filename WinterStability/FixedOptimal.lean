module

public import WinterStability.FixedTriangle
public import WinterStability.FixedStep
public import WinterStability.TriLow
public import WinterStability.UniqueSides
public import WinterStability.SideSegment
public import WinterStability.OptimalWinter

@[expose] public section

/-! Sharp constants on each individual class of n-sided pyramids.
The marked point is interior. The radius is the distance to the frontier. -/
noncomputable section
open WinterLaw ConeWinter Set OptimalWinter
set_option maxHeartbeats 1300000
namespace FixedWinter

def values (n : ℕ) (x : ℝ) : Set ℝ :=
  {m | ∃ p : Pyramid, sides p n ∧ scale p = x ∧ ratio p = m}

/-- Conversion to unit normals without changing the geometry. -/
theorem included {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    values n x ⊆ feasible x := by
  classical
  rintro m ⟨p,⟨s,hc,hB,ha⟩,hp,hm⟩
  have hn' : 0 < s.card := by omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hn'
  letI : Nonempty (↥s) := ⟨⟨u,hu⟩⟩
  let f := fun i : ↥s => (1 / ‖(i : Plane)‖) • (i : Plane)
  let o := fun i : ↥s => 1 / ‖(i : Plane)‖
  have pos (i : ↥s) : 0 < ‖(i : Plane)‖ := normal_pos ha i.property
  have eq (z : Plane) (i : ↥s) : @inner ℝ Plane _ (f i) z ≤ o i ↔
      @inner ℝ Plane _ (i : Plane) z ≤ 1 := by
    unfold f o
    rw [real_inner_smul_left]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (one_div_pos.mpr (pos i))]
    rw [mul_one]
  have eqB : {z : Plane | ∀ i, @inner ℝ Plane _ (f i) z ≤ o i} = p.B := by
    rw [hB]
    ext z
    constructor
    · exact fun hz v hv => (eq z ⟨v,hv⟩).mp (hz ⟨v,hv⟩)
    · exact fun hz i => (eq z i).mpr (hz _ i.property)
  let g : Polygon (↥s) := {
    normal := f
    offset := o
    unit := by
      intro i
      unfold f
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (pos i)),
        div_mul_cancel₀ _ (pos i).ne']
    positive := fun i => one_div_pos.mpr (pos i)
    bounded := eqB.symm ▸ p.bounded
    h := p.h
    hp := p.hp }
  have hb : g.toPyramid.B = p.B := eqB
  have hr : g.toPyramid.r = p.r := by
    rw [g.toPyramid.radius_eq,p.radius_eq,hb]
  have he : g.toPyramid = p := by
    suffices H : ∀ a b : Pyramid, a.B = b.B → a.h = b.h → a.r = b.r → a = b from
      H _ _ hb rfl hr
    rintro ⟨B,h,r,_,_,_,_,_⟩ ⟨B',h',r',_,_,_,_,_⟩
    simp only [Pyramid.mk.injEq]
    exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩
  exact ⟨↥s,inferInstance,inferInstance,g,by rw [he,hp],by rw [he,hm]⟩

theorem approach_low {n : ℕ} (hn : 3 ≤ n) {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    ∃ m ∈ values n x, m < floorW x + δ := by
  obtain ⟨p,a,e,ha,he,hB,hx',hm⟩ := low_triangle hx (half_pos hd)
  obtain ⟨q,hq,hh,hr,h⟩ := approximate (triangle ha he hB) hn (half_pos hd)
  refine ⟨q.M,⟨q,hq,?_,ratio_eq q⟩,?_⟩
  · rw [scale_eq,Pyramid.X,hh,hr,hx']
  · linarith [(abs_lt.mp h).2]

theorem approach_high {n : ℕ} (hn : 3 ≤ n) {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    ∃ m ∈ values n x, ceilingW x - δ < m := by
  obtain ⟨c,hc,he,hv⟩ := cube_parameter x
  obtain ⟨p,e,hep,_,hh,hr,hB,_,hm⟩ := SharpExamples.sharp_upper hx hc he (half_pos hd)
  have ha := (ExtremumWinter.equality_parameter hx hc he).1
  obtain ⟨q,hq,hh',hr',h⟩ := approximate (triangle ha hep hB) hn (half_pos hd)
  refine ⟨q.M,⟨q,hq,?_,ratio_eq q⟩,?_⟩
  · rw [scale_eq,Pyramid.X,hh',hr',hh,hr,div_one]
  · rw [hv] at hm
    linarith [(abs_lt.mp h).1]

/-- Sharpness is internal to each fixed side count, without redundant cuts. -/
theorem optimal {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    values n x ⊆ Ioo (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))))
      (1/Real.cosh (Real.arsinh x/3)^3) ∧
    IsGLB (values n x) (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))) ∧
    IsLUB (values n x) (1/Real.cosh (Real.arsinh x/3)^3) := by
  have step : values n x ⊆ Ioo (floorW x) (ceilingW x) :=
    (included hn x).trans (feasible_interior x)
  refine ⟨step,⟨fun _ h => (step h).1.le,?_⟩,⟨fun _ h => (step h).2.le,?_⟩⟩
  · intro b hb
    change b ≤ floorW x
    by_contra! h
    obtain ⟨m,hm,hl⟩ := approach_low hn hx (sub_pos.mpr h)
    linarith [show b ≤ m from hb hm]
  · intro b hb
    change ceilingW x ≤ b
    by_contra! h
    obtain ⟨m,hm,hu⟩ := approach_high hn hx (sub_pos.mpr h)
    linarith [show m ≤ b from hb hm]

end FixedWinter
#print axioms FixedWinter.included
#print axioms FixedWinter.approach_low
#print axioms FixedWinter.approach_high
#print axioms FixedWinter.optimal
