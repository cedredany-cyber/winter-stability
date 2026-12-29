module

public import WinterStability.AutoFaces

@[expose] public section

noncomputable section
namespace AutoWinter
open WinterLaw FixedWinter Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1900000

open scoped Classical

def vertices (p : Pyramid) (h : ∃ s : Finset Plane, p.B = region s) : ℕ → Plane :=
  (convertBase p h).vertex

theorem conversion (p : Pyramid) (h : ∃ s : Finset Plane, p.B = region s)
    {n : ℕ} (hn : (edges p.B).ncard = n) :
    let V := vertices p h
    V n = V 0 ∧ Function.Injective (fun k : Fin n => V k.val) ∧
    p.B = convexHull ℝ (range fun k : Fin n => V k.val) ∧
    faceSum p.h n V = p.angularDefect := by
  rw [← hn,← (reduced_spec p h).2.2.2]
  let c := convertBase p h
  exact ⟨c.ordered.2.1,c.ordered.2.2.1,c.ordered.2.2.2,c.defect_eq⟩

/-- Starting with the original constraints. No additional angular data. -/
theorem halfplanes {ι : Type} [Fintype ι] [Nonempty ι] (g : Polygon ι) :
    let p := g.toPyramid
    let V := vertices p (raw g)
    let n := (edges p.B).ncard
    V n = V 0 ∧ Function.Injective (fun k : Fin n => V k.val) ∧
    p.B = convexHull ℝ (range fun k : Fin n => V k.val) ∧
    faceSum g.h n V = p.angularDefect :=
  conversion g.toPyramid (raw g) rfl

/-- The measured quantity uses only n Euclidean angles and the normalization. -/
def faceValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {m | ∃ (p : Pyramid) (h : ∃ s : Finset Plane, p.B = region s),
    (edges p.B).ncard = n ∧ OptimalWinter.scale p = x ∧
    faceSum p.h n (vertices p h) / (p.A*p.h^2) = m}

theorem face_eq (n : ℕ) (x : ℝ) : faceValues n x = geometricValues n x := by
  ext m
  constructor
  · rintro ⟨p,h,hn,hx,hm⟩
    rw [(conversion p h hn).2.2.2] at hm
    exact ⟨p,h,hn,hx,hm⟩
  · rintro ⟨p,h,hn,hx,hm⟩
    refine ⟨p,h,hn,hx,?_⟩
    rw [(conversion p h hn).2.2.2]
    exact hm

theorem optimal_faces {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    faceValues n x ⊆ Ioo (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))))
      (1/Real.cosh (Real.arsinh x/3)^3) ∧
    IsGLB (faceValues n x) (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))) ∧
    IsLUB (faceValues n x) (1/Real.cosh (Real.arsinh x/3)^3) := by
  rw [face_eq]
  exact geometric_optimal hn hx

def inputValues (n : ℕ) (x : ℝ) : Set ℝ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : Polygon ι),
    (edges g.toPyramid.B).ncard = n ∧ OptimalWinter.scale g.toPyramid = x ∧
    faceSum g.h n (vertices g.toPyramid (raw g)) / (g.toPyramid.A*g.h^2) = m}

theorem input_eq {n : ℕ} (hn : 3 ≤ n) (x : ℝ) : inputValues n x = faceValues n x := by
  ext m
  constructor
  · rintro ⟨ι,fi,ne,g,hc,hx,h⟩
    exact ⟨g.toPyramid,raw g,hc,hx,h⟩
  rintro ⟨p,h,hc',hx,hm⟩
  obtain ⟨s,hc,hB,ha⟩ := (count_iff (p := p) (n := n)).mpr ⟨h,hc'⟩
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
  refine ⟨↥s,inferInstance,inferInstance,g,by rw [he,hc'],by rw [he,hx],?_⟩
  change faceSum g.toPyramid.h n _ / (g.toPyramid.A*g.toPyramid.h^2) = m
  rw [(conversion g.toPyramid (raw g) (show (edges g.toPyramid.B).ncard = n by rw [he,hc'])).2.2.2,he]
  rw [(conversion p h hc').2.2.2] at hm
  exact hm

theorem optimal_inputs {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    inputValues n x ⊆ Ioo (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))))
      (1/Real.cosh (Real.arsinh x/3)^3) ∧
    IsGLB (inputValues n x) (2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2)))) ∧
    IsLUB (inputValues n x) (1/Real.cosh (Real.arsinh x/3)^3) := by
  rw [input_eq hn]
  exact optimal_faces hn hx

theorem both_limits {n : ℕ} (hn : 3 ≤ n) {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    (∃ m ∈ inputValues n x, m < 2/(Real.sqrt (1+x^2)*(1+Real.sqrt (1+x^2))) + ε) ∧
    (∃ m ∈ inputValues n x, 1/Real.cosh (Real.arsinh x/3)^3 - ε < m) := by
  rw [input_eq hn,face_eq,values_eq]
  exact ⟨approach_low hn hx he,approach_high hn hx he⟩

end AutoWinter
#print axioms AutoWinter.conversion
#print axioms AutoWinter.halfplanes
#print axioms AutoWinter.face_eq
#print axioms AutoWinter.optimal_faces
#print axioms AutoWinter.input_eq
#print axioms AutoWinter.optimal_inputs
#print axioms AutoWinter.both_limits
