module

public import WinterStability.FaceFinite
public import WinterStability.DefectWinter

@[expose] public section

noncomputable section
namespace FaceWinter
open Real Set
open scoped Pointwise
set_option maxHeartbeats 2400000

/-- Scaled signed area. Division by d_i*d_j*d_k gives twice the signed area
of the triangle of base vertices when the height is one. -/
def orient {ι : Type} (φ d : ι → ℝ) (i j k : ι) : ℝ :=
  d k * (cos (φ i)*sin (φ j)-sin (φ i)*cos (φ j)) +
  d i * (cos (φ j)*sin (φ k)-sin (φ j)*cos (φ k)) +
  d j * (cos (φ k)*sin (φ i)-sin (φ k)*cos (φ i))

theorem area_test {ι : Type} (φ d : ι → ℝ) (pos : ∀ i, 0<d i)
    (i j k : ι) (h : ℝ) :
    let X := fun l => h/d l * cos (φ l)
    let Y := fun l => h/d l * sin (φ l)
    (X j-X i)*(Y k-Y i)-(Y j-Y i)*(X k-X i) =
      h^2 * orient φ d i j k / (d i*d j*d k) := by
  dsimp only [orient]
  have hi := pos i
  have hj := pos j
  have hk := pos k
  field_simp <;> ring

lemma frame {a b d x y : ℝ} (hab : a^2+b^2=1) (he : a*x+b*y=d) :
    edge a b d (a*y-b*x) = !₂[x,y] := by
  subst d
  ext i
  fin_cases i
  · change a*(a*x+b*y)-b*(a*y-b*x)=x
    linear_combination x*hab
  · change b*(a*x+b*y)+a*(a*y-b*x)=y
    linear_combination y*hab

lemma positive_det {α β : ℝ} {w : ℝ} (hw : w=0 ∨ w=2*π)
    (h : β+w ∈ Set.Ioo α (α+π)) : 0 < cos α * sin β - sin α * cos β := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1)
    (show β+w-α < π by linarith [h.2])
  rw [Real.sin_sub] at hs
  rcases hw with rfl | rfl
  · rw [add_zero] at hs
    linarith
  · rw [Real.sin_add_two_pi,Real.cos_add_two_pi] at hs
    linarith

/-- Conversion from primal polygon data. No dual vertices, area, angle sum
or sector partition are hypotheses. -/
theorem primal {ι : Type} [Fintype ι] [DecidableEq ι] (p : WinterLaw.Pyramid)
    (φ d : ι → ℝ) (σ : Equiv.Perm ι) (first : ι)
    (pos : ∀ i, 0<d i)
    (order : ∀ i, φ (σ i) + (if σ i=first then 2*π else 0) ∈ Set.Ioo (φ i) (φ i + π))
    (hull : p.B = convexHull ℝ (Set.range fun i =>
      (!₂[p.h/d i*Real.cos (φ i),p.h/d i*Real.sin (φ i)] : Plane)))
    (left : ∀ i k, 0 ≤ orient φ d i (σ i) k)
    (strict : ∀ i, 0 < orient φ d i (σ i) (σ (σ i))) :
    p.angularDefect = byFaces p φ d σ := by
  let a := fun i => cos (φ i)
  let b := fun i => sin (φ i)
  let D := fun i => a i * b (σ i) - b i * a (σ i)
  have pd (i : ι) : 0 < D i :=
    positive_det (by split_ifs <;> simp) (order i)
  let X := fun i => (d i*b (σ i) - b i*d (σ i))/D i
  let Y := fun i => (a i*d (σ i) - d i*a (σ i))/D i
  have first_line (i : ι) : a i*X i + b i*Y i = d i := by
    have h := pd i
    unfold X Y
    field_simp
    unfold D
    ring
  have next_line (i : ι) : a (σ i)*X i + b (σ i)*Y i = d (σ i) := by
    have h := pd i
    unfold X Y
    field_simp
    unfold D
    ring
  have slack (i k : ι) : (d k-(a k*X i + b k*Y i))*D i = orient φ d i (σ i) k := by
    have h := pd i
    unfold X Y
    field_simp
    unfold orient D a b
    ring
  let v := fun i => a i*Y i - b i*X i
  let u := fun i => a i*Y (σ.symm i) - b i*X (σ.symm i)
  have ev (i : ι) : edge (a i) (b i) (d i) (v i) = !₂[X i,Y i] :=
    frame (Real.cos_sq_add_sin_sq _) (first_line i)
  have eu (i : ι) : edge (a (σ i)) (b (σ i)) (d (σ i)) (u (σ i)) = !₂[X i,Y i] := by
    unfold u
    rw [σ.symm_apply_apply]
    exact frame (Real.cos_sq_add_sin_sq _) (next_line i)
  have join (i : ι) := (ev i).trans (eu i).symm
  have ordered (j : ι) : u j < v j := by
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hp : 0 < (d (σ (σ i))-(a (σ (σ i))*X i+b (σ (σ i))*Y i)) :=
      pos_of_mul_pos_left (by rw [slack]; exact strict i) (pd i).le
    apply (mul_lt_mul_iff_right₀ (pd (σ i))).mp
    unfold u v
    rw [σ.symm_apply_apply]
    unfold D
    have h₁ := next_line i
    have h₂ := first_line (σ i)
    have h₃ := next_line (σ i)
    let m := a (σ i)*a (σ (σ i))+b (σ i)*b (σ (σ i))
    have unit : a (σ i)^2+b (σ i)^2 = 1 := Real.cos_sq_add_sin_sq _
    have idn (x y : ℝ) : (a (σ i)*b (σ (σ i))-b (σ i)*a (σ (σ i))) *
          (a (σ i)*y - b (σ i)*x) =
        (a (σ (σ i))*x+b (σ (σ i))*y) - m*(a (σ i)*x+b (σ i)*y) := by
      unfold m
      linear_combination (a (σ (σ i))*x+b (σ (σ i))*y)*unit
    rw [idn,idn,h₁,h₂,h₃]
    linarith
  have test (i k : ι) : a k * edge (a i) (b i) (d i) (v i) 0 +
      b k * edge (a i) (b i) (d i) (v i) 1 ≤ d k := by
    rw [ev]
    change a k * X i + b k * Y i ≤ d k
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (pd i)
    rw [slack]
    exact left i k
  obtain ⟨vertices, ends⟩ := finite_vertices φ d v pos p hull test
  obtain ⟨sep,cover⟩ := ordered_chain φ d u v σ first pos ordered join order
  exact conversion (u := u) (v := v) (β := φ first + bearing (d first) (u first))
    ⟨pos,ordered,join,sep,cover,vertices,ends⟩

end FaceWinter
#print axioms FaceWinter.area_test
#print axioms FaceWinter.primal
