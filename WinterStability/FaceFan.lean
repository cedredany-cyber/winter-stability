module

public import WinterStability.FaceGeometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

noncomputable section
namespace FaceWinter
open Real
set_option maxHeartbeats 1500000

def base (h a b d : ℝ) : Space := !₂[h/d*a,h/d*b,0]
def apex (h : ℝ) : Space := !₂[0,0,h]

lemma base_dir {d : ℝ} (hd : 0 < d) (h a b : ℝ) :
    base h a b d - apex h = (h/d) • ray a b d := by
  ext i
  fin_cases i <;> simp [base,apex,ray,hd.ne']

theorem at_apex {a b d c f e v u h : ℝ} (hab : a^2+b^2=1) (hcf : c^2+f^2=1)
    (hd : 0 < d) (he : 0 < e)
    (hit : edge a b d v = edge c f e u)
    (hord : u/e ≤ v/d) (hh : 0 < h) :
    EuclideanGeometry.angle (base h a b d) (apex h) (base h c f e) =
      tilt d v - tilt e u := by
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub,vsub_eq_sub,base_dir hd,base_dir he,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hh hd),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hh he)]
  exact face_angle hab hcf hd he hit hord

theorem fan_formula {ι : Type} [Fintype ι] (a b d u v : ι → ℝ) (σ : Equiv.Perm ι)
    (unit : ∀ i, (a i)^2+(b i)^2=1)
    (pos : ∀ i, 0<d i)
    (join : ∀ i, edge (a i) (b i) (d i) (v i)=edge (a (σ i)) (b (σ i)) (d (σ i)) (u (σ i)))
    (turn : ∀ i, u (σ i)/d (σ i) ≤ v i/d i)
    (full : ∑ i, (bearing (d i) (v i) - bearing (d i) (u i)) = 2*Real.pi)
    {h : ℝ} (hh : 0<h) :
    (∑ i, ∫ y in u i..v i, d i / (Real.sqrt (1 + ((d i)^2+y^2)) *
                                      (1 + Real.sqrt (1 + ((d i)^2+y^2))))) =
    2*Real.pi - ∑ i, EuclideanGeometry.angle
      (base h (a i) (b i) (d i)) (apex h) (base h (a (σ i)) (b (σ i)) (d (σ i))) := by
  have aux (i : ι) := at_apex (unit i) (unit (σ i)) (pos i) (pos (σ i))
    (join i) (turn i) hh
  have hi (i : ι) := sector_integral (pos i) (u i) (v i)
  have he := Equiv.sum_comp σ (fun i => tilt (d i) (u i))
  simp_rw [hi,aux]
  rw [Finset.sum_sub_distrib, full, Finset.sum_sub_distrib, Finset.sum_sub_distrib, he]

end FaceWinter
#print axioms FaceWinter.at_apex
#print axioms FaceWinter.fan_formula
