module

public import WinterStability.FixedDefs
public import WinterStability.FaceRays

@[expose] public section

noncomputable section
open WinterLaw
namespace AutoWinter

def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

end AutoWinter
