module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Dense
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ResidueLift
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange

/-!
# The adic spectrum is unchanged by completing integral elements
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open Topology

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {P : Huber.Pair R} {Q : Huber.Pair U}
    (p : ℕ)
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

/-- The map on adic spectra is a homeomorphism. The range is proved
using arbitrary completed residue pairs, the topology by approximation
of rational neighbourhoods along the dense generic map. -/
theorem spa_homeomorph (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (e : Cₚ(P.plus) ≃+* Q.plus)
    (j : P.Hom Q) (hj : onPlus j = e.toRingHom.comp (algebraMap P.plus _))
    (hb : IsBounded (Q.plus : Set U)) : IsHomeomorph j.spaComap :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(j.isInducing_spaComap_of_denseRange (dense_generic p hp hu e j hj hb)).isEmbedding,
      spa_surjective p hp hu e j hj⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
