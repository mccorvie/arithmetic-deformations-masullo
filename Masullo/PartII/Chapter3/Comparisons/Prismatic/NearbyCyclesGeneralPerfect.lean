module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTestRows

/-!
# Descent of the left leg to the perfected Čech presentation
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent Coherent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
variable (x : target P R ⟶ X) (o : P.obj.prism.Orientation)

    (K : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒰" => Reflection.unit o.ideal_eq K
local notation "𝒢" => Coherent.coefficients p R o.gen
local notation "φ" => Coherent.operation p R o.gen
local notation "α" => Functor.whiskerLeft (Coherent.chart K) (φ)
local notation "β" => Reflection.action o.ideal_eq K
local notation "N" => Coherent.chart K ⋙ Marked.pointed P R
local notation "M" => Reflection.perfected o.ideal_eq K ⋙ Marked.pointed P R
local notation "a" => Functor.whiskerRight (𝒰) (Marked.pointed P R)
local notation "C" => ArtinSchreier.cochains

variable [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]

/-- The specified perfection arrow of Čech diagrams induces a quasi-isomorphism
on the reduced Frobenius fibres of the Laurent structure sheaf. -/
theorem move_quasi (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    QuasiIso (moveFibre V (a) r) := by
  let m := p.val ^ r.val
  let f := Functor.whiskerRight (𝒰) (𝒢)
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  have k : (C).map (α) ≫ (C).map f = (C).map f ≫ (C).map (β) :=
    ((C).map_comp _ _).symm.trans
      ((congrArg (C).map (unit_comm o K)).trans ((C).map_comp _ _))
  have h := quasi_fixed (α) (β) f (unit_comm o K) m (invert_unit o K hp r.val) k
  have h₁ := quasiIso_mappedFibre L _ (compare_frob x o (Coherent.chart K)) m
    (compare_reduce x o (Coherent.chart K) r.val)
  have h₂ := quasiIso_mappedFibre L _ (compare_frob x o (Reflection.perfected o.ideal_eq K)) m
    (compare_reduce x o (Reflection.perfected o.ideal_eq K) r.val)
  have e := mappedFibre_square L _ (compare_frob x o (Coherent.chart K))
    _ (compare_frob x o (Reflection.perfected o.ideal_eq K)) ((C).map f)
    (one_sub_square _ k) _ (move_square V (a)) (compare_change x o (𝒰)) m
  exact (quasiIso_iff_comp_left (hφ := h₁) _ _).mp
    ((congrArg (fun g => QuasiIso g) e).mp (quasiIso_comp (hφ := h) (hφ' := h₂)))

/-- The actual left leg is invertible on the perfected presentation. -/
theorem left_quasi (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    QuasiIso (chartLeft P X V (M) r) :=
  (chartLeft_iff V (a) hp r (move_quasi x o K hp r)).mp
    (quasiIso_chartLeft P X V hp (siteNerve_isNerve x K) r)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
