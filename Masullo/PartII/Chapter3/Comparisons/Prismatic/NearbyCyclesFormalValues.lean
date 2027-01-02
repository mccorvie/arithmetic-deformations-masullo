module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Charts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Exact

/-!
# Evaluation of the cohomology presheaf

Complete II.3.8.4.1, p. 211. Identify the cohomology of the actual
presheaf of fixed points with the presheaf of cohomology of its values.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) (n : ℤ)

/-- Compare the cohomology of the image complex with the image of cohomology. -/
@[expose] def valueCohomologyIso :
    (homologyFunctor D n).obj (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≅
      F.obj ((homologyFunctor C n).obj (Q.obj K)) :=
  (homologyFunctor D n).mapIso (F.mapDerivedCategoryFactors.app K).symm ≪≫
    (F.mapDerivedCategoryHomologyIso n).app (Q.obj K)

variable {F} in
theorem valueCohomology_transformation {G : C ⥤ D} [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) :
    (homologyFunctor D n).map (Q.map ((τ.mapHomologicalComplex (.up ℤ)).app K)) ≫
        (valueCohomologyIso G K n).hom =
      (valueCohomologyIso F K n).hom ≫ τ.app ((homologyFunctor C n).obj (Q.obj K)) := by
  have h := HodgeTateChart.exactHomology_transformation τ n (Q.obj K)
  rw [NatTrans.mapDerivedCategory_app_Q_obj, Functor.map_comp, Functor.map_comp,
    assoc, assoc] at h
  simp only [valueCohomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Iso.app_hom, assoc]
  rw [← h, ← (homologyFunctor D n).map_comp_assoc (F.mapDerivedCategoryFactors.inv.app K), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, id_comp]

end Exact

variable {p : Nat.Primes} [Fact p.val.Prime] (P : BP.{u} p.val) (X : PadicFormalTarget P)

/-- Cohomology of fixed points evaluated on all formal models, with restrictions. -/
@[expose] def presheafValuesCohomology (r : ℕ+) (n : ℤ) :
    presheafValues P X r ⋙ homologyFunctor _ n ≅
      (homologyFunctor _ n).obj (Q.obj (fixedPresheaf P X r)) :=
  NatIso.ofComponents (fun V =>
    valueCohomologyIso ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj V)
      (fixedPresheaf P X r) n) (fun f =>
    valueCohomology_transformation (fixedPresheaf P X r) n
      ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).map f))

end Masullo.Foundations.PrismaticSite.NearbyAssembly
