module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDensity_Restriction

/-!
# Detecting connectivity on a dense family

Paper: Complete Proposition II.3.8.3.2, p. 210. An arbitrary presheaf vanishing on the family need not vanish everywhere. Its sheafification does vanish, which is sufficient for cohomology sheaves.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard
open Opposite TauCeti Masullo.Foundations.PrismaticSite.HodgeTate

universe u

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  (S : Type u) [CommRing S]

theorem sheafification_zero_on_dense {B D A : Type*} [Category* B] [Category* D]
    [Category* A] [Abelian A] {J : GrothendieckTopology D}
    [HasSheafify J A] (F : B ⥤ D) [F.IsCoverDense J] [F.IsLocallyFull J]
    (L : Dᵒᵖ ⥤ A) (hL : ∀ U, IsZero (L.obj (op (F.obj U)))) :
    IsZero ((presheafToSheaf J A).obj L) := by
  let T := (presheafToSheaf J A).obj L
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction J A).homEquiv L T).injective
  apply (F.whiskerLeft_obj_map_bijective_of_isCoverDense (K := J) L T.obj T.property).injective
  apply NatTrans.ext
  funext U
  exact (hL U.unop).eq_of_src _ _

theorem connective_on_dense {B : Type*} [Category* B]
    (F : B ⥤ FormalEt X) [F.IsCoverDense (JEt X)] [F.IsLocallyFull (JEt X)]
    (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S)))
    (hK : ∀ U, ((chartSections X S (F.obj U)).obj K).IsGE 0) : K.IsGE 0 := by
  apply (isGE_iff _ _).mpr
  intro n hn
  let V := (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj K
  let L := (homologyFunctor _ n).obj V
  have hz : ∀ U, IsZero (L.obj (op (F.obj U))) := by
    intro U
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).obj (op (F.obj U))
    exact ((isGE_iff _ _).mp (hK U) n hn).of_iso
      ((E.mapDerivedCategoryHomologyIso n).app V).symm
  exact (sheafification_zero_on_dense (J := JEt X) F L hz).of_iso
    ((reflectHomology (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S)) n).app K).symm

end Masullo.ADIV.PrimeComparison.HodgeTateChart
