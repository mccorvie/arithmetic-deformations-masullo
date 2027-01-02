module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Row
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Strings

/-!
# The coefficient map is the transpose of the class map
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open MonoidalClosed Holim.OrdinalResolution
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra CoherentNormalization
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {B : Type} [CommRing B] (H : Ideal B) {I : Type} [SmallCategory I]
  (D : I ⥤ CommAlgCat.{0} B)
local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "F" => cartierFibre H
local notation "E" => (ModuleCat.extendScalars q : (ModuleCat B : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "U" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "Z" => strings D
local notation "W" => strings (D ⋙ F)
local notation "reg" => Fibre.Regular H (D ⋙ forgetMod B)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "K" => Functor.obj (cochains B) (Z)
local notation "L" => Functor.obj (cochains S) (W)
local notation "cls" => classCochains H D
local notation "a" h:max => Iso.hom (linear H D h)
local notation "coeff" h:max => NatTrans.app (Iso.hom (reindexIso (q) (Z) (W) (linear H D h))) indexCone.pt

theorem linear_adj (h : reg) (n : ℕ) :
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (q)).homEquiv ((K).X n) ((L).X n)
      ((a h).app ⦋n⦌) = (cls).f n := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => linear_unit H D h ⦋n⦌ x

theorem ordinary_terms (h : reg) (n : ℕ) :
    (E).map ((K).extendXIso emb (i := n) rfl).inv ≫ (ordinary H D).f ((emb).f n) =
      (a h).app ⦋n⦌ ≫ ((L).extendXIso emb (i := n) rfl).inv := by
  let A := ModuleCat.extendRestrictScalarsAdj.{0,0,0} (q)
  apply (A.homEquiv ((K).X n) (((L).extend emb).X ((emb).f n))).injective
  erw [A.homEquiv_naturality_left, ordinary_unit H D, A.homEquiv_naturality_right ((a h).app ⦋n⦌),
    ← classCochains_roos, extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl,
    Iso.inv_hom_id_assoc, linear_adj H D h n]
  rfl

theorem identity_terms (Y : SimplexCategory ⥤ CommAlgCat.{0} B)
    (V : SimplexCategory ⥤ CommAlgCat.{0} S) (e : Y ⋙ U B ⋙ E ≅ V ⋙ U S) (n : ℕ) :
    (E).map (((cochains B).obj Y).extendXIso emb (i := n) rfl).inv ≫
        ((reindexIso (q) Y V e).hom.app indexCone.pt).f ((emb).f n) =
      e.hom.app ⦋n⦌ ≫ (((cochains S).obj V).extendXIso emb (i := n) rfl).inv := by
  have g := terms_f (E) («S» := Y ⋙ U B) (T := V ⋙ U S) e.hom (n := n) rfl
  exact g

/-- Paper: Complete II.3.8.2.1, p. 208. On the identity reindexing the linear
map in the comparison is exactly the transpose of the string class map. -/
theorem coefficient_ordinary (h : reg) :
    (coeff h) = ordinary H D := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n,rfl⟩ := hi
    apply (cancel_epi ((E).map ((K).extendXIso emb (i := n) rfl).inv)).mp
    refine Eq.trans ?_ (ordinary_terms H D h n).symm
    exact identity_terms H (Z) (W) (linear H D h) n
  exact ((L).isZero_extend_X emb i fun n h' => hi ⟨n,h'⟩).eq_of_tgt _ _

end Masullo.ADIV.PrimeComparison.CrystallineExtended
