module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonModels
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_FibreReduction

/-!
# Natural reduction of raised derived rows

Complete, Theorem II.3.8.2.1, p. 208. On regular diagrams the Roos complex
already computes ordinary and derived reduction. Compare the two universes
on that complex, then pass through the algebraic Cartier fibre.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory DerivedCategory Masullo.Roos HomologicalComplex
open CochainComplex.DerivedExtensionScalars
open DerivedCriterion Masullo.PartII.Chapter2
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
attribute [local instance] HasDerivedCategory.standard DerivedCriterion.extend_additive

universe u
variable {I : Type u} [SmallCategory I] {A : Type u} [CommRing A] (H : Ideal A)

local notation "q₀" => Ideal.Quotient.mk H
local notation "S" => A ⧸ H
local notation "E" => ModuleCat.extendScalars q₀
local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "C" V:arg => HomologicalComplex.extend (Functor.obj complexFunctor V) emb

/-- The regularity assumption used by `fibreReduction`, on the underlying modules. -/
@[expose] def Regular (V : I ⥤ ModuleCat.{u} A) : Prop :=
  H = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ H = Ideal.span {c} ∧ ∀ i, IsSMulRegular (V.obj i) c

section Comparison
variable (V : I ⥤ ModuleCat.{u} A)

private theorem principal (h : Regular H V) : ∃ d : A, H = Ideal.span {d} := by
  rcases h with hb | ⟨d, _, hd, _⟩
  · exact ⟨0, hb.trans Ideal.span_singleton_zero.symm⟩
  · exact ⟨d, hd⟩

private def small (h : Regular H V) :
    (derivedBaseChange q₀).obj (derivedRow V) ≅
      Q.obj ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj (C V)) :=
  have hi := comparison_regular.{u,0} H (C V) (h.imp_right (by
    rintro ⟨d, hd, he, hr⟩
    exact ⟨d, hd, he, cochains_regular V d hr⟩))
  (derivedBaseChange q₀).mapIso (roosIso V) ≪≫
    @asIso _ _ _ _ ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app (C V)) hi

private theorem small_natural {V W : I ⥤ ModuleCat.{u} A}
    (h : Regular H V) (k : Regular H W) (f : V ⟶ W) :
    (derivedBaseChange q₀).map ((row I A).map f) ≫ (small H W k).hom =
      (small H V h).hom ≫ Q.map ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).map
        (extendMap (complexFunctor.map f) emb)) := by
  have s := (derivedBaseChange q₀).map_commSq (CommSq.mk (roosIso_natural f))
  have t := CommSq.mk ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.naturality
    (extendMap (complexFunctor.map f) emb))
  exact (s.vert_comp t).w

/-- The derived base change of a row, computed by termwise reduction. -/
def rowReductionIso (h : Regular H V) :
    (derivedBaseChange q₀).obj (derivedRow V) ≅ derivedRow (V ⋙ E) :=
  small H V h ≪≫ Q.mapIso (ordinary H V (principal H V h)) ≪≫ (roosIso (V ⋙ E)).symm

/-- The change square for ordinary reduction of a derived row. -/
theorem rowReductionIso_natural {V W : I ⥤ ModuleCat.{u} A}
    (h : Regular H V) (k : Regular H W) (f : V ⟶ W) :
    (derivedBaseChange q₀).map ((row I A).map f) ≫ (rowReductionIso H W k).hom =
      (rowReductionIso H V h).hom ≫ (row I S).map (Functor.whiskerRight f (E)) := by
  have s := CommSq.mk (small_natural H h k f)
  have t := Q.map_commSq (CommSq.mk (ordinary_natural H (principal H V h) f))
  have r := CommSq.mk (roosIso_natural (Functor.whiskerRight f (E)))
  exact (s.vert_comp (t.vert_comp r.vert_inv)).w

/-- Tensor products with the quotient commute with raising the universe of modules. -/
private def tensorLift (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (bc q₀).obj ((mc (ModuleCat.uliftFunctor.{u+1,u} A)).obj K) ≅
      (mc (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H))).obj
        ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj K) := by
  let e (M : ModuleCat.{u} A) :
      (ModuleCat.extendScalars.{u,u,u+1} q₀).obj ((ModuleCat.uliftFunctor.{u+1,u} A).obj M) ≅
        (ModuleCat.uliftFunctor.{u+1,u} (A ⧸ H)).obj
          ((ModuleCat.extendScalars.{u,u,u} q₀).obj M) :=
    LinearEquiv.toModuleIso
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (A ⧸ H) (A ⧸ H))
        (ULift.moduleEquiv (R := A) (M := M))).trans
        (ULift.moduleEquiv (R := A ⧸ H) (M := TensorProduct A (A ⧸ H) M)).symm)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e (K.X i)) ?_
  intro i j _
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

private theorem tensorLift_natural {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    (bc q₀).map ((mc (ModuleCat.uliftFunctor.{u+1,u} A)).map f) ≫ (tensorLift H L).hom =
      (tensorLift H K).hom ≫ (mc (ModuleCat.uliftFunctor.{u+1,u} S)).map
        ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

private def raised (h : Regular H V) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj
      ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj (derivedRow V)) ≅
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
      (Q.obj ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj (C V))) := by
  let F := totalDerivedExtensionScalars.{u,u,u+1} q₀
  let P := ModuleCat.uliftFunctor.{u+1,u} A
  let T := ModuleCat.uliftFunctor.{u+1,u} S
  have hi := comparison_regular.{u,u+1} H ((mc P).obj (C V)) (h.imp_right (by
    rintro ⟨d, hd, he, hr⟩
    refine ⟨d, hd, he, fun n => ?_⟩
    exact (ULift.moduleEquiv (R := A) (M := (C V).X n)).isSMulRegular_congr d |>.mpr
      (cochains_regular V d hr n)))
  exact F.functor.mapIso (P.mapDerivedCategory.mapIso (roosIso V) ≪≫
      P.mapDerivedCategoryFactors.app (C V)) ≪≫
    asIso (F.comparison.app ((mc P).obj (C V))) ≪≫ Q.mapIso (tensorLift H (C V)) ≪≫
    (T.mapDerivedCategoryFactors.app ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj (C V))).symm

private theorem raised_natural {V W : I ⥤ ModuleCat.{u} A}
    (h : Regular H V) (k : Regular H W) (f : V ⟶ W) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.map
        ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.map ((row I A).map f)) ≫
      (raised H W k).hom =
      (raised H V h).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
        (Q.map ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).map
          (extendMap (complexFunctor.map f) emb))) := by
  let F := totalDerivedExtensionScalars.{u,u,u+1} q₀
  let P := ModuleCat.uliftFunctor.{u+1,u} A
  let T := ModuleCat.uliftFunctor.{u+1,u} S
  let g := extendMap (complexFunctor.map f) emb
  have a := P.mapDerivedCategory.map_commSq (CommSq.mk (roosIso_natural f))
  have b := CommSq.mk (P.mapDerivedCategoryFactors.hom.naturality g)
  have c := CommSq.mk (F.comparison.naturality ((mc P).map g))
  have d := Q.map_commSq (CommSq.mk (tensorLift_natural H g))
  have e := CommSq.mk (T.mapDerivedCategoryFactors.inv.naturality
    ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).map g))
  exact ((F.functor.map_commSq (a.vert_comp b)).vert_comp
    (c.vert_comp (d.vert_comp e))).w

/-- The lift comparison on a regular row. Compare both derived extensions
with the tensor product of the same cochains, using the tensor lift in between. -/
def reduceLiftIso (h : Regular H V) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj
      ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj (derivedRow V)) ≅
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
      ((derivedBaseChange q₀).obj (derivedRow V)) :=
  raised H V h ≪≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso (small H V h).symm

/-- The reduction comparison commutes with change of diagram before lifting. -/
theorem reduceLiftIso_natural {V W : I ⥤ ModuleCat.{u} A}
    (h : Regular H V) (k : Regular H W) (f : V ⟶ W) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.map
        ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.map ((row I A).map f)) ≫
      (reduceLiftIso H W k).hom =
      (reduceLiftIso H V h).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
        ((derivedBaseChange q₀).map ((row I A).map f)) := by
  have a := CommSq.mk (raised_natural H h k f)
  have b := CommSq.mk (small_natural H h k f)
  exact (a.vert_comp ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map_commSq
    b.vert_inv)).w

end Comparison

section Algebras
variable (L : I ⥤ CommAlgCat.{u} A)
local notation "T" => cartierFibre H ⋙ forgetMod S

private def toFibre (h : Regular H (L ⋙ forgetMod A)) :
    (derivedBaseChange q₀).obj (derivedRow (L ⋙ forgetMod A)) ≅ derivedRow (L ⋙ T) :=
  rowReductionIso H _ h ≪≫ (row I S).mapIso (Functor.isoWhiskerLeft L (baseFibreIso H)).symm

private theorem toFibre_natural {L P : I ⥤ CommAlgCat.{u} A}
    (h : Regular H (L ⋙ forgetMod A)) (k : Regular H (P ⋙ forgetMod A)) (a : L ⟶ P) :
    (derivedBaseChange q₀).map ((row I A).map (Functor.whiskerRight a (forgetMod A))) ≫
      (toFibre H P k).hom =
    (toFibre H L h).hom ≫ (row I S).map (Functor.whiskerRight a (T)) := by
  have b : CommSq (Functor.whiskerRight (Functor.whiskerRight a (forgetMod A)) (E))
      (Functor.isoWhiskerLeft L (baseFibreIso H)).inv
      (Functor.isoWhiskerLeft P (baseFibreIso H)).inv (Functor.whiskerRight a (T)) :=
    ⟨NatTrans.ext (funext fun i => (baseFibreIso H).inv.naturality (a.app i))⟩
  exact ((CommSq.mk (rowReductionIso_natural H h k (Functor.whiskerRight a (forgetMod A)))).vert_comp
    ((row I S).map_commSq b)).w

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Derived reduction of the
raised row by lifting the small reduction and identifying the Cartier fibre. -/
def fibreReductionIso (h : Regular H (L ⋙ forgetMod A)) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.obj
        ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.obj
          (derivedRow (L ⋙ forgetMod A))) ≅
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj (derivedRow (L ⋙ T)) :=
  reduceLiftIso H _ h ≪≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso
    (toFibre H L h)

/-- The fibre comparison commutes with every map between regular diagrams. -/
theorem fibreReductionIso_natural {L P : I ⥤ CommAlgCat.{u} A}
    (h : Regular H (L ⋙ forgetMod A)) (k : Regular H (P ⋙ forgetMod A)) (a : L ⟶ P) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.map
      ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.map
        ((row I A).map (Functor.whiskerRight a (forgetMod A)))) ≫ (fibreReductionIso H P k).hom =
    (fibreReductionIso H L h).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
      ((row I S).map (Functor.whiskerRight a (T))) := by
  have s := CommSq.mk (reduceLiftIso_natural H h k (Functor.whiskerRight a (forgetMod A)))
  have t := CommSq.mk (toFibre_natural H h k a)
  exact (s.vert_comp ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map_commSq t)).w

/-- Change of the algebra diagram by an isomorphism, with both vertical
arrows obtained by applying the derived row functor to that isomorphism. -/
theorem fibreReductionIso_change {L P : I ⥤ CommAlgCat.{u} A}
    (h : Regular H (L ⋙ forgetMod A)) (k : Regular H (P ⋙ forgetMod A)) (e : L ≅ P) :
    (totalDerivedExtensionScalars.{u,u,u+1} q₀).functor.map
      ((ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory.map
        ((row I A).mapIso (Functor.isoWhiskerRight e (forgetMod A))).hom) ≫
      (fibreReductionIso H P k).hom =
    (fibreReductionIso H L h).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
      ((row I S).mapIso (Functor.isoWhiskerRight e (T))).hom :=
  fibreReductionIso_natural H h k e.hom

local notation "V" => L ⋙ forgetMod A

/-- Computation before cancelling the small comparison. -/
theorem fibreReductionIso_hom (h : Regular H (V)) (hp : ∃ d : A, H = Ideal.span {d}) :
    let F := (totalDerivedExtensionScalars.{u,u,u+1} q₀)
    let P := ModuleCat.uliftFunctor.{u+1,u} A
    let U := ModuleCat.uliftFunctor.{u+1,u} (S)
    have hi := comparison_regular.{u,0} H (C (V)) (h.imp_right (by
      rintro ⟨d, hd, he, hr⟩
      exact ⟨d, hd, he, cochains_regular (V) d hr⟩))
    let s := (derivedBaseChange q₀).mapIso (roosIso (V)) ≪≫
      @asIso _ _ _ _ ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app (C (V))) hi
    let e (M : ModuleCat.{u} A) :
        (ModuleCat.extendScalars.{u,u,u+1} q₀).obj (P.obj M) ≅
          U.obj ((ModuleCat.extendScalars.{u,u,u} q₀).obj M) :=
      LinearEquiv.toModuleIso
        ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (S) (S))
          (ULift.moduleEquiv (R := A) (M := M))).trans
          (ULift.moduleEquiv (R := (S)) (M := TensorProduct A (S) M)).symm)
    let t : (mc (ModuleCat.extendScalars.{u,u,u+1} q₀)).obj ((mc P).obj (C (V))) ≅
        (mc U).obj ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj (C (V))) :=
      HomologicalComplex.Hom.isoOfComponents (fun i => e ((C (V)).X i))
        (fun _ _ _ => ModuleCat.ExtendScalars.hom_ext fun _ => rfl)
    let b := (Functor.isoWhiskerLeft L (baseFibreIso H)).inv
    (fibreReductionIso H L h).hom =
      ((F.functor.map (P.mapDerivedCategory.map (roosIso (V)).hom ≫
        P.mapDerivedCategoryFactors.hom.app (C (V))) ≫
        F.comparison.app ((mc P).obj (C (V))) ≫ Q.map t.hom ≫
        U.mapDerivedCategoryFactors.inv.app ((mc (ModuleCat.extendScalars.{u,u,u} q₀)).obj (C (V)))) ≫
        U.mapDerivedCategory.map s.inv) ≫
        U.mapDerivedCategory.map ((s.hom ≫
          Q.map (ordinary H (V) hp).hom ≫
          (roosIso ((V) ⋙ E)).inv) ≫ (row I (S)).map b) := by
  rfl

end Algebras
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
