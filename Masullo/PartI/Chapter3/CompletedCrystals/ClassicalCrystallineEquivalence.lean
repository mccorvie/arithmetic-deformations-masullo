module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Ordinary
public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Tensor

/-! # Classical specialization on a framed smooth affine

Complete, Theorem I.3.4.2.1. Compare the two descriptions at q = 1
by evaluation on the actual PD thickenings. We use finite lists to compute
pullback, so the underlying ring maps are the substitutions on generators.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame classicalBundles)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.UncompletedCrystalline
open scoped Simplicial TensorProduct NewtonTensor
local notation "Sm" => smoothRings.FullSubcategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "CrisLF(" U ")" => ObjectProperty.FullSubcategory (classicalBundles
  (integralSituation (AlgebraicGeometry.Spec (ObjectProperty.FullSubcategory.obj U))))
local notation "Hat(" U ")" => HatCrys (smoothSpec.obj (op U))

open ClassicalCech MonoidalCategory

section Formal
variable {A B C D E G H I : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* G] [Category* H] [Category* I]

private def pullSquare (a : A ⥤ B) (b : C ≌ D) (c : E ≌ G) (d : H ≌ I)
    (u : B ⥤ D) (v : G ⥤ I) (r : B ⥤ G) (s : D ⥤ I) (w : u ⋙ s ≅ r ⋙ v) :
    (a ⋙ u ⋙ b.inverse) ⋙ (b.functor ⋙ s ⋙ d.inverse) ≅
      (a ⋙ r ⋙ c.inverse) ⋙ (c.functor ⋙ v ⋙ d.inverse) :=
  Functor.isoWhiskerLeft (a ⋙ u) (Functor.isoWhiskerRight b.counitIso (s ⋙ d.inverse)) ≪≫
  Functor.isoWhiskerLeft a (Functor.isoWhiskerRight w d.inverse) ≪≫
  Functor.isoWhiskerLeft (a ⋙ r) (Functor.isoWhiskerRight c.counitIso.symm (v ⋙ d.inverse))

private def changeList (a : A ⥤ B) (b : A ⥤ D) (c : E ≌ G) (d : E ≌ I)
    (u : B ⥤ D) (v : G ⥤ I) (r : B ⥤ G) (s : D ⥤ I) (w : u ⋙ s ≅ r ⋙ v)
    (i : a ⋙ u ≅ b) (j : c.functor ⋙ v ≅ d.functor) :
    a ⋙ r ⋙ c.inverse ≅ b ⋙ s ⋙ d.inverse :=
  Iso.isoCompInverse (H := d) (Functor.isoWhiskerLeft (a ⋙ r ⋙ c.inverse) j.symm ≪≫
    Functor.isoWhiskerLeft (a ⋙ r) (Functor.isoWhiskerRight c.counitIso v) ≪≫
    Functor.isoWhiskerLeft a w.symm ≪≫ Functor.isoWhiskerRight i s)

end Formal

section Pull
variable (F G : Frame) (V : generatingSets F.R.obj) (W : generatingSets G.R.obj)
  (f : F.R ⟶ G.R)

/-- Pullback computed by substitution on the completed list envelopes. -/
def pullCompleted (hf : CarriesLabels f V W) : Hat(F.R) ⥤ Hat(G.R) :=
  evalList F.R V ⋙ bc (underlyingMap (affineSubstitution f V W hf)) ⋙ (hatListEquiv G.R W).inverse

/-- Pullback on the small site computed on the PD presentations.
See `pdSubstitution_spec` for the action at each finite order. -/
def pullClassical (hV : HasCoords F V) (hW : HasCoords G W) (hf : CarriesLabels f V W) :
    CrisLF(F.R) ⥤ CrisLF(G.R) :=
  (classicalListEquiv F V hV).functor ⋙ bc (pdSubstitution f V W hf) ⋙
    (classicalListEquiv G W hW).inverse

/-- Paper: Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1, pp. 92, 98.
Specialization commutes with affine pullback on compatible generating lists. -/
def specializeCrystal_pull (hV : HasCoords F V) (hW : HasCoords G W) (hf : CarriesLabels f V W) :
    pullCompleted F G V W f hf ⋙ specializeCrystal G W hW ≅
      specializeCrystal F V hV ⋙ pullClassical F G V W f hV hW hf :=
  pullSquare (evalList F.R V) (hatListEquiv G.R W) (classicalListEquiv F V hV)
    (classicalListEquiv G W hW) _ _ _ _ (redStrat_affine f V W hf)

/-- The pullback condition on the lists can be met for every affine map,
including the coordinates of the receiving frame. -/
theorem exists_pullList (F G : Frame) (V : generatingSets F.R.obj) (f : F.R ⟶ G.R) :
    ∃ W : generatingSets G.R.obj, HasCoords G W ∧ CarriesLabels f V W := by
  classical
  obtain ⟨L, hL⟩ := exists_targetStage f V
  let W := L.val ∪ Finset.univ.image (fun i => G.coord (MvPolynomial.X i))
  have h : (L.val : Set G.R.obj) ⊆ (W : Set G.R.obj) := Finset.subset_union_left
  exact ⟨⟨W, top_unique (L.property.symm.trans_le (Algebra.adjoin_mono h))⟩,
    fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    fun x hx => h (hL x hx)⟩

end Pull

section Lists
variable (F : Frame) {V W : generatingSets F.R.obj}

/-- On actual classical crystals, changing the list is extension of scalars. -/
def classicalList_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    (classicalListEquiv F V hV).functor ⋙ bc (pdEnlargeMap F.R hVW) ≅
      (classicalListEquiv F W hW).functor :=
  Functor.isoWhiskerLeft (classicalEquiv F.R).functor (FrameChange.compIso
    (classicalFrameMap F V hV) (pdEnlargeMap F.R hVW) (classicalFrameMap F W hW)
    (pdFrameMap_enlarge F hVW hV hW))

/-- The specialization on the site is independent of enlarging the list. -/
def specializeCrystal_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    specializeCrystal F V hV ≅ specializeCrystal F W hW :=
  changeList (evalList F.R V) (evalList F.R W) (classicalListEquiv F V hV)
    (classicalListEquiv F W hW) _ _ _ _ (redStrat_enlargeMap F.R hVW)
    (evalList_bc F.R hVW) (classicalList_enlarge F hVW hV hW)

end Lists

section Tensor
open PowerSeries ModuleCat
variable {F : Frame} (M N : F.Connection)
local notation "cc(" F ")" => constantCoeff (R := (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat))

/-- The tensor constraint on the underlying modules at h = 0. -/
def ordinaryTensor :
    (ordinaryObj M).M ⊗ (ordinaryObj N).M ≅ (ordinaryObj (tensorConnection M N)).M :=
  Functor.Monoidal.μIso (extendScalars cc(F)) M.M N.M

theorem ordinaryTensor_gen (x : M.M) (y : N.M) :
    (ordinaryTensor M N).hom (gen cc(F) x ⊗ₜ[F.R.obj] gen cc(F) y) =
      gen cc(F) (M := (tensorConnection M N).M) (x ⊗ₜ[A(F)] y) :=
  CategoryTheory.congr_fun (Functor.Monoidal.δ_μ (extendScalars cc(F)) M.M N.M)
    (gen cc(F) (M := M.M ⊗ N.M) (x ⊗ₜ[A(F)] y))

/-- Paper: Complete Lemma I.3.4.2.3 and Theorem I.3.4.2.1, pp. 92–95.
The mixed term h xᵢ Dᵢ ⊗ Dᵢ vanishes. The resulting tensor constraint
intertwines the ordinary Leibniz connection on all pure tensors. -/
theorem ordinaryTensor_nabla (i : Fin F.dim) (x : (ordinaryObj M).M) (y : (ordinaryObj N).M) :
    (ordinaryObj (tensorConnection M N)).nabla i ((ordinaryTensor M N).hom (x ⊗ₜ[F.R.obj] y)) =
      (ordinaryTensor M N).hom
        ((ordinaryObj M).nabla i x ⊗ₜ[F.R.obj] y + x ⊗ₜ[F.R.obj] (ordinaryObj N).nabla i y) := by
  have h : Function.Surjective cc(F) := fun r => ⟨C r, constantCoeff_C r⟩
  obtain ⟨v,rfl⟩ := Step.gen_onto h M.M x
  obtain ⟨w,rfl⟩ := Step.gen_onto h N.M y
  erw [ordinaryTensor_gen, ordinaryObj_nabla, tensorConnection_D, tensorD_tmul,
    Step.gen_add, Step.gen_add, Step.gen_smul, map_mul, constantCoeff_X, zero_mul, zero_smul,
    add_zero, ordinaryObj_nabla, ordinaryObj_nabla, map_add, ordinaryTensor_gen, ordinaryTensor_gen]
  rfl

end Tensor

section Comparison
open ClassicalSite

variable (F : Frame) (V : generatingSets F.R.obj)
local notation "site(" U ")" => integralSituation (AlgebraicGeometry.Spec
  (ObjectProperty.FullSubcategory.obj U))

/-- The framed comparison of the tensor of two completed crystals with
the Jackson tensor product. -/
def hatFramedTensor (hV : HasCoords F V) (X Y : Hat(F.R)) :
    (hatFramedEquiv F V hV).functor.obj (X ⊗ Y) ≅
      (hatFramedEquiv F V hV).functor.obj X ⊗ (hatFramedEquiv F V hV).functor.obj Y :=
  (framedListEquiv F V hV).functor.mapIso (evalListTensor F.R V X Y) ≪≫
    (Functor.Monoidal.μIso (framedListEquiv F V hV).functor
      ((evalList F.R V).obj X) ((evalList F.R V).obj Y)).symm

/-- The specialization of the framed tensor with its ordinary operators.
Under `ordinaryTensor` these are given by `ordinaryTensor_nabla`. -/
def specializeConnection_tensor (hV : HasCoords F V) (X Y : Hat(F.R)) :
    (specializeConnection F V hV).obj (X ⊗ Y) ≅
      ordinaryObj (tensorConnection ((hatFramedEquiv F V hV).functor.obj X)
        ((hatFramedEquiv F V hV).functor.obj Y)) :=
  (reduce F).reduce.mapIso (hatFramedTensor F V hV X Y)

private def listTensor (hV : HasCoords F V) (X Y : CrisLF(F.R)) :
    (classicalListEquiv F V hV).functor.obj (bundleTensor site(F.R) X Y) ≅
    (classicalListEquiv F V hV).functor.obj X ⊗ (classicalListEquiv F V hV).functor.obj Y :=
  (bc (classicalFrameMap F V hV)).mapIso (classicalTensor F.R X Y) ≪≫
    FrameChange.bcTensor (classicalFrameMap F V hV) _ _

private def specialTensor (X Y : Hat(F.R)) :
    (evalList F.R V ⋙ redList F.R V).obj (X ⊗ Y) ≅
    (evalList F.R V ⋙ redList F.R V).obj X ⊗ (evalList F.R V ⋙ redList F.R V).obj Y :=
  (redList F.R V).mapIso (evalListTensor F.R V X Y) ≪≫
    FrameChange.bcTensor (listSpecial F V) _ _

private def compareTensor {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory C] (q : A ⥤ B) (r : B ≌ C) (s : A ⥤ C)
    (i : q ⋙ r.functor ≅ s) (X Y : A) (Z : B)
    (j : r.functor.obj Z ≅ r.functor.obj (q.obj X) ⊗ r.functor.obj (q.obj Y))
    (k : s.obj (X ⊗ Y) ≅ s.obj X ⊗ s.obj Y) : q.obj (X ⊗ Y) ≅ Z :=
  r.functor.preimageIso (i.app _ ≪≫ k ≪≫ tensorIso (i.symm.app X) (i.symm.app Y) ≪≫ j.symm)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–97. Specialization takes
the actual completed tensor to the pointwise tensor on the classical site. -/
def specializeCrystal_tensor (hV : HasCoords F V) (X Y : Hat(F.R)) :
    (specializeCrystal F V hV).obj (X ⊗ Y) ≅
      bundleTensor site(F.R) ((specializeCrystal F V hV).obj X)
        ((specializeCrystal F V hV).obj Y) :=
  compareTensor (specializeCrystal F V hV) (classicalListEquiv F V hV)
    (evalList F.R V ⋙ redList F.R V) (specializeCrystal_list F V hV) X Y _
    (listTensor F V hV _ _) (specialTensor F V X Y)

end Comparison

section Square
variable (F : Frame) (V : generatingSets F.R.obj)
local notation "Q(" F "," V "," h "," X ")" => (Functor.obj (specializeConnection F V h) X)
local notation "C(" F "," V "," h "," X ")" =>
  (Functor.obj (specializeCrystal F V h ⋙ classicalConnection F) X)

/-- The module comparison is linear over the original smooth ring. -/
def specializationLinear (hV : HasCoords F V) (X : Hat(F.R)) :
    (Q(F,V,hV,X)).M ≃ₗ[F.R.obj] (C(F,V,hV,X)).M :=
  { specialVertex F V hV X with
    map_smul' := fun r v => by
      refine (specialVertex_smul F V hV X r v).trans ?_
      rw [← ClassicalSite.vertexEquiv_apply]
      rfl }

private def squareAt (hV : HasCoords F V) (X : Hat(F.R)) :
    Q(F,V,hV,X) ≅ C(F,V,hV,X) :=
  let e := specializationLinear F V hV X
  have he (i : Fin F.dim) (v : (Q(F,V,hV,X)).M) :
      e ((Q(F,V,hV,X)).nabla i v) = (C(F,V,hV,X)).nabla i (e v) :=
    specialVertex_nabla F V hV X i v
  { hom := ⟨e.toModuleIso.hom, he⟩
    inv := ⟨e.toModuleIso.inv, fun i x => by
      change e.symm _ = (Q(F,V,hV,X)).nabla i (e.symm x)
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]⟩
    hom_inv_id := Ordinary.Hom.ext e.toModuleIso.hom_inv_id
    inv_hom_id := Ordinary.Hom.ext e.toModuleIso.inv_hom_id }

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Reducing the framed connection
modulo h agrees naturally with differentiating the specialized small-site crystal. -/
def classicalSpecialization (hV : HasCoords F V) :
    (hatFramedEquiv F V hV).functor ⋙ (reduce F).reduce ≅
      specializeCrystal F V hV ⋙ classicalConnection F :=
  NatIso.ofComponents (squareAt F V hV) fun f =>
    Ordinary.Hom.ext (ModuleCat.hom_ext (LinearMap.ext (specialVertex_natural F V hV f)))

/-- Paper: Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1, pp. 92, 98.
The ordinary operators on the pullback are obtained by differentiating
the pullback of the classical crystal. -/
def specializeConnection_pull (G : Frame) (W : generatingSets G.R.obj)
    (f : F.R ⟶ G.R) (hV : HasCoords F V) (hW : HasCoords G W) (hf : CarriesLabels f V W) :
    pullCompleted F G V W f hf ⋙ specializeConnection G W hW ≅
      specializeCrystal F V hV ⋙ pullClassical F G V W f hV hW hf ⋙ classicalConnection G :=
  Functor.isoWhiskerLeft (pullCompleted F G V W f hf) (classicalSpecialization G W hW) ≪≫
    Functor.isoWhiskerRight (specializeCrystal_pull F G V W f hV hW hf) (classicalConnection G)

/-- The tensor comparison in the category of ordinary connections. -/
def classicalSpecialization_tensor (hV : HasCoords F V) (X Y : Hat(F.R)) :
    ordinaryObj (tensorConnection ((hatFramedEquiv F V hV).functor.obj X)
      ((hatFramedEquiv F V hV).functor.obj Y)) ≅
    (classicalConnection F).obj (ClassicalSite.bundleTensor _
      ((specializeCrystal F V hV).obj X) ((specializeCrystal F V hV).obj Y)) :=
  (specializeConnection_tensor F V hV X Y).symm ≪≫
    (classicalSpecialization F V hV).app (X ⊗ Y) ≪≫
    (classicalConnection F).mapIso (specializeCrystal_tensor F V hV X Y)

end Square

end Masullo.Complete.Crystals
