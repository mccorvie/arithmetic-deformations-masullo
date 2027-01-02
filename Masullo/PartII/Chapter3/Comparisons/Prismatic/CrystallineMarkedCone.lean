module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdgesChart
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models

/-!
# Strict cones on complexes of charts
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StrictCone

open CategoryTheory Limits HomologicalComplex DerivedCategory
open Masullo.Foundations.PrismaticSite.SectionModels
open CrystallineTower.Finite SimplexEdges
attribute [local instance] HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section

variable {I : Type*} [Category* I] {A : Type*} [Category* A] [Abelian A] [HasLimitsOfShape I A]
  {Z Z₁ : CochainComplex A ℕ} {X Y : CochainComplex (I ⥤ A) ℕ}
  (s : constant I Z ⟶ X)

local instance constAdditive : (Functor.const I (C := A)).Additive := ⟨by intros; rfl⟩

/-- The map to the ordinary limit of the complexes, formed degreewise. -/
@[expose] def lift : Z ⟶ (mc lim).obj X where
  f n := limit.lift _ ⟨_, s.f n⟩
  comm' n m _ := by
    apply limit.hom_ext
    intro i
    erw [Category.assoc, Category.assoc (Z.d n m), limMap_π, ← Category.assoc,
      limit.lift_π, limit.lift_π]
    exact NatTrans.congr_app (s.comm n m) i

theorem lift_π (n : ℕ) (i : I) :
    (lift s).f n ≫ limit.π (X.X n) i = (s.f n).app i :=
  limit.lift_π ⟨_, s.f n⟩ i

theorem lift_natural (t : constant I Z₁ ⟶ Y) (a : Z ⟶ Z₁) (b : X ⟶ Y)
    (h : s ≫ b = (mc (Functor.const I)).map a ≫ t) :
    lift s ≫ (mc lim).map b = a ≫ lift t := by
  ext n : 1
  apply limit.hom_ext
  intro i
  erw [comp_f, comp_f, Category.assoc, Category.assoc (a.f n), limMap_π, ← Category.assoc,
    lift_π, lift_π]
  exact NatTrans.congr_app (congrArg (fun v => v.f n) h) i

/-- The strict cone in integer degrees, before localization. -/
@[expose] def into : Z.extend emb ⟶ (mz lim).obj (X.extend emb) :=
  extendAfter lim (lift s)

theorem into_π (n : ℕ) (i : I) :
    (into s).f n ≫ lim.map (X.extendXIso emb (i := n) rfl).hom ≫ limit.π (X.X n) i =
      (Z.extendXIso emb (i := n) rfl).hom ≫ (s.f n).app i := by
  rw [into, ← Category.assoc, extendAfter_f, Category.assoc, lift_π]

theorem into_natural (t : constant I Z₁ ⟶ Y) (a : Z ⟶ Z₁) (b : X ⟶ Y)
    (h : s ≫ b = (mc (Functor.const I)).map a ≫ t) :
    into s ≫ (mz lim).map (extendMap b emb) = extendMap a emb ≫ into t := by
  rw [into, into, extendAfter, extendAfter, extend_exchange, extend_exchange,
    ← cancel_mono (mapHomologicalComplexExtendIso lim Y emb).inv]
  erw [Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← extendMap_comp, ← extendMap_comp, lift_natural s t a b h]

end

universe u
section
attribute [local instance] openLimits
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  {Z : CochainComplex (ModuleCat.{u} R) ℕ} {X : CochainComplex (I ⥤ ModuleCat.{u} R) ℕ}
  (s : constant I Z ⟶ X)

/-- Raising the whole cone before taking limits agrees with raising the strict
map to the limit and using preservation of limits. -/
theorem into_raised :
    into (Z := (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj Z)
      ((mc ((Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))).map s) ≫
        (mz lim).map (mapHomologicalComplexExtendIso
          (((Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))) X emb).hom =
      (mapHomologicalComplexExtendIso (ModuleCat.uliftFunctor.{u+1,u} R) Z emb).hom ≫
        (mz (ModuleCat.uliftFunctor.{u+1,u} R)).map (into s) ≫
        (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := I) (ModuleCat.uliftFunctor.{u+1,u} R))
          (.up ℤ)).hom.app (X.extend emb) := by
  let U := ModuleCat.uliftFunctor.{u+1,u} R
  let W := (Functor.whiskeringRight I _ _).obj U
  apply Masullo.Foundations.PrismaticSite.SectionModels.ext_nat
  intro n
  apply (cancel_mono (lim.map ((W).map (X.extendXIso emb (i := n) rfl).hom))).mp
  apply limit.hom_ext
  intro i
  let Y := (mc W).obj X
  let Z₁ := (mc U).obj Z
  let t : constant I Z₁ ⟶ Y := (mc W).map s
  let g := (X.extendXIso emb (i := n) rfl).hom
  let P := preservesLimitNatIso (J := I) U
  change (((into t).f n ≫ lim.map ((mapHomologicalComplexExtendIso (W) X emb).hom.f n)) ≫
      lim.map ((W).map g)) ≫ limit.π ((W).obj (X.X n)) i =
    (((mapHomologicalComplexExtendIso U Z emb).hom.f n ≫ U.map ((into s).f n) ≫
      P.hom.app _) ≫ lim.map ((W).map g)) ≫ limit.π _ i
  have h : (mapHomologicalComplexExtendIso (W) X emb).hom.f n ≫ (W).map g =
      (Y.extendXIso emb (i := n) rfl).hom := by
    erw [mapHomologicalComplexExtendIso_hom_f _ _ _ (i := n) rfl, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, W.map_id, Category.comp_id]
  have hh : P.hom.app _ ≫ lim.map ((W).map g) = U.map (lim.map g) ≫ P.hom.app _ :=
    (P.hom.naturality g).symm
  erw [Category.assoc (into t |>.f _), ← lim.map_comp, h, Category.assoc, into_π,
    Category.assoc _ _ (lim.map _), Category.assoc _ _ (lim.map _), hh]
  simp only [Category.assoc]
  erw [preservesLimitIso_hom_π, ← U.map_comp, ← U.map_comp, into_π,
    mapHomologicalComplexExtendIso_hom_f _ _ _ (i := n) rfl, Category.assoc,
    ← U.map_comp, Iso.inv_hom_id_assoc]
  rfl

end

end Masullo.ADIV.PrimeComparison.MarkedDescent.StrictCone
