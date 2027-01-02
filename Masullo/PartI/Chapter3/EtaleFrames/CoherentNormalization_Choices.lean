module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Arrows
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Flat
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Realization

/-!
# Restriction of operator choices to the singleton fibre
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## Singleton restriction of the augmentation diagram -/

section Choices

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar OperatorDescent OperatorTuples Series OperatorSingleton
open CategoryOfOperators
open scoped CategoryTheory.Prod MonObj
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] CochainComplex.braidedCategory resolutionFlatBraided
variable {J : Type 1} [Category.{0} J]
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "B₁" => nerve (FinPointed : Type 1)
local notation "inc" T:max => Functor.mapCommMon (ObjectProperty.ι (flatCochains T))
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "incl" T:max => ObjectProperty.ι (flatCochains T)
local notation "pick" C:max => diagonal C (one) ⋙ CategoryOfOperators.ι C (one)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))
local notation "chc" T:max => Series.Choice (OperatorTuples.flat T) (weak T)
local notation "fromF" T:max => goodSource (OperatorTuples.flat T) (weak T) ⋙ toFlatOp T
local notation "toF" T:max => Series.projection (OperatorTuples.flat T) (weak T)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

/-- The nerve for a functor from a category with smaller hom types. -/
@[expose] def raiseN {D : Type 1} [SmallCategory D] (F : J ⥤ D) : nerve J ⟶ nerve D where
  app _ := ↾fun x => x ⋙ F
  naturality _ _ _ := rfl

/-- Restrict an operator diagram to the unique input at arity one. -/
@[expose] def first (J : Type 1) [Category.{0} J] : J ⥤ FinPointed.{1} × J where
  obj j := (one,j)
  map f := (𝟙 _, f)
  map_comp f g := CategoryTheory.Prod.hom_ext (Category.id_comp _).symm rfl

theorem first_nerve :
    lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J)) ≫ AlgebraScalar.flip =
      raiseN (first J) := by
  ext n x
  rfl

section Strict
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

theorem single_multiply (A : CommMon C) {I : Type} {j : I} {l : List I} (e : l = [j]) :
    strictFibreProduct A l =
      (listTensorPermIso (fun _ => A.X) (.of_eq e)).hom ≫ (ρ_ A.X).hom := by
  subst l
  rw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp, strictFibreProduct_cons,
    strictFibreProduct_nil, MonObj.mul_one]

theorem single_operator {A D : CommMon C} (f : A ⟶ D) :
    (strictOperator C).map (X := (one, A)) (Y := (one, D)) (𝟙 _, f) =
      (pick C).map f.hom.hom := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp, ι_map_app]
  change strictFibreProduct A (FinPointed.Hom.fiber (𝟙 (one)) j) ≫ f.hom.hom = _
  erw [single_multiply A (FinPointed.fiber_id j), Category.assoc]
  rfl

@[expose] def forgetMon (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] :
    CommMon C ⥤ C where
  obj A := A.X
  map f := f.hom.hom

theorem first_family (F : J ⥤ CommMon C) :
    first J ⋙ AlgebraScalar.family F = (F ⋙ forgetMon C) ⋙ pick C := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact single_operator (F.map f)

end Strict

variable (S : Type) [CommRing S]

theorem include_pick :
    raiseN (pick (Flat S)) = includeSingleton S := by
  have h : nerveMap (diagonal (Flat S) (one)) ≫ (nerveFiberIso (Flat S) (one)).hom =
      (nerveFiberOneIso (Flat S)).inv := by
    rw [← cancel_mono (nerveFiberOneIso (Flat S)).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  rw [includeSingleton, ← h]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact (nerveFiberIso_hom_app_coe (Flat S) (one) n (x ⋙ diagonal (Flat S) (one))).symm

/-- Apply the chosen K-flat replacement to all complexes at arity one. -/
@[expose] def chooseFlat : Ch S ⥤ chc S where
  obj X := {
    source := (pick (Ch S)).obj ((flatReplacement S).obj X).obj
    target := (pick (Ch S)).obj X
    arrow := (pick (Ch S)).map ((flatAugmentation S).app X)
    good := fun _ => ((flatReplacement S).obj X).property
    weak := IsWeak.tuple _ (fun _ => flatAugmentation_quasiIso S _) }
  map f := ⟨(pick (Ch S)).map ((flatReplacement S).map f).hom, (pick (Ch S)).map f,
    (Functor.whiskerRight (flatAugmentation S) (pick (Ch S))).naturality f⟩
  map_id X := Choice.Hom.ext ((flatReplacement S ⋙ incl S ⋙ pick (Ch S)).map_id X)
    ((pick (Ch S)).map_id X)
  map_comp f g := Choice.Hom.ext ((flatReplacement S ⋙ incl S ⋙ pick (Ch S)).map_comp f g)
    ((pick (Ch S)).map_comp f g)

theorem choose_source : chooseFlat S ⋙ fromF S = flatReplacement S ⋙ pick (Flat S) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact OperatorRestriction.restrict_family (P := flatCochains S)
    (A := fun _ : Fin 1 => (flatReplacement S).obj i)
    (B := fun _ : Fin 1 => (flatReplacement S).obj j)
    (fun _ => ((flatReplacement S).map f).hom) (m := one)

variable {S} (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
  (G : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ)) (a : F ⋙ inc S ⟶ G)
local notation "P" => F ⋙ forgetMon (Flat S)
local notation "L" => (P) ⋙ incl S
local notation "ff" => Functor.whiskerRight a (forgetMon (Ch S))

/-- The square from the chosen replacement of the source to the given
operator augmentation, simultaneously on every parameter simplex. -/
@[expose] def toChoice (ha : ∀ j, QuasiIso (a.app j).hom.hom) : (L) ⋙ chooseFlat S ⟶ first J ⋙ operatorChoices F G a ha where
  app j := ⟨(pick (Ch S)).map ((flatAugmentation S).app ((L).obj j)),
    (pick (Ch S)).map (a.app j).hom.hom, by
      change _ ≫ (strictOperator (Ch S)).map (X := (one, (F ⋙ inc S).obj j)) (Y := (one, G.obj j)) (𝟙 (one), a.app j) = _
      rw [single_operator]
      rfl⟩
  naturality i j h := by
    apply Choice.Hom.ext
    · change _ ≫ _ = _ ≫ (strictOperator (Ch S)).map (X := (one, (F ⋙ inc S).obj i)) (Y := (one, (F ⋙ inc S).obj j)) (𝟙 (one), (F ⋙ inc S).map h)
      erw [single_operator]
      exact (Functor.whiskerRight (flatAugmentation S) (pick (Ch S))).naturality ((L).map h)
    · change _ ≫ _ = _ ≫ (strictOperator (Ch S)).map (X := (one, G.obj i)) (Y := (one, G.obj j)) (𝟙 (one), G.map h)
      erw [single_operator]
      exact (Functor.whiskerRight (ff) (pick (Ch S))).naturality h

end Choices

/-! ## Natural transformations into the category of operator choices -/

section Cylinder

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

variable {J D B : Type 1} [Category.{0} J] [SmallCategory D] [SmallCategory B] {F G : J ⥤ D}

@[expose] def cylinder (a : F ⟶ G) : nerve J ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun x => (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ a)
  naturality _ _ _ := rfl

theorem cylinder_end (a : F ⟶ G) {n : SimplexCategoryᵒᵖ}
    (x : (nerve J ⊗ Δ[1] : SSet.{1}).obj n) (y : (nerve J).obj n) (i : Fin 2)
    (h : x.1 = y) (hi : ∀ k, stdSimplex.asOrderHom x.2 k = i) :
    (cylinder a).app n x = y ⋙ (ComposableArrows.mk₁ a).obj i := by
  change (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙ _ = _
  rw [stdSimplex.asOrderHom_monotone_functor_eq_const _ i hi, ← h]
  exact Functor.const_obj_prod'_comp_uncurry_obj _ i x.1

@[expose] def path (a : F ⟶ G) : Edge pt(raiseN F) pt(raiseN G) :=
  (ihomEdgeEquiv _ _).symm (SSet.Homotopy.mk' (cylinder a)
    (by
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact cylinder_end a _ x 0 (ι₀_app_fst x) (ι₀_app_snd_apply x))
    (by
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact cylinder_end a _ x 1 (ι₁_app_fst x) (ι₁_app_snd_apply x)))

theorem cylinder_post (a : F ⟶ G) (T : D ⥤ B) :
    cylinder a ≫ nerveMap T = cylinder (Functor.whiskerRight a T) := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight a T)) =
      Functor.uncurry.obj (ComposableArrows.mk₁ a) ⋙ T := by
    refine CategoryTheory.Functor.ext (fun ⟨i,b⟩ => ?_) (fun ⟨i,b⟩ ⟨j,c⟩ ⟨f,g⟩ => ?_)
    · fin_cases i <;> rfl
    · have h := leOfHom f
      fin_cases i <;> fin_cases j <;> dsimp at h <;> try omega
      all_goals erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      all_goals simp [Functor.uncurry, ComposableArrows.mk₁, ComposableArrows.Mk₁.map]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change _ = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight a T))
  rw [h]
  rfl

variable {C : Type 1} [Category.{0} C] {L N : J ⥤ C}

theorem cylinder_raise (b : L ⟶ N) (U : C ⥤ B) :
    b.nerveHomotopy.h ≫ raiseN U = cylinder (Functor.whiskerRight b U) := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight b U)) =
      Functor.uncurry.obj (ComposableArrows.mk₁ b) ⋙ U := by
    refine CategoryTheory.Functor.ext (fun ⟨i,x⟩ => ?_) (fun ⟨i,x⟩ ⟨j,c⟩ ⟨f,g⟩ => ?_)
    · fin_cases i <;> rfl
    · have h := leOfHom f
      fin_cases i <;> fin_cases j <;> dsimp at h <;> try omega
      all_goals erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      all_goals simp [Functor.uncurry, ComposableArrows.mk₁, ComposableArrows.Mk₁.map]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change _ = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight b U))
  rw [h, NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app]
  rfl

theorem cylinder_eq {F' G' : J ⥤ D} {a : F ⟶ G} {b : F' ⟶ G'}
    (h : Arrow.mk a = Arrow.mk b) : cylinder a = cylinder b := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [Arrow.mk_injective _ _ h]

theorem path_post {X : SSet.{1}} (a : F ⟶ G) (T : D ⥤ B) (p : nerve B ⟶ X)
    (b : L ⟶ N) (U : C ⥤ B)
    (h : Arrow.mk (Functor.whiskerRight a T) = Arrow.mk (Functor.whiskerRight b U)) :
    Arrow.mk (postArrow (nerveMap T ≫ p) (homMk (path a))) =
      Arrow.mk (M (raiseN U ≫ p) b) := by
  rw [post_mk, mapHomotopyCategory_map_homMk]
  apply arrow_of_edge
  rw [Edge.map_edge, path, ihomEdgeEquiv_symm_apply_edge, SSet.Homotopy.mk'_h,
    mapTransformation_edge, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
    ← Category.assoc, cylinder_post, cylinder_eq h, ← cylinder_raise, Category.assoc]

end Cylinder

/-! ## Comparing the K-flat counit with a prescribed augmentation -/

section Square

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar OperatorDescent OperatorTuples Series OperatorSingleton
open CategoryOfOperators
open scoped CategoryTheory.Prod MonObj
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] CochainComplex.braidedCategory resolutionFlatBraided
variable {J : Type 1} [Category.{0} J]
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "B₁" => nerve (FinPointed : Type 1)
local notation "inc" T:max => Functor.mapCommMon (ObjectProperty.ι (flatCochains T))
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "incl" T:max => ObjectProperty.ι (flatCochains T)
local notation "pick" C:max => diagonal C (one) ⋙ CategoryOfOperators.ι C (one)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))
local notation "fromF" T:max => goodSource (OperatorTuples.flat T) (weak T) ⋙ toFlatOp T
local notation "toF" T:max => Series.projection (OperatorTuples.flat T) (weak T)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

theorem arrow_nat {C : Type*} [Category* C] {A B A' B' : J ⥤ C}
    {f : A ⟶ B} {g : A' ⟶ B'} (h : A = A') (k : B = B')
    (e : ∀ j, f.app j ≫ eqToHom (congrArg (fun H : J ⥤ C => H.obj j) k) =
      eqToHom (congrArg (fun H : J ⥤ C => H.obj j) h) ≫ g.app j) :
    Arrow.mk f = Arrow.mk g := by
  subst A' B'
  exact congrArg Arrow.mk (NatTrans.ext (funext fun j => by simpa using e j))

variable {S : Type} [CommRing S] (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
  (G : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ)) (a : F ⋙ inc S ⟶ G)
local notation "P" => F ⋙ forgetMon (Flat S)
local notation "L" => (P) ⋙ incl S
local notation "Dg" => G ⋙ forgetMon (Ch S)
local notation "ff" => Functor.whiskerRight a (forgetMon (Ch S))

local notation "pr₁" => nerveMap (fromF S) ≫ localizeOp S
local notation "cmp" => homMk (OperatorTuples.comparison S)
local notation "Q" => toSingleton S

local notation "v" => Functor.whiskerRight (ff) (chooseFlat S)

theorem choice_counit (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Arrow.mk (Functor.whiskerRight (toChoice F G a ha) (fromF S)) =
      Arrow.mk (Functor.whiskerRight (flatResolve S (P)) (pick (Flat S))) := by
  refine arrow_nat (congrArg ((L) ⋙ ·) (choose_source S))
    ((congrArg (first J ⋙ ·) (AlgebraScalar.choices_source F G a ha)).trans (first_family F)) ?_
  intro j
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact OperatorRestriction.restrict_family («P» := flatCochains S) (m := one)
    (A := fun _ : Fin 1 => (flatReplacement S).obj ((L).obj j))
    (B := fun _ : Fin 1 => (P).obj j)
    (fun _ => (flatAugmentation S).app ((L).obj j))

theorem choice_augmentation (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Arrow.mk (Functor.whiskerRight (toChoice F G a ha) (toF S)) =
      Arrow.mk (Functor.whiskerRight (ff) (pick (Ch S))) := by
  refine arrow_nat rfl (first_family G) ?_
  intro j
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem choice_resolution :
    Arrow.mk (Functor.whiskerRight (v) (fromF S)) =
      Arrow.mk (Functor.whiskerRight (Functor.whiskerRight (ff) (flatReplacement S))
        (pick (Flat S))) := by
  change Arrow.mk (Functor.whiskerRight (ff) (chooseFlat S ⋙ fromF S)) = _
  rw [choose_source]
  rfl

theorem choice_equal (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Arrow.mk (postArrow (pr₁) (homMk (path (toChoice F G a ha))) ≫ preArrow (raiseN (first J ⋙ operatorChoices F G a ha)) (cmp)) =
      Arrow.mk (postArrow (pr₁) (homMk (path (v))) ≫
        preArrow (raiseN ((Dg) ⋙ chooseFlat S)) (cmp)) := by
  erw [whisker_interchange, whisker_interchange]
  apply comp_mk (by rfl)
  refine (path_post _ _ _ _ _ (choice_augmentation F G a ha)).trans ?_
  exact (path_post (v) (toF S) (localizeAll S) (ff) (pick (Ch S)) rfl).symm

theorem choice_left (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Arrow.mk (postArrow (pr₁) (homMk (path (toChoice F G a ha)))) =
      Arrow.mk (postArrow (Fi S) (M (onSingleton S) (flatResolve S (P)))) := by
  refine (path_post _ _ _ _ _ (choice_counit F G a ha)).trans ?_
  rw [include_pick, includeSingleton_localize, post_stage]

theorem choice_right :
    Arrow.mk (postArrow (pr₁) (homMk (path (v)))) =
      Arrow.mk (postArrow (Fi S) (M (Q) (ff))) := by
  refine (path_post _ _ _ _ _ (choice_resolution F G a)).trans ?_
  rw [include_pick, includeSingleton_localize, post_stage]
  exact congrArg Arrow.mk (stage_right (onSingleton S ≫ Fi S) (flatReplacement S) (ff)).symm

end Square

/-! ## The two restrictions of descent to singleton operators -/

section Pull

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar OperatorDescent OperatorTuples Series OperatorSingleton
open CategoryOfOperators
open scoped CategoryTheory.Prod MonObj
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] CochainComplex.braidedCategory resolutionFlatBraided
variable {J : Type 1} [Category.{0} J]
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "B₁" => nerve (FinPointed : Type 1)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "pick" C:max => diagonal C (one) ⋙ CategoryOfOperators.ι C (one)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

open Arity
local notation "fst₁" => lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J))

theorem pull_one {K₀ : Type 1} [SmallCategory K₀] {X : SSet.{1}} [X.Quasicategory]
    (A : FinPointed.{1} × J ⥤ K₀) {f g : nerve K₀ ⟶ X}
    (e : Edge pt(f) pt(g)) (he : e.IsEquivalence)
    {l r : B₁ ⊗ nerve J ⟶ X}
    (a : (AlgebraScalar.flip ≫ nerveMap A) ≫ f = l)
    (b : (AlgebraScalar.flip ≫ nerveMap A) ≫ g = r) :
    Arrow.mk (preArrow (fst₁) (pullIso _ e he a b).hom) =
      Arrow.mk (preArrow (raiseN (first J ⋙ A)) (homMk e)) := by
  subst l r
  have h : (fst₁) ≫ AlgebraScalar.flip ≫ nerveMap A = raiseN (first J ⋙ A) := by
    rw [← Category.assoc, first_nerve]
    rfl
  rw [← h, ← pre_pre]
  apply pre_congr
  rw [pre_mk, mapHomotopyCategory_map_homMk]
  exact arrow_of_edge _ _ rfl

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R)))
local notation "P" => F ⋙ forgetMon (Flat R)

theorem extend_one :
    Arrow.mk (preArrow (fst₁) (extendIso φ F).hom) =
      Arrow.mk (postArrow (Fi S) (preArrow (nerveMap (P)) (homMk (singleton_exists φ).choose))) := by
  have := TotalLoc.quasicategory_singleton S
  refine (pull_one (AlgebraScalar.family F) (descent φ).comparison (descent φ).equiv
    (realize_extended φ F).symm (by
      rw [realize_diagram, ← operators_family]
      rfl)).trans ?_
  rw [first_family]
  have h : raiseN ((P) ⋙ pick (Flat R)) = nerveMap (P) ≫ includeSingleton R := by
    rw [← include_pick]
    rfl
  rw [h, ← pre_pre, post_pre]
  apply pre_congr
  rw [post_mk, pre_mk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact arrow_of_edge _ _ (singleton_exists φ).choose_spec.2.symm

end Pull

end Masullo.Complete.EInfinity.CoherentNormalization
