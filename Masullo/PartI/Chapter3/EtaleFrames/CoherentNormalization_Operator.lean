module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Choices

/-!
# The common target of the two operator augmentations
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## Evaluating a prescribed operator comparison at arity one -/

section Evaluation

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
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

open Arity

local notation "fst₁" => lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J))

variable {S : Type} [CommRing S]
  {f g : nerve J ⟶ (TotalLoc.derivedAlgebras S).obj}
local notation "op(" h ")" => Arity.run (derivedArity S) h

theorem evaluation_path (b : Edge pt(f) pt(g)) (e : Edge pt(op(f)) pt(op(g)))
    (h : (ihomEdgeEquiv _ _ b).h ≫ Arity.includeSections (derivedArity S) =
      restrictedPath (𝟙 _) e) :
    (ihomEdgeEquiv _ _ b).h ≫ TotalLoc.underlying S ≫ Fi S =
      (fst₁) ▷ Δ[1] ≫ (ihomEdgeEquiv _ _ e).h := by
  have k : TotalLoc.underlying S ≫ Fi S =
      Arity.includeSections (derivedArity S) ≫ evalAt (FinPointed.vertex (one)) _ :=
    atArity_eval (derivedArity S) (one)
  erw [k, ← Category.assoc, h, restrictedPath, curry_evalAt]
  rfl

theorem evaluation_one (b : Edge pt(f) pt(g)) (e : Edge pt(op(f)) pt(op(g)))
    (h : (ihomEdgeEquiv _ _ b).h ≫ Arity.includeSections (derivedArity S) =
      restrictedPath (𝟙 _) e) :
    Arrow.mk (postArrow (Fi S) (postArrow (TotalLoc.underlying S) (homMk b))) =
      Arrow.mk (preArrow (fst₁) (homMk e)) := by
  have := (TotalLoc.derivedAlgebras S).property
  rw [post_post, post_mk, pre_mk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  apply arrow_of_edge
  apply (ihomObjEquiv _ _).injective
  rw [Edge.map_edge, Edge.map_edge, ihomObjEquiv_ihom_map_app, ihomObjEquiv_apply,
    ihomObjEquiv_apply, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  have w := evaluation_path b e h
  rw [ihomEdgeEquiv_apply_h, ihomEdgeEquiv_apply_h] at w
  exact w

end Evaluation

/-! ## Cancellation of the common target resolution -/

section Anchor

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

variable {X Y : SSet.{1}} {f g : X ⟶ Y}

@[expose] def preIso {K : SSet.{1}} (p : K ⟶ X) (i : H(f) ≅ H(g)) : H(p ≫ f) ≅ H(p ≫ g) where
  hom := preArrow p i.hom
  inv := preArrow p i.inv
  hom_inv_id := by rw [← preArrow_comp, i.hom_inv_id, preArrow_id]
  inv_hom_id := by rw [← preArrow_comp, i.inv_hom_id, preArrow_id]

@[expose] def postIsoOf {Z : SSet.{1}} (p : Y ⟶ Z) (i : H(f) ≅ H(g)) : H(f ≫ p) ≅ H(g ≫ p) where
  hom := postArrow p i.hom
  inv := postArrow p i.inv
  hom_inv_id := by rw [← postArrow_comp, i.hom_inv_id, postArrow_id]
  inv_hom_id := by rw [← postArrow_comp, i.inv_hom_id, postArrow_id]

section
variable {C : Type*} [Category* C] {x y z x' y' z' : C}
theorem inv_mk (i : x ≅ y) (j : x' ≅ y') (h : Arrow.mk i.hom = Arrow.mk j.hom) :
    Arrow.mk i.inv = Arrow.mk j.inv := by
  obtain ⟨rfl,rfl,_⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [show i = j from Iso.ext (Arrow.mk_injective _ _ h)]

theorem move_left {w z'' : C} (i : x ≅ y) {a : w ⟶ z} {b : x' ⟶ y'} {c : y' ⟶ z'} {d : x ⟶ z''}
    (h : Arrow.mk i.hom = Arrow.mk b) (k : Arrow.mk a = Arrow.mk c)
    (e : Arrow.mk (b ≫ c) = Arrow.mk d) :
    Arrow.mk a = Arrow.mk (i.inv ≫ d) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp k
  have q := (comp_mk h k).trans e
  have t := comp_mk (u := i.inv) (f := i.inv) rfl q
  rwa [Iso.inv_hom_id_assoc] at t
end

variable {S : Type} [CommRing S] (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
  (G : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ)) (a : F ⋙ inc S ⟶ G)
local notation "P" => F ⋙ forgetMon (Flat S)
local notation "Dg" => G ⋙ forgetMon (Ch S)
local notation "ff" => Functor.whiskerRight a (forgetMon (Ch S))

local notation "pr₁" => nerveMap (fromF S) ≫ localizeOp S
local notation "pr₂" => nerveMap (toF S) ≫ localizeAll S
local notation "cmp" => homMk (OperatorTuples.comparison S)
local notation "Q" => toSingleton S

theorem anchor_source :
    (nerveMap (Dg) ≫ Q) ≫ Fi S = raiseN ((Dg) ⋙ chooseFlat S) ≫ pr₁ := by
  change _ = raiseN ((Dg) ⋙ chooseFlat S ⋙ fromF S) ≫ localizeOp S
  rw [choose_source]
  change _ = (nerveMap (Dg) ≫ nerveMap (flatReplacement S) ≫ raiseN (pick (Flat S))) ≫ _
  rw [include_pick, Category.assoc, Category.assoc, Category.assoc, includeSingleton_localize]
  rfl

/-- The same resolution of the target for the two input augmentations. -/
@[expose] def anchor : H((nerveMap (Dg) ≫ Q) ≫ Fi S) ≅
    H(raiseN ((Dg) ⋙ chooseFlat S) ≫ pr₂) :=
  eqToIso (congrArg (fun p => H(p)) (anchor_source G)) ≪≫
    preIso (raiseN ((Dg) ⋙ chooseFlat S))
      (edgeIsoOf (OperatorTuples.comparison S) (OperatorTuples.comparison_equiv S))

@[expose] def counit {T : Type} [CommRing T] (A : J ⥤ Flat T) :
    H(nerveMap (A ⋙ incl T) ≫ CAlgEndpoint.toSingleton T) ≅ H(nerveMap A ≫ onSingleton T) :=
  edgeIsoOf _ (flatResolve_equiv T A)

local notation "fst₁" => lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J))

theorem augment_one (ha : ∀ j, QuasiIso (a.app j).hom.hom) :
    Arrow.mk (preArrow (fst₁) (augmentIso F G a ha).hom) =
      Arrow.mk (postArrow (Fi S) ((counit (P)).inv ≫ M (Q) (ff)) ≫ (anchor G).hom) := by
  rw [postArrow_comp, Category.assoc (postArrow (Fi S) (counit (P)).inv)]
  have h : Arrow.mk (preArrow (fst₁) (augmentIso F G a ha).hom) =
      Arrow.mk (preArrow (raiseN (first J ⋙ operatorChoices F G a ha)) (cmp)) := by
    exact pull_one (operatorChoices F G a ha) _ (OperatorTuples.comparison_equiv S)
      (by rw [realize_diagram, ← AlgebraScalar.choices_source F G a ha]; rfl) rfl
  refine move_left (postIsoOf (Fi S) (counit (P))) (choice_left F G a ha).symm h ?_
  refine (choice_equal F G a ha).trans (comp_mk (choice_right F G a) ?_)
  dsimp only [anchor, Iso.trans_hom, eqToIso.hom]
  rw [Arrow.arrow_mk_eqToHom_comp]
  rfl

end Anchor

/-! ## Single input of the span of localized augmentations -/

section Zigzag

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
local notation "inc" T:max => Functor.mapCommMon (ObjectProperty.ι (flatCochains T))
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

section
variable {X Y K : SSet.{1}} {p q r s : X ⟶ Y}

theorem cancel_right_iso (t : K ⟶ X) (f : H(p) ≅ H(q)) (g : H(q) ≅ H(r))
    (l : H(s) ≅ H(r)) :
    preArrow t (f ≪≫ g ≪≫ l.symm).hom ≫ preArrow t l.hom =
      preArrow t f.hom ≫ preArrow t g.hom := by
  rw [← preArrow_comp, ← preArrow_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains R)))
    (G : J ⥤ CommMon (ObjectProperty.FullSubcategory (flatCochains S)))
    (D : J ⥤ CommMon (CochainComplex (ModuleCat.{0} S) ℤ))
    (a : (F ⋙ (flat φ).mapCommMon) ⋙ inc S ⟶ D) (b : G ⋙ inc S ⟶ D)

local notation "fst₁" => lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J))
local notation "d" => homMk (Exists.choose (singleton_exists φ))
local notation "U" => F ⋙ forgetMon (Flat R)
local notation "L" => (U) ⋙ flat φ
local notation "c" => preArrow (nerveMap (U)) (d)
local notation "ff" => Functor.whiskerRight a (forgetMon (Ch S))
local notation "Q" => CAlgEndpoint.toSingleton S

theorem span_one (ha : ∀ j, QuasiIso (a.app j).hom.hom)
    (hb : ∀ j, QuasiIso (b.app j).hom.hom) :
    Arrow.mk (preArrow (fst₁) (spanIso φ F G D a b ha hb).hom ≫
      preArrow (fst₁) (augmentIso G D b hb).hom) =
      Arrow.mk (postArrow (Fi S) ((c) ≫ (counit (L)).inv ≫ M (Q) (ff)) ≫
        (anchor D).hom) := by
  have e := cancel_right_iso (fst₁) (extendIso φ F) (augmentIso _ D a ha) (augmentIso G D b hb)
  refine (congrArg Arrow.mk e).trans ?_
  rw [postArrow_comp, Category.assoc (postArrow (Fi S) (c))]
  exact comp_mk (extend_one φ F) (augment_one _ D a ha)

end Zigzag

/-! ## Scalar extension on arbitrary diagrams of resolutions -/

section Tensor

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {J : Type 1} [Category.{0} J]

local notation "M" p:max a:max => homMk (mapTransformation p a)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "ι" T:max => ObjectProperty.ι (flatCochains T)
local notation "s" T:max => onSingleton T
local notation "m" => AlgebraScalar.modules φ
local notation "FR" => flatReplacement R
local notation "FS" => (FR) ⋙ flat φ

variable (P : J ⥤ Flat R)
local notation "L" => P ⋙ ι R
local notation "B" => (L) ⋙ FS
local notation "d" => homMk (Exists.choose (singleton_exists φ))
local notation "FRP" => M (s R) (flatResolve R P)
local notation "FSP" => M (s S) (flatResolve S (P ⋙ flat φ))

theorem flat_interchange :
    postArrow (m) (FRP) ≫ preArrow (nerveMap P) (d) =
      preArrow (nerveMap (L)) (homMk (liftSource φ)) ≫
        M (s S) (Functor.whiskerRight (flatResolve R P) (flat φ)) := by
  have := TotalLoc.quasicategory_singleton S
  have a := stage_interchange (flatResolve R P) (d)
  erw [stage_right] at a
  rw [post_stage]
  have b : homMk (liftSource φ) = preArrow (nerveMap (FR)) (d) := by
    symm
    exact preArrow_edge _ _ _ rfl
  erw [b, pre_pre]
  exact a

theorem flat_formula :
    postArrow (m) (FRP) ≫ preArrow (nerveMap P) (d) =
      preArrow (nerveMap (L)) (onComplexes φ) ≫ FSP := by
  rw [flat_interchange]
  have := TotalLoc.quasicategory_singleton S
  have a := flatResolve_square S (Functor.whiskerRight (flatResolve R P) (flat φ))
  unfold onComplexes
  erw [preArrow_comp, Category.assoc (preArrow _ (resolved φ).hom), pre_stage]
  have h : preArrow (nerveMap (L)) (resolved φ).hom ≫
      M (s S) (flatResolve S (B)) = preArrow (nerveMap (L)) (homMk (liftSource φ)) := by
    have u : M (s S) (flatResolve S (B)) =
        preArrow (nerveMap (L)) (homMk (liftTarget φ)) :=
      (pre_stage (s S) (L) (flatResolve S (FS))).symm
    erw [u, ← preArrow_comp]
    have := (liftTarget_equiv φ).isIso_homotopyCategoryHomMk
    simp only [resolved, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    rfl
  erw [← h, Category.assoc (preArrow _ (resolved φ).hom)]
  exact congrArg (preArrow (nerveMap (L)) (resolved φ).hom ≫ ·) a

end Tensor

end Masullo.Complete.EInfinity.CoherentNormalization
