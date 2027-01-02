module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Span

/-!
# The linear formula for scalar extension of ordinary diagrams
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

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
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "incl" T:max => ObjectProperty.ι (flatCochains T)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S]
local notation "ring" T:max => CommRingCat.of T
local notation "alg" T:max => toCAlg (ring T)
local notation "res" T:max => resolution (ring T)
local notation "und" T:max => DiscreteResolution.underlying (ring T) ⋙ degreeZero (ring T)
local notation "U" T:max => TotalLoc.underlying T
local notation "Q" T:max => CAlgEndpoint.toSingleton T
local notation "P" T:max => res T ⋙ forgetMon (Flat T)
local notation "aug" T:max => augmentation (ring T)

theorem forget_injective
    {f g f' g' : nerve J ⟶ (fiber (derivedArity S) (FinPointed.vertex (one)) : SSet)}
    (hf : f = f') (hg : g = g') {u : H(f) ⟶ H(g)} {v : H(f') ⟶ H(g')}
    (h : Arrow.mk (postArrow (Fi S) u) = Arrow.mk (postArrow (Fi S) v)) :
    Arrow.mk u = Arrow.mk v := by
  subst f' g'
  have := TotalLoc.quasicategory_singleton S
  exact congrArg Arrow.mk (post_inj _ _ h)

variable {φ : R →+* S} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary (R := ring R) («S» := ring S) φ F G)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "m" => AlgebraScalar.modules φ
local notation "d" => homMk (Exists.choose (singleton_exists φ))
local notation "src" => nerveMap F ≫ alg R ≫ extend φ
local notation "tgt" => nerveMap G ≫ alg S
local notation "op(" h ")" => Arity.run (derivedArity S) h

local notation "L" => (F ⋙ P R) ⋙ flat φ
local notation "mapA" => Functor.whiskerRight (Functor.whiskerLeft F (aug R)) (E) ≫ zeroMap a
local notation "dF" => preArrow (nerveMap (F ⋙ P R)) (d)
local notation "aF" => Functor.whiskerLeft F (aug R)
local notation "C" => preArrow (nerveMap (F ⋙ und R)) (onComplexes φ)
local notation "rhs" => postArrow (m) (preArrow (nerveMap F) (Iso.hom (coordinate R))) ≫
    (C) ≫ M (Q S) (zeroMap a)

theorem augmentation_interchange :
    postArrow (m) (M (Q R) (aF)) ≫ (C) ≫ M (Q S) (zeroMap a) =
      preArrow (nerveMap ((F ⋙ P R) ⋙ incl R)) (onComplexes φ) ≫ M (Q S) (mapA) := by
  have := TotalLoc.quasicategory_singleton S
  have h := stage_interchange (aF) (onComplexes φ)
  erw [stage_right] at h
  erw [post_stage, ← Category.assoc (M (Q R ≫ m) (aF)), h,
    Category.assoc (preArrow _ (onComplexes φ)), stage_comp]
  rfl

theorem counit_cancel :
    postArrow (m) (counit (F ⋙ P R)).inv ≫
        preArrow (nerveMap ((F ⋙ P R) ⋙ incl R)) (onComplexes φ) =
      (dF) ≫ (counit (L)).inv := by
  let i := postIsoOf (m) (counit (F ⋙ P R))
  let j := counit (L)
  change i.inv ≫ _ = _ ≫ j.inv
  erw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← cancel_mono j.hom,
    Category.assoc i.hom, Category.assoc (dF), Iso.inv_hom_id, Category.comp_id]
  exact (flat_formula φ (F ⋙ P R)).symm

section
private theorem «Masullo/PartII/Chapter3/Comparisons/Prismatic/CrystallineCoherentNormalization_paste_scalar»
    {D : Type*} [Category* D] {x y z w r s : D}
    {l : x ⟶ y} {k : y ⟶ z} {u : z ⟶ w} {v : y ⟶ r} {g : r ⟶ w} {f : x ⟶ s} {i : s ⟶ r}
    (h : k ≫ u = v ≫ g) (e : l ≫ v = f ≫ i) :
    Arrow.mk ((l ≫ k) ≫ u) = Arrow.mk (f ≫ i ≫ g) := by
  rw [Category.assoc, h, ← Category.assoc, e, Category.assoc]

end

theorem coordinate_scalar :
    Arrow.mk (rhs) = Arrow.mk ((dF) ≫ (counit (L)).inv ≫ M (Q S) (mapA)) := by
  have := TotalLoc.quasicategory_singleton R
  refine (comp_mk (post_congr (m) (coordinate_eq F)) (v := (C) ≫ M (Q S) (zeroMap a))
    (g := (C) ≫ M (Q S) (zeroMap a)) rfl).trans ?_
  rw [postArrow_comp]
  exact «Masullo/PartII/Chapter3/Comparisons/Prismatic/CrystallineCoherentNormalization_paste_scalar»
    (augmentation_interchange a) (counit_cancel (φ := φ) (F := F))

/-- Paper: Complete II.3.8.2.1, p. 208. The actual comparison specified
on operators has the ordinary reduction as its discrete coordinate. -/
theorem discrete (h : ∀ j, IsIso ((derived φ).comparison.app (((zeroAlgebra (ring R)).obj (F.obj j)).X)))
    (b : Edge pt(src) pt(tgt)) (e : Edge pt(op(src)) pt(op(tgt)))
    (he : homMk e = (a.comparison h).hom)
    (hp : (ihomEdgeEquiv _ _ b).h ≫ Arity.includeSections (derivedArity S) =
      restrictedPath (𝟙 _) e) :
    Arrow.mk (postArrow (U S) (homMk b) ≫ preArrow (nerveMap G) (coordinate S).hom) =
      Arrow.mk (rhs) := by
  refine Eq.trans ?_ (coordinate_scalar a).symm
  refine forget_injective ?_ rfl (span_formula a h b e he hp)
  erw [Category.assoc, Category.assoc, extend_underlying, ← Category.assoc (alg R),
    toCAlg_underlying]
  rfl

end Masullo.Complete.EInfinity.CoherentNormalization
