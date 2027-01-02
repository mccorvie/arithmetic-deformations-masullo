module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Change

/-!
# Restriction of derived limits on arbitrary derived diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Transport the restriction identities on complexes
along the localization of the category of diagrams. All comparisons take place before
evaluation at individual indices.
-/

public section

namespace Masullo.Complete.EInfinity.CechLimit.Restriction

open CategoryTheory DerivedCategory
open Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

variable (R : Type) [CommRing R]
  {I J H : Type} [SmallCategory I] [SmallCategory J] [SmallCategory H]

local notation "N" => (ModuleCat R : Type 2)
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "D(" w ")" => Functor.mapDerivedCategory (pre(w))
local notation "T(" I ")" => coverDerivedLimit I R
local notation "r(" w ")" => coverDerivedLimitPull R w

section

private theorem on_representatives {F G : DerivedCategory (I ⥤ N) ⥤ DerivedCategory N}
    (α β : F ⟶ G) (K : DerivedCategory (I ⥤ N))
    (h : ∀ X : CochainComplex (I ⥤ N) ℤ, α.app (Q.obj X) = β.app (Q.obj X)) :
    α.app K = β.app K :=
  NatTrans.congr_app (Localization.natTrans_ext Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) h) K

-- On complexes the comparison for successive precompositions is the identity.
-- This leaves just the two localization isomorphisms in the composite.
private theorem comp_factors (w : J ⥤ I) (v : H ⥤ J) (X : CochainComplex (I ⥤ N) ℤ) :
    (Functor.mapDerivedCategoryCompIso (pre(w)) (pre(v))).hom.app (Q.obj X) ≫
      (pre(v ⋙ w)).mapDerivedCategoryFactors.hom.app X =
    (D(v)).map ((pre(w)).mapDerivedCategoryFactors.hom.app X) ≫
      (pre(v)).mapDerivedCategoryFactors.hom.app ((along R w).obj X) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (pre(w) ⋙ pre(v))) (.up ℤ)).hom.app X = 𝟙 _ := by
    exact HomologicalComplex.hom_ext _ _ fun _ => rfl
  erw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h, Q.map_id, Category.id_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

end

/-- Two restrictions agree with restriction along the composite, via the canonical
comparison for composition of exact functors on the derived category. -/
theorem derived_pull_comp (w : J ⥤ I) (v : H ⥤ J) (K : DerivedCategory (I ⥤ N)) :
    (r(w)).app K ≫ (r(v)).app ((D(w)).obj K) ≫
      (T(H)).map ((Functor.mapDerivedCategoryCompIso (pre(w)) (pre(v))).hom.app K) =
    (r(v ⋙ w)).app K := by
  refine on_representatives R (r(w) ≫ Functor.whiskerLeft (D(w)) (r(v)) ≫
    Functor.whiskerRight (Functor.mapDerivedCategoryCompIso (pre(w)) (pre(v))).hom
      (T(H))) (r(v ⋙ w)) K ?_
  intro X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  apply (cancel_epi (direct R X).hom).mp
  apply (cancel_mono ((T(H)).map ((pre(v ⋙ w)).mapDerivedCategoryFactors.hom.app X))).mp
  -- Move the first localization isomorphism through the second restriction by naturality.
  have h := pull_quotient R (v ⋙ w) X
  erw [← pull_comp R w v, Category.assoc, pull_quotient R v, ← Category.assoc,
    pull_quotient R w, Category.assoc, Category.assoc, (r(v)).naturality_assoc,
    Functor.comp_map] at h
  simp only [Category.assoc]
  erw [← Functor.map_comp, comp_factors, Functor.map_comp]
  exact h

/-- Restricting along the identity gives the identity after the derived unit comparison. -/
theorem derived_pull_id (K : DerivedCategory (I ⥤ N)) :
    (r(𝟭 I)).app K ≫ (T(I)).map ((Functor.mapDerivedCategoryIdIso (I ⥤ N)).hom.app K) =
      𝟙 ((T(I)).obj K) := by
  refine on_representatives R (r(𝟭 I) ≫ Functor.whiskerRight
    (Functor.mapDerivedCategoryIdIso (I ⥤ N)).hom (T(I))) (𝟙 (T(I))) K ?_
  intro X
  have h : (Functor.mapHomologicalComplexIdIso (I ⥤ N) (.up ℤ)).hom.app X = 𝟙 X := by
    exact HomologicalComplex.hom_ext _ _ fun _ => rfl
  have e := pull_quotient R (𝟭 I) X
  erw [pull_id, Category.id_comp] at e
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app]
  erw [Functor.mapDerivedCategoryIdIso_hom_app, h, Q.map_id, Category.comp_id]
  apply (cancel_epi (direct R X).hom).mp
  erw [Category.comp_id]
  exact e.symm

/-- A transformation of indexing functors compares their derived restrictions. -/
theorem derived_pull_change {w v : J ⥤ I} (e : w ⟶ v) (K : DerivedCategory (I ⥤ N)) :
    (r(w)).app K ≫ (T(J)).map
      (((Functor.whiskeringLeft J I N).map e).mapDerivedCategory.app K) =
    (r(v)).app K := by
  refine on_representatives R (r(w) ≫ Functor.whiskerRight
    ((Functor.whiskeringLeft J I N).map e).mapDerivedCategory (T(J))) (r(v)) K ?_
  intro X
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  apply (cancel_epi (direct R X).hom).mp
  apply (cancel_mono ((T(J)).map ((pre(v)).mapDerivedCategoryFactors.hom.app X))).mp
  have h := direct_square R w ((change R e).app X)
  rw [pull_change, pull_quotient] at h
  erw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    NatTrans.mapDerivedCategory_app_Q_obj, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  exact h.symm

/-- A retraction of the indexing functor makes restriction invertible on any derived diagram. -/
theorem derived_pull_inv_of_retraction {w : J ⥤ I} (a : Retraction w)
    (K : DerivedCategory (I ⥤ N)) : IsIso ((r(w)).app K) :=
  (NatTrans.isIso_app_iff_of_iso (r(w)) (Q.objObjPreimageIso K)).mp
    (derived_pull_inv R a (Q.objPreimage K))

end Masullo.Complete.EInfinity.CechLimit.Restriction
