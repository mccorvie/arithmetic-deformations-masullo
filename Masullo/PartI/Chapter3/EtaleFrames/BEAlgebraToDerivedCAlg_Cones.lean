module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Coherent cones and detection of limits

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.4.1, p. 106.
We construct actual vertices of the slice from strict resolutions. For a
diagram admitting one limit preserved by singleton evaluation, evaluation
detects every limit. This is independent of tensor commuting with limits.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory Limits SSet TauCeti MorphismProperty
open scoped Simplicial

section Strict

universe v

variable {J C : Type (max 1 v)} [Category.{v} J] [Category.{v} C] {F : J ⥤ C}
  {X : SSet.{max 1 v}} (p : nerve C ⟶ X) (c : Cone F)

private def under : J ⥤ Under c.pt where
  obj j := Under.mk (c.π.app j)
  map f := Under.homMk (F.map f) (c.w f)
  map_id j := Under.UnderMorphism.ext (F.map_id j)
  map_comp f g := Under.UnderMorphism.ext (F.map_comp f g)

private def coneMap : SSet.join Δ[0] (nerve J) ⟶ nerve C :=
  (coslice.homEquiv (nerveMap (under c) ≫ (nerve.cosliceIso c.pt).hom)).val

private theorem coneMap_inr : SSet.join.inr _ _ ≫ coneMap c = nerveMap F := by
  rw [coneMap, ← coslice.comp_π, Category.assoc, nerve.cosliceIso_hom_comp_π]
  rfl

/-- Push an ordinary cone through a functor of quasicategories, retaining
the whole coherent cone over the specified diagram. -/
def mapCone : (slice (nerveMap F ≫ p)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨coneMap c ≫ p, by rw [← Category.assoc, coneMap_inr]⟩

theorem mapCone_apex :
    (slice.π _).app _ (mapCone p c) = p.app (.op ⦋0⦌) (nerveEquiv.symm c.pt) := by
  have h : SSet.join.inl _ _ ≫ coneMap c = SSet.const (nerveEquiv.symm c.pt) :=
    (coslice.homEquiv (nerveMap (under c) ≫ (nerve.cosliceIso c.pt).hom)).property
  rw [slice.π_app, mapCone, Equiv.apply_symm_apply]
  dsimp only
  erw [← Category.assoc, h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- Restricting the coherent cone to one leg gives the original algebra map. -/
theorem mapCone_leg (j : J) :
    SSet.join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm (nerveEquiv.symm j : (nerve J) _⦋0⦌)) ≫
      (slice.objEquiv (mapCone p c)).val =
    (SSet.join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (c.π.app j)).edge ≫ p := by
  rw [mapCone, Equiv.apply_symm_apply]
  dsimp only [coneMap]
  erw [← Category.assoc, ← coslice.objEquiv_app_coe, NatTrans.comp_app_apply,
    nerveMap_app_nerveEquiv_symm, nerve.objEquiv_cosliceIso_hom_app_nerveEquiv_symm_coe,
    Category.assoc]

end Strict

section Towers

attribute [local instance] uliftCategory
variable {C : Type 1} [Category.{0} C] {F : ℕᵒᵖ ⥤ C}
  {X : SSet.{1}} (p : nerve C ⟶ X) (c : Cone F)

/-- Index the countable tower in the universe of the algebra quasicategory. -/
@[expose] def towerIndex : ULift.{1} ℕᵒᵖ ⥤ ℕᵒᵖ := CategoryTheory.ULift.downFunctor

/-- The entire countable cone, including its transition simplices. -/
@[expose] def mapTower : (slice (nerveMap (towerIndex ⋙ F) ≫ p)) _⦋0⦌ :=
  mapCone p (c.whisker towerIndex)

theorem mapTower_apex :
    (slice.π _).app _ (mapTower p c) = p.app (.op ⦋0⦌) (nerveEquiv.symm c.pt) :=
  mapCone_apex p _

end Towers

section Family

open MonoidalClosed
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {X : SSet.{1}}
  (p : nerve D ⟶ X) {T : ℕᵒᵖ ⥤ C ⥤ D} (c : Cone T)

/-- Postcompose families, retaining every coherent parameter simplex. -/
@[expose] def mapFamilies (C : Type 1) [Category.{0} C] :
    nerve (C ⥤ D) ⟶ (ihom (nerve C)).obj X :=
  nerveFunctorCategoryToIhom C D ≫ (ihom (nerve C)).map p

theorem mapFamilies_at (F : C ⥤ D) :
    (mapFamilies p C).app (.op ⦋0⦌) (nerveEquiv.symm F) =
      (ihomObj₀Equiv _ _).symm (nerveMap F ≫ p) := by
  have e : (nerveFunctorCategoryToIhom C D).app (.op ⦋0⦌) (nerveEquiv.symm F) =
      (ihomObj₀Equiv _ _).symm (nerveMap F) := by
    rw [nerveFunctorCategoryToIhom_app_nerveEquiv_symm, ihomObj₀Equiv_symm_eq_unitHomEquiv]
    rfl
  erw [mapFamilies, NatTrans.comp_app_apply, e]
  exact (Equiv.eq_symm_apply _).2 (by simp)

/-- The whole tower cone in the quasicategory of coherent families. -/
def mapFamilyTower :
    (slice (nerveMap ((AsSmall.down : AsSmall.{1} ℕᵒᵖ ⥤ ℕᵒᵖ) ⋙ T) ≫ mapFamilies p C)) _⦋0⦌ :=
  mapCone.{1} (mapFamilies p C) (c.whisker AsSmall.down)

theorem mapFamilyTower_apex :
    (slice.π _).app _ (mapFamilyTower p c) =
      (ihomObj₀Equiv _ _).symm (nerveMap c.pt ≫ p) :=
  (mapCone_apex.{1} (mapFamilies p C) (c.whisker AsSmall.down)).trans
    (mapFamilies_at p c.pt)

end Family

section Detection

variable {X Y Z K : SSet.{1}}

private theorem rlp_cancel (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (monomorphisms SSet.{1}).rlp f)
    (hfg : (monomorphisms SSet.{1}).rlp (f ≫ g)) : (monomorphisms SSet.{1}).rlp g := by
  have := isSplitEpi_of_rlp_monomorphisms hf
  intro A B i hi
  have := hfg i hi
  refine ⟨fun {a b} S ↦ ?_⟩
  have sq : CommSq (a ≫ section_ f) i (f ≫ g) b := ⟨by
    rw [Category.assoc, ← Category.assoc (section_ f), IsSplitEpi.id, Category.id_comp, S.w]⟩
  exact ⟨⟨sq.lift ≫ f, by rw [← Category.assoc, sq.fac_left, Category.assoc, IsSplitEpi.id,
    Category.comp_id], by rw [Category.assoc, sq.fac_right]⟩⟩

private theorem terminal_source [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y)
    (he : e.IsEquivalence) (hy : X.IsTerminalVertex y) : X.IsTerminalVertex x := by
  rw [isTerminalVertex_iff_rlp_monomorphisms_π] at hy ⊢
  have ht := (Edge.isEquivalence_iff_rlp_slice_map e).mp he
  have hy' : (monomorphisms SSet.{1}).rlp
      (slice.π (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge)) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
    exact hy
  apply rlp_cancel (slice.map (stdSimplex.δ 1) (𝟙 X)
    (p := SSet.yonedaEquiv.symm e.edge) (by simp))
  · intro A B i hi
    have : Mono i := hi
    exact slice.hasLiftingProperty_map_δ_one _ _ i
  · have h := (monomorphisms SSet.{1}).rlp.comp_mem _ _ ht hy'
    rw [slice.map_π] at h ⊢
    exact h

/-- A conservative functor detects limit cones on any diagram for which
one limit cone has been constructed and shown to be preserved. -/
theorem detects_limit [Quasicategory X] [Quasicategory Y] (p : K ⟶ X) (f : X ⟶ Y)
    (hf : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), (e.map f).IsEquivalence → e.IsEquivalence)
    (c : (slice p) _⦋0⦌) (hc : slice.IsLimit p c)
    (hc' : slice.IsLimit (p ≫ f) ((slice.map (𝟙 K) f (Category.id_comp _)).app _ c))
    (d : (slice p) _⦋0⦌)
    (hd : slice.IsLimit (p ≫ f) ((slice.map (𝟙 K) f (Category.id_comp _)).app _ d)) :
    slice.IsLimit p d := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  have he := hd.isEquivalence hc' (e.map (slice.map (𝟙 K) f (Category.id_comp _)))
  refine (slice.isLimit_iff _).mpr (terminal_source e ?_ ((slice.isLimit_iff _).mp hc))
  apply (Edge.isEquivalence_map_iff_of_rightFibration (slice.π p) _).mp
  apply hf
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (he.map (slice.π _))
  change (slice.map _ _ _ ≫ slice.π _).app _ e.edge = (slice.π p ≫ f).app _ e.edge
  rw [slice.map_π]

/-- Detection for the actual forgetful functor, conditional only on one
preserved limit for the fixed diagram. -/
theorem forget_detects_limit (R : Type) [CommRing R] (h : PreservesOperators R)
    (hl : LocalizesTuples R) (p : K ⟶ (derivedCAlg R h hl).obj)
    (c : (slice p) _⦋0⦌) (hc : slice.IsLimit p c)
    (hc' : slice.IsLimit (p ≫ forget R h hl)
      ((slice.map (𝟙 K) (forget R h hl) (Category.id_comp _)).app _ c))
    (d : (slice p) _⦋0⦌)
    (hd : slice.IsLimit (p ≫ forget R h hl)
      ((slice.map (𝟙 K) (forget R h hl) (Category.id_comp _)).app _ d)) :
    slice.IsLimit p d := by
  have := (derivedCAlg R h hl).property
  exact detects_limit p _ (fun _ _ e ↦ (forget_detects R h hl e).mp) c hc hc' d hd

end Detection

end Masullo.Complete.EInfinity.CAlgEndpoint
