module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.LeftKanExtensionExactness
import StacksFrontier.Homology.DerivedCategory.MateDerivedCategory
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Restricting complexes with descent along a functor of sites

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

Let `u : C ⥤ D` be a functor of sites. We restrict complexes of abelian presheaves from `D` to `C`.

* If `u` is continuous and lifts covers, restriction preserves the maps that become invertible after
  sheafification (`isIso_restrict`).
* If in addition left Kan extension along `u` is exact, restriction preserves the complexes that
  satisfy descent (`local_restrict`). Exactness holds when every component of each comma category
  has an initial object (`lan_exact`).
* If `u` is a dense subsite, restriction preserves derived sections of sheaves
  (`local_restrict_dense`).

Two complexes with descent which receive maps from the same object, both invertible after
sheafification, are isomorphic under that object, and uniquely (`existsUnique_iso`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

section Homology

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- An exact functor inverts a map of complexes if and only if it inverts its homology. -/
theorem isIso_map_iff {K M : DerivedCategory B} (f : K ⟶ M) :
    IsIso (L.mapDerivedCategory.map f) ↔
      ∀ n : ℤ, IsIso (L.map ((homologyFunctor B n).map f)) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n ↦ ?_
  exact NatIso.isIso_map_iff (L.mapDerivedCategoryHomologyIso n) f

theorem isZero_map_iff (K : DerivedCategory B) :
    IsZero (L.mapDerivedCategory.obj K) ↔
      ∀ n : ℤ, IsZero (L.obj ((homologyFunctor B n).obj K)) := by
  have h (M : DerivedCategory D) : IsZero M ↔ ∀ n : ℤ, IsZero ((homologyFunctor D n).obj M) := by
    refine ⟨fun h n ↦ (homologyFunctor D n).map_isZero h, fun h ↦ ?_⟩
    have h0 : IsIso (0 : M ⟶ M) := (DerivedCategory.isIso_iff D _).mpr fun n ↦
      ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
  rw [h]
  exact forall_congr' fun n ↦ ((L.mapDerivedCategoryHomologyIso n).app K).isZero_iff

end Homology

section Unique

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] [U.Full] [U.Faithful]

/-- Maps into a complex with descent are determined after a map inverted by sheafification. -/
theorem local_bijective (a : L ⊣ U) {K M E : DerivedCategory B} (f : K ⟶ M)
    (hf : IsIso (L.mapDerivedCategory.map f)) (hE : IsLocalComplex L E) :
    Function.Bijective (fun g : M ⟶ E ↦ f ≫ g) := by
  let b := derivedReflection a
  have hu := isIso_unit_of_local a E hE
  have key (N : DerivedCategory B) (g : N ⟶ E) : b.unit.app N ≫
      U.rightDerivedFunctor.map (L.mapDerivedCategory.map g) = g ≫ b.unit.app E :=
    (b.unit.naturality g).symm
  constructor
  · intro g h e
    have e' : L.mapDerivedCategory.map g = L.mapDerivedCategory.map h := by
      rw [← cancel_epi (L.mapDerivedCategory.map f), ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg L.mapDerivedCategory.map e
    rw [← cancel_mono (b.unit.app E), ← key, ← key, e']
  · intro g
    refine ⟨b.unit.app M ≫ U.rightDerivedFunctor.map
      (inv (L.mapDerivedCategory.map f) ≫ L.mapDerivedCategory.map g) ≫ inv (b.unit.app E), ?_⟩
    have n : f ≫ b.unit.app M = b.unit.app K ≫
        U.rightDerivedFunctor.map (L.mapDerivedCategory.map f) := b.unit.naturality f
    change f ≫ b.unit.app M ≫ _ = g
    rw [← Category.assoc, n, Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, key, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Two complexes with descent under the same object, by maps which sheafification inverts, are
isomorphic under that object in exactly one way. -/
theorem existsUnique_iso (a : L ⊣ U) {K M E : DerivedCategory B} (f : K ⟶ M) (g : K ⟶ E)
    (hf : IsIso (L.mapDerivedCategory.map f)) (hg : IsIso (L.mapDerivedCategory.map g))
    (hM : IsLocalComplex L M) (hE : IsLocalComplex L E) : ∃! e : M ≅ E, f ≫ e.hom = g := by
  obtain ⟨s, hs⟩ := (local_bijective a f hf hE).2 g
  obtain ⟨t, ht⟩ := (local_bijective a g hg hM).2 f
  have hs' : f ≫ s = g := hs
  have ht' : g ≫ t = f := ht
  refine ⟨⟨s, t, (local_bijective a f hf hM).1 ?_, (local_bijective a g hg hE).1 ?_⟩, hs,
    fun e he ↦ Iso.ext ((local_bijective a f hf hE).1 (he.trans hs.symm))⟩
  · change f ≫ s ≫ t = f ≫ 𝟙 M
    rw [← Category.assoc, hs', ht', Category.comp_id]
  · change g ≫ t ≫ s = g ≫ 𝟙 E
    rw [← Category.assoc, ht', hs', Category.comp_id]

end Unique

section Equivalence

variable {B B' S S' : Type*} [Category* B] [Category* B'] [Category* S] [Category* S']
  [Abelian B] [Abelian B'] [Abelian S] [Abelian S']
  {L : B ⥤ S} {U : S ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions S] [TauCeti.HasKInjectiveResolutions S']

/-- Let an exact functor on presheaves restrict to an equivalence on sheaves. Then it takes derived
sections of complexes of sheaves to complexes with descent. -/
private theorem local_of_equivalence (a : L ⊣ U) (V : S' ⥤ B') [V.Additive] (r : B' ⥤ B)
    [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r] (R : S' ⥤ S)
    [R.IsEquivalence] (e : V ⋙ r ≅ R ⋙ U) (Y : DerivedCategory S') :
    IsLocalComplex L (r.mapDerivedCategory.obj (V.rightDerivedFunctor.obj Y)) := by
  have : R.Additive := R.additive_of_preserves_binary_products
  let b : R.asEquivalence.inverse ⊣ R := R.asEquivalence.symm.toAdjunction
  obtain ⟨I, i, hi, hI⟩ :=
    TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective (Q.objPreimage Y)
  let e' : Q.obj I ≅ Y := (asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y
  let I' : CochainComplex S ℤ := (R.mapHomologicalComplex (.up ℤ)).obj I
  have hJ : I'.IsKInjective := CochainComplex.isKInjective_map_of_adjunction b I
  let t : r.mapDerivedCategory.obj (V.rightDerivedFunctor.obj Y) ≅
      U.rightDerivedFunctor.obj (Q.obj I') :=
    r.mapDerivedCategory.mapIso
      (V.rightDerivedFunctor.mapIso e'.symm ≪≫ V.rightDerivedFunctorObjIso I) ≪≫
      r.mapDerivedCategoryFactors.app _ ≪≫
      Q.mapIso ((NatIso.mapHomologicalComplex e (.up ℤ)).app I) ≪≫
      (U.rightDerivedFunctorObjIso I').symm
  intro T hT g
  have h := local_of_derived_inclusion a (Q.obj I') T hT (g ≫ t.hom)
  rw [← cancel_mono t.hom, h, zero_comp]

end Equivalence

universe w v₁ v₂ u₁ u₂

section Restriction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Restriction of abelian presheaves. -/
@[expose] def restrictPresheaf : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{w}).obj u.op

instance instRestrictPresheafAdditive : (restrictPresheaf.{w} u).Additive := by
  unfold restrictPresheaf
  infer_instance

instance instRestrictPresheafLimits : PreservesFiniteLimits (restrictPresheaf.{w} u) := by
  unfold restrictPresheaf
  infer_instance

instance instRestrictPresheafColimits : PreservesFiniteColimits (restrictPresheaf.{w} u) := by
  unfold restrictPresheaf
  infer_instance

variable [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]

/-- Restriction along a continuous functor which lifts covers preserves the maps inverted by
sheafification. -/
theorem isIso_restrict [u.IsContinuous J K] [u.IsCocontinuous J K]
    [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasPointwiseRightKanExtension F]
    {E M : DerivedCategory (Dᵒᵖ ⥤ AddCommGrpCat.{w})} (f : E ⟶ M)
    (hf : IsIso ((presheafToSheaf K AddCommGrpCat.{w}).mapDerivedCategory.map f)) :
    IsIso ((presheafToSheaf J AddCommGrpCat.{w}).mapDerivedCategory.map
      ((restrictPresheaf u).mapDerivedCategory.map f)) := by
  rw [isIso_map_iff] at hf ⊢
  intro n
  have h := hf n
  let e := u.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{w} J K
  have h1 : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((restrictPresheaf u).map ((homologyFunctor _ n).map f))) :=
    (NatIso.isIso_map_iff e ((homologyFunctor _ n).map f)).mpr
      (inferInstanceAs (IsIso ((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map
        ((presheafToSheaf K AddCommGrpCat.{w}).map ((homologyFunctor _ n).map f)))))
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    ((restrictPresheaf u).mapDerivedCategoryHomologyIso n)
      (presheafToSheaf J AddCommGrpCat.{w})) f).mpr h1

/-- Restriction along a functor with exact left Kan extension preserves descent. A map from a
complex killed by sheafification is transposed to a map from its left Kan extension, which is
killed as well. -/
theorem local_restrict [u.IsContinuous J K]
    [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasLeftKanExtension F]
    (hl : PreservesFiniteLimits
      (u.op.lan : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Dᵒᵖ ⥤ AddCommGrpCat.{w})))
    {E : DerivedCategory (Dᵒᵖ ⥤ AddCommGrpCat.{w})}
    (hE : IsLocalComplex (presheafToSheaf K AddCommGrpCat.{w}) E) :
    IsLocalComplex (presheafToSheaf J AddCommGrpCat.{w})
      ((restrictPresheaf u).mapDerivedCategory.obj E) := by
  let l : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Dᵒᵖ ⥤ AddCommGrpCat.{w}) := u.op.lan
  let b : l ⊣ restrictPresheaf u := u.op.lanAdjunction AddCommGrpCat.{w}
  have := b.isLeftAdjoint
  have : PreservesFiniteLimits l := hl
  have : PreservesFiniteColimits l := by
    have := b.leftAdjoint_preservesColimits
    exact PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} l
  have : l.Additive := l.additive_of_preserves_binary_products
  let R := u.sheafPushforwardContinuous AddCommGrpCat.{w} J K
  let c : l ⋙ presheafToSheaf K AddCommGrpCat.{w} ⊣
      R ⋙ sheafToPresheaf J AddCommGrpCat.{w} :=
    b.comp (sheafificationAdjunction K AddCommGrpCat.{w})
  intro T hT g
  apply (b.mapDerivedCategory.homEquiv T E).symm.injective
  have hz : IsZero ((presheafToSheaf K AddCommGrpCat.{w}).mapDerivedCategory.obj
      (l.mapDerivedCategory.obj T)) := by
    rw [isZero_map_iff] at hT ⊢
    intro n
    have h : IsZero ((presheafToSheaf K AddCommGrpCat.{w}).obj
        (l.obj ((homologyFunctor _ n).obj T))) := by
      rw [IsZero.iff_id_eq_zero]
      apply (c.homEquiv ((homologyFunctor _ n).obj T) _).injective
      apply ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv
        ((homologyFunctor _ n).obj T) (R.obj _)).symm.injective
      exact (hT n).eq_of_src _ _
    exact h.of_iso ((presheafToSheaf K AddCommGrpCat.{w}).mapIso
      ((l.mapDerivedCategoryHomologyIso n).app T))
  rw [hE _ hz ((b.mapDerivedCategory.homEquiv T E).symm g)]
  exact (hE _ hz _).symm

variable [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]

/-- Restriction to a dense subsite preserves derived sections of complexes of sheaves. -/
theorem local_restrict_dense [u.IsDenseSubsite J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsEquivalence]
    (Y : DerivedCategory (Sheaf K AddCommGrpCat.{w})) :
    IsLocalComplex (presheafToSheaf J AddCommGrpCat.{w})
      ((restrictPresheaf u).mapDerivedCategory.obj
        ((sheafToPresheaf K AddCommGrpCat.{w}).rightDerivedFunctor.obj Y)) := by
  exact local_of_equivalence (sheafificationAdjunction J AddCommGrpCat.{w})
    (sheafToPresheaf K AddCommGrpCat.{w}) (restrictPresheaf u)
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K) (Iso.refl _) Y

end Restriction

section Exact

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)

/-- Left Kan extension of abelian presheaves is exact if each comma category has, below every
object, an object which maps to everything mapping there, by at most one arrow to any target. -/
theorem lan_exact [UnivLE.{max u₁ v₂, w}] [UnivLE.{v₁, w}]
    [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{w}, u.op.HasPointwiseLeftKanExtension F]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow u.op X) AddCommGrpCat.{w}]
    (h : ∀ (V : D) (x : StructuredArrow V u), ∃ W : StructuredArrow V u,
      (∀ {y : StructuredArrow V u}, (y ⟶ x) → Nonempty (W ⟶ y)) ∧
        ∀ {y : StructuredArrow V u} (q q' : W ⟶ y), q = q') :
    PreservesFiniteLimits
      (u.op.lan : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Dᵒᵖ ⥤ AddCommGrpCat.{w})) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Y
  have hp := fun x ↦ h Y.unop x
  have : HasColimitsOfShape (StructuredArrow Y.unop u)ᵒᵖ AddCommGrpCat.{w} :=
    hasColimitsOfShape_of_equivalence (structuredArrowOpEquivalence u Y.unop).symm
  have : HasExactColimitsOfShape (StructuredArrow Y.unop u)ᵒᵖ AddCommGrpCat.{w} := by
    refine Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
      (J := (StructuredArrow Y.unop u)ᵒᵖ) (A := AddCommGrpCat.{w}) ?_ ?_
    · intro x y z a b
      obtain ⟨W, hW, hs⟩ := hp x.unop
      obtain ⟨q₁⟩ := hW a.unop
      obtain ⟨q₂⟩ := hW b.unop
      exact ⟨op W, q₁.op, q₂.op, Quiver.Hom.unop_inj (hs _ _)⟩
    · intro x y a b
      obtain ⟨W, hW, hs⟩ := hp x.unop
      obtain ⟨q⟩ := hW a.unop
      exact ⟨op W, q.op, Quiver.Hom.unop_inj (hs _ _)⟩
  have : HasExactColimitsOfShape (CostructuredArrow u.op Y) AddCommGrpCat.{w} :=
    HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence u Y.unop)
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit AddCommGrpCat.{w} u.op Y).symm

end Exact

end Masullo.Foundations.PrismaticSite.ArcTopology
