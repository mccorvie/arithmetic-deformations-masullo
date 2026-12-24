module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.Basic

/-!
# The finite-type étale subsite

For a locally noetherian scheme, the quasi-compact objects over the
base are stable under finite limits. The covering argument is local
on the source and also applies to non-separated étale objects.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

variable (X : Scheme.{0})

/-- Étale already implies locally of finite type. -/
@[expose] public def finiteType : ObjectProperty X.Etale := fun U ↦ QuasiCompact U.hom

/-- The finite-type site with its topology induced by the small étale site. -/
@[expose] public def finiteTopology : GrothendieckTopology (finiteType X).FullSubcategory :=
  (finiteType X).ι.restrictedTopology X.smallEtaleTopology

/-- The usual étale final object. -/
public def etaleTerminal : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  have : IsIso (Scheme.Etale.mk (𝟙 X)).hom := inferInstanceAs (IsIso (𝟙 X))
  isTerminalOfIsIsoHom (Scheme.Etale.mk (𝟙 X))

public instance finiteTypeTerminal :
    (finiteType X).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) where
  limitsOfShape_le U h := by
    let t : IsTerminal U := (ObjectProperty.limitsOfShape_isEmpty_iff _ _ _ |>.mp h).some
    let e := t.uniqueUpToIso (etaleTerminal X)
    let i := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso e
    have w : U.hom = i.hom := by
      have he : e.hom.left ≫ 𝟙 X = U.hom := MorphismProperty.Over.w e.hom
      exact he.symm.trans (Category.comp_id _)
    change QuasiCompact U.hom
    rw [w]
    exact quasiCompact_of_isIso i.hom

variable [IsLocallyNoetherian X]

public instance finiteTypePullbacks :
    (finiteType X).IsClosedUnderLimitsOfShape WalkingCospan where
  limitsOfShape_le := by
    rintro U ⟨p,h⟩
    let S := p.diag.obj WalkingCospan.one
    let V := p.diag.obj WalkingCospan.right
    let W := p.diag.obj WalkingCospan.left
    let g : V ⟶ S := p.diag.map WalkingCospan.Hom.inr
    let a : U ⟶ W := p.π.app .left
    let F := Scheme.Etale.forget X ⋙ Over.forget X
    have sq : IsPullback a.left (p.π.app .right).left
        (p.diag.map WalkingCospan.Hom.inl).left g.left :=
      IsPullback.of_isLimit_cone (isLimitOfPreserves F p.isLimit)
    have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian (Y := X) S.hom
    have : QuasiCompact (g.left ≫ S.hom) := by
      rw [MorphismProperty.Over.w g]
      exact h .right
    have hg := QuasiCompact.of_comp g.left S.hom
    have ha : QuasiCompact a.left :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip hg
    have : QuasiCompact W.hom := h .left
    change QuasiCompact U.hom
    rw [← MorphismProperty.Over.w a]
    infer_instance

public instance finiteTypeLimits : HasFiniteLimits (finiteType X).FullSubcategory :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

public instance finiteTypePreserves : PreservesFiniteLimits (finiteType X).ι :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- An affine open neighbourhood of any point is finite type over the base. -/
public instance finiteTypeCover : (finiteType X).ι.IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    apply (mem_smallEtaleTopology_iff _).mpr
    intro x
    obtain ⟨R, j, _, y, hy⟩ := U.left.exists_Spec_apply_eq x
    let V : (finiteType X).FullSubcategory :=
      ⟨Scheme.Etale.mk (j ≫ U.hom), inferInstanceAs (QuasiCompact (show Spec R ⟶ X from j ≫ U.hom))⟩
    let f : V.obj ⟶ U := MorphismProperty.Over.homMk j rfl trivial
    exact ⟨_, f, Presieve.in_coverByImage (finiteType X).ι (Y := V) f, y, hy⟩

public instance finiteTypeDense :
    (finiteType X).ι.IsDenseSubsite (finiteTopology X) X.smallEtaleTopology :=
  inferInstanceAs ((finiteType X).ι.IsDenseSubsite
    ((finiteType X).ι.restrictedTopology X.smallEtaleTopology) X.smallEtaleTopology)

/-- Joint surjectivity characterizes covering sieves in the finite-type site. -/
public theorem finite_cover_iff {U : (finiteType X).FullSubcategory} (S : Sieve U) :
    S ∈ finiteTopology X U ↔ ∀ x : U.obj.left, ∃ (V : (finiteType X).FullSubcategory)
      (f : V ⟶ U), S f ∧ x ∈ Set.range f.hom.left := by
  rw [← Functor.functorPushforward_mem_iff (finiteTopology X) X.smallEtaleTopology
    (finiteType X).ι, mem_smallEtaleTopology_iff]
  constructor
  · intro h x
    obtain ⟨W, g, ⟨V, i, j, hi, rfl⟩, w, hw⟩ := h x
    exact ⟨V, i, hi, j.left w, hw⟩
  · intro h x
    obtain ⟨V, f, hf, hx⟩ := h x
    exact ⟨_, (finiteType X).ι.map f, Presieve.image_mem_functorPushforward _ _ hf, hx⟩

/-- Affine objects inside the finite-type subsite. -/
@[expose] public def affine : ObjectProperty (finiteType X).FullSubcategory :=
  fun U ↦ IsAffine U.obj.left

public instance affineCover : (affine X).ι.IsCoverDense (finiteTopology X) where
  is_cover U := by
    apply (finite_cover_iff X _).mpr
    intro x
    obtain ⟨R, j, _, y, hy⟩ := U.obj.left.exists_Spec_apply_eq x
    let V : (finiteType X).FullSubcategory :=
      ⟨Scheme.Etale.mk (j ≫ U.obj.hom), inferInstanceAs (QuasiCompact (show Spec R ⟶ X from j ≫ U.obj.hom))⟩
    let A : (affine X).FullSubcategory := ⟨V, inferInstanceAs (IsAffine (Spec R))⟩
    let f : V ⟶ U := ObjectProperty.homMk (MorphismProperty.Over.homMk j rfl trivial)
    exact ⟨V, f, Presieve.in_coverByImage (affine X).ι (Y := A) f, y, hy⟩

/-- The affine basis is dense with its induced topology. -/
public theorem affine_dense : (affine X).ι.IsDenseSubsite
    ((affine X).ι.restrictedTopology (finiteTopology X)) (finiteTopology X) := by infer_instance

/-- The comparison lemma for the finite-type étale site. -/
public def finiteSheafEquiv : Sheaf (finiteTopology X) AddCommGrpCat.{1} ≌
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (finiteType X).ι _

end Masullo.Complete.EtaleToClassicalSite
