module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Algebra.Category.Grp.Limits
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Opens_Imports

/-!
# Local homeomorphisms and the classical site

Covers are jointly surjective. Local inverses give the covering sieve
needed to apply the comparison lemma to open subsets.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits TopologicalSpace

/-- The property cutting out the classical étale spaces in the slice. -/
@[expose] public def localHomeo : MorphismProperty TopCat.{0} :=
  fun _ _ f ↦ IsLocalHomeomorph f

public instance localHomeoMultiplicative : localHomeo.IsMultiplicative where
  id_mem X := (Homeomorph.refl X).isLocalHomeomorph
  comp_mem f g hf hg := IsLocalHomeomorph.comp (g := ⇑g) (f := ⇑f) hg hf

public instance localHomeoIso : localHomeo.RespectsIso := by
  apply MorphismProperty.respectsIso_of_isStableUnderComposition
  intro X Y f hf
  have : IsIso f := hf
  exact (TopCat.homeoOfIso (asIso f)).isLocalHomeomorph

public instance localHomeoCancel : localHomeo.HasOfPostcompProperty localHomeo where
  of_postcomp f g hg hfg :=
    IsLocalHomeomorph.of_comp (f := ⇑f) (g := ⇑g) hfg hg f.hom.continuous

public instance localHomeoBaseChange : localHomeo.IsStableUnderBaseChange where
  of_isPullback {X Y P S f g a b} sq hg := by
    have h : IsLocalHomeomorph g := hg
    let e := sq.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype g f
    have w : e.hom ≫ TopCat.pullbackSnd g f = b := by
      rw [Iso.trans_hom, Category.assoc, TopCat.pullbackIsoProdSubtype_hom_snd,
        sq.isoPullback_hom_snd]
    rw [← w]
    exact (h.pullback_snd f.hom.continuous).comp (TopCat.homeoOfIso e).isLocalHomeomorph

local notation "Loc(" X ")" => localHomeo.Over ⊤ X

section Covers

private theorem lift_pair {X : TopCat.{0}} {U V W : Loc(X)} (f : V ⟶ U) (g : W ⟶ U)
    (v : V.left) (w : W.left) (h : f.left v = g.left w) :
    ∃ p : (pullback f g).left, (pullback.fst f g).left p = v ∧ (pullback.snd f g).left p = w := by
  let F := MorphismProperty.Over.forget localHomeo ⊤ X
  have sq := (((IsPullback.of_hasPullback f g).map F).map (Over.forget X)).map (forget TopCat)
  exact Types.exists_of_isPullback sq v w h

/-- The classical topology on local homeomorphisms over a space. -/
@[expose] public def localTopology (X : TopCat.{0}) : GrothendieckTopology Loc(X) where
  sieves U := {S | ∀ x : U.left, ∃ (V : Loc(X)) (f : V ⟶ U), S f ∧ x ∈ Set.range f.left}
  top_mem' U x := ⟨U, 𝟙 U, trivial, x, rfl⟩
  pullback_stable' U V S f h x := by
    obtain ⟨W, g, hg, w, hw⟩ := h (f.left x)
    obtain ⟨p, hp, -⟩ := lift_pair f g x w hw.symm
    refine ⟨_, pullback.fst f g, ?_, p, hp⟩
    change S (pullback.fst f g ≫ f)
    rw [pullback.condition]
    exact S.downward_closed hg _
  transitive' U S h R hr x := by
    obtain ⟨V, f, hf, v, rfl⟩ := h x
    obtain ⟨W, g, hg, w, rfl⟩ := hr hf v
    exact ⟨_, g ≫ f, hg, w, rfl⟩

end Covers

section Basis

variable (X : TopCat.{0})

/-- An open set as its inclusion in the classical space. -/
@[expose] public def openBasis : Opens X ⥤ Loc(X) where
  obj U := MorphismProperty.Over.mk ⊤ U.inclusion' U.isOpenEmbedding.isLocalHomeomorph
  map i := MorphismProperty.Over.homMk ((Opens.toTopCat X).map i) rfl trivial
  map_id U := MorphismProperty.Over.Hom.ext ((Opens.toTopCat X).map_id U)
  map_comp i j := MorphismProperty.Over.Hom.ext ((Opens.toTopCat X).map_comp i j)

public instance openBasisFaithful : (openBasis X).Faithful :=
  ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩

public instance openBasisFull : (openBasis X).Full where
  map_surjective {U V} f := by
    have he (x : U) : (f.left x).val = x.val :=
      DFunLike.congr_fun (congrArg (fun a : (Opens.toTopCat X).obj U ⟶ X ↦ a.hom)
        (MorphismProperty.Over.w f)) x
    have h : U ≤ V := fun x hx ↦ Set.mem_of_eq_of_mem (he ⟨x,hx⟩).symm (f.left ⟨x,hx⟩).property
    exact ⟨homOfLE h, MorphismProperty.Over.Hom.ext (TopCat.ext fun x ↦ Subtype.ext (he x).symm)⟩

public instance openBasisCover : (openBasis X).IsCoverDense (localTopology X) where
  is_cover U x := by
    have h : IsLocalHomeomorph U.hom := U.prop
    let p : U.left ⟶ X := U.hom
    let e := (show IsLocalHomeomorph p from h).localInverseAt x
    let V : Opens X := ⟨e.source, e.open_source⟩
    let i : (Opens.toTopCat X).obj V ⟶ U.left :=
      TopCat.ofHom ⟨fun y : V ↦ e y.val, continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩
    have hi : i ≫ U.hom = V.inclusion' :=
      TopCat.ext fun y ↦ h.apply_localInverseAt_of_mem y.property
    let j : (openBasis X).obj V ⟶ U := MorphismProperty.Over.homMk i hi trivial
    exact ⟨_, j, Presieve.in_coverByImage (openBasis X) (Y := V) j,
      ⟨U.hom x, h.apply_self_mem_localInverseAt_source⟩, h.localInverseAt_apply_self (x := x)⟩

/-- The open subsets form a dense subsite with precisely their usual covers. -/
public instance openBasisDense :
    (openBasis X).IsDenseSubsite (Opens.grothendieckTopology X) (localTopology X) where
  functorPushforward_mem_iff {U S} := by
    constructor
    · intro h x hx
      obtain ⟨W, g, ⟨V, i, j, hi, rfl⟩, w, hw⟩ := h ⟨x,hx⟩
      have e : (j.left w).val = x := congrArg Subtype.val hw
      exact ⟨V, i, hi, Set.mem_of_eq_of_mem e.symm (j.left w).property⟩
    · intro h x
      obtain ⟨V, i, hi, hx⟩ := h x.val x.property
      exact ⟨_, (openBasis X).map i, Presieve.image_mem_functorPushforward _ _ hi,
        ⟨x.val,hx⟩, rfl⟩

/-- Restriction along the open basis identifies abelian sheaves on the two sites. -/
public def openSheafEquiv : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{1} ≌
    Sheaf (localTopology X) AddCommGrpCat.{1} :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (openBasis X) _

end Basis

end Masullo.Complete.EtaleToClassicalSite
