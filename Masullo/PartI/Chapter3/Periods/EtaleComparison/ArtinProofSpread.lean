module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTrivial
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPropagation
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

/-!
# A connected algebraic fibre over one complex point suffices
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal


section
variable {U : Scheme.{0}} (p : U ⟶ pt) [Smooth p]

private theorem hit_open (V : U.Opens) (x : U) (hx : x ∈ V) :
    ∃ y : C(p), y.val (IsLocalRing.closedPoint ℂ) ∈ V := by
  have : Nonempty V.toScheme := ⟨⟨x, hx⟩⟩
  obtain ⟨z⟩ := nonempty_complexPointSpace (V.ι ≫ p)
  refine ⟨pointMap V.ι rfl z, ?_⟩
  rw [pointMap_apply]
  exact (z.val (IsLocalRing.closedPoint ℂ)).property

/-- For a smooth scheme, connectedness of complex points implies
integrality. A nonempty open and its nonempty open complement would
both have complex points. -/
theorem integral_of_complex [ConnectedSpace C(p)] : IsIntegral U := by
  have : Nonempty U :=
    ⟨(Classical.arbitrary C(p)).val (IsLocalRing.closedPoint ℂ)⟩
  have : PreconnectedSpace U := by
    apply preconnectedSpace_iff_clopen.mpr
    intro V hv
    let W := {y : C(p) | y.val (IsLocalRing.closedPoint ℂ) ∈ V}
    have hw : IsClopen W :=
      ⟨isOpen_compl_iff.mp (classical_open p ⟨Vᶜ, hv.isClosed.isOpen_compl⟩),
        classical_open p ⟨V, hv.isOpen⟩⟩
    rcases isClopen_iff.mp hw with h | h
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y, hy⟩ := hit_open p ⟨V, hv.isOpen⟩ x hx
      exact (Set.notMem_empty y) (h ▸ (show y ∈ W from hy))
    · right
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      obtain ⟨y, hy⟩ := hit_open p ⟨Vᶜ, hv.isClosed.isOpen_compl⟩ x hx
      exact hy (show y ∈ W from h.symm ▸ Set.mem_univ _)
  have : ConnectedSpace U := { toNonempty := inferInstance }
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth p

end

section
variable {U S Y : Scheme.{0}} (f : U ⟶ S) (t : S ⟶ pt)
local notation "π" => pointMap f (t := t) rfl

private theorem fibre_criterion [SmoothOfRelativeDimension 1 f] (y : C(t)) :
    IsIntegral (pullback f y.val) ↔ IsConnected ((π) ⁻¹' {y}) := by
  let p := pullback.snd f y.val
  have := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨e⟩ := fibre_homeo f t _ p y (.of_hasPullback _ _)
  rw [isConnected_iff_connectedSpace, ← e.connectedSpace_iff]
  constructor
  · intro h
    exact { toPreconnectedSpace := preconnected_curve p, toNonempty := nonempty_complexPointSpace p }
  · intro h
    exact integral_of_complex p

variable (i : Y ⟶ U) [Etale i] [Surjective i]
local notation "ρ" => pointMap i (s := (i ≫ f) ≫ t) (t := f ≫ t) (Eq.symm (Category.assoc i f t))

private theorem fibre_composite (y : C(t)) :
    pointMap (i ≫ f) (t := t) rfl ⁻¹' {y} = (ρ) ⁻¹' ((π) ⁻¹' {y}) := by
  have h : ⇑(pointMap (i ≫ f) (t := t) rfl) = ⇑(π) ∘ (ρ) := by
    funext z
    apply Subtype.ext
    erw [Function.comp_apply, pointMap_apply, pointMap_apply, pointMap_apply]
    exact (Category.assoc z.val i f).symm
  rw [h, Set.preimage_comp]

/-- On a family over a classically preconnected base, integrality
of the fibres of the translated cover can be tested at one point. -/
theorem integral_over_one [Smooth t] [PreconnectedSpace C(t)] (hf : IsElementaryFibration f)
    {D : Type} [AddCommGroup D] (a : DeckAction i D)
    (x : C(t)) (hx : IsIntegral (pullback (i ≫ f) x.val)) :
    ∀ y : C(t), IsIntegral (pullback (i ≫ f) y.val) := by
  have := fibration_dimension f hf
  have : SmoothOfRelativeDimension 1 (i ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) (i ≫ f))
  have hs : Function.Surjective (ρ) := fun z => pointMap_lift i _ z (i.surjective _)
  have hc : IsCoveringMap (ρ) := (DeckAction.realize i a (Eq.symm (Category.assoc i f t))).cover
    _ _ (isLocalHomeomorph_pointMap i _) hs
  have h := (fibre_criterion (i ≫ f) t x).mp hx
  rw [fibre_composite] at h
  intro y
  apply (fibre_criterion (i ≫ f) t y).mpr
  rw [fibre_composite]
  refine ⟨?_, preconnected_over_one (π) (trivial_families f t hf) (smooth_basis t)
    (ρ) hc x h.isPreconnected y⟩
  obtain ⟨W, j, p, hp, sq⟩ := fibre_fibration hf y.val
  obtain ⟨u⟩ := fibre_homeo f t j p y sq
  have := curve_connected p hp
  obtain ⟨z⟩ := ConnectedSpace.toNonempty (α := C(p))
  obtain ⟨w, hw⟩ := hs (u z).val
  exact ⟨w, by rw [Set.mem_preimage, hw]; exact (u z).property⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
