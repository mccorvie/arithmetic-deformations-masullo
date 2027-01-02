module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofComparison
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofValues
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Testing the local conditions at closed points

The union of images of arrows in a sieve is open. If its complement
is nonempty it has a closed point by the Jacobson property. This works
for arbitrary étale objects over a locally finite type complex scheme.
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

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => localTopology C(s)

section
variable [LocallyOfFiniteType s]

include s in
/-- Closed points suffice to test whether a sieve covers. -/
theorem cover_of_closed {U : X.Etale} (S : Sieve U)
    (h : ∀ x : U.left, IsClosed ({x} : Set U.left) →
      ∃ (V : X.Etale) (i : V ⟶ U), S i ∧ x ∈ Set.range i.left) :
    S ∈ (J) U := by
  let Z : Set U.left := {x | ∃ (V : X.Etale) (i : V ⟶ U), S i ∧ x ∈ Set.range i.left}
  have ho : IsOpen Z := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V, i, hi, hx⟩
    have : Etale (i.left ≫ U.hom) := by erw [MorphismProperty.Over.w i]; infer_instance
    have : Etale i.left := Etale.of_comp i.left U.hom
    exact ⟨_, fun _ hy => ⟨V, i, hi, hy⟩, i.left.isOpenMap.isOpen_range, hx⟩
  have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace (U.hom ≫ s)
  apply (mem_smallEtaleTopology_iff S).mpr
  intro x
  change x ∈ Z
  by_contra hx
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (show Zᶜ.Nonempty from ⟨x, hx⟩) ho.isClosed_compl.isLocallyClosed
  exact hy (h y hc)

/-- The map from the constant presheaf is always locally injective.
For a nonempty chart a single complex point detects equality. -/
theorem constants_injective (A : Ab₁) :
    Presheaf.IsLocallyInjective J (constants K (realize s) A) := by
  constructor
  rintro ⟨U⟩ a b hab
  apply (mem_smallEtaleTopology_iff _).mpr
  intro x
  have : Nonempty U.left := ⟨x⟩
  obtain ⟨z⟩ := nonempty_complexPointSpace (X := U.left) (U.hom ≫ s)
  exact ⟨U, 𝟙 _, constant_injective A (U := (realize s).obj U) z hab, x, rfl⟩

end

/-- Existence of algebraic étale neighbourhoods with preconnected
classical total space. Only the neighbourhoods need be preconnected. -/
@[expose] def ConnectedCharts : Prop :=
  ∀ (U : X.Etale) (x : U.left), IsClosed ({x} : Set U.left) →
    ∃ (V : X.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧
      PreconnectedSpace (complexPointSpace (V.hom ≫ s))

/-- Constancy on preconnected neighbourhoods supplies étale local
surjectivity, without a global connectedness hypothesis. -/
theorem constants_surjective [LocallyOfFiniteType s] (A : Ab₁) (c : ConnectedCharts s) :
    Presheaf.IsLocallySurjective J (constants K (realize s) A) := by
  constructor
  intro U a
  apply cover_of_closed s
  intro x hx
  obtain ⟨V, i, hi, hv⟩ := c U x hx
  have : PreconnectedSpace ((realize s).obj V).left := hv
  have : Nonempty V.left := ⟨hi.choose⟩
  obtain ⟨z⟩ := nonempty_complexPointSpace (X := V.left) (V.hom ≫ s)
  obtain ⟨f, hf⟩ := section_values A (U := (realize s).obj U) a
  let g := (realize s).map i
  have hg : IsLocallyConstant (fun y => f (g.left y)) :=
    f.isLocallyConstant.comp_continuous g.left.hom.continuous
  exact ⟨V, i, ⟨f (g.left z), hf g _ (fun y => hg.apply_eq_of_preconnectedSpace y z)⟩, hi⟩

/-- The degree-zero condition holds for locally finite type schemes
admitting such a basis of charts. -/
theorem constants_local [LocallyOfFiniteType s] (A : Ab₁) (c : ConnectedCharts s) :
    (J).W (constants K (realize s) A) :=
  ((J).W_iff_isLocallyBijective _).mpr
    ⟨constants_injective s A, constants_surjective s A c⟩

/-- Degree zero for arbitrary constant coefficients, allowing empty
and disconnected complex fibres. -/
theorem imageClass_zero [LocallyOfFiniteType s] (A : Ab₁) (c : ConnectedCharts s) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) 0) :=
  imageClass_of_local s A 0 (constants_local s A c) (fun i hi => (Nat.not_lt_zero i hi).elim)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
