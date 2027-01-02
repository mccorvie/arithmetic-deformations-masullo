module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProjection
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Counting the underlying closed points in finite fibres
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
variable {U B : Scheme.{0}} (s : U ⟶ pt) (t : B ⟶ pt)

local notation "o" => IsLocalRing.closedPoint ℂ

private theorem closed_section [IsSeparated s] (x : C(s)) : IsClosedImmersion x.val := by
  have : IsClosedImmersion (x.val ≫ s) := x.property.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 pt))
  exact IsClosedImmersion.of_comp x.val s

theorem complex_closed [IsSeparated s] (x : C(s)) : IsClosed ({x.val o} : Set U) := by
  have := closed_section s x
  have e : Set.range x.val = {x.val o} := by
    ext z
    exact ⟨fun ⟨a, h⟩ => h.symm.trans (congrArg x.val.base (Subsingleton.elim a _)),
      fun h => ⟨o, (show z = x.val o from h).symm⟩⟩
  rw [← e]
  exact x.val.isClosedMap.isClosed_range

/-- On separated complex schemes a rational point is determined by
its underlying point. -/
theorem complex_injective [IsSeparated s] : Function.Injective (fun x : C(s) => x.val o) := by
  intro x y e
  have := closed_section s y
  obtain ⟨i, hi⟩ := (y.val.exists_comp_eq_iff_mem_range x.val).mpr ⟨o, e.symm⟩
  have h : i = 𝟙 pt := by
    rw [← Category.comp_id i, ← y.property, ← Category.assoc, hi, x.property, y.property]
  exact Subtype.ext (hi.symm.trans (by rw [h, Category.id_comp]))

variable (f : U ⟶ B)

/-- Finite fibres of the classical map have exactly the cardinality
of the scheme-theoretic sets of points, even at ramification. -/
theorem point_fibre_count (hf : f ≫ t = s) [IsSeparated s] [IsSeparated t] [LocallyOfFiniteType s]
    [IsFinite f] (y : C(t)) : ((pointMap f hf) ⁻¹' {y}).Finite ∧
      Nat.card ((pointMap f hf) ⁻¹' {y}) = Nat.card (f ⁻¹' {y.val o}) := by
  have he (x : C(s)) : ((pointMap f hf) x).val o = f (x.val o) := by rw [pointMap_apply]; rfl
  let g : ((pointMap f hf) ⁻¹' {y}) → (f ⁻¹' {y.val o}) := fun x =>
    ⟨x.val.val o, (he x.val).symm.trans (congrArg (fun z : C(t) => z.val o)
      (show (pointMap f hf) x.val = y from x.property))⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x z h
      exact Subtype.ext (complex_injective s (congrArg Subtype.val h))
    · intro x
      have hx : IsClosed ({x.val} : Set U) := isClosed_of_subset_discrete_closed
        (Set.singleton_subset_iff.mpr x.property) (f.isDiscrete_preimage_singleton _)
        ((complex_closed t y).preimage f.continuous)
      obtain ⟨z, hz⟩ := closed_lift s _ hx
      have h : (pointMap f hf) z = y := complex_injective t
        ((he z).trans ((congrArg f.base hz).trans x.property))
      exact ⟨⟨z, h⟩, Subtype.ext hz⟩
  let e := Equiv.ofBijective g hg
  have : Finite (f ⁻¹' {y.val o}) := f.finite_preimage_singleton _
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm), Nat.card_congr e⟩

theorem unramified_points (hf : f ≫ t = s) (V : B.Opens) [Etale (f ∣_ V)] :
    IsLocalHomeomorphOn (pointMap f hf) {x | ((pointMap f hf) x).val o ∈ V} := by
  let i := (f ⁻¹ᵁ V).ι
  let a := pointMap i (t := s) rfl
  have h : (f ∣_ V) ≫ V.ι ≫ t = i ≫ s := by rw [← Category.assoc, morphismRestrict_ι,
    Category.assoc, hf]
  have e : ⇑(pointMap f hf) ∘ a = ⇑(pointMap V.ι (t := t) rfl) ∘ ⇑(pointMap (f ∣_ V) h) := by
    funext x
    apply Subtype.ext
    simp only [Function.comp_apply, a, pointMap_apply, Category.assoc, morphismRestrict_ι, i]
  have hh : IsLocalHomeomorph (⇑(pointMap f hf) ∘ a) := by
    rw [e]
    exact (isLocalHomeomorph_pointMap V.ι rfl).comp (isLocalHomeomorph_pointMap (f ∣_ V) h)
  apply (hh.isLocalHomeomorphOn.of_comp_right
    (isLocalHomeomorph_pointMap i rfl).isLocalHomeomorphOn).mono
  intro x hx
  change ((pointMap f hf) x).val o ∈ V at hx
  rw [pointMap_apply] at hx
  obtain ⟨z, hz⟩ := pointMap_lift i (t := s) rfl x ⟨⟨x.val o, hx⟩, rfl⟩
  exact ⟨z, Set.mem_univ z, hz⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
