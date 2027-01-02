module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Ordinary
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Restriction

/-!
# Pinning the constant projection to the universal cone

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Use the ordinal resolution marking of the universal algebra. Its value on
the **whole constant diagram** is specified by the augmentation, followed
by inclusion into alternating cochains. Project to normalized cochains
only after making this identification.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open Masullo.ADIV.PrimeComparison RelativeTower

variable (R : Type) [CommRing R]
local notation "T" => RelativeTower.universal R
local notation "U" => TotalLoc.underlying R
local notation "C" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "c" => TotalFamily.cone (T) ≫ CategoryTheory.Functor.map (ihom (nerve (C))) (U)


local notation "Δ" => SimplexCategory
local notation "constF" => (Functor.const Δ : (CommAlgCat R : Type 1) ⥤ C)
local notation "p₀" => nerveMap (constF)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : (ULift SimplexCategory : Type 1))
local notation "F₀" => TotalFamily.functor (T)
local notation "d₀" => toCAlg (CommRingCat.of R)
local notation "A₀" => (F₀) ≫ (U)
local notation "M₀" => nerveMap (AC) ≫ toSingleton R
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (p₀)) (One))

@[expose] def restricted := restrict (T) (constF)

theorem constant_projection_equiv :
    (legMap (restricted R).cone (restricted R).over (ULift.up.{1} (⦋0⦌ : Δ))).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  let T' := restricted R
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  let y := (DiscreteResolution.toCAlg (CommRingCat.of R)).app (op ⦋0⦌) (nerveEquiv.symm X)
  have h := over_at T'.over X
  have h' : join.inr Δ[0] _ ≫ T'.cone ≫ evalAt (nerveEquiv.symm X) _ = SSet.const y := by
    refine h.trans ?_
    have e : nerveMap ((AlgebraTotalization.levels (R := CommRingCat.of R) (Functor.const Δ ⋙ inputs R)).obj X) =
        SSet.const (nerveEquiv.symm X) := by
      ext n x
      exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; rfl)
    exact (congrArg (· ≫ DiscreteResolution.toCAlg (CommRingCat.of R)) e).trans (const_comp _ _)
  have hE := equivalence_of_constant (T'.isLimit_at X) y h'
    (nerveEquiv.symm (ULift.up.{1} (⦋0⦌ : SimplexCategory)))
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr hE
  rw [Edge.map_edge]
  have ha := legMap_edge T'.cone T'.over (ULift.up.{1} (⦋0⦌ : SimplexCategory))
  refine (congrArg (fun z => (evalAt (nerveEquiv.symm X) _).app (op ⦋1⦌) z) ha).trans ?_
  let k := nerveEquiv.symm (ULift.up.{1} (⦋0⦌ : Δ))
  exact congrArg (fun z => (evalAt (nerveEquiv.symm X) _).app (op ⦋1⦌) z)
    (leg_join T'.cone k)

/-- The projection from the actual cone of the universal algebra family. -/
@[expose] def projection : Edge pt(p₀ ≫ F₀) pt(d₀) :=
  (legMap (restricted R).cone (restricted R).over (ULift.up.{1} (⦋0⦌ : Δ))).ofEq
    (congrArg (ihomObj₀Equiv _ _).symm (restrict_functor (T) (constF))) rfl

theorem projection_edge :
    (projection R).edge = ((pre (p₀)).app _).app _
      (((joinLeg (k₀)).map (T).cone).edge) :=
  (legMap_edge (restricted R).cone (restricted R).over (ULift.up.{1} (⦋0⦌ : Δ))).trans
    (leg_join (restricted R).cone (k₀))

@[expose] def projected : Edge
    (((pre (p₀)).app (One)).app _ pt(A₀)) pt(discreteUnderlying (CommRingCat.of R)) :=
  ((projection R).map ((ihom (nerve (CommAlgCat R : Type 1))).map (U))).ofEq
    ((post_vertex _ _).trans ((congrArg (ihomObj₀Equiv _ _).symm (Category.assoc _ _ _)).trans
      (pre_app_app_ihomObj₀Equiv_symm _ _).symm))
    (post_vertex _ _)

theorem projected_equiv : (projected R).IsEquivalence := by
  have h : (projection R).IsEquivalence :=
    (Edge.isEquivalence_ofEq_iff _ _).mpr (constant_projection_equiv R)
  exact (Edge.isEquivalence_ofEq_iff _ _).mpr
    (h.map ((ihom (nerve (CommAlgCat R : Type 1))).map (U)))

/-- The prescribed isomorphism on all constants, using the actual zero leg. -/
@[expose] def pin : (res).obj H(A₀) ≅ (res).obj H(M₀) :=
  edgeIsoOf (projected R) (projected_equiv R) ≪≫
    (edgeIsoOf (toUnderlying R) (toUnderlying_equiv R)).symm ≪≫
    edgeIsoOf (toModule R) (toModule_equiv R) ≪≫ edgeIsoOf (toAlternating R) (toAlternating_equiv R)

@[expose] def pinned : H(A₀) ≅ H(M₀) :=
  (prescribe_alternating (R := R) (pin R)).choose

theorem pinned_restriction : (res).map (pinned R).hom = (pin R).hom :=
  (prescribe_alternating (R := R) (pin R)).choose_spec

@[expose] def output : diagram (A₀) ⋙ oneToDerived (CommRingCat.of R) ≅ (AC) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (readIso (pinned R)) _ ≪≫ seeChains R (AC)

end Masullo.Complete.EInfinity.CoherentNormalization
