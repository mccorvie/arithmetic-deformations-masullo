module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SharpResidue_Algebra
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-!
# Sharp modulo p on the Laurent pair and its overlap

Paper: Complete I.3.5.3.1, pp. 102–103.
The identifications of tilted rational localizations and the comparison
of mixed residues with ordinary sections are separate inputs. The resulting
three sharp maps commute with the restrictions of the completed plus rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TauCeti Huber
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

namespace SharpResidue

/-- A perfectoid pair over the coefficient field has p invertible, including
when its ambient ring is zero. -/
@[expose] def MixedPair.ofField {B : Type*} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [Perfectoid.IsPerfectoidTateRing p.val B] (Q : Huber.Pair B) (ι : c.C →+* B) :
    MixedPair p.val where
  carrier := B
  pair := Q
  unit := by
    rw [← map_natCast ι]
    exact (isUnit_iff_ne_zero.mpr (prime_field_ne_zero c)).map ι

namespace Comparison

variable {A E : Type*} [CommRing A] [TopologicalSpace A] [CommRing E]
  {D : Subring A} (X : Comparison p.val D E) (s : 𝒪[c.C] →+* X.mixed.pair.plus)

/-- Multiplication by a nonunit puts every mixed residue in the image
of reduced sharp, with a topologically nilpotent representative. -/
theorem liftWeighted (hs : Continuous s) (x : 𝒪[c.C]) (hx : ¬ IsUnit x)
    (z : ModP X.mixed.pair.plus p.val) :
    ∃ y : D, IsTopologicallyNilpotent (y : A) ∧
      X.sigma y = X.compare (Ideal.Quotient.mk _ (s x)) * X.compare z := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨u, hu, rfl⟩ := integer_nonunit_factors c hx
  have hn : IsTopologicallyNilpotent u :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (lt_of_le_of_ne (Valued.integer.norm_le_one u)
        (fun h => hu (Valued.integer.isUnit_iff_norm_eq_one.mpr h)))
  have ht : IsTopologicallyNilpotent (s u : X.mixed.carrier) :=
    (hn.map hs).map (φ := X.mixed.pair.plus.subtype) continuous_subtypeVal
  have hz : IsTopologicallyNilpotent ((s u * z : X.mixed.pair.plus) : X.mixed.carrier) := by
    rw [Subring.coe_mul, mul_comm]
    have hb := X.mixed.pair.isRingOfIntegralElements.le_powerBoundedSubring z.property
    exact (mem_powerBoundedSubring.mp hb).isTopologicallyNilpotent_mul ht
  obtain ⟨y, hy, he⟩ := X.liftProduct (s u) (s u * z) ht hz
  refine ⟨y, hy, he.trans ?_⟩
  rw [map_mul s, ← mul_assoc, map_mul (Ideal.Quotient.mk _), map_mul X.compare]

/-- The special case of the weighted lift at one gives the scalar required
by the characteristic p Laurent splitting. -/
theorem liftScalar (hs : Continuous s) (x : 𝒪[c.C]) (hx : ¬ IsUnit x) :
    ∃ y : D, IsTopologicallyNilpotent (y : A) ∧
      X.sigma y = X.compare (Ideal.Quotient.mk _ (s x)) := by
  simpa only [map_one, mul_one] using X.liftWeighted c s hs x hx 1

end Comparison
end SharpResidue

open SharpResidue

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {V W Z : (objects S).FullSubcategory}

local notation "M" => modPresheaf S Γ p.val
local notation "k" Y:max => modClass S Γ p.val (op Y)
local notation "m" Y:max => CommRingCat.Hom.hom (NatTrans.app (residueScalars S Γ c b) (op Y))

section Stages

variable {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages Z.obj I)
  {A : Type*} [CommRing A] [TopologicalSpace A] {D : Subring A}
  (X : Comparison p.val D ((modPresheaf S Γ p.val).obj (op Z)))

/-- Ordinary sections map to the mixed residues compatibly with their
canonical images in the presheaf modulo p. -/
@[expose] def SharpResidue.StageSquare : Prop :=
  ∀ i, ∃ τ : Γ.obj (op (J.F.obj i)) →+* ModP X.mixed.pair.plus p.val,
    ∀ z : Γ.obj (op (J.F.obj i)),
      X.compare (τ z) = modClass S Γ p.val (op Z) (stageMap S Γ (leg S J i) z)

/-- An isomorphism on residues supplies the stage squares by inversion. -/
theorem SharpResidue.stageSquare_of_bijective (h : Function.Bijective X.compare) :
    StageSquare S Γ J X := by
  let e := RingEquiv.ofBijective X.compare h
  intro i
  refine ⟨e.symm.toRingHom.comp ((k Z).comp (stageMap S Γ (leg S J i)).hom), fun z => ?_⟩
  exact e.apply_symm_apply _

/-- For either leg of the overlap, the mixed residue square can be checked
on ordinary sections when the comparison on the source is injective.
The same representative must compare to the section and its restriction. -/
theorem SharpResidue.residueSquare_of_stages {F : Type*} [CommRing F] [TopologicalSpace F]
    {H : Subring F} (Y : Comparison p.val H ((M).obj (op V)))
    (l : Z ⟶ V) (K : Stages V.obj I) (d : J.F ⟶ K.F) (hd : J.Represents K l.hom d)
    (g : Huber.Pair.Hom Y.mixed.pair X.mixed.pair)
    (hi : Function.Injective Y.compare)
    (hs : ∀ i (z : Γ.obj (op (K.F.obj i))), ∃ a : ModP Y.mixed.pair.plus p.val,
      Y.compare a = (k V) (stageMap S Γ (leg S K i) z) ∧
      X.compare (ModP.map p.val (g.toRingHom.restrict _ _ g.map_mem_plus) a) =
        (k Z) (stageMap S Γ (leg S J i) (Γ.map (d.app i).op z))) :
    ∀ a : ModP Y.mixed.pair.plus p.val,
      X.compare (ModP.map p.val (g.toRingHom.restrict _ _ g.map_mem_plus) a) =
        (M).map l.op (Y.compare a) := by
  intro a
  obtain ⟨t, ht⟩ := modClass_surjective S Γ p.val (op V) (Y.compare a)
  obtain ⟨i, z, rfl⟩ := stage_exists S Γ K t
  obtain ⟨w, hw, hg⟩ := hs i z
  have he : w = a := hi (hw.trans ht)
  rw [← he, hg, hw, modClass_map, stageMap_source_apply, stageMap_target_apply,
    map_leg S (f := l) hd]

end Stages

section Laurent

open UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B : Subring A) (f : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away f R]
  [CommRing H] [Algebra A H] [IsLocalization.Away f H]

local notation "T" => ({1, f * f} : Finset A)
local notation "Tl" => (Singleton.singleton f : Finset A)
local notation "Tr" => ({1} : Finset A)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Almost surjectivity of the binary
difference modulo p from three identifications of completed tilted plus rings.
The arrows on mixed residues must agree with the actual two restrictions on
sections. On the overlap the comparison also respects scalars and stages. -/
theorem differenceOfSharpResidue [PerfectRing A p.val] (hp0 : (p.val : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B)
    (hb : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T f H) (l : Z ⟶ V) (r : Z ⟶ W)
    {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages Z.obj I) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.locUniformSpace T f H w
    letI := P.isUniformAddGroup_locUniformSpace T f H w
    letI := P.isTopologicalRing_locUniformSpace T f H w
    let LL := P.completedPlusSubring B Tl 1 L d
    let RR := P.completedPlusSubring B Tr f R e
    let D := P.completedPlusSubring B T f H w
    let left := P.restrictionRingHom Tl 1 L d T f H w f (one_mul f).symm (by simp)
    let right := P.restrictionRingHom Tr f R e T f H w 1 (mul_one f).symm (by simp)
    ∀ (X : Comparison p.val LL ((M).obj (op V)))
      (Y : Comparison p.val RR ((M).obj (op W)))
      (U : Comparison p.val D ((M).obj (op Z))),
      X.Restriction U left ((M).map l.op).hom →
      Y.Restriction U right ((M).map r.op).hom →
      ∀ s : 𝒪[c.C] →+* U.mixed.pair.plus, Continuous s →
      (∀ x, U.compare (Ideal.Quotient.mk _ (s x)) = (m Z) (ULift.up x)) →
      StageSquare S Γ J U → Difference c S Γ b l r := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr f R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr f R e
  have _ := P.isTopologicalRing_locUniformSpace Tr f R e
  let _ := P.locUniformSpace T f H w
  have _ := P.isUniformAddGroup_locUniformSpace T f H w
  have _ := P.isTopologicalRing_locUniformSpace T f H w
  intro LL RR D left right X Y U rl rr s hs hscalar hstage
  refine differenceOfLaurent c S Γ b P B f L R H hp0 hI hb d e w l r J
    U.sigma U.locallyConstant ?_ ?_ ?_ ?_
  · intro x hx
    rw [← hscalar]
    exact U.liftScalar c s hs x hx
  · intro x hx i z
    obtain ⟨τ, hτ⟩ := hstage i
    obtain ⟨y, _, hy⟩ := U.liftWeighted c s hs x hx (τ z)
    exact ⟨y, by rw [hy, hscalar, hτ]⟩
  · exact fun a z hz => ⟨X.sigma a, (X.restrict U rl a z hz).symm⟩
  · exact fun a z hz => ⟨Y.sigma a, (Y.restrict U rr a z hz).symm⟩

end Laurent

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
