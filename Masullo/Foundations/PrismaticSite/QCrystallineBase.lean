module

public import Masullo.Foundations.PrismaticSite.Basic
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Prismatic.QDeRham
public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.DeltaRing.WittVector
import Masullo.Foundations.PrismaticSite.QCrystallineBase_Imports

/-!
# q-PD bases and the two cyclotomic parameters

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §§16–17.
We use a bounded prism to carry the δ-ring and its distinguished ideal.
The q-PD ideal is a separate argument. A base also remembers the map from
the initial Taylor pair and a concrete presentation of its residue ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

open TauCeti.QCrys

/-- Paper: BS Definition 16.2(3), p. 106. A uniform bound on higher Tor
against every module annihilated by the ideal of completion. -/
@[expose] def finiteCompleteTor (E : Type) [CommRing E] (I : Ideal E)
    (M : ModuleCat.{0} E) : Prop :=
  ∃ k : ℕ, ∀ N : ModuleCat.{0} E, (∀ a ∈ I, ∀ y : N, a • y = 0) →
    ∀ n : ℕ, k < n → IsZero (((Tor (ModuleCat E) n).obj M).obj N)

/-- Paper: BS Definition 16.2, p. 106. The conditions on a δ-pair over the
Taylor pair. The structure map is recorded on the base and on relative tests.
Both modules are derived complete. The Frobenius containment makes γ defined
on the entire ideal, and regularity gives uniqueness of the quotient. -/
structure IsQPD {p : ℕ} [Fact p.Prime] (P : BP.{0} p) (q : P.obj.carrier)
    (J : Ideal P.obj.carrier) : Prop where
  delta_q : DeltaRing.delta p q = 0
  sub_one : q - 1 ∈ J
  prismIdeal : P.obj.prism.ideal = Ideal.span {qInteger q p}
  regular : IsRegular (qInteger q p)
  ringComplete : IsDerivedComplete (Ideal.span {(p : P.obj.carrier), qInteger q p}) P.obj.carrier
  idealComplete : IsDerivedComplete (Ideal.span {(p : P.obj.carrier), qInteger q p}) J
  frobenius : J ≤ frobeniusPreimageIdeal p q
  gamma_mem : ∀ x ∈ J, gamma p q x ∈ J
  pRegular : IsLeftRegular (p : P.obj.carrier ⧸ Ideal.span {q - 1})
  tor : finiteCompleteTor P.obj.carrier (Ideal.span {(p : P.obj.carrier), qInteger q p})
    (ModuleCat.of P.obj.carrier (P.obj.carrier ⧸ Ideal.span {q - 1}))

section Principal

variable {E : Type} [CommRing E] [IsDomain E]

/-- A quotient by a nonzero element of a domain has complete Tor-amplitude
at most one, independently of the ideal of completion. -/
theorem finiteCompleteTor_principal {x : E} (hx : x ≠ 0) (I : Ideal E) :
    finiteCompleteTor E I (ModuleCat.of E (E ⧸ Ideal.span {x})) := by
  let J := Ideal.span {x}
  let e := LinearEquiv.funUnique (Fin 1) E E
  let f := J.mkQ.comp e.toLinearMap
  have hf : Function.Surjective f := J.mkQ_surjective.comp e.surjective
  have h : Submodule.map e.toLinearMap (LinearMap.ker f) = J := by
    rw [show LinearMap.ker f = Submodule.comap e.toLinearMap J by
      rw [show f = J.mkQ.comp e.toLinearMap from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  let a := LinearEquiv.toSpanSingletonOfInjective x (isRegular_iff_ne_zero.mpr hx).right
  let : Module.Flat E (LinearMap.ker f) :=
    Module.Flat.of_linearEquiv ((e.ofSubmodules _ J h).trans a.symm)
  refine ⟨1, fun N _ n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  exact (isZero_Tor_succ_of_flat (ModuleCat.of E (LinearMap.ker f)) N k).of_iso
    (torShiftIsoApp k (ModuleCat.of E (E ⧸ J)) f hf N)

end Principal

variable {p : Nat.Primes} [Fact p.val.Prime]

/-- Paper: BS Notation 16.1, p. 106. The prism of the Taylor δ-ring. -/
@[expose] def taylorPrism (p : Nat.Primes) [Fact p.val.Prime] : BP.{0} p.val :=
  letI := DeltaRing.qDeRham p.val
  ⟨PrismCat.of (Prism.qDeRham p.val), Prism.isBounded_qDeRham⟩

/-- Paper: BS Definition 16.12, p. 111. A base q-PD pair over the Taylor
pair, with the indicated quotient identified by a surjection onto V. -/
structure QBase (p : Nat.Primes) [Fact p.val.Prime] where
  P : BP.{0} p.val
  ι : taylorPrism p ⟶ P
  q : P.obj.carrier
  parameter : ι.hom.toRingHom (1 + PowerSeries.X) = q
  H : Ideal P.obj.carrier
  pair : IsQPD P q H
  V : CommRingCat.{0}
  reduce : P.obj.carrier →+* V
  onto : Function.Surjective reduce
  kernel : RingHom.ker reduce = H

/-- The coefficient ring D. -/
@[expose] def QBase.ring (b : QBase p) := CommRingCat.of b.P.obj.carrier

section Taylor

open PowerSeries

variable (p)
local notation "A" => PowerSeries (PadicInt p.val)

private theorem regular_mod_X : IsLeftRegular (p.val : A ⧸ Ideal.span {(X : A)}) := by
  let f : A ⧸ Ideal.span {(X : A)} →+* ℤ_[p.val] :=
    Ideal.Quotient.lift _ constantCoeff (fun a ha =>
      X_dvd_iff.mp (Ideal.mem_span_singleton.mp ha))
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr ha))
  intro a b h
  apply hinj
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℤ_[p.val]).mpr p.property.ne_zero)
  simpa only [map_mul, map_natCast] using congrArg f (show (p.val : _) * a = _ * b from h)

private theorem taylor_stable :
    letI := DeltaRing.qDeRham p.val
    let q : A := 1 + X
    ∀ h : IsRegular (qInteger q p.val), Ideal.span {(X : A)} ≤
      gammaIdeal h (Ideal.span {(X : A)}) := by
  let := DeltaRing.qDeRham p.val
  let q : A := 1 + X
  have hq : DeltaRing.delta p.val q = 0 := DeltaRing.delta_one_add_X_qDeRham
  have he : q - 1 = X := add_sub_cancel_left 1 X
  dsimp only
  intro h
  apply (span_le_gammaIdeal_iff h).mpr
  rintro _ (rfl : _ = X)
  have hm := sub_one_mem_frobeniusPreimageIdeal hq
  have hg := gamma_sub_one hq h
  rw [he] at hm hg
  refine ⟨Ideal.mem_span_singleton_self _, hm, ?_⟩
  rw [hg]
  apply Ideal.sub_mem _ (Ideal.mem_span_singleton_self _)
  rw [Ideal.mem_span_singleton, X_dvd_iff,
    DeltaRing.isDeltaMap_constantCoeff_qDeRham.map_delta, constantCoeff_X, DeltaRing.delta_zero]

/-- Paper: BS Example 16.9(1), p. 109. The initial q-PD pair has ideal (X)
and residue map given by the constant coefficient. -/
theorem taylor_pair : IsQPD (taylorPrism p) (1 + X) (Ideal.span {(X : A)}) := by
  let := DeltaRing.qDeRham p.val
  let q : A := 1 + X
  have he : q - 1 = X := add_sub_cancel_left 1 X
  have hr : IsRegular (qInteger q p.val) := by
    rw [← Prism.Orientation.qDeRham_gen]
    exact (Prism.Orientation.qDeRham p.val).isRegular
  have hc := (Prism.qDeRham p.val).isDerivedComplete
  rw [Prism.qDeRham_ideal, ← Ideal.span_union, Set.singleton_union] at hc
  let e := LinearEquiv.toSpanSingletonOfInjective (X : A)
    (isRegular_iff_ne_zero.mpr X_ne_zero).right
  have hs := taylor_stable p hr
  have hJ := hc.of_linearEquiv e
  have ht := finiteCompleteTor_principal (E := A) (x := q - 1) (by rw [he]; exact X_ne_zero)
    (Ideal.span {(p.val : A), qInteger q p.val})
  refine ⟨DeltaRing.delta_one_add_X_qDeRham, he.symm ▸ Ideal.mem_span_singleton_self _,
    Prism.qDeRham_ideal, hr, hc, hJ, hs.trans
      (gammaIdeal_le_frobeniusPreimageIdeal hr _), fun _ hx =>
      ((mem_gammaIdeal hr).mp (hs hx)).2.2, ?_, ?_⟩
  · change IsLeftRegular (p.val : A ⧸ Ideal.span {q - 1})
    rw [he]
    exact regular_mod_X p
  · exact ht

/-- Paper: BS Example 16.9(1), p. 109. Taylor base with q = 1 + X. -/
@[expose] def QBase.taylor : QBase p where
  P := taylorPrism p
  ι := 𝟙 _
  q := 1 + X
  parameter := Prism.Hom.id_apply _ _
  H := Ideal.span {(X : A)}
  pair := taylor_pair p
  V := CommRingCat.of ℤ_[p.val]
  reduce := constantCoeff
  onto a := ⟨C a, constantCoeff_C _⟩
  kernel := by
    ext a
    exact X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm

end Taylor

/-- Paper: BS Notation 17.1, p. 117. The compatible system of primitive roots,
specialized to the complete algebraically closed extensions used in Complete
Theorem I.3.5.3.1, p. 102. The two sharp values say ε₀ = 1 and ε₁ ≠ 1. -/
structure Cyclo (p : Nat.Primes) [Fact p.val.Prime] where
  C : Type
  [fieldC : NontriviallyNormedField C]
  [ultra : IsUltrametricDist C]
  [complete : CompleteSpace C]
  [closed : IsAlgClosed C]
  [extension : NormedAlgebra ℚ_[p.val] C]
  [nonunit : Fact ¬IsUnit (p.val : 𝒪[C])]
  [adic : IsAdicComplete (Ideal.span {(p.val : 𝒪[C])}) 𝒪[C]]
  ε : PreTilt 𝒪[C] p.val
  roots : PreTilt.untilt ε = 1 ∧
    PreTilt.untilt ((frobeniusEquiv (PreTilt 𝒪[C] p.val) p.val).symm ε) ≠ 1

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt 𝒪[c.C] p.val)
local notation "qε" => WittVector.teichmuller p.val c.ε

/-- Paper: BS Notation 17.1, p. 117. The q-PD generator is φ⁻¹([p]q).
The associated prism instead has ideal generated by [p]q. -/
@[expose] def Cyclo.ξ : W :=
  (WittVector.frobeniusEquiv p.val (PreTilt 𝒪[c.C] p.val)).symm (qInteger qε p.val)

/-- Paper: BS Notation 17.1, p. 117. The period base on the Witt ring, with its
δ-structure, Teichmüller parameter, ξ and θ. The instance for every `Cyclo p`
is constructed in `QCrystallinePeriod`. -/
class PeriodPair where
  prism : Prism p.val W
  bounded : prism.IsBounded
  over : taylorPrism p ⟶ (⟨PrismCat.of prism, bounded⟩ : BP p.val)
  parameter : over.hom.toRingHom (1 + PowerSeries.X) = qε
  pair : IsQPD (⟨PrismCat.of prism, bounded⟩ : BP p.val) qε (Ideal.span {c.ξ})
  onto : Function.Surjective (WittVector.fontaineTheta 𝒪[c.C] p.val)
  kernel : RingHom.ker (WittVector.fontaineTheta 𝒪[c.C] p.val) = Ideal.span {c.ξ}

/-- Paper: BS Notation 17.1, p. 117. The period base with residue map θ. -/
@[expose] def QBase.period [s : PeriodPair c] : QBase p where
  P := ⟨PrismCat.of s.prism, s.bounded⟩
  ι := s.over
  q := qε
  parameter := s.parameter
  H := Ideal.span {c.ξ}
  pair := s.pair
  V := CommRingCat.of 𝒪[c.C]
  reduce := WittVector.fontaineTheta 𝒪[c.C] p.val
  onto := s.onto
  kernel := s.kernel

end Masullo.Foundations.PrismaticSite
