module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Mathlib.Tactic.Ring

/-!
# Reduction of sharp on a chosen ring of integral elements

Paper: Complete I.3.5.3.1, pp. 102–103.
For a perfectoid Tate pair, sharp modulo p lifts products of two topologically
nilpotent elements. Surjectivity is used only on the power-bounded subring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.SharpResidue

open TauCeti Huber Perfectoid uniformTilt

/-- A mixed perfectoid pair, allowing the zero ring. The prime is a unit in
the ambient Tate ring. The plus ring can be smaller than the power-bounded ring. -/
structure MixedPair (p : ℕ) where
  carrier : Type*
  [ring : CommRing carrier]
  [space : UniformSpace carrier]
  [group : IsUniformAddGroup carrier]
  [topRing : IsTopologicalRing carrier]
  [tate : IsTateRing carrier]
  [complete : CompleteSpace carrier]
  [hausdorff : T2Space carrier]
  [perfectoid : IsPerfectoidTateRing p carrier]
  pair : Huber.Pair carrier
  unit : IsUnit (p : carrier)

attribute [instance] MixedPair.ring MixedPair.space MixedPair.group MixedPair.topRing
  MixedPair.tate MixedPair.complete MixedPair.hausdorff MixedPair.perfectoid

variable {p : ℕ}

instance MixedPair.uniform (B : MixedPair p) : IsUniform B.carrier :=
  IsPerfectoidTateRing.isUniform p

instance MixedPair.nil (B : MixedPair p) : Fact (IsTopologicallyNilpotent (p : B.carrier)) :=
  ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩

section Pair
variable [Fact p.Prime] (B : MixedPair p)

local notation "O" => B.pair.plus
local notation "hO" => B.pair.isRingOfIntegralElements
local notation "T" => plusSubring p hO
local notation "q" => Ideal.Quotient.mk (Ideal.span {(p : O)})
local notation "s" => plusSharp p hO

/-- Sharp on the integral tilt reduced in the specified plus ring. -/
@[expose] def MixedPair.residue : T →+* ModP O p :=
  sharpQuot hO _ (Ideal.mem_span_singleton_self _)

section Lifting

private theorem nilLift (x : O) (hx : IsTopologicallyNilpotent (x : B.carrier)) :
    ∃ y : T, IsTopologicallyNilpotent (y : uniformTilt p B.carrier) ∧
      ∃ a : powerBoundedSubring B.carrier,
        ((s) y : B.carrier) = x + (a : B.carrier) * p := by
  let A := powerBoundedSubring B.carrier
  let z : A := ⟨x, (hO).le_powerBoundedSubring x.property⟩
  obtain ⟨y, hy⟩ := sharpQuot_surjective (Ideal.span {(p : A)})
    (Ideal.mem_span_singleton_self _) (Ideal.Quotient.mk _ z)
  rw [sharpQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  obtain ⟨a, ha⟩ := hy
  have he : coeff p B.carrier 0 y = x + (a : B.carrier) * p := by
    have h := congrArg (fun v : A => (v : B.carrier)) (sub_eq_iff_eq_add.mp ha)
    simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, coe_plusSharp,
      z, add_comm, mul_comm] using h
  have hn : IsTopologicallyNilpotent (coeff p B.carrier 0 y) := by
    rw [he]
    exact isTopologicallyNilpotent_add hx
      ((mem_powerBoundedSubring.mp a.property).isTopologicallyNilpotent_mul Fact.out)
  refine ⟨⟨y, mem_plusSubring_iff_coeff_zero.mpr
    ((hO).mem_of_isTopologicallyNilpotent hn)⟩,
    isTopologicallyNilpotent_iff_coeff_zero.mpr hn, a, ?_⟩
  rw [coe_plusSharp]
  exact he

private theorem productError (x z : O)
    (hx : IsTopologicallyNilpotent (x : B.carrier))
    (hz : IsTopologicallyNilpotent (z : B.carrier))
    (a b : powerBoundedSubring B.carrier) :
    (b : B.carrier) * x + (a : B.carrier) * z +
      ((a : B.carrier) * b) * p ∈ O := by
  have ha := mem_powerBoundedSubring.mp a.property
  have hb := mem_powerBoundedSubring.mp b.property
  apply (hO).mem_of_isTopologicallyNilpotent
  exact isTopologicallyNilpotent_add
    (isTopologicallyNilpotent_add (hb.isTopologicallyNilpotent_mul hx)
      (ha.isTopologicallyNilpotent_mul hz))
    ((ha.mul hb).isTopologicallyNilpotent_mul Fact.out)

end Lifting

/-- The two errors individually lie in p times the power-bounded ring.
After multiplying the lifts, the error divided by p is topologically
nilpotent and therefore belongs to the chosen plus ring. -/
theorem MixedPair.liftProduct (x z : O)
    (hx : IsTopologicallyNilpotent (x : B.carrier))
    (hz : IsTopologicallyNilpotent (z : B.carrier)) :
    ∃ y : T, IsTopologicallyNilpotent (y : uniformTilt p B.carrier) ∧
      B.residue y = (q) (x * z) := by
  obtain ⟨u, hu, a, ha⟩ := nilLift B x hx
  obtain ⟨v, hv, b, hb⟩ := nilLift B z hz
  refine ⟨u * v, (IsPowerBounded.of_isTopologicallyNilpotent hu).isTopologicallyNilpotent_mul hv,
    ?_⟩
  rw [MixedPair.residue, sharpQuot_apply, map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨_, productError B x z hx hz a b⟩, Subtype.ext ?_⟩
  simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_natCast, ha, hb]
  ring

/-- Openness of p times the plus ring gives local constancy of reduced sharp. -/
theorem MixedPair.locallyConstant : IsLocallyConstant B.residue := by
  have hopen : IsOpen ((fun a : B.carrier => (p : B.carrier) * a) '' (O : Set B.carrier)) :=
    B.unit.isOpenMap_smul _ (hO).isOpen
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hc : Continuous (fun y : T => ((s) y : B.carrier)) := by
    simp only [coe_plusSharp]
    exact (continuous_coeff 0).comp continuous_subtypeVal
  have hn := (hc.sub (continuous_const (y := ((s) x : B.carrier)))).continuousAt
    (x := x) |>.preimage_mem_nhds (hopen.mem_nhds (by
      exact ⟨0, (O).zero_mem, by simp only [mul_zero, Pi.sub_apply, sub_self]⟩))
  filter_upwards [hn] with y hy
  obtain ⟨a, ha, he⟩ := hy
  rw [MixedPair.residue, sharpQuot_apply, sharpQuot_apply, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact ⟨⟨a, ha⟩, Subtype.ext he.symm⟩

end Pair

section Restrictions

variable [Fact p.Prime] {B : MixedPair p} {D : MixedPair p} (g : Huber.Pair.Hom B.pair D.pair)

/-- The actual restriction on the integral tilt of a Huber pair. -/
@[expose] def tiltMap :
    plusSubring p B.pair.isRingOfIntegralElements →+*
      plusSubring p D.pair.isRingOfIntegralElements :=
  (uniformTilt.map g.toRingHom g.continuous_toRingHom).restrict _ _
    fun _ hx => map_mem_plusSubring _ _ g.map_mem_plus hx

/-- The square between tilted and mixed plus restrictions commutes after reduction. -/
theorem residue_tiltMap (x : plusSubring p B.pair.isRingOfIntegralElements) :
    D.residue (tiltMap g x) =
      ModP.map p (g.toRingHom.restrict _ _ g.map_mem_plus) (B.residue x) := by
  rw [MixedPair.residue, MixedPair.residue, sharpQuot_apply, sharpQuot_apply, ModP.map_mk]
  apply congrArg
  apply Subtype.ext
  rw [coe_plusSharp]
  exact (coeff_map (p := p) g.toRingHom g.continuous_toRingHom x.val 0).trans
    (congrArg g.toRingHom (coe_plusSharp B.pair.isRingOfIntegralElements x).symm)

end Restrictions

/-- The two independent comparisons for one completed plus ring.
The topological isomorphism identifies it with the integral tilt, while the
second arrow compares mixed residues to sections before sheafification. -/
structure Comparison.{u} (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [TopologicalSpace A] (D : Subring A) (E : Type*) [CommRing E] where
  mixed : MixedPair.{u} p
  tilt : D ≃+* plusSubring p mixed.pair.isRingOfIntegralElements
  continuous : Continuous tilt
  continuousInv : Continuous tilt.symm
  compare : ModP mixed.pair.plus p →+* E

namespace Comparison

variable [Fact p.Prime] {A E : Type*} [CommRing A] [TopologicalSpace A] [CommRing E]
  {D : Subring A} (X : Comparison p D E)

/-- Sharp modulo p on a completed plus ring, in ordinary section coordinates. -/
@[expose] def sigma : D →+* E :=
  X.compare.comp (X.mixed.residue.comp X.tilt.toRingHom)

/-- The section comparison needs no topology on the target. -/
theorem locallyConstant : IsLocallyConstant X.sigma :=
  (X.mixed.locallyConstant.comp_continuous X.continuous).comp X.compare

/-- Transport a topologically nilpotent lift back through the plus isomorphism. -/
theorem liftProduct (x z : X.mixed.pair.plus)
    (hx : IsTopologicallyNilpotent (x : X.mixed.carrier))
    (hz : IsTopologicallyNilpotent (z : X.mixed.carrier)) :
    ∃ y : D, IsTopologicallyNilpotent (y : A) ∧
      X.sigma y = X.compare (Ideal.Quotient.mk _ (x * z)) := by
  obtain ⟨y, hy, he⟩ := X.mixed.liftProduct x z hx hz
  refine ⟨X.tilt.symm y, ?_, ?_⟩
  · have hn : IsTopologicallyNilpotent y := isTopologicallyNilpotent_mk y.property hy
    exact (hn.map X.continuousInv).map (φ := D.subtype) continuous_subtypeVal
  · change X.compare (X.mixed.residue (X.tilt (X.tilt.symm y))) = _
    rw [RingEquiv.apply_symm_apply, he]

variable {F G : Type*} [CommRing F] [TopologicalSpace F] [CommRing G]
  {H : Subring F} (Y : Comparison p H G)

/-- A restriction between the mixed pairs, with the two comparison squares.
The first square uses the given ambient restriction on completions. The
second uses the restriction on sections modulo p. -/
structure Restriction (u : A →+* F) (v : E →+* G) where
  mixedMap : Huber.Pair.Hom X.mixed.pair Y.mixed.pair
  tiltSquare : ∀ a : D, (Y.tilt.symm (tiltMap mixedMap (X.tilt a)) : F) = u a
  residueSquare : ∀ a : ModP X.mixed.pair.plus p,
    Y.compare (ModP.map p (mixedMap.toRingHom.restrict _ _ mixedMap.map_mem_plus) a) =
      v (X.compare a)

/-- Commutativity for the actual restriction of any integral section. -/
theorem restrict {u : A →+* F} {v : E →+* G} (r : X.Restriction Y u v)
    (a : D) (z : H) (hz : (z : F) = u a) : Y.sigma z = v (X.sigma a) := by
  have he : z = Y.tilt.symm (tiltMap r.mixedMap (X.tilt a)) :=
    Subtype.ext (hz.trans (r.tiltSquare a).symm)
  change Y.compare (Y.mixed.residue (Y.tilt z)) =
    v (X.compare (X.mixed.residue (X.tilt a)))
  rw [he, RingEquiv.apply_symm_apply, residue_tiltMap, r.residueSquare]

end Comparison

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.SharpResidue
