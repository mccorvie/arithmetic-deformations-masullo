module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# Sharp modulo p on the tilted Laurent square

Paper: Complete I.3.5.3.1, pp. 102–103.
A single compatible system of scalar roots of p gives a kernel generator
on the base and on every chart. The residue squares use the mixed pair maps
of the primitive construction, with no surjectivity condition on sharp.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue

section Scalars

open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.closed

/-- Compatible scalar roots of p give an integral tilt element with sharp exactly p. -/
theorem existsSharpPrime {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    (B : MixedPair p.val) (a : 𝒪[c.C] →+* B.pair.plus) :
    ∃ π : uniformTilt.plusSubring p.val B.pair.isRingOfIntegralElements,
      uniformTilt.plusSharp p.val B.pair.isRingOfIntegralElements π = p.val := by
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  choose f hf using fun x : 𝒪[c.C] => IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  let r (n : ℕ) := f^[n] (p.val : 𝒪[c.C])
  have hr (n : ℕ) : r (n + 1) ^ p.val = r n :=
    (congrArg (· ^ p.val) (Function.iterate_succ_apply' f n _)).trans (hf _)
  let g := B.pair.plus.subtype.comp a
  let t : uniformTilt p.val B.carrier := uniformTilt.mk (fun n => g (r n)) fun n => by
    rw [← map_pow, hr]
  have ht : uniformTilt.coeff p.val B.carrier 0 t = p.val := by
    dsimp only [t]
    rw [uniformTilt.coeff_mk]
    exact map_natCast g p.val
  have hm : t ∈ uniformTilt.plusSubring p.val B.pair.isRingOfIntegralElements :=
    uniformTilt.mem_plusSubring_iff_coeff_zero.mpr (ht.symm ▸ natCast_mem B.pair.plus p.val)
  refine ⟨⟨t, hm⟩, Subtype.ext ?_⟩
  rw [uniformTilt.coe_plusSharp, Subring.coe_natCast]
  exact ht

end Scalars

variable {p : ℕ} [hp : Fact p.Prime]

section Kernel

/-- The kernel of reduced sharp on any mixed pair with a chosen sharp lift of p. -/
theorem kerResidue (B : MixedPair p)
    (π : uniformTilt.plusSubring p B.pair.isRingOfIntegralElements)
    (hπ : uniformTilt.plusSharp p B.pair.isRingOfIntegralElements π = p) :
    RingHom.ker B.residue = Ideal.span {π} := by
  have hu : IsUnit (uniformTilt.coeff p B.carrier 0 π) := by
    rw [← uniformTilt.coe_plusSharp B.pair.isRingOfIntegralElements π, hπ, Subring.coe_natCast]
    exact B.unit
  rw [← uniformTilt.ker_sharpQuot B.pair.isRingOfIntegralElements hu (dvd_of_eq hπ)]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, MixedPair.residue, uniformTilt.sharpQuot_apply,
    uniformTilt.sharpQuot_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, hπ]

end Kernel

section Charts

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
  [PerfectRing D p] {Q : Pair D}

namespace Datum

variable (X : Datum p Q)

/-- Reduced sharp in the original coordinates of the perfect chart. -/
@[expose] def residue : Q.plus →+* ModP X.mixed.pair.plus p :=
  X.mixed.residue.comp X.identify.symm.toRingHom

/-- The integral identification takes primitive sharp to the zeroth coefficient,
including for the empty chart. -/
theorem identifySharp (x : Q.plus) :
    (uniformTilt.plusSharp p X.mixed.pair.isRingOfIntegralElements (X.identify.symm x) :
      X.mixed.carrier) = untilt.sharp p Q (Ideal.span {X.ξ}) x := by
  rcases subsingleton_or_nontrivial D with h | h
  · let s := untilt.sharp p Q (Ideal.span {X.ξ})
    have : Subsingleton X.mixed.carrier :=
      subsingleton_of_zero_eq_one ((map_zero s).symm.trans
        ((congrArg s (Subsingleton.elim 0 1)).trans (map_one s)))
    exact Subsingleton.elim _ _
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.zero
  have : Fact X.ξ.IsPrimitive := ⟨X.primitive⟩
  have he : X.identify = untilt.tiltPlusEquiv (P := Q) (ξ := X.ξ) :=
    X.identification.choose_spec.2.2
  rw [uniformTilt.coe_plusSharp, he]
  exact (untilt.sharp_tiltEquiv (P := Q) (ξ := X.ξ) _).symm.trans
    (congrArg (untilt.sharp p Q (Ideal.span {X.ξ}))
      ((untilt.coe_tiltPlusEquiv (P := Q) (ξ := X.ξ) _).symm.trans
        (congrArg Subtype.val (RingEquiv.apply_symm_apply _ x))))

/-- Transport the principal kernel through the chart identification. -/
theorem kerResidue (z : Q.plus)
    (hz : uniformTilt.plusSharp p X.mixed.pair.isRingOfIntegralElements
      (X.identify.symm z) = p) : RingHom.ker X.residue = Ideal.span {z} := by
  ext x
  change X.identify.symm x ∈ RingHom.ker X.mixed.residue ↔ x ∈ Ideal.span {z}
  rw [LaurentUntilt.kerResidue _ _ hz, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    map_dvd_iff]

end Datum

variable {B : MixedPair p}

section Structure

variable [IsTateRing (uniformTilt p B.carrier)] (b : Base B)
  (d : Pair.Hom (B.pair.tilt (p := p)) Q)

local notation "T" => uniformTilt.plusSubring p B.pair.isRingOfIntegralElements

/-- The chart map restricted to the integral tilt in the coordinates of `B.residue`. -/
@[expose] def chartPlus : T →+* Q.plus :=
  d.toRingHom.restrict _ _ fun x hx => d.map_mem_plus x (by rwa [Pair.tilt_plus])

/-- Sharp commutes with the mixed structure map on the chosen plus rings. -/
theorem Base.chartSharp (x : T) :
    uniformTilt.plusSharp p (b.chart d).mixed.pair.isRingOfIntegralElements
      ((b.chart d).identify.symm (chartPlus d x)) =
      (b.structureMap d).toRingHom.restrict _ _ (b.structureMap d).map_mem_plus
        (uniformTilt.plusSharp p B.pair.isRingOfIntegralElements x) := by
  apply Subtype.ext
  exact ((b.chart d).identifySharp (chartPlus d x)).trans
    ((b.structureMap_sharp d x).symm.trans (congrArg (b.structureMap d).toRingHom
      (uniformTilt.coe_plusSharp B.pair.isRingOfIntegralElements x).symm))

/-- The reduction square uses the actual mixed map from the recovered base. -/
theorem Base.chartResidue (x : T) :
    (b.chart d).residue (chartPlus d x) =
      ModP.map p ((b.structureMap d).toRingHom.restrict _ _ (b.structureMap d).map_mem_plus)
        (B.residue x) := by
  rw [Datum.residue, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    MixedPair.residue, MixedPair.residue, uniformTilt.sharpQuot_apply, uniformTilt.sharpQuot_apply,
    ModP.map_mk, b.chartSharp d x]

/-- The same base generator cuts out the kernel on every perfect chart. -/
theorem Base.kerChartResidue (π : T)
    (hπ : uniformTilt.plusSharp p B.pair.isRingOfIntegralElements π = p) :
    RingHom.ker (b.chart d).residue = Ideal.span {chartPlus d π} := by
  apply Datum.kerResidue
  rw [b.chartSharp d π, hπ, map_natCast]

end Structure

variable {F : Type*} [CommRing F] [UniformSpace F] [IsUniformAddGroup F]
  [IsTopologicalRing F] [IsTateRing F] [CompleteSpace F] [T2Space F]
  [PerfectRing F p] {R : Pair F}

/-- On either leg of the Laurent square, the actual ambient restriction of an
integral element reduces to its image under the mixed restriction modulo p. -/
theorem Leg.residueSquare {X : Datum p Q} {Y : Datum p R}
    {i : Pair.Hom B.pair X.mixed.pair} {j : Pair.Hom B.pair Y.mixed.pair}
    {u : D →+* F} (g : Leg X Y i j u) (x : Q.plus) (y : R.plus)
    (hy : (y : F) = u x) : Y.residue y = g.modMap (X.residue x) := by
  have he : y = Y.identify (tiltMap g.map (X.identify.symm x)) :=
    Subtype.ext (hy.trans (g.tiltSquare x).symm)
  change Y.mixed.residue (Y.identify.symm y) = _
  rw [he, RingEquiv.symm_apply_apply]
  exact residue_tiltMap g.map (X.identify.symm x)

/-- The ambient restriction on a leg preserves the specified plus rings. -/
theorem Leg.mapsPlus {X : Datum p Q} {Y : Datum p R}
    {i : Pair.Hom B.pair X.mixed.pair} {j : Pair.Hom B.pair Y.mixed.pair}
    {u : D →+* F} (g : Leg X Y i j u) (x : D) (hx : x ∈ Q.plus) : u x ∈ R.plus := by
  rw [← g.tiltSquare ⟨x, hx⟩]
  exact Subtype.property _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Both restrictions of the tilted
Laurent square commute with reduced sharp as homomorphisms on plus rings. -/
theorem Square.residueSquares
    {G : Type*} [CommRing G] [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G]
    [IsTateRing G] [CompleteSpace G] [T2Space G] [PerfectRing G p]
    {O : Pair G} {l : D →+* G} {r : F →+* G} (N : Square B Q R O l r) :
    N.U.residue.comp (l.restrict _ _ N.left.mapsPlus) = N.left.modMap.comp N.X.residue ∧
    N.U.residue.comp (r.restrict _ _ N.right.mapsPlus) = N.right.modMap.comp N.Y.residue :=
  ⟨RingHom.ext fun x => N.left.residueSquare x _ rfl,
    RingHom.ext fun y => N.right.residueSquare y _ rfl⟩

end Charts

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
