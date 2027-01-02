module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeLocal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentTiltKernel

/-!
# Naturality of the four mixed Laurent comparisons

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5.
The structure map commutes with sharp at every coordinate by perfection.
Uniqueness in the ordinary Laurent universal property then gives commutation
on the actual integral sections of a side and the intersection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid SharpResidue AnalyticSite AdicSpace
open LaurentApproximation Ordinary LocalizedTower
open scoped nonZeroDivisors Classical
open LaurentUntilt uniformTilt

section

variable {q : ℕ} [Fact q.Prime] {B U : MixedPair.{0} q}
local notation "T" X:max => plusSubring q (Pair.isRingOfIntegralElements (MixedPair.pair X))

private theorem from_sharp {f g : T B →+* T U}
    (h : ∀ x, plusSharp q U.pair.isRingOfIntegralElements (f x) =
      plusSharp q U.pair.isRingOfIntegralElements (g x)) (x : T B) : f x = g x := by
  apply Subtype.ext
  apply uniformTilt.ext
  intro n
  induction n generalizing x with
  | zero =>
    have e := congrArg Subtype.val (h x)
    rwa [coe_plusSharp, coe_plusSharp] at e
  | succ n ih =>
    obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := T B) (p := q)).2 x
    change y ^ q = x at hy
    rw [← hy, map_pow, map_pow, Subring.coe_pow, Subring.coe_pow, map_pow, map_pow,
      coeff_pow_p, coeff_pow_p]
    exact ih y

variable [IsTateRing (uniformTilt q B.carrier)] (b : Base B)
  {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D q] {Q : Pair D}
  (d : Pair.Hom (B.pair.tilt (p := q)) Q)

/-- The tilt of the mixed structure map is the prescribed characteristic p map. -/
theorem baseSquare (x : T B) :
    ((b.chart d).identify (tiltMap (b.structureMap d) x) : D) = d.toRingHom x := by
  let f := (b.chart d).identify.symm.toRingHom.comp (LaurentUntilt.chartPlus d)
  have he : ∀ y, plusSharp q (b.chart d).mixed.pair.isRingOfIntegralElements (f y) =
      plusSharp q (b.chart d).mixed.pair.isRingOfIntegralElements (tiltMap (b.structureMap d) y) := by
    intro y
    apply Subtype.ext
    rw [show f y = (b.chart d).identify.symm (LaurentUntilt.chartPlus d y) from rfl,
      b.chartSharp, coe_plusSharp]
    exact (congrArg (b.structureMap d).toRingHom
      (coe_plusSharp B.pair.isRingOfIntegralElements y)).trans
      (coeff_map (p := q) (b.structureMap d).toRingHom
        (b.structureMap d).continuous_toRingHom y.val 0).symm
  rw [← from_sharp he x]
  exact congrArg Subtype.val ((b.chart d).identify.apply_symm_apply _)

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U V W : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {J : Stages U.obj I}
  {K : Stages V.obj I} {N : Stages W.obj I}
  {p : Nat.Primes} [Fact p.val.Prime]
  (O : StageChart S Γ p.val J)

local notation "F" => integralPresheaf S Γ

/-- A commuting square on the colimit gives all the ordinary restriction identities. -/
theorem stages_of_square (X : StageChart S Γ p.val K) (f : V ⟶ U) (a : K.F ⟶ J.F)
    (ha : K.Represents J f.hom a) (φ : Pair.Hom O.mixed.pair X.mixed.pair)
    (he : ∀ y, (X.toPlus ((F).map f.op y) : X.mixed.carrier) = φ.toRingHom (O.toPlus y))
    (i : I) (x : Γ.obj (op (J.F.obj i))) :
    φ.toRingHom.restrict _ _ φ.map_mem_plus (O.atStage i x) =
      X.atStage i (Γ.map (a.app i).op x) := by
  apply Subtype.ext
  have h := he (stageMap S Γ (leg S J i) x)
  rw [stageMap_source_apply, map_leg S (f := f) ha] at h
  change φ.toRingHom (O.toPlus _) =
    (X.toPlus (stageMap S Γ (leg S K i) (Γ.map (a.app i).op x)) : X.mixed.carrier)
  rw [stageMap_target_apply]
  exact h.symm

variable [IsTateRing (uniformTilt p.val O.mixed.carrier)]

local notation "P" => O.mixed.pair.tilt (p := p.val)

/-- Use the original integral tilt at the base. -/
@[expose] def StageChart.baseTilt : O.Tilt (P).plus where
  equiv := RingEquiv.subringCongr (Pair.tilt_plus _)
  continuous := continuous_subtypeVal.subtype_mk _
  continuousInv := continuous_subtypeVal.subtype_mk _

variable (b : Base O.mixed)
  {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [PerfectRing D p.val] {Q : Pair D}
  (d : Pair.Hom (O.mixed.pair.tilt (p := p.val)) Q)
  {f : V ⟶ U} {a : K.F ⟶ J.F}

/-- The tilted coordinates on the localized comparison. -/
@[expose] def localTilt (L : LocalComparison O K (b.chart d).mixed (b.structureMap d)
    ((F).map f.op).hom) : (L.chart O).Tilt Q.plus where
  equiv := (b.chart d).identify.symm
  continuous := (b.chart d).identification.choose_spec.2.1
  continuousInv := (b.chart d).identification.choose_spec.1

/-- The base-to-side arrow on both integral and tilted presentations. -/
@[expose] def baseArrow (L : LocalComparison O K (b.chart d).mixed (b.structureMap d)
    ((F).map f.op).hom) (ha : K.Represents J f.hom a) :
    O.Arrow (L.chart O) O.baseTilt (localTilt O b d L) a d.toRingHom where
  hom := b.structureMap d
  stages := stages_of_square O (L.chart O) f a ha (b.structureMap d) L.square
  tilt := fun x ↦ baseSquare b d (O.baseTilt.equiv x)
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.closed

/-- The same scalar gives the base vanishing and the overlap kernel with
the actual tilting coordinates on both sides. -/
theorem chartKernel (c : Cyclo p) (ι : 𝒪[c.C] →+* O.mixed.pair.plus)
    (L : LocalComparison O K (b.chart d).mixed (b.structureMap d) ((F).map f.op).hom) :
    ∃ π : (P).plus, O.mixed.residue (O.baseTilt.equiv π) = 0 ∧
      ∀ y : Q.plus, (L.chart O).mixed.residue ((localTilt O b d L).equiv y) = 0 ↔
        ∃ v : Q.plus, (y : D) = d.toRingHom π * v := by
  obtain ⟨x, hx⟩ := existsSharpPrime c O.mixed ι
  refine ⟨O.baseTilt.equiv.symm x, ?_, fun y ↦ ?_⟩
  · rw [RingEquiv.apply_symm_apply, MixedPair.residue, sharpQuot_apply, hx,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  change (b.chart d).residue y = 0 ↔ _
  rw [← RingHom.mem_ker, b.kerChartResidue d x hx, Ideal.mem_span_singleton]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, congrArg Subtype.val hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩


variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [IsTateRing E] [CompleteSpace E] [T2Space E] [PerfectRing E p.val] {R : Pair E}
  (t : Pair.Hom (O.mixed.pair.tilt (p := p.val)) R) (g : Pair.Hom Q R)
  {l : W ⟶ V} {s : N.F ⟶ K.F} {m : W ⟶ U}

/-- The side-to-overlap comparison follows by uniqueness of extensions. -/
@[expose] def sideArrow
    (L : LocalComparison O K (b.chart d).mixed (b.structureMap d) ((F).map f.op).hom)
    (M : LocalComparison O N (b.chart t).mixed (b.structureMap t) ((F).map m.op).hom)
    (e : g.toRingHom.comp d.toRingHom = t.toRingHom)
    (hs : N.Represents K l.hom s) (hm : l ≫ f = m)
    {x : (F).obj (op U)} {n : ℕ} {k : Side} (cut : MixedCut p.val x n ((F).map f.op).hom k) :
    (L.chart O).Arrow (M.chart O) (localTilt O b d L) (localTilt O b t M) s g.toRingHom := by
  let v := (b.chart d).map (b.chart t) g (b.image_eq d t g e)
  refine ⟨v, stages_of_square (L.chart O) (M.chart O) l s hs v ?_,
    (b.chart d).tiltSquare (b.chart t) g (b.image_eq d t g e)⟩
  let u := (v.toRingHom.restrict _ _ v.map_mem_plus).comp L.map
  have H : M.map.comp ((F).map l.op).hom = u := by
    apply cut.ext (b.chart t).mixed
    rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, hm]
    refine RingHom.ext fun y ↦ Subtype.ext ?_
    change (M.map _ : (b.chart t).mixed.carrier) = v.toRingHom (L.map _)
    rw [M.square, L.square]
    exact (DFunLike.congr_fun (b.map_commutes d t g e) _).symm
  exact fun y ↦ congrArg Subtype.val (DFunLike.congr_fun H y)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
