module

public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EnvelopeFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre
import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre_Chart
import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre_Completion
import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow
import StacksFrontier.RingTheory.Tor.Balancing.TorShift
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Sup
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.QuotSMulTop

/-! Complete II.3.8.2.1, p. 208. The completed Adams diagonal is flat over
the completed base. This follows from flatness of the PD envelopes on the
fibre I = 0 and the local criterion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial TauCeti CrystallineChange

universe u

section Criterion

private theorem flat_over_completion {A S : Type u} [CommRing A] [CommRing S] [IsNoetherianRing A]
    (I : Ideal A) (g : AdicCompletion I A →+* S)
    (hf : (g.comp (algebraMap A (AdicCompletion I A))).Flat)
    (hc : IsAdicComplete (I.map (g.comp (algebraMap A (AdicCompletion I A)))) S) :
    g.Flat := by
  let j := algebraMap A (AdicCompletion I A)
  let := g.toAlgebra
  let := (g.comp j).toAlgebra
  have : Module.Flat A S := hf
  have : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ S).mp hc
  have : Module.Flat (ULift.{u} A) (ULift.{u} S) := by
    rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
    infer_instance
  have hfg := I.fg_of_isNoetherianRing
  have := (AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient I hfg inferInstance
    (Module.Flat.quotient_smul_top (P := S) I)
    (Tor_iso_Tor'.tor_flat_isZero (ULift.{u} A)
      (ModuleCat.of (ULift.{u} A) (ULift.{u} S))
      (ModuleCat.of (ULift.{u} A) (ULift.{u} (A ⧸ I))) 0)).2
  let e : S ≃ₗ[AdicCompletion I A] AdicCompletion I S :=
    { __ := AdicCompletion.ofLinearEquiv I S
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext n
        obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg n r
        have h := Ideal.mem_map_of_mem g ha
        rw [Ideal.map_map, map_sub] at h
        rw [← AdicCompletion.ker_evalₐ_eq_map_powTC hfg, RingHom.mem_ker, map_sub,
          sub_eq_zero] at ha
        change (AdicCompletion.of I S (r • x)).val n =
          (r • AdicCompletion.of I S x).val n
        rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul,
          ha.trans (AdicCompletion.evalₐ_of I n a)]
        change Submodule.Quotient.mk (g r * x) =
          (Submodule.Quotient.mk (g (j a) * x) : S ⧸ (I ^ n • (⊤ : Submodule A S)))
        rw [Submodule.Quotient.eq, ← sub_mul, Ideal.smul_top_eq_map]
        exact Ideal.mul_mem_right x _ h }
  exact Module.Flat.of_linearEquiv e

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : S)
    [Module.Flat (S ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap S T))] :
    Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap S T))
  apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap S T)
  have he : h • (⊤ : Submodule S T) = J.restrictScalars S :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)



private theorem flat_lift {A S : Type u} [CommRing A] [CommRing S] [IsNoetherianRing A] (I : Ideal A) (c : A →+* S)
    (hc : IsAdicComplete (I.map c) S)
    (hf : (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat)
    (hr : I = ⊥ ∨ ∃ x, IsLeftRegular (c x) ∧ I = Ideal.span {x}) : c.Flat := by
  rcases hr with rfl | ⟨x,hx,rfl⟩
  · let e := (Ideal.quotEquivOfEq (Ideal.map_bot (f := c))).trans (RingEquiv.quotientBot S)
    exact ((RingHom.Flat.of_bijective (f := (RingEquiv.quotientBot A).symm.toRingHom)
      (RingEquiv.quotientBot A).symm.bijective).comp hf).comp
      (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  · let := c.toAlgebra
    let I := Ideal.span {x}
    have : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ _).mp hc
    have : Module.Flat (A ⧸ I) (S ⧸ I.map (algebraMap A S)) := RingHom.flat_algebraMap_iff.mp hf
    have : Module.Flat (A ⧸ I) (QuotSMulTop x S) := flat_quotSMulTop_of_flat_quotient x
    exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete (show IsSMulRegular S x from hx)


private theorem flat_map_completion {A S : Type u} [CommRing A] [CommRing S] [IsNoetherianRing A]
    (c : A →+* S) (hc : c.Flat) (I : Ideal A) :
    ((algebraMap S (AdicCompletion (I.map c) S)).comp c).Flat := by
  let := c.toAlgebra
  have : Module.Flat A S := hc
  have := adicCompletion_flat_of_flat I S
  let e := adicCompletionLinearEquivMap I S
  let D := AdicCompletion (I.map c) S
  let f := (algebraMap S D).comp c
  have he (x : A) (y : AdicCompletion I S) : e (x • y) = f x * e y := by
    rw [map_smul, RingHom.comp_apply, ← Algebra.smul_def]
    exact (IsScalarTower.algebraMap_smul S x (e y)).symm
  let := f.toAlgebra
  let a : AdicCompletion I S ≃ₗ[A] D := { e.toAddEquiv with map_smul' := he }
  exact Module.Flat.of_linearEquiv a.symm

end Criterion

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p

private theorem ordinary_flat {ι : Type u} [Finite ι] (hs : Algebra.Smooth A₀ R)
    (r : MvPolynomial ι A₀ →+* R) (hr : Function.Surjective r)
    (hC : ∀ x, r (C x) = algebraMap A₀ R x)
    {hK : (botDPRing A₀).ideal.map MvPolynomial.C ≤ RingHom.ker r}
    (E : DividedPowerEnvelope (botDPRing A₀) MvPolynomial.C (RingHom.ker r) hK) :
    E.structureMap.toRingHom.Flat := by
  let K := botDPRing A₀
  let i : botDPRing A₀ →+* R := algebraMap A₀ R
  let : Algebra (botDPRing A₀) R := i.toAlgebra
  let e := RingEquiv.quotientBot A₀
  let : Algebra (K ⧸ K.ideal) R := ((algebraMap A₀ R).comp e.toRingHom).toAlgebra
  have : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := RingHom.smooth_algebraMap.mp
    ((RingHom.Smooth.of_bijective e.bijective).comp (RingHom.smooth_algebraMap.mpr hs))
  let π : MvPolynomial ι K →ₐ[K] R := { r with commutes' := hC }
  exact flat_pd_coordinates (K := K) («B» := MvPolynomial ι K) E
    (hasLocalFlatCoordinates_ker_of_smooth (A := K) π hr)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every term of the completed
Adams diagonal is flat over B. -/
theorem adamsDiagonal_flat (Z : MarkedDiagram N V p) (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) :
    Module.Flat B (Z.algebras.obj a) := by
  let : IsNoetherianRing A := N.noetherian
  let T := Z.algebras.obj a
  let c := (algebraMap B T).comp (algebraMap A B)
  let W := V.generators
  let L := V.toric a.len
  let E := N.envelope L (RingHom.ker (V.augmentation a.len))
  let b := algebraMap (MvPolynomial (Fin (a.len+1) × W) A) E
  let H := Ideal.map b (Ideal.map (algebraMap A _) (Ideal.span {(p.val : A)} ⊔ G.I))
  let J := G.I.map (b.comp MvPolynomial.C)
  let m := hZ.choose a
  have hm (x : A) : m (algebraMap E _ (b (C x))) = c x := hZ.choose_spec.1 a x
  have hfg : (Ideal.span {(p.val : A)} ⊔ G.I).FG :=
    (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  have hbase : (m.toRingHom.comp (algebraMap E (AdicCompletion H E))).comp (b.comp C) = c :=
    RingHom.ext hm
  have hHc : (H.map (algebraMap E (AdicCompletion H E))).map m.toRingHom =
      (Ideal.span {(p.val : A)} ⊔ G.I).map c := by
    rw [← hbase]
    simp only [H, Ideal.map_map]
    rfl
  have hc : IsAdicComplete ((Ideal.span {(p.val : A)} ⊔ G.I).map c) T := by
    have h₀ : IsAdicComplete (H.map (algebraMap E (AdicCompletion H E))) (AdicCompletion H E) :=
      (IsAdicComplete.map_algebraMap_iff H (AdicCompletion H E)).mpr
        (AdicCompletion.isAdicComplete (Ideal.FG.map (Ideal.FG.map hfg _) _))
    rw [← hHc]
    exact (IsAdicComplete.congr_ringEquiv _ m).mpr h₀
  obtain ⟨ι, v, r, K, hK, Q, t, hKr, hr, hrC, hrX, hreg, htC, htX⟩ :=
    toric_chart_reduction N p W a.len V.smooth V.generate L
      (fun l => V.adams a.len l.val l.property.ne_zero)
  subst hKr
  have : Finite ι := Finite.of_equiv _ v
  have hQ : Q.structureMap.toRingHom.Flat := ordinary_flat V.smooth r hr hrC Q
  have hH : H = Ideal.span {(p.val : E)} ⊔ J := by
    simp only [H, Ideal.map_map, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    rfl
  have hKc : G.I.map c = J.map (m.toRingHom.comp (algebraMap E (AdicCompletion H E))) := by
    rw [← hbase, Ideal.map_map]
  obtain ⟨w, hw⟩ := toric_quotient_transport p.val H J hH
    (Ideal.FG.map G.locallyPrincipal.fg _) t hreg m _ hKc
  let q := Ideal.Quotient.mk G.I
  have hflat : ((algebraMap Q.object (AdicCompletion (Ideal.span {(p.val : Q.object)}) Q.object)).comp
      Q.structureMap.toRingHom).Flat := by
    have h := flat_map_completion (A := A₀) Q.structureMap.toRingHom hQ (Ideal.span {(p.val : A₀)})
    have he : (Ideal.span {(p.val : A₀)}).map Q.structureMap.toRingHom =
        Ideal.span {(p.val : Q.object)} := by
      refine (Ideal.map_span _ _).trans ?_
      rw [Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) (map_natCast Q.structureMap.toRingHom p.val)
    exact he ▸ h
  have hq : (Ideal.quotientMap (G.I.map c) c Ideal.le_comap_map).Flat := by
    have he : Ideal.quotientMap (G.I.map c) c Ideal.le_comap_map = w.symm.toRingHom.comp
        ((algebraMap Q.object (AdicCompletion (Ideal.span {(p.val : Q.object)}) Q.object)).comp
          Q.structureMap.toRingHom) := by
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      apply w.injective
      refine Eq.trans ?_ (w.apply_symm_apply _).symm
      have h1 := (hw (b (C x))).trans (congrArg _ (htC x))
      rw [hm] at h1
      exact h1
    rw [he]
    exact hflat.comp (RingHom.Flat.of_bijective w.symm.bijective)
  have hcI : IsAdicComplete (G.I.map c) T :=
    @IsAdicComplete.of_fg_le _ _ _ _ _ _ hc _ (Ideal.FG.map G.locallyPrincipal.fg _)
      (Ideal.map_mono le_sup_right)
  have hcf : c.Flat := flat_lift G.I c hcI hq (N.principal.imp_right fun ⟨h, hh, he⟩ =>
    ⟨h, HodgeTateZero.diagonal_parameter Z hZ a h hh he, he⟩)
  let e := completedBaseEquiv G p
  let g := (algebraMap B T).comp e.symm.toRingHom
  have he : g.comp (algebraMap A _) = c :=
    RingHom.ext fun x => congrArg (algebraMap B T) (e.symm.commutes x)
  have hg := flat_over_completion (Ideal.span {(p.val : A)} ⊔ G.I) g (he.symm ▸ hcf) (he.symm ▸ hc)
  have h : g.comp e.toRingHom = algebraMap B T :=
    RingHom.ext fun x => congrArg (algebraMap B T) (e.symm_apply_apply x)
  exact RingHom.flat_algebraMap_iff.mp
    (h ▸ (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hg)

end Masullo.ADIV.PrimeComparison
