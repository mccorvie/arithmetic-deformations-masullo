module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Exterior
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_BaseChange
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Period_Imports

/-!
# The period Jackson complex in logarithmic coordinates

Complete I.3.5.3.1, p. 102. BMS §9, in the proof of Theorem 9.4.
The divided operator is defined integrally, by scalar extension of tᵢ∂ᵢ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise PeriodChart
open scoped TensorProduct NormedField Valued

local notation "S" => Polynomial ℤ
local notation "H(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R

section Coefficients

variable (p : Nat.Primes) {B : Type} [CommRing B]
local notation "Ap" => AdicCompletion (phIdeal p S) S
variable (β : AdicCompletion (phIdeal p S) S →+* B) (I : Ideal B)
  {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame d R)

theorem term_flat (n : ℕ) :
    Module.Flat Ap (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj E.L |>.X n) := by
  classical
  have : Algebra.Smooth S R := Affine.smooth_of_frame E
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing S R
  have : Module.Flat S H(R) := Module.Flat.trans S R _
  have : Module.Flat S ((Fin n ↪o Fin d) → H(R)) := Module.Flat.trans S H(R) _
  exact completed_flat (M := (Fin n ↪o Fin d) → H(R)) (phIdeal p S)

local notation "G" => completedExtension p β I

/-- Paper: BMS §9. The integral quotient on completed period coefficients. -/
def divided (i : Fin d) : Module.End B ((G).obj (ModuleCat.of S H(R))) :=
  transport G (logOp E) i

/-- The action obtained by extending the book's actual coordinate dilations. -/
def dilation (i : Fin d) : Module.End B ((G).obj (ModuleCat.of S H(R))) :=
  transport G (fun j => (E.shift j).toLinearMap) i

theorem divided_apply (i : Fin d) (x : H(R)) :
    divided p β I E i (includeCoeff p β I x) =
      includeCoeff p β I (E.t i * E.partialOp i x) := by
  rw [divided, transport_apply, map_includeCoeff, logOp_apply]

theorem dilation_apply (i : Fin d) (x : H(R)) :
    dilation p β I E i (includeCoeff p β I x) = includeCoeff p β I (E.shift i x) := by
  rw [dilation, transport_apply, map_includeCoeff]
  rfl

theorem divided_commute (i j : Fin d) :
    Function.Commute (divided p β I E i) (divided p β I E j) :=
  transport_commute G (logOp E) (logOp_commute E) i j

theorem divided_difference (fg : I.FG)
    (le : (phIdeal p S).map (β.comp (algebraMap S Ap)) ≤ I) (i : Fin d) :
    β (algebraMap S Ap h) • divided p β I E i = dilation p β I E i - LinearMap.id := by
  have e : ModuleCat.ofHom (h • logOp E i) =
      ModuleCat.ofHom (E.shift i).toLinearMap - 𝟙 (ModuleCat.of S H(R)) :=
    ModuleCat.hom_ext (LinearMap.ext (logOp_difference E i))
  have eq := (G).congr_map e
  rw [Functor.map_sub, (G).map_id] at eq
  have eq' := congrArg ModuleCat.Hom.hom eq
  rw [ModuleCat.hom_sub, ModuleCat.hom_id, map_smul_extension p β I fg le] at eq'
  exact LinearMap.ext fun x => by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, divided, dilation, transport_apply,
      transport_apply]
    exact LinearMap.congr_fun eq' x

/-- Paper: Complete I.3.5.3.1, p. 102, and BMS §9. Strict comparison
after the three coefficient functors. -/
def comparison (hu : ∀ i, IsUnit (E.t i)) :
    ((G).mapHomologicalComplex (.up ℕ)).obj E.L ≅
      koszul _ (divided_commute p β I E) :=
  ((G).mapHomologicalComplex (.up ℕ)).mapIso (integralIso E hu) ≪≫
    transportIso G (logOp E) (logOp_commute E)

theorem comparison_apply (hu : ∀ i, IsUnit (E.t i)) (n : ℕ)
    (x : (Fin n ↪o Fin d) → H(R)) (K : Fin n ↪o Fin d) :
    (comparison p β I E hu).hom.f n (includeCoeff p β I x) K =
      includeCoeff p β I (weight E K * x K) := by
  let u : Module.End S ((Fin n ↪o Fin d) → H(R)) := ((integralIso E hu).hom.f n).hom
  change (transportIso G (logOp E) (logOp_commute E)).hom.f n
    ((G).map (ModuleCat.ofHom u) (includeCoeff p β I x)) K = _
  erw [map_includeCoeff p β I u x, transportIso_apply, map_includeCoeff]
  exact congrArg (includeCoeff p β I) (integralIso_apply E hu n x K)

end Coefficients

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local instance valuationNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance valuationComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt 𝒪[Cyclo.C c] p.val)
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "μ" => WittVector.teichmuller p.val (Cyclo.ε c) - 1

/-- Paper: Complete I.3.5.3.1, p. 102. The coefficient map from the
direct completion, through its power series identification. -/
def periodScalars : Ap →+* W :=
  (periodBaseDp p.val c.C c.ε c.roots).comp (exists_apEquiv_adic p).choose.toRingHom

theorem periodScalars_flat : (periodScalars c).Flat :=
  (RingHom.Flat.of_bijective (f := (exists_apEquiv_adic p).choose.toRingHom)
    (exists_apEquiv_adic p).choose.bijective).comp (periodBaseDp_flat p.val c.C c.ε c.roots)

theorem periodScalars_h : periodScalars c (algebraMap S Ap h) = μ := by
  change periodBaseDp p.val c.C c.ε c.roots ((exists_apEquiv_adic p).choose
    (algebraMap S Ap h)) = _
  exact (congrArg (periodBaseDp p.val c.C c.ε c.roots)
    (((exists_apEquiv_adic p).choose_spec h).trans (toAp_h p))).trans
      (periodBaseDp_X p.val c.C c.ε c.roots)

theorem periodScalars_X :
    periodScalars c (algebraMap S Ap Polynomial.X) = WittVector.teichmuller p.val c.ε := by
  have e := periodScalars_h c
  rw [h, map_sub, map_one, map_sub, map_one] at e
  exact sub_left_inj.mp e

/-- The ideal of period completion, using the generator of the actual Witt test. -/
@[expose] def periodIdeal : Ideal W := Ideal.span {(p.val : W), c.ξ}

theorem periodIdeal_fg : (periodIdeal c).FG := Submodule.fg_span (Set.toFinite _)

theorem periodScalars_le [PeriodPair c] :
    (phIdeal p S).map ((periodScalars c).comp (algebraMap S Ap)) ≤ periodIdeal c := by
  change (Ideal.span {(p.val : S), h}).map _ ≤ _
  rw [Ideal.map_span, Set.image_pair, map_natCast, RingHom.comp_apply, periodScalars_h,
    Ideal.span_le, Set.pair_subset_iff]
  refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
  exact (Ideal.span_mono (show ({c.ξ} : Set W) ⊆ {(p.val : W), c.ξ} from
    Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))) (QBase.period c).pair.sub_one

variable {A : Type} [CommRing A] (F : VerySmallFrame A)
local notation "G" => completedExtension p (periodScalars c) (periodIdeal c)

/-- The period extension of the book's fixed-frame complex. -/
@[expose] def periodJackson : CochainComplex (ModuleCat.{0} W) ℕ :=
  ((G).mapHomologicalComplex (.up ℕ)).obj (frame F).L

/-- The fixed-frame logarithmic Koszul complex on those coefficients. -/
@[expose] def logarithmic : CochainComplex (ModuleCat.{0} W) ℕ :=
  koszul _ (divided_commute p (periodScalars c) (periodIdeal c) (frame F))

/-- Paper: Complete §I.3.2.3 and I.3.5.3.1, pp. 85 and 102, BMS §9.
The strict logarithmic comparison, valid also for the zero formal model. -/
def jacksonIso : periodJackson c F ≅ logarithmic c F :=
  comparison p (periodScalars c) (periodIdeal c) (frame F) (frame_unit F)

theorem jacksonIso_apply (n : ℕ)
    (x : (Fin n ↪o Fin F.d) → H(S ⊗[ℤ] A)) (K : Fin n ↪o Fin F.d) :
    (jacksonIso c F).hom.f n (includeCoeff p (periodScalars c) (periodIdeal c) x) K =
      includeCoeff p (periodScalars c) (periodIdeal c)
        ((∏ j, (frame F).t (K j)) * x K) :=
  comparison_apply p _ _ (frame F) (frame_unit F) n x K

/-- The logarithmic differential really divides γᵢ − 1 by μ on all coefficients. -/
theorem period_difference [PeriodPair c] (i : Fin F.d) :
    (μ) • divided p (periodScalars c) (periodIdeal c) (frame F) i =
      dilation p (periodScalars c) (periodIdeal c) (frame F) i - LinearMap.id := by
  rw [← periodScalars_h]
  exact divided_difference p _ _ _ (periodIdeal_fg c) (periodScalars_le c) i

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
