module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous

/-!
# From integral functions to continuous Witt cochains

Paper: Complete I.3.5.3.1, p. 102, via BMS §§5, 9.
The weak topology tests a single Witt coordinate at a single tilt level.
Consequently passage from locally constant integral functions to continuous
period functions requires no uniform bound on their levels of definition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Mod

variable (p : ℕ) [Fact p.Prime] (T R : Type) [TopologicalSpace T] [CommRing R]

private def reduceLC : ModP (LocallyConstant T R) p →+* LocallyConstant T (ModP R p) :=
  Ideal.Quotient.lift _ (LocallyConstant.mapRingHom (Ideal.Quotient.mk _)) (by
    change span {(p : LocallyConstant T R)} ≤ RingHom.ker (LocallyConstant.mapRingHom (Ideal.Quotient.mk (span {(p : R)})))
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    ext t
    exact (map_natCast (LocallyConstant.evalRingHom t) p).trans
      ((map_natCast (Ideal.Quotient.mk _) p).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _))))

/-- Reduction commutes with locally constant functions, even when there
is no canonical division by p. -/
def locallyConstantMod : ModP (LocallyConstant T R) p ≃+* LocallyConstant T (ModP R p) := by
  apply RingEquiv.ofBijective (reduceLC p T R)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h (t : T) : (p : R) ∣ f t :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg (fun z : LocallyConstant T (ModP R p) => z t) hx))
    classical
    let d : R → R := fun r => if hr : (p : R) ∣ r then hr.choose else 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine Ideal.mem_span_singleton.mpr ⟨f.map d, ?_⟩
    ext t
    change f t = (LocallyConstant.evalRingHom t (p : LocallyConstant T R)) * d (f t)
    rw [map_natCast, show d (f t) = (h t).choose from dite_eq_left (h t)]
    exact (h t).choose_spec
  · intro f
    let l := Function.surjInv (Ideal.Quotient.mk_surjective (I := span {(p : R)}))
    refine ⟨Ideal.Quotient.mk _ (f.map l), ?_⟩
    ext t
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective (f t)

/-- Passing to the completion at precision one. -/
def completionMod : ModP PComp(p, R) p ≃+* ModP R p :=
  (Ideal.quotEquivOfEq (show span {(p : PComp(p, R))} = span {(p : PComp(p, R)) ^ 1}
    by rw [pow_one])).trans ((KummerTorus.truncate p R 1).trans
      (Ideal.quotEquivOfEq (by rw [pow_one])))

/-- Special fibre of the completed ring of locally constant functions. -/
def completedFunctionsMod :
    ModP PComp(p, LocallyConstant T R) p ≃+* LocallyConstant T (ModP PComp(p, R) p) :=
  (completionMod p _).trans ((locallyConstantMod p T R).trans
    (LocallyConstant.congrRightRingEquiv (completionMod p R).symm))

theorem completionMod_of (x : R) :
    completionMod p R (Ideal.Quotient.mk _ (algebraMap R PComp(p, R) x)) =
      Ideal.Quotient.mk _ x := by
  simp only [completionMod, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, KummerTorus.truncate_of]

/-- The special fibre can be tested on uncompleted functions. -/
theorem completionMod_surj (x : ModP PComp(p, R) p) :
    ∃ y : R, Ideal.Quotient.mk _ (algebraMap R PComp(p, R) y) = x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (completionMod p R x)
  exact ⟨y, (completionMod p R).injective ((completionMod_of p R y).trans hy)⟩

theorem completedFunctionsMod_of (f : LocallyConstant T R) (t : T) :
    completedFunctionsMod p T R
      (Ideal.Quotient.mk _ (algebraMap (LocallyConstant T R) PComp(p, LocallyConstant T R) f)) t =
        Ideal.Quotient.mk _ (algebraMap R PComp(p, R) (f t)) := by
  rw [completedFunctionsMod, RingEquiv.trans_apply, completionMod_of]
  exact (completionMod p R).symm_apply_eq.mpr (completionMod_of p R (f t)).symm

end Mod

/-- Compatibility of the p-adic completion mod-p identification with ring homomorphisms. -/
theorem completionMod_natural (p : ℕ) [Fact p.Prime] {A B : CommRingCat.{0}}
    (f : A ⟶ B) (x : ModP ((completeRing p).obj A) p) :
    completionMod p B (ModP.map p ((completeRing p).map f).hom x) =
      ModP.map p f.hom (completionMod p A x) := by
  obtain ⟨y, rfl⟩ := completionMod_surj p A x
  let g : PComp(p, A) →+* PComp(p, B) := ((completeRing p).map f).hom
  have h : g (algebraMap A PComp(p, A) y) =
      algebraMap B PComp(p, B) (f.hom y) :=
    KummerTorus.extend_of p f.hom.toIntAlgHom y
  change completionMod p B (ModP.map p g (Ideal.Quotient.mk _ (algebraMap A PComp(p, A) y))) =
    ModP.map p f.hom (completionMod p A (Ideal.Quotient.mk _ (algebraMap A PComp(p, A) y)))
  rw [ModP.map_mk, h, completionMod_of, completionMod_of, ModP.map_mk]

section Coefficients

variable {p : ℕ} [Fact p.Prime] {T D R : Type} [TopologicalSpace T] [CommRing D] [CommRing R]
    [Fact ¬IsUnit (p : D)] [Fact ¬IsUnit (p : R)]
    (e : ModP D p ≃+* LocallyConstant T (ModP R p))

/-- Evaluation of compatible Frobenius systems. -/
def tiltAt (t : T) : PreTilt D p →+* PreTilt R p :=
  Perfection.map p ((LocallyConstant.evalRingHom t).comp e.toRingHom)

theorem tiltAt_coeff (t : T) (x : PreTilt D p) (j : ℕ) :
    PreTilt.coeff j (tiltAt e t x) = e (PreTilt.coeff j x) t := by
  rw [PreTilt.coeff_def, PreTilt.coeff_def]
  exact Perfection.coeff_map p ((LocallyConstant.evalRingHom t).comp e.toRingHom) x j

/-- The tilt consists of systems which are locally constant at each precision. -/
theorem tiltAt_range (f : T → PreTilt R p) :
    (∃ x, ∀ t, tiltAt e t x = f t) ↔
      ∀ j, IsLocallyConstant (fun t => PreTilt.coeff j (f t)) := by
  constructor
  · rintro ⟨x, rfl'⟩ j
    simp only [← rfl', tiltAt_coeff]
    exact (e (PreTilt.coeff j x)).isLocallyConstant
  · intro h
    let a (j : ℕ) := e.symm ⟨_, h j⟩
    have ha (j : ℕ) : a (j+1) ^ p = a j := by
      apply e.injective
      rw [map_pow, show e (a (j+1)) = _ from e.apply_symm_apply _,
        show e (a j) = _ from e.apply_symm_apply _]
      ext t
      rw [LocallyConstant.pow_apply]
      exact PreTilt.coeff_pow_p (f t) j
    refine ⟨⟨a, ha⟩, fun t => PreTilt.ext fun j => ?_⟩
    erw [tiltAt_coeff]
    exact DFunLike.congr_fun (e.apply_symm_apply ⟨_, h j⟩) t

local notation "W" => WittVector p (PreTilt R p)
local notation "L" => WittVector p (PreTilt D p)

/-- The periodic coefficients evaluated at a tuple of group elements. -/
def wittAt (t : T) : L →+* W := WittVector.map (tiltAt e t)

theorem wittAt_coeff (t : T) (x : L) (i j : ℕ) :
    PreTilt.coeff j ((wittAt e t x).coeff i) = e (PreTilt.coeff j (x.coeff i)) t := by
  rw [wittAt, WittVector.map_coeff, tiltAt_coeff]

variable [TopologicalSpace (WittVector p (PreTilt R p))]
    [IsTopologicalRing (WittVector p (PreTilt R p))]

/-- Criterion for continuity into period coefficients with the weak topology. -/
@[expose] def TestsCoefficients (T : Type) [TopologicalSpace T] (p : ℕ) [Fact p.Prime]
    (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)]
    [TopologicalSpace (WittVector p (PreTilt R p))] : Prop :=
  ∀ f : T → WittVector p (PreTilt R p), Continuous f ↔ ∀ i j, IsLocallyConstant (fun t => PreTilt.coeff j ((f t).coeff i))

private def wittSections (h : TestsCoefficients T p R) : L →+* C(T, W) where
  toFun x := ⟨fun t => wittAt e t x, (h _).mpr fun i j => by
    simp only [wittAt_coeff]
    exact (e (PreTilt.coeff j (x.coeff i))).isLocallyConstant⟩
  map_one' := ContinuousMap.ext fun t => map_one (wittAt e t)
  map_mul' x y := ContinuousMap.ext fun t => map_mul (wittAt e t) x y
  map_zero' := ContinuousMap.ext fun t => map_zero (wittAt e t)
  map_add' x y := ContinuousMap.ext fun t => map_add (wittAt e t) x y

/-- Witt vectors on the tilt of completed functions are precisely continuous
functions on the parameter space. -/
def wittSectionsEquiv (h : TestsCoefficients T p R) : L ≃+* C(T, W) := by
  apply RingEquiv.ofBijective (wittSections e h)
  constructor
  · intro x y hxy
    refine WittVector.ext fun i => PreTilt.ext fun j => e.injective ?_
    ext t
    rw [← wittAt_coeff, ← wittAt_coeff]
    exact congrArg (fun z : C(T, W) => PreTilt.coeff j ((z t).coeff i)) hxy
  · intro f
    choose a ha using fun i => (tiltAt_range e (fun t => (f t).coeff i)).mpr
      ((h f).mp f.continuous i)
    refine ⟨WittVector.mk p a, ContinuousMap.ext fun t => WittVector.ext fun i => ?_⟩
    exact ha i t

theorem wittSectionsEquiv_apply (h : TestsCoefficients T p R) (x : L) (t : T) :
    wittSectionsEquiv e h x t = wittAt e t x := by rfl

end Coefficients

section Tower

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)

variable [hn : Fact ¬IsUnit (p.val : Completed c b U)]

local instance weakNerve : TopologicalSpace W := weakTopology c b U
local instance nerveRing : IsTopologicalRing W := topologicalWitt c b U

theorem weakTestsCoefficients (T : Type) [TopologicalSpace T] : TestsCoefficients T q B := by
  let : TopologicalSpace (ModP B q) := ⊥
  let : DiscreteTopology (ModP B q) := ⟨rfl⟩
  intro f
  constructor
  · intro hf i j
    have h : Continuous (fun x : W => fun r n : ℕ => PreTilt.coeff n (x.coeff r)) :=
      continuous_induced_dom
    exact (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_apply j).comp ((continuous_apply i).comp (h.comp hf)))
  · intro hf
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => continuous_pi fun j => (hf i j).continuous

/-- Evaluation at the identity detects the nonunit condition needed by PreTilt. -/
theorem nerve_nonunit (k : ℕ) : Fact ¬IsUnit (q : N k) := by
  let f : LocallyConstant (H k) ↥P →+* P := LocallyConstant.evalRingHom 1
  let u : N k →+* B := (KummerTorus.extend q f.toIntAlgHom).toRingHom
  refine ⟨fun h => hn.out ?_⟩
  exact (map_natCast u q) ▸ h.map u

attribute [local instance] nerve_nonunit

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9. After the integral
locally constant function calculation, the completion, tilt and Witt
construction gives continuous cochains in all degrees. -/
def nerveWittEquiv (k : ℕ) : WittVector q (PreTilt (N k) q) ≃+* C(H k, W) :=
  letI := nerve_nonunit c b U k
  @wittSectionsEquiv q hp (H k) (N k) B _ _ _ (nerve_nonunit c b U k) hn
    (completedFunctionsMod q (H k) ↥P) _ _ (weakTestsCoefficients c b U (H k))

/-- Evaluation at a tuple keeps both the Witt and Frobenius coordinates. -/
theorem nerveWittEquiv_coeff (k : ℕ) (x : WittVector q (PreTilt (N k) q)) (g : H k) (i j : ℕ) :
    PreTilt.coeff j ((nerveWittEquiv c b U k x g).coeff i) =
      completedFunctionsMod q (H k) ↥P (PreTilt.coeff j (x.coeff i)) g :=
  by exact @wittAt_coeff q hp (H k) (N k) B _ _ _ (nerve_nonunit c b U k) hn
       (completedFunctionsMod q (H k) ↥P) g x i j

end Tower

end Masullo.Foundations.PrismaticSite.AOmega
