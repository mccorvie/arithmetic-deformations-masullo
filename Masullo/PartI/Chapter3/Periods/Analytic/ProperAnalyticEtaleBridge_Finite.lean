module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBetti
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Finite_Imports

/-!
# Finiteness at every coefficient level and vanishing of the first derived limit

Paper: Complete Theorem I.3.5.3.2, p. 103. In the singular cochain model we use
the Bockstein exact sequence instead of a finite cellular replacement. The finite
Artin comparison is an explicit input so that the dependence on SGA 4 is visible.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory AlgebraicGeometry HomologicalComplex IntegralEtale
open Masullo.ADI.Scholze

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

section Singular

open Coefficients

variable (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (p : Nat.Primes) (k : ℕ)

local notation "K" => cochains C ℤ
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)

private theorem reduction_zero : (p.val ^ k • 𝟙 K) ≫ reduction C p k = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext
    (LinearMap.ext fun (f : C.X j →ₗ[ℤ] ℤ) => LinearMap.ext fun x => ?_))
  change (((p.val ^ k) • (f : C.X j →ₗ[ℤ] ℤ) x : ℤ) : M(p,k)) = 0
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private def sequence := ShortComplex.mk _ _ (reduction_zero C p k)

/-- A functional vanishing modulo `n` lifts through multiplication by `n`. -/
private theorem lift_mul {A : Type} [AddCommGroup A] [Module ℤ A] [Module.Projective ℤ A]
    (n : ℕ) (f : A →ₗ[ℤ] ℤ) (hf : ∀ x, (f x : ZMod n) = 0) :
    ∃ g : A →ₗ[ℤ] ℤ, n • g = f := by
  let m := n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have h (x : A) : f x ∈ m.range := by
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hf x)
    exact ⟨a, (nsmul_eq_mul n a).trans ha.symm⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property m.rangeRestrict
    (f.codRestrict m.range h) m.surjective_rangeRestrict
  exact ⟨g, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

private theorem reduction_exact (ht : ∀ j, Module.Projective ℤ (C.X j)) :
    (sequence C p k).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro j
  have := ht j
  refine { exact := (ShortComplex.moduleCat_exact_iff _).mpr ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro x hx
    exact lift_mul (p.val ^ k) (x : C.X j →ₗ[ℤ] ℤ)
      (fun a => LinearMap.congr_fun (show ((Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap
        ∘ₗ (x : C.X j →ₗ[ℤ] ℤ)) = 0 from hx) a)
  · change Function.Injective fun x : C.X j →ₗ[ℤ] ℤ => (p.val ^ k) • x
    intro x y h
    exact LinearMap.ext fun z => nsmul_right_injective (pow_ne_zero k p.property.ne_zero)
      (LinearMap.congr_fun h z)
  · intro x
    exact Module.projective_lifting_property (Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap
      (x : C.X j →ₗ[ℤ] M(p,k)) ZMod.intCast_surjective

private theorem finite_middle {S : ShortComplex (ModuleCat.{0} ℤ)} (h : S.Exact)
    [m : Module.Finite ℤ S.X₁] [m' : Module.Finite ℤ S.X₃] : Module.Finite ℤ S.X₂ := by
  have := isNoetherian_of_range_eq_ker S.f.hom S.g.hom h.moduleCat_range_eq_ker
  infer_instance

private theorem finite_killed {V : Type} [AddCommGroup V] [m : Module ℤ V]
    [Module.Finite ℤ V] (d : ℕ) (hd : d ≠ 0) (h : ∀ x : V, d • x = 0) : Finite V := by
  obtain rfl : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  apply Module.finite_of_fg_torsion V
  intro x
  refine ⟨⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hd)⟩, ?_⟩
  change (d : ℤ) • x = 0
  rw [natCast_zsmul, h]

private theorem finite_reduction (ht : ∀ j, Module.Projective ℤ (C.X j)) (n : ℕ)
    (h₀ : Module.Finite ℤ ((K).homology n)) (h₁ : Module.Finite ℤ ((K).homology (n + 1))) :
    Finite ((cochains C M(p,k)).homology n) := by
  let T := cochains C M(p,k)
  have : Module.Finite ℤ (T.homology n) :=
    finite_middle (m := h₀) (m' := h₁) ((reduction_exact C p k ht).homology_exact₃ n (n + 1) rfl)
  have h : p.val ^ k • (𝟙 T) = 0 := by
    refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext
      (LinearMap.ext fun (f : C.X j →ₗ[ℤ] M(p,k)) => LinearMap.ext fun a => ?_))
    change (p.val ^ k) • f a = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (homologyFunctor _ _ n).map h
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at he
  exact finite_killed (V := T.homology n) (p.val ^ k) (pow_ne_zero k p.property.ne_zero)
    (fun x => congrArg (fun u => u.hom x) he)

open scoped Simplicial in
private theorem chains_projective {N : ℕ+} {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (j : ℕ) :
    Module.Projective ℤ ((EtaleComparison.singularChains g).X j) := by
  have : Projective ((EtaleComparison.singularChains g).X j) :=
    inferInstanceAs (Projective (∐ fun _ : (TopCat.toSSet.obj (complexPoints g)) _⦋j⦌ =>
      ModuleCat.of ℤ ℤ))
  exact ModuleCat.projective_of_module_projective _

end Singular

/-- Solve the difference equation for a countable tower of finite abelian groups.
The twisted transitions have a compatible family by the finite inverse limit theorem. -/
theorem difference_surjective {G : ℕ → Type*} [∀ k, AddCommGroup (G k)]
    [∀ k, Finite (G k)] (r : ∀ k, G (k + 1) → G k) :
    Function.Surjective (fun x : ∀ k, G k => fun k => x k - r k (x (k + 1))) := by
  intro y
  let f : ∀ k, G (k + 1) ⟶ G k := fun k => ↾(fun z => y k + r k z)
  let T := Functor.ofOpSequence (X := G) f
  have (j : ℕᵒᵖ) : Finite (T.obj j) := inferInstanceAs (Finite (G j.unop))
  have (j : ℕᵒᵖ) : Nonempty (T.obj j) := ⟨(0 : G j.unop)⟩
  obtain ⟨x, hx⟩ := nonempty_sections_of_finite_inverse_system T
  refine ⟨fun k => x ⟨k⟩, funext fun k => sub_eq_iff_eq_add.mpr ?_⟩
  have hh := hx (homOfLE (Nat.le_succ k)).op
  unfold T at hh
  rw [Functor.ofOpSequence_map_homOfLE_succ] at hh
  exact hh.symm

section Levels

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Finiteness of the cohomology of
the geometric generic fibre at each finite level, given the finite Artin comparison. -/
theorem finiteEtale (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (k n : ℕ) :
    Finite ((etaleFunctor (padicFiber p g) n).obj (coefficients p k)) := by
  obtain ⟨e⟩ := EtaleComparison.Embeddings.nonempty p
  let a := EtaleComparison.finiteEtaleBetti (.ofEmbeddings e) A s h k n
  have := finite_reduction (EtaleComparison.singularChains g) p k (chains_projective g) n
    (bettiCoh_finite_int g s h n) (bettiCoh_finite_int g s h (n + 1))
  exact Finite.of_equiv _ a.symm.toEquiv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cokernel of one minus the
transition shift on the product of the étale cohomology groups is zero. -/
theorem limOne_eq_zero (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (h : IsProper g) (n : ℕ) :
    let F := etaleFunctor (padicFiber p g) n
    Function.Surjective (fun x : ∀ k, F.obj (coefficients p k) =>
      fun k => x k - F.map (reduce p k) (x (k + 1))) := by
  have (k : ℕ) := finiteEtale p A s h k n
  exact difference_surjective (G := fun k => (etaleFunctor (padicFiber p g) n).obj
    (coefficients p k)) (fun k => (etaleFunctor (padicFiber p g) n).map (reduce p k))

end Levels

end Masullo.Complete.BettiLattices.ProperBeta
