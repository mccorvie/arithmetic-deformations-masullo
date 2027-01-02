module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Bounds
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentReducedForms
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-! Completed derived extension of the Čech–Alexander cochains along a
map b : B → D for which b(I) has divided powers modulo p. The closed
fibre of B is Noetherian and the cochains have bounded flat dimension
there. No finiteness is needed for D. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open PrimeComparison.LaurentChart CochainComplex.DerivedExtensionScalars
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation "ι" => ComplexShape.embeddingUpNat
local notation "C(" T "," L ")" => HomologicalComplex.extend (Functor.obj (affineCochains T) L) ι

section Completion

variable {S : Type u} [CommRing S] (r : S)
local notation "I" => Ideal.span (singleton r : Set S)
local notation "pc" => completionFunctor I (Submodule.fg_span_singleton _)

/-- A map passing the Koszul test for (r,r) is invertible after derived
r-completion. -/
theorem koszul_completion_isIso {X Y : DerivedCategory (ModuleCat.{u} S)}
    {f : X ⟶ Y} (hf : KoszulAcyclic r r f) : IsIso ((pc).map f) := by
  let hI : (I).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection S (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let η := completionUnit I hI
  have hc (Z : DerivedCategory (ModuleCat.{u} S)) :
      IsDerivedComplete (Ideal.span {r, r}) ((pc).obj Z) := by
    rw [Set.insert_eq_of_mem (Set.mem_singleton r)]
    exact H.1 Z
  obtain ⟨g, hg : f ≫ _ = η.app X⟩ := (hf.bijective (hc X)).surjective (η.app X)
  obtain ⟨a, ha : η.app Y ≫ _ = g⟩ := (H.2 Y _ (H.1 X)).surjective g
  have he : η.app X ≫ (pc).map f = f ≫ η.app Y := (η.naturality f).symm
  refine ⟨a, ?_, ?_⟩
  · apply (H.2 X _ (H.1 X)).injective
    change η.app X ≫ (pc).map f ≫ a = η.app X ≫ 𝟙 _
    erw [← Category.assoc, he, Category.assoc, ha, hg, Category.comp_id]
  · apply (H.2 Y _ (H.1 Y)).injective
    apply (hf.bijective (hc Y)).injective
    change f ≫ η.app Y ≫ a ≫ (pc).map f = f ≫ η.app Y ≫ 𝟙 _
    erw [← Category.assoc (η.app Y), ha, ← Category.assoc, hg, he, Category.comp_id]

end Completion

section Powers

variable {T S : Type u} [CommRing T] [CommRing S]

/-- If b(d) has a divided power of order p, then (d,p)ᵖ maps into pS. -/
theorem closed_pow (p : Nat.Primes) (b : T →+* S) (K : Ideal T)
    (hK : K = ⊥ ∨ ∃ d, IsRegular d ∧ K = Ideal.span {d})
    (H : Ideal S) (γ : DividedPowers H) (hb : K ≤ H.comap b) :
    (K ⊔ Ideal.span {(p.val : T)}) ^ p.val ≤
      (Ideal.span {b (p.val : T), (p.val : S)}).comap b := by
  let Q := Ideal.span {b (p.val : T), (p.val : S)}
  have hp : (p.val : S) ∈ Q := Ideal.subset_span (by simp)
  have hx : ∃ d ∈ K, K = Ideal.span {d} := by
    rcases hK with h | ⟨d, _, h⟩
    · exact ⟨0, K.zero_mem, h.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨d, h ▸ Ideal.mem_span_singleton_self d, h⟩
  obtain ⟨d, hd, h⟩ := hx
  have hz : b d ^ p.val ∈ Q := by
    rw [← γ.factorial_mul_dpow_eq_pow (hb hd), ← Nat.mul_factorial_pred p.property.ne_zero,
      Nat.cast_mul, mul_assoc]
    exact Q.mul_mem_right _ hp
  let g := (Ideal.Quotient.mk Q).comp b
  have hs : (K ⊔ Ideal.span {(p.val : T)}).map g ≤ Ideal.span {g d} := by
    rw [Ideal.map_sup, h, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton]
    refine sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have : g (p.val : T) = 0 := by
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [this]
    exact Ideal.zero_mem _
  intro x hx
  have hm := Ideal.pow_right_mono hs p.val ((Ideal.map_pow g _ _) ▸ Ideal.mem_map_of_mem g hx)
  have hg : g d ^ p.val = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((map_pow b d p.val).symm ▸ hz)
  rw [Ideal.span_singleton_pow, hg, Ideal.span_singleton_zero] at hm
  have hz' : Ideal.Quotient.mk Q (b x) = 0 := Ideal.mem_bot.mp hm
  exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hz')

end Powers

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "J₀" => IB ⊔ pI B

/-- The ideal of the original prism remains principal, with a regular
generator, on the completed base. -/
theorem completedBase_principal (N : Normalization G) (p : Nat.Primes) :
    Ideal.map (toCompletedBase G p) G.I = ⊥ ∨
      ∃ d, IsRegular d ∧ Ideal.map (toCompletedBase G p) G.I = Ideal.span {d} := by
  rcases N.principal with hi | ⟨a, ha, hi⟩
  · left
    rw [hi, Ideal.map_bot]
  let := N.noetherian
  let : Module.Flat A (CompletedBase G p) :=
    Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  refine .inr ⟨toCompletedBase G p a, isLeftRegular_iff_isRegular.mp
    (ha.isSMulRegular.of_flat («S» := CompletedBase G p)), ?_⟩
  rw [hi, Ideal.map_span, Set.image_singleton]

private theorem flat_terms (F : MarkedDiagram N V p) (hF : F.IsCechAlexander) (i : ℤ) :
    Module.Flat B ((C(B,F.algebras)).X i) := by
  let X := (affineCochains B).obj F.algebras
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have : Module.Flat B (X.X n) := cechAlexander_flat_completedBase F hF ⦋n⦌
    exact Module.Flat.of_linearEquiv (X.extendXIso ι hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (X.extend ι).X i →ₗ[B] B) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The canonical map from
derived to termwise extension of the Čech–Alexander cochains along b is
invertible after derived p-completion. The hypotheses on the target are
that p is regular and that b(I) lies in an ideal with divided powers. -/
theorem crystalline_scalar_comparison (F : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    {D : Type u} [CommRing D] (hr : IsRegular (p.val : D)) (b : B →+* D)
    (H : Ideal D) (γ : DividedPowers H) (hb : IB ≤ H.comap b) :
    IsIso ((completionFunctor (pI D) (Submodule.fg_span_singleton _)).map
      ((totalDerivedExtensionScalars.{u,u,0} b).comparison.app (C(B,F.algebras)))) := by
  let := N.noetherian
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _
    (completedBaseEquiv G p).symm.toRingEquiv
  obtain ⟨L, f, hf, hL, hu, hl⟩ := cechAlexander_reduced_boundedFlat F hF
  obtain ⟨h₀, h⟩ := cechAlexander_reduced_flat F hF
  have hB := primeQuotientBound_of_quasiIso (noetherian_purity _) h₀ hL hu h hl f hf
  have hk := koszul_comparison_of_closed b (p.val : D) (p.val : B) IB (C(B,F.algebras))
    ((completedBase_principal N p).imp_right fun ⟨d, hd, h⟩ => ⟨d, hd.left, h⟩)
    (crystallineBase_regular p N).isSMulRegular hr
    ⟨p.val, closed_pow p b IB (completedBase_principal N p) H γ hb⟩
    (flat_terms F hF) (.inr (.inr ⟨_, hB⟩))
  rw [map_natCast] at hk
  exact koszul_completion_isIso _ hk

end Masullo.ADIV.Interpolation.CrystallinePullback
