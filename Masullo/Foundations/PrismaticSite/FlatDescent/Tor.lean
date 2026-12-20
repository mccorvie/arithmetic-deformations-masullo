module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.Foundations.PrismaticSite.FlatDescent.Tor_Imports

/-!
# Completely flat modules and vanishing of higher Tor on torsion modules

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2 and §3.

For a `K`-completely flat `A`-module `M`, higher `Tor` against any `A`-module annihilated by a
power of `K` vanishes; consequently the finite reductions `(A / K^e) ⊗_A M` are flat (and
faithfully flat under complete faithful flatness) over `A / K^e`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

section Tor

open MonoidalCategory

variable {A : Type u} [CommRing A]

/-- Tensoring by a projective module preserves projectives and homology. The associator
therefore identifies `Torᵢ(M, N ⊗ P)` with `Torᵢ(M, N) ⊗ P`. -/
private theorem tor_vanish_tensor_projective (M N P : ModuleCat.{u} A) [Projective P]
    (i : ℕ) (h : IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj N)) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj (ModuleCat.of A (N ⊗[A] P))) := by
  have : Module.Projective A P := inferInstance
  have : Module.Flat A P := inferInstance
  have : PreservesFiniteColimits (tensorRight P) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight P)
  have : (tensorRight P).PreservesHomology := Functor.preservesHomologyOfExact _
  have : (tensorRight P).PreservesProjectiveObjects := by
    constructor
    intro X hX
    have : Module.Projective A X := inferInstance
    exact (IsProjective.iff_projective (R := A) (X ⊗[A] P)).mp inferInstance
  let e : tensorLeft M ⋙ tensorRight P ≅ tensorRight P ⋙ tensorLeft M :=
    NatIso.ofComponents (fun X => α_ M X P) (fun f => associator_naturality_middle M f P)
  let t := ((tensorRight P).compLeftDerivedIso (tensorLeft M) i).symm ≪≫
    Functor.leftDerivedIsoOfNatIso e.symm i ≪≫
    (tensorLeft M).leftDerivedCompIso (tensorRight P) i
  exact ((tensorRight P).map_isZero h).of_iso (t.app N)

private theorem leftDerivedZero_mono_iff
    (M : ModuleCat.{u} A) {X Y : ModuleCat.{u} A} (f : X ⟶ Y) :
    Mono (((tensorLeft M).leftDerived 0).map f) ↔ Mono ((tensorLeft M).map f) := by
  let e := (tensorLeft M).leftDerivedZeroIsoSelf
  constructor
  · intro h
    rw [← NatIso.naturality_1 e f]
    infer_instance
  · intro h
    rw [← NatIso.naturality_2 e f]
    infer_instance

private theorem lTensor_injective_of_tor_one (M : ModuleCat.{u} A)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj S.X₃)) :
    Function.Injective (S.f.hom.lTensor M) := by
  have hm := ((tensorLeft M).leftDerived_exact_δ₂ hS 0).mono_g (h.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp ((leftDerivedZero_mono_iff M S.f).mp hm)

private theorem tor_one_of_lTensor_injective (M : ModuleCat.{u} A)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj S.X₂))
    (hf : Function.Injective (S.f.hom.lTensor M)) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj S.X₃) := by
  have := (leftDerivedZero_mono_iff M S.f).mpr ((ModuleCat.mono_iff_injective _).mpr hf)
  exact ((tensorLeft M).leftDerived_exact_δ₁ hS 0).isZero_X₂ (h.eq_of_src _ _)
    (zero_of_comp_mono _ ((tensorLeft M).leftDerivedδ_comp_map_f hS 0))

end Tor

section BaseChange

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- For a map of `B`-modules, tensoring over `A` by `M` tests the same injectivity as
tensoring over `B` by `B ⊗[A] M`. -/
private theorem lTensor_injective_iff_baseChange (M : Type u) [AddCommGroup M] [Module A M]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module B X] [IsScalarTower A B X]
    [Module A Y] [Module B Y] [IsScalarTower A B Y] (f : X →ₗ[B] Y) :
    Function.Injective ((f.restrictScalars A).lTensor M) ↔
      Function.Injective (f.lTensor (B ⊗[A] M)) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, LinearMap.lTensor_inj_iff_rTensor_inj]
  let eX := (AlgebraTensorModule.cancelBaseChange A B B X M).symm
  let eY := (AlgebraTensorModule.cancelBaseChange A B B Y M).symm
  rw [← Equiv.comp_injective _ eY.toEquiv, ← Equiv.injective_comp eX.toEquiv]
  apply iff_of_eq
  apply congrArg Function.Injective
  funext z
  induction z using TensorProduct.inductionOn with
  | tmul x m => rfl
  | add x y hx hy =>
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, map_add] at hx hy ⊢
    rw [hx, hy]

/-- Vanishing against `B` and flatness of the reduction imply vanishing against every
`B`-module. Present `N` by `B ⊗[A] P` for an `A`-projective `P`. In degree one flatness
preserves the kernel inclusion. In higher degrees shift to the kernel. -/
private theorem tor_vanish_of_flat_baseChange (M : ModuleCat.{u} A)
    (h : ∀ n : ℕ, 0 < n →
      IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj (ModuleCat.of A B)))
    (hflat : Module.Flat B (B ⊗[A] M)) (i : ℕ) (hi : 0 < i) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N],
      IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj (ModuleCat.of A N)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    intro N _ _ _ _
    let X := ModuleCat.of A N
    let P : ModuleCat.{u} A := Projective.over X
    let p : B ⊗[A] P →ₗ[B] N := (Projective.π X).hom.liftBaseChange B
    have hp : Function.Surjective p := by
      intro y
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (Projective.π X)).mp inferInstance y
      exact ⟨1 ⊗ₜ[A] x, LinearMap.liftBaseChange_one_tmul B (Projective.π X).hom x⟩
    have hs := LinearMap.shortExact_shortComplexKer (f := p.restrictScalars A) hp
    have hmid := tor_vanish_tensor_projective M (ModuleCat.of A B) P (j + 1) (h _ hi)
    let L := p.ker.restrictScalars A
    cases j with
    | zero =>
      let ι : L →ₗ[B] B ⊗[A] P := p.ker.subtype
      have hcomp := lTensor_injective_iff_baseChange (A := A) M ι
      have hinj := Module.Flat.lTensor_preserves_injective_linearMap
        (M := B ⊗[A] M) ι p.ker.injective_subtype
      exact tor_one_of_lTensor_injective M hs hmid (hcomp.mpr hinj)
    | succ j =>
      have hk := ih (j + 1) (Nat.lt_succ_self _) (Nat.succ_pos _) L
      exact ((MonoidalCategory.tensorLeft M).leftDerived_exact_δ₁ hs (j + 1)).isZero_X₂
        (hmid.eq_of_src _ _) (hk.eq_of_tgt _ _)

/-- Apply the degree-one Tor sequence to the cokernel of an injection of `B`-modules. -/
private theorem flat_baseChange_of_tor_one (M : ModuleCat.{u} A)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N],
      IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj (ModuleCat.of A N))) :
    Module.Flat B (B ⊗[A] M) := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro X Y _ _ _ _ f hf
  let Q := Y ⧸ f.range
  let : Module A X := Module.compHom X (algebraMap A B)
  let : Module A Y := Module.compHom Y (algebraMap A B)
  let : Module A Q := Module.compHom Q (algebraMap A B)
  have : IsScalarTower A B X := IsScalarTower.of_compHom A B X
  have : IsScalarTower A B Y := IsScalarTower.of_compHom A B Y
  have : IsScalarTower A B Q := IsScalarTower.of_compHom A B Q
  have hex : Function.Exact (f.restrictScalars A) (f.range.mkQ.restrictScalars A) :=
    f.exact_map_mkQ_range
  let S := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact S hex hf f.range.mkQ_surjective
  exact (lTensor_injective_iff_baseChange M f).mp (lTensor_injective_of_tor_one M hs (h Q))

end BaseChange

section Annihilator

variable {A : Type u} [CommRing A] {K : Ideal A}

private theorem tor_vanish_of_le_annihilator (M N : ModuleCat.{u} A)
    (hM : IsCompletelyFlatModule A K M) (hN : K ≤ Module.annihilator A N)
    (i : ℕ) (hi : 0 < i) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj N) := by
  have ht : Module.IsTorsionBySet A N K :=
    (Module.isTorsionBySet_iff_subset_annihilator A N).mpr hN
  let := ht.module
  have : IsScalarTower A (A ⧸ K) N := ht.isScalarTower
  exact tor_vanish_of_flat_baseChange (B := A ⧸ K) M hM.1 hM.2 i hi N

private theorem smul_top_eq_bot_of_quotient_module (I : Ideal A) (N : Type u)
    [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] :
    I • (⊤ : Submodule A N) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr x _ => ?_)
  rw [Submodule.mem_bot, ← IsScalarTower.algebraMap_smul (A ⧸ I),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]

end Annihilator

/-- Paper: BS §1.2, pp. 10–11. If `M` is `K`-completely flat over `A` and `N` is annihilated by
`K ^ e` (`e ≥ 1`), then `Tor_i^A(M, N) = 0` for every `i > 0`. -/
theorem tor_vanish_of_completelyFlat_of_pow_annihilates
    {A : Type u} [CommRing A] {K : Ideal A}
    (M N : ModuleCat.{u} A) (e : ℕ) (he : 1 ≤ e)
    (hM : IsCompletelyFlatModule A K M)
    (hN : (K ^ e) • (⊤ : Submodule A N) = ⊥)
    (i : ℕ) (hi : 0 < i) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj M).obj N) := by
  induction e, he using Nat.le_induction generalizing N with
  | base =>
    rw [pow_one, ← Submodule.le_annihilator_iff, Submodule.annihilator_top] at hN
    exact tor_vanish_of_le_annihilator M N hM hN i hi
  | succ e he ih =>
    let L := (K ^ e) • (⊤ : Submodule A N)
    have hL : K ≤ L.annihilator := by
      rw [Submodule.le_annihilator_iff]
      rw [pow_succ', Submodule.mul_smul] at hN
      exact hN
    have hQ : K ^ e • (⊤ : Submodule A (N ⧸ L)) = ⊥ := by
      rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
      exact (Module.isTorsionBySet_iff_subset_annihilator A _).mp
        (Module.isTorsionBySet_quotient_ideal_smul N (K ^ e))
    have hex := LinearMap.exact_subtype_mkQ L
    let S := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
    have hs := ModuleCat.shortComplex_shortExact S hex L.injective_subtype L.mkQ_surjective
    have h₁ := tor_vanish_of_le_annihilator M (ModuleCat.of A L) hM hL i hi
    have h₃ := ih (ModuleCat.of A (N ⧸ L)) hQ
    exact ((MonoidalCategory.tensorLeft M).leftDerived_exact hs i).isZero_X₂
      (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Paper: BS §1.2, pp. 10–11. If `M` is `K`-completely flat over `A`, then `(A / K^e) ⊗_A M`
is flat over `A / K^e` for every `e ≥ 1`. -/
theorem flat_quotient_pow_of_completelyFlat
    {A : Type u} [CommRing A] {K : Ideal A}
    (M : ModuleCat.{u} A) (e : ℕ) (he : 1 ≤ e)
    (hM : IsCompletelyFlatModule A K M) :
    Module.Flat (A ⧸ K ^ e) ((A ⧸ K ^ e) ⊗[A] M) := by
  refine flat_baseChange_of_tor_one (B := A ⧸ K ^ e) M ?_
  intro N _ _ _ _
  exact tor_vanish_of_completelyFlat_of_pow_annihilates M (ModuleCat.of A N) e he hM
    (smul_top_eq_bot_of_quotient_module (K ^ e) N) 1 Nat.zero_lt_one

section

variable {A : Type u} [CommRing A] {K : Ideal A}

/-- Faithfulness modulo `K` detects that `N / KN = 0`. Since a power of `K` kills `N`,
iterating `KN = N` gives `N = 0` without a finiteness assumption. -/
private theorem subsingleton_of_tensor_of_pow_annihilates (M : ModuleCat.{u} A)
    (hf : Module.FaithfullyFlat (A ⧸ K) ((A ⧸ K) ⊗[A] M)) (N : Type u)
    [AddCommGroup N] [Module A N] (e : ℕ) (hN : K ^ e • (⊤ : Submodule A N) = ⊥)
    (h : Subsingleton (N ⊗[A] M)) : Subsingleton N := by
  let L := K • (⊤ : Submodule A N)
  have : IsScalarTower A (A ⧸ K) (N ⧸ L) :=
    (Module.isTorsionBySet_quotient_ideal_smul N K).isScalarTower
  have : Subsingleton ((N ⧸ L) ⊗[A] M) :=
    (LinearMap.rTensor_surjective M L.mkQ_surjective).subsingleton
  have : Subsingleton ((N ⧸ L) ⊗[A ⧸ K] ((A ⧸ K) ⊗[A] M)) :=
    (AlgebraTensorModule.cancelBaseChange A (A ⧸ K) (A ⧸ K) (N ⧸ L) M).injective.subsingleton
  have hL : K • (⊤ : Submodule A N) = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp
      (Module.FaithfullyFlat.rTensor_reflects_triviality (A ⧸ K) ((A ⧸ K) ⊗[A] M) (N ⧸ L))
  have hpow : ∀ n : ℕ, K ^ n • (⊤ : Submodule A N) = ⊤ := by
    intro n
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ n ih => rw [pow_succ, Submodule.mul_smul, hL, ih]
  have : Subsingleton (⊤ : Submodule A N) :=
    Submodule.subsingleton_iff_eq_bot.mpr ((hpow e).symm.trans hN)
  exact (Submodule.topEquiv (R := A) (M := N)).surjective.subsingleton

end

/-- Paper: BS §1.2, pp. 10–11. If `M` is `K`-completely faithfully flat over `A`, then
`(A / K^e) ⊗_A M` is faithfully flat over `A / K^e` for every `e ≥ 1`. -/
theorem faithfullyFlat_quotient_pow_of_completelyFaithfullyFlat
    {A : Type u} [CommRing A] {K : Ideal A}
    (M : ModuleCat.{u} A) (e : ℕ) (he : 1 ≤ e)
    (hM : IsCompletelyFaithfullyFlatModule A K M) :
    Module.FaithfullyFlat (A ⧸ K ^ e) ((A ⧸ K ^ e) ⊗[A] M) := by
  refine (Module.FaithfullyFlat.iff_flat_and_rTensor_reflects_triviality _ _).mpr
    ⟨flat_quotient_pow_of_completelyFlat M e he hM.1, ?_⟩
  intro N _ _ h
  let B := A ⧸ K ^ e
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  exact subsingleton_of_tensor_of_pow_annihilates M hM.2 N e
    (smul_top_eq_bot_of_quotient_module (K ^ e) N)
    (AlgebraTensorModule.cancelBaseChange A B B N M).surjective.subsingleton

end Masullo.Foundations.PrismaticSite

end
end
