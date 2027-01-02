module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Derived

/-!
# Derived completeness from a Koszul model

Paper: Complete I.3.5.3.1, pp. 102–103. The derived completeness argument for the fixed frame only needs completeness of the coefficients. It therefore works on larger towers without a decomposition by weights.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Inflation
open CategoryTheory Limits DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)

open TauCeti PeriodChart

section Strict
variable {A : Type} [CommRing A] (u : A) (K : CochainComplex (ModuleCat A) ℤ)

private theorem completeHomology (hd : ∀ i, TauCeti.IsDerivedComplete (Ideal.span {u}) (K.X i))
    (i : ℤ) : TauCeti.IsDerivedComplete (Ideal.span {u}) (K.homology i) := by
  let j := (ComplexShape.up ℤ).prev i
  let d := (K.d i (i+1)).hom
  let b := (K.d j i).hom.codRestrict (LinearMap.ker d)
    (fun x => K.d_comp_d_apply j i (i+1) x)
  let π := K.moduleCatKerHomologyClass (next ℤ i)
  have he : LinearMap.ker π = LinearMap.range b := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    refine (K.exact_inclusion_moduleCatKerHomologyClass (next ℤ i)
      (show (ComplexShape.up ℤ).prev i = j from rfl) x).trans ?_
    constructor
    · rintro ⟨⟨_,y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,y,rfl⟩,rfl⟩
  apply TauCeti.IsDerivedComplete.of_linearEquiv _ (π.quotKerEquivOfSurjective
    (K.moduleCatKerHomologyClass_surjective (next ℤ i)))
  rw [he]
  exact (hd j).quotient_range ((hd i).ker (hd (i+1)) d) b

end Strict

local notation "H" => homologyFunctor (ModuleCat W)
local notation "emb" => ComplexShape.embeddingUpNat

section Extension

variable (K : CochainComplex (ModuleCat (WittVector p.val (PreTilt 𝒪[c.C] p.val))) ℕ)
local notation "L" => K.extend emb

private theorem extendComplete (hd : ∀ n, TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) (K.X n))
    (i : ℤ) : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) ((L).X i) := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n,hn⟩ := hi
    exact (hd n).of_linearEquiv (K.extendXIso emb hn).symm.toLinearEquiv
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb i (not_exists.mp hi))
  rw [TauCeti.isDerivedComplete_iff]
  intro a ha
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end Extension

section Model
variable {N : Type} [AddCommGroup N] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N]
    {r : ℕ} (D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N)

/-- The argument works for every commuting family with derived complete coefficients. -/
theorem complete_of_koszul (hc : ∀ i j, Function.Commute (D i) (D j))
    (hd : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) N)
    (C : DerivedCategory (ModuleCat W))
    (e : C ≅ Q.obj ((koszul D hc).extend emb)) :
    completeCohomology (q : W) C := by
  let K := koszul D hc
  let L := K.extend emb
  intro i
  let f : (H i).obj C ≅ L.homology i := (H i).mapIso e ≪≫ (homologyFunctorFactors _ i).app L
  apply TauCeti.IsDerivedComplete.of_linearEquiv _ f.symm.toLinearEquiv
  refine completeHomology _ _ (extendComplete c K ?_) i
  intro n
  exact TauCeti.IsDerivedComplete.pi (M := fun _ : Fin n ↪o Fin r => N) (fun _ => hd)

end Model

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Inflation
