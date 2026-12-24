module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Koszul

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open PeriodChart HomologicalComplex

section Splitting

private theorem divided_map {M N : Type} [AddCommGroup M] [Module W M] [AddCommGroup N]
    [Module W N] (f : M →ₗ[W] N) (x : M)
    (h : ∀ n, ∃ y, dividedXi c n • y = x) (n : ℕ) :
    ∃ y, dividedXi c n • y = f x := by
  obtain ⟨y,rfl⟩ := h n
  exact ⟨f y,(map_smul f _ _).symm⟩

private theorem split_homology {K A : CochainComplex (ModuleCat.{0} W) ℕ}
    {r : ℕ} (B : Fin r → CochainComplex (ModuleCat.{0} W) ℕ)
    (f : A ⟶ K) (P : K ⟶ A) (u : ∀ t, K ⟶ B t) (v : ∀ t, B t ⟶ K)
    (hs : P ≫ f + ∑ t, u t ≫ v t = 𝟙 K) (i : ℕ)
    (hA : DividedIntersection c (A.homology i))
    (ht : ∀ t (z : (B t).homology i), (∀ n, ∃ y, dividedXi c n • y = z) → z = 0) :
    DividedIntersection c (K.homology i) := by
  intro z hz
  have hz' (s : Finset (Fin r)) :
      (homologyMap (∑ t ∈ s, u t ≫ v t) i).hom z = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, homologyMap_zero]; rfl
    | @insert t s h ih =>
      rw [Finset.sum_insert h, homologyMap_add, homologyMap_comp, ModuleCat.hom_add,
        LinearMap.add_apply, ih, add_zero]
      change (homologyMap (v t) i).hom ((homologyMap (u t) i).hom z) = 0
      rw [ht t _ (divided_map c _ z hz), map_zero]
  have he := congrArg (fun a : K ⟶ K => (homologyMap a i).hom z) hs
  rw [homologyMap_add, homologyMap_id, ModuleCat.hom_add, LinearMap.add_apply,
    hz', add_zero, homologyMap_comp] at he
  obtain ⟨x,hx⟩ := hA _ (divided_map c (homologyMap P i).hom z hz)
  exact ⟨(homologyMap f i).hom x, (map_smul _ _ _).symm.trans ((congrArg _ hx).trans he)⟩

variable {M N : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
  [AddCommGroup N] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N] {r : ℕ}
  {D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N}
  {E : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M}

private def entry (hc : ∀ i j, Function.Commute (D i) (D j)) (n : ℕ)
    (x : (Fin n ↪o Fin r) → N) (I : Fin n ↪o Fin r) : (koszul D hc ⟶ koszul D hc) →+ N where
  toFun f := (show (Fin n ↪o Fin r) → N from (f.f n).hom x) I
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Paper: BMS §9, lem:niceintersection. Coefficient-level splitting
criterion in the notation of the integral comparison. An injective
difference in each fractional block must divide all other differences. -/
public theorem dividedIntersection_split (hc : ∀ i j, Function.Commute (D i) (D j))
    (he : ∀ i j, Function.Commute (E i) (E j))
    (f : M →ₗ[W] N) (hf : ∀ i x, f (E i x) = D i (f x))
    (P : N →ₗ[W] M) (hP : ∀ i x, P (D i x) = E i (P x))
    (B : Fin r → Type) [∀ t, AddCommGroup (B t)] [∀ t, Module W (B t)]
    (F : ∀ t, Fin r → Module.End W (B t)) (hcF : ∀ t i j, Function.Commute (F t i) (F t j))
    (u : ∀ t, N →ₗ[W] B t) (v : ∀ t, B t →ₗ[W] N)
    (hu : ∀ t i x, u t (D i x) = F t i (u t x))
    (hv : ∀ t i x, v t (F t i x) = D i (v t x))
    (hs : ∀ x, f (P x) + ∑ t, v t (u t x) = x)
    (hm : DividedCoefficients c M) (hb : ∀ t, DividedCoefficients c (B t))
    (hE : ∀ i x, ∃ y, μ • y = E i x)
    (hi : ∀ t, Function.Injective (F t t))
    (hd : ∀ t (x : B t), ∃ y, F t t y = μ • x)
    (ht : ∀ t j x, F t j x ∈ LinearMap.range (F t t)) (i : ℕ) :
    DividedIntersection c ((koszul D hc).homology i) := by
  refine split_homology c (fun t => koszul (F t) (hcF t)) (koszulMap he hc f hf)
    (koszulMap hc he P hP) (fun t => koszulMap hc (hcF t) (u t) (hu t))
    (fun t => koszulMap (hcF t) hc (v t) (hv t)) ?_ i
    (dividedIntersection_integral c E he hm hE i)
    (fun t => fractional_class_zero c (F t) (hcF t) (hb t) t (hi t) (hd t) (ht t) i)
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => funext fun I => ?_)
  let z : (Fin n ↪o Fin r) → N := x
  let a := koszulMap hc he P hP ≫ koszulMap he hc f hf
  let b (t) := koszulMap hc (hcF t) (u t) (hu t) ≫ koszulMap (hcF t) hc (v t) (hv t)
  change entry c hc n z I (a + ∑ t, b t) = z I
  rw [map_add, map_sum]
  exact hs (z I)

end Splitting

section Transfer

private theorem transport_division {X Y : ModuleCat.{0} W} (e : X ≅ Y)
    (h : DividedIntersection c Y) : DividedIntersection c X := by
  intro x hx
  obtain ⟨y,hy⟩ := h _ (divided_map c e.hom.hom x hx)
  refine ⟨e.inv y, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
  rw [map_smul, ← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]
  exact hy

/-- Transport the intersection along a derived identification with a
nonnegatively graded complex, including the vanishing negative degrees. -/
public theorem dividedIntersection_of_model (C : DerivedCategory (ModuleCat.{0} W))
    (K : CochainComplex (ModuleCat.{0} W) ℕ)
    (e : C ≅ Q.obj (K.extend ComplexShape.embeddingUpNat))
    (h : ∀ i, DividedIntersection c (K.homology i)) (j : ℤ) :
    DividedIntersection c ((DerivedCategory.homologyFunctor (ModuleCat.{0} W) j).obj C) := by
  refine transport_division c ((DerivedCategory.homologyFunctor _ j).mapIso e ≪≫
    (homologyFunctorFactors _ j).app _) ?_
  change DividedIntersection c ((K.extend ComplexShape.embeddingUpNat).homology j)
  by_cases hj : ∃ i, ComplexShape.embeddingUpNat.f i = j
  · obtain ⟨i,hi⟩ := hj
    exact transport_division c (K.extendHomologyIso ComplexShape.embeddingUpNat hi) (h i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.extend_exactAt ComplexShape.embeddingUpNat j (not_exists.mp hj)).isZero_homology
    exact fun x _ => ⟨0,Subsingleton.elim _ _⟩

end Transfer

end Masullo.Foundations.PrismaticSite.AOmega
