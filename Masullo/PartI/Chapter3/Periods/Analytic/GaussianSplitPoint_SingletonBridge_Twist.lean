module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodSiteEval_Calibration
public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients.Complete
import StacksFrontier.Homology.DerivedComplete.CompleteAdic

/-!
# The completion-unit twist acts by one universal scalar

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104 (the completed Taylor sections of Theorem
I.3.5.3.1, p. 102). Task 2498, part (C).

`PeriodLabels.taylorCompletionTwist c` is the whiskering of the natural automorphism
`CoherentChange.cechUnitToDerivedCompletionUnitIso W PJ` of derived `(p, ξ)`-completion on
`D(W)`, `W = A_inf(𝒪_C)`. It is not assumed to be the identity. This file shows that every
natural endomorphism `τ` of a reflection `F` with unit `η` acts on maps out of an object `S`
with `η_S` invertible by precomposition with the single endomorphism `η_S ≫ τ_S ≫ η_S⁻¹`
(`comp_app_eq_of_reflectionUnit`). For derived completion on `D(A)` and `S = A[0]` derived
complete, that endomorphism is multiplication by one scalar `u : A`, a unit when `τ` is an
isomorphism (`exists_unit_smul_of_derivedCompletion`). For `W` and `PJ = (p, ξ)` the ring `W` is
`(p, ξ)`-adically complete, so this applies to `cechUnitToDerivedCompletionUnitIso W PJ`
(`exists_unit_cechUnitToDerivedCompletionUnitIso`).
-/

public section
noncomputable section

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace Masullo.Foundations.PrismaticSite.CoherentChange

section Reflection

variable {C : Type*} [Category* C]

/-- Paper: Complete I.3.5.3.1, p. 102 (completion unit). Let `η : 𝟭 ⟶ F` be a unit with `η_{F K}`
invertible and with precomposition by `η_K` injective on maps `F K ⟶ F (F K)` (as for a
reflection). Then for every natural endomorphism `τ` of `F` and every object `S` with `η_S`
invertible, each map `x : S ⟶ F K` satisfies `x ≫ τ_K = (η_S ≫ τ_S ≫ η_S⁻¹) ≫ x`. -/
theorem comp_app_eq_of_reflectionUnit (F : C ⥤ C) (η : 𝟭 C ⟶ F) (τ : F ⟶ F) {S K : C}
    (hS : IsIso (η.app S)) (hK : IsIso (η.app (F.obj K)))
    (hinj : ∀ a b : F.obj K ⟶ F.obj (F.obj K), η.app K ≫ a = η.app K ≫ b → a = b)
    (x : S ⟶ F.obj K) :
    x ≫ τ.app K = (η.app S ≫ τ.app S ≫ inv (η.app S)) ≫ x := by
  have hF : F.map (η.app K) = η.app (F.obj K) := hinj _ _ (η.naturality (η.app K)).symm
  have h1' : τ.app K ≫ η.app (F.obj K) = η.app (F.obj K) ≫ τ.app (F.obj K) := by
    rw [← hF]
    exact (τ.naturality _).symm
  have h1 : τ.app K = (η.app (F.obj K) ≫ τ.app (F.obj K)) ≫ inv (η.app (F.obj K)) :=
    (IsIso.eq_comp_inv _).mpr h1'
  have hn : x ≫ η.app (F.obj K) = η.app S ≫ F.map x := η.naturality x
  have h2 : F.map x ≫ inv (η.app (F.obj K)) = inv (η.app S) ≫ x := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [h1]
  simp only [Category.assoc]
  rw [← Category.assoc x, hn, Category.assoc, ← Category.assoc (F.map x), τ.naturality x,
    Category.assoc, h2]

end Reflection

section DerivedCompletion

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The reflection unit `derivedCompletionUnit` is invertible on every derived-complete object. -/
private theorem isIso_unit_of_complete (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((DerivedCompletion.derivedCompletionUnit A f).app E) := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  obtain ⟨r, hr⟩ := (hu E E hE).surjective (𝟙 E)
  dsimp only at hr
  refine ⟨⟨r, hr, (hu E _ (hc E)).injective ?_⟩⟩
  change (DerivedCompletion.derivedCompletionUnit A f).app E ≫
      (r ≫ (DerivedCompletion.derivedCompletionUnit A f).app E) =
    (DerivedCompletion.derivedCompletionUnit A f).app E ≫ 𝟙 _
  rw [← Category.assoc, hr]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The ring `A` placed in degree zero of `D(A)`. -/
@[expose] def unitSingle : DerivedCategory (ModuleCat.{0} A) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A)

/-- Every endomorphism of `A[0]` in `D(A)` is multiplication by a scalar. -/
theorem unitSingle_endo_eq_smul (θ : unitSingle A ⟶ unitSingle A) :
    ∃ u : A, θ = u • 𝟙 (unitSingle A) := by
  let G := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  let φ : ModuleCat.of A A ⟶ ModuleCat.of A A := G.preimage θ
  refine ⟨φ.hom 1, ?_⟩
  have hφ : φ = φ.hom 1 • 𝟙 (ModuleCat.of A A) := by
    ext
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, smul_eq_mul, mul_one]
  have hθ : θ = G.map φ := (G.map_preimage θ).symm
  rw [hθ]
  conv_lhs => rw [hφ]
  rw [Functor.map_smul, G.map_id]
  rfl

/-- A scalar acts as the identity on `A[0]` only if it is `1`. -/
private theorem smul_id_unitSingle_injective {u v : A}
    (h : u • 𝟙 (unitSingle A) = v • 𝟙 (unitSingle A)) : u = v := by
  let G := DerivedCategory.singleFunctor (ModuleCat.{0} A) 0
  have h' : G.map (u • 𝟙 (ModuleCat.of A A)) = G.map (v • 𝟙 (ModuleCat.of A A)) := by
    rw [Functor.map_smul, Functor.map_smul, G.map_id]
    exact h
  have h'' := congrArg (fun g : ModuleCat.of A A ⟶ ModuleCat.of A A => g.hom 1) (G.map_injective h')
  simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, smul_eq_mul, mul_one] using h''

/-- Paper: Complete I.3.5.3.1, p. 102 (completion unit). If `A[0]` is derived complete for the
ideal generated by `f`, every natural endomorphism `τ` of derived completion acts on maps
`A[0] ⟶ K^∧` by multiplication with one scalar `u : A`, independent of `K`. -/
theorem exists_smul_of_derivedCompletion
    (hS : IsDerivedComplete (Ideal.span (Set.range f)) (unitSingle A))
    (τ : DerivedCompletion.derivedCompletionFunctor A f ⟶
      DerivedCompletion.derivedCompletionFunctor A f) :
    ∃ u : A, ∀ (K : DerivedCategory (ModuleCat.{0} A))
      (x : unitSingle A ⟶ (DerivedCompletion.derivedCompletionFunctor A f).obj K),
      x ≫ τ.app K = u • x := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  let η := DerivedCompletion.derivedCompletionUnit A f
  have : IsIso (η.app (unitSingle A)) := isIso_unit_of_complete A f _ hS
  obtain ⟨u, hu'⟩ := unitSingle_endo_eq_smul A
    (η.app (unitSingle A) ≫ τ.app (unitSingle A) ≫ inv (η.app (unitSingle A)))
  refine ⟨u, fun K x => ?_⟩
  have : IsIso (η.app ((DerivedCompletion.derivedCompletionFunctor A f).obj K)) :=
    isIso_unit_of_complete A f _ (hc K)
  rw [comp_app_eq_of_reflectionUnit _ η τ (S := unitSingle A) (K := K) ‹_› ‹_›
    (fun a b h => (hu K _ (hc _)).injective h) x, hu', Linear.smul_comp]
  exact congrArg (u • ·) (Category.id_comp x)

/-- Paper: Complete I.3.5.3.1, p. 102 (completion unit). If `A[0]` is derived complete for the
ideal generated by `f`, every natural automorphism `τ` of derived completion acts on maps
`A[0] ⟶ K^∧` by multiplication with one unit `u : Aˣ`, independent of `K`. -/
theorem exists_unit_smul_of_derivedCompletion
    (hS : IsDerivedComplete (Ideal.span (Set.range f)) (unitSingle A))
    (τ : DerivedCompletion.derivedCompletionFunctor A f ≅
      DerivedCompletion.derivedCompletionFunctor A f) :
    ∃ u : Aˣ, ∀ (K : DerivedCategory (ModuleCat.{0} A))
      (x : unitSingle A ⟶ (DerivedCompletion.derivedCompletionFunctor A f).obj K),
      x ≫ τ.hom.app K = (u : A) • x := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  obtain ⟨u, hu₁⟩ := exists_smul_of_derivedCompletion A f hS τ.hom
  obtain ⟨v, hv₁⟩ := exists_smul_of_derivedCompletion A f hS τ.inv
  let η := DerivedCompletion.derivedCompletionUnit A f
  have hη : IsIso (η.app (unitSingle A)) := isIso_unit_of_complete A f _ hS
  have e1 : η.app (unitSingle A) = (u * v) • η.app (unitSingle A) := by
    calc η.app (unitSingle A)
        = η.app (unitSingle A) ≫ τ.hom.app _ ≫ τ.inv.app _ := by
          rw [Iso.hom_inv_id_app, Category.comp_id]
      _ = (η.app (unitSingle A) ≫ τ.hom.app _) ≫ τ.inv.app _ := (Category.assoc _ _ _).symm
      _ = (u • η.app (unitSingle A)) ≫ τ.inv.app _ := by rw [hu₁]
      _ = u • (v • η.app (unitSingle A)) := by rw [Linear.smul_comp, hv₁]
      _ = (u * v) • η.app (unitSingle A) := smul_smul _ _ _
  have huv : (u * v) • 𝟙 (unitSingle A) = (1 : A) • 𝟙 (unitSingle A) := by
    have h := congrArg (· ≫ inv (η.app (unitSingle A))) e1
    simp only [Linear.smul_comp, IsIso.hom_inv_id] at h
    rw [one_smul]
    exact h.symm
  have h1 : u * v = 1 := smul_id_unitSingle_injective A huv
  have h2 : v * u = 1 := by rw [mul_comm]; exact h1
  exact ⟨⟨u, v, h1, h2⟩, hu₁⟩

end DerivedCompletion

end Masullo.Foundations.PrismaticSite.CoherentChange

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

open Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars CoherentChange

section TwistScalar

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance twistScalarNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance twistScalarComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Paper: Complete I.3.5.3.1, p. 102. The ring `W = A_inf(𝒪_C)` in degree zero is derived
`(p, ξ)`-complete, since `W` is `(p, ξ)`-adically complete. -/
theorem unitSingle_isDerivedComplete :
    IsDerivedComplete (Ideal.span (Set.range PJ)) (unitSingle W) := by
  have hr : Set.range PJ = {(p.val : W), xi p.val c.C c.ε c.roots} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [hr]
  have := period_isAdicComplete p.val c.C c.ε c.roots
  exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective W
    (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}) W).1 this

/-- Paper: Complete I.3.5.3.1, p. 102 (completion unit). The canonical automorphism
`cechUnitToDerivedCompletionUnitIso W PJ` of derived `(p, ξ)`-completion on `D(W)`, comparing the
explicit Čech unit with `DerivedCompletion.derivedCompletionUnit`, acts on all maps
`W[0] ⟶ K^∧`, for every `K`, as multiplication by one unit `u : Wˣ`. -/
theorem exists_unit_cechUnitToDerivedCompletionUnitIso :
    ∃ u : Wˣ, ∀ (K : DerivedCategory (ModuleCat.{0} W))
      (x : unitSingle W ⟶ (DerivedCompletion.derivedCompletionFunctor W PJ).obj K),
      x ≫ (cechUnitToDerivedCompletionUnitIso W PJ).hom.app K = (u : W) • x :=
  exists_unit_smul_of_derivedCompletion W PJ (unitSingle_isDerivedComplete c)
    (cechUnitToDerivedCompletionUnitIso W PJ)

/-- Evaluation of `taylorCompletionTwist` at a smooth `ℤ`-algebra. -/
theorem taylorCompletionTwist_hom_app (E : SmoothZ) :
    (taylorCompletionTwist c).hom.app E =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        ((cechUnitToDerivedCompletionUnitIso W PJ).hom.app
          ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj E))) := by
  rfl

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104. The completion-unit twist
`taylorCompletionTwist c` acts by one universal unit: there is `u : Wˣ` such that for every
smooth `ℤ`-algebra `E` and every map `x : W[0] ⟶ R̂Γ` into the completed (unlifted) Taylor
sections of `E`, the lift of `x` followed by `(taylorCompletionTwist c).hom.app E` is the lift of
`u • x`. In particular the twist need not be the identity, but it is the same scalar for all `E`
(for instance `E = AOmega.Gaussian.algebra`). -/
theorem exists_unit_taylorCompletionTwist :
    ∃ u : Wˣ, ∀ (E : SmoothZ)
      (x : unitSingle W ⟶ (DerivedCompletion.derivedCompletionFunctor W PJ).obj
        ((totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (taylorCochains.obj E))),
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map x ≫
          (taylorCompletionTwist c).hom.app E =
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map ((u : W) • x) := by
  obtain ⟨u, hu⟩ := exists_unit_cechUnitToDerivedCompletionUnitIso c
  refine ⟨u, fun E x => ?_⟩
  rw [taylorCompletionTwist_hom_app]
  exact ((ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map_comp _ _).symm.trans
    (congrArg (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (hu _ x))

end TwistScalar

end Masullo.Foundations.PrismaticSite.PeriodLabels
