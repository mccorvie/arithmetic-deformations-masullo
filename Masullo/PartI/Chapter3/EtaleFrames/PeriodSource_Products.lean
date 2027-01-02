module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Factors
import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Completion of the finite Čech products

Paper: Complete I.3.5.3.1, p. 102. Derived completion is additive.
The chosen products on the arity-one complexes remain products after
localization and completion, also for the empty family.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation RW
local notation "U" => Factor.allFrames
local notation "Ind" => Atlas × SimplexCategory

section

private theorem product_iso {C : Type*} [Category* C] {I : Type}
    {X Y : C} {A D : I → C} (a : ∀ i, X ⟶ A i) (d : ∀ i, Y ⟶ D i)
    (ha : IsLimit (Fan.mk X a)) (hd : IsLimit (Fan.mk Y d)) (e : ∀ i, A i ≅ D i) :
    ∃ u : X ≅ Y, ∀ i, u.hom ≫ d i = a i ≫ (e i).hom := by
  let f := hd.lift (Fan.mk X (fun i => a i ≫ (e i).hom))
  let g := ha.lift (Fan.mk Y (fun i => d i ≫ (e i).inv))
  have hf (i) : f ≫ d i = a i ≫ (e i).hom :=
    hd.fac (Fan.mk X (fun i => a i ≫ (e i).hom)) ⟨i⟩
  have hg (i) : g ≫ a i = d i ≫ (e i).inv :=
    ha.fac (Fan.mk Y (fun i => d i ≫ (e i).inv)) ⟨i⟩
  refine ⟨⟨f, g, ha.hom_ext ?_, hd.hom_ext ?_⟩, hf⟩
  · rintro ⟨i⟩
    change (f ≫ g) ≫ a i = 𝟙 _ ≫ a i
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rintro ⟨i⟩
    change (g ≫ f) ≫ d i = 𝟙 _ ≫ d i
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

variable {R : Type} [CommRing R] {n : ℕ} (b : Fin n → R)
local notation "C" => derivedCompletionFunctor R b
local notation "M" => DerivedCategory (ModuleCat R : Type 1)

private theorem completion_additive : (C).Additive where
  map_add {X Y f g} := by
    let u := derivedCompletionUnit R b
    obtain ⟨hc, he⟩ := derivedCompletion_isReflection R b
    refine (he X _ (hc Y)).injective ?_
    change u.app X ≫ (C).map (f + g) = u.app X ≫ ((C).map f + (C).map g)
    rw [Preadditive.comp_add, ← u.naturality, ← u.naturality, ← u.naturality,
      Functor.id_map, Functor.id_map, Functor.id_map, Preadditive.add_comp]

theorem product_completion {I : Type} [Finite I] {X Y : M} {A D : I → M}
    (a : ∀ i, X ⟶ A i) (d : ∀ i, Y ⟶ D i)
    (ha : IsLimit (Fan.mk X a)) (hd : IsLimit (Fan.mk Y d))
    (f : X ⟶ Y) (v : ∀ i, A i ⟶ D i)
    (h : ∀ i, f ≫ d i = a i ≫ v i) (hv : ∀ i, Presents b (v i)) :
    Presents b f := by
  let ft := Fintype.ofFinite I
  have ha₀ := completion_additive b
  choose e he using hv
  obtain ⟨u, hu⟩ := product_iso (fun i => (C).map (a i)) d
    (isLimitFanMkObjOfIsLimit (C) A a ha) hd e
  refine ⟨u, hd.hom_ext ?_⟩
  rintro ⟨i⟩
  change ((derivedCompletionUnit R b).app X ≫ u.hom) ≫ d i = f ≫ d i
  rw [Category.assoc, hu, ← Category.assoc, ← NatTrans.naturality, Functor.id_map,
    Category.assoc, he, h]

end

section

local notation "Q" => DerivedCategory.Q

/-- Read the product at the singleton before and after localization. -/
@[expose] def fanLimit (A : Factor ⥤ ChainAlgebra RW) (D : Ind) :
    IsLimit (Fan.mk ((Ev ⋙ Q).obj (term A D))
      (fun i => (Ev ⋙ Q).map (Tuple.project A D i)) :
      Fan fun i => (Ev ⋙ Q).obj (factor A D i)) := by
  let ft := Fintype.ofFinite (Label D)
  exact isLimitFanMkObjOfIsLimit Q _ _
    (ChainAlgebra.productLevelIsLimit (factor A D) (FintypeCat.of (Fin 1)))

end

/-- The actual Čech product map from the finite stages to the first
vertex of the integral roof presents (p, ξ)-completion in every degree. -/
theorem rows_completion (D : Ind) :
    Presents J (DerivedCategory.Q.map
      ((Ev).map ((specializeRows c ≫ toRows c).app D))) := by
  let F := Ev ⋙ DerivedCategory.Q
  let A := samples c U
  let T := Factor.charts c ⋙ Marked.Boundary.source c
  exact product_completion J
    (fun i => F.map (Tuple.project A D i)) (fun i => F.map (Tuple.project T D i))
    (fanLimit c A D) (fanLimit c T D) (F.map ((specializeRows c ≫ toRows c).app D))
    (fun i => F.map ((coefficientMap c U ≫ collapseAlgebra c U).app ⟨D,i⟩))
    (fun i => CechLimit.Rows.pass_square F (specialize_project c D i))
    (fun i => factor_completion c ⟨D,i⟩)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
