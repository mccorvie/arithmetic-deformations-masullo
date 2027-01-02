module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Descent
public import Mathlib.Algebra.Homology.Embedding.Extend
import Masullo.PartI.Chapter1.Jackson.PolynomialComplex

/-!
# Products and Koszul complexes of presheaves of modules

Paper: BMS Proposition 9.14, pp. 77–80, and Lemma 7.3. Two-open descent for a presheaf of
modules passes to products of copies of it. Hence it passes to the Koszul complex of any finite
family of commuting endomorphisms, placed in degrees `0, …, n`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite AOmega AOmega.FormalLeg DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section Differential

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]
  [Module A N] {n : ℕ}

/-- The Koszul differential on functions of increasing tuples, for modules in any universe. -/
@[expose] def koszulDifferential (δ : Fin n → Module.End A M) (i : ℕ) :
    ((Fin i ↪o Fin n) → M) →ₗ[A] ((Fin (i + 1) ↪o Fin n) → M) :=
  LinearMap.pi fun I => ∑ j : Fin (i + 1), ((-1 : ℤ) ^ j.val) •
    ((δ (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

theorem koszulDifferential_apply (δ : Fin n → Module.End A M) (i : ℕ) (x : (Fin i ↪o Fin n) → M)
    (I : Fin (i + 1) ↪o Fin n) : koszulDifferential δ i x I =
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ j.val) • δ (I j) (x (j.succAboveOrderEmb.trans I)) := by
  simp only [koszulDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

theorem koszulDifferential_sq (δ : Fin n → Module.End A M)
    (h : ∀ i j, Function.Commute (δ i) (δ j)) (i : ℕ) :
    (koszulDifferential δ (i + 1)).comp (koszulDifferential δ i) = 0 := by
  let : Algebra (Polynomial ℤ) A := (Polynomial.aeval (1 : A)).toRingHom.toAlgebra
  let : Module (Polynomial ℤ) M := Module.compHom M (algebraMap (Polynomial ℤ) A)
  let : IsScalarTower (Polynomial ℤ) A M := IsScalarTower.of_compHom _ _ _
  let e := fun j => (δ j).restrictScalars (Polynomial ℤ)
  have hd (k : ℕ) (x : (Fin k ↪o Fin n) → M) :
      koszulDifferential δ k x = ADII.jacksonDifferential e k x := by
    funext I
    simp only [koszulDifferential, ADII.jacksonDifferential, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, hd, hd]
  exact LinearMap.congr_fun (ADII.jacksonDifferential_sq e h i) x

/-- The differential commutes with equivariant maps. -/
theorem koszulDifferential_map (δ : Fin n → Module.End A M) (ε : Fin n → Module.End A N)
    (f : M →ₗ[A] N) (h : ∀ i x, f (δ i x) = ε i (f x)) (i : ℕ) (x : (Fin i ↪o Fin n) → M)
    (I : Fin (i + 1) ↪o Fin n) :
    f (koszulDifferential δ i x I) = koszulDifferential ε i (fun J => f (x J)) I := by
  rw [koszulDifferential_apply, koszulDifferential_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_zsmul f _ _).trans (congrArg _ (h _ _))

end Differential

section Products

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] {b : B} {S : Sieve b}
  (q : PairSquare S)

/-- The product of a family of presheaves of modules, formed on each value. -/
@[expose] def productPresheaf {ι : Type} (F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A) :
    Bᵒᵖ ⥤ ModuleCat.{1} A where
  obj V := ModuleCat.of A (∀ i, (F i).obj V)
  map f := ModuleCat.ofHom (LinearMap.pi fun i => ((F i).map f).hom.comp (LinearMap.proj i))
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom ((F i).map_id V) (x i))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom ((F i).map_comp f g) (x i))

/-- The projections from the product. -/
@[expose] def productProjection {ι : Type} (F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A) (i : ι) :
    productPresheaf F ⟶ F i where
  app _ := ModuleCat.ofHom (LinearMap.proj i)
  naturality _ _ _ := rfl

/-- `productPresheaf` is the product in the category of presheaves. -/
@[expose] def productPresheafLimit {ι : Type} (F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A) :
    IsLimit (Fan.mk (productPresheaf F) (productProjection F)) :=
  Fan.IsLimit.mk _
    (fun s =>
      { app := fun V => ModuleCat.ofHom (LinearMap.pi fun i => ((s.proj i).app V).hom)
        naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
          ConcreteCategory.congr_hom ((s.proj i).naturality f) x) })
    (fun _ _ => rfl)
    (fun _ _ h => NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun i => ConcreteCategory.congr_hom (congrArg (fun r => r.app V) (h i)) x)))

/-- Two-open exactness passes to products. -/
theorem TermExact.product {ι : Type} {F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A}
    (h : ∀ i, TermExact q (F i)) : TermExact q (productPresheaf F) where
  injective x hx := funext fun i => (h i).injective (x i)
    (Prod.ext (congrFun (congrArg Prod.fst hx) i) (congrFun (congrArg Prod.snd hx) i))
  glue y hy := by
    choose x hx using fun i => (h i).glue (y.1 i, y.2 i) (congrFun hy i)
    exact ⟨x, Prod.ext (funext fun i => congrArg Prod.fst (hx i))
      (funext fun i => congrArg Prod.snd (hx i))⟩
  split z := by
    choose y hy using fun i => (h i).split (z i)
    exact ⟨(fun i => (y i).1, fun i => (y i).2), funext hy⟩

/-- Two-open exactness passes to any product in the category of presheaves. -/
theorem TermExact.of_isLimit {ι : Type} {F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A}
    (h : ∀ i, TermExact q (F i)) {s : Fan F} (hs : IsLimit s) : TermExact q s.pt :=
  (TermExact.product q h).of_iso q ((productPresheafLimit F).conePointUniqueUpToIso hs)

/-- Two-open exactness passes to finite direct sums, that is, to biproducts. -/
theorem TermExact.biproduct {ι : Type} {F : ι → Bᵒᵖ ⥤ ModuleCat.{1} A} [HasBiproduct F]
    (h : ∀ i, TermExact q (F i)) : TermExact q (⨁ F) :=
  .of_isLimit q h (biproduct.isLimit F)

end Products

section Complex

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] {n : ℕ}

/-- Paper: BMS Lemma 7.3. The Koszul complex of commuting endomorphisms of a presheaf of
modules, in degrees at least zero. -/
@[expose] def koszulPresheaf (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ :=
  CochainComplex.of (fun i => productPresheaf fun _ : Fin i ↪o Fin n => F)
    (fun i =>
      { app := fun V => ModuleCat.ofHom (koszulDifferential (fun j => ((δ j).app V).hom) i)
        naturality := fun V W f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun I =>
          (koszulDifferential_map (fun j => ((δ j).app V).hom) (fun j => ((δ j).app W).hom)
            (F.map f).hom (fun j y => (ConcreteCategory.congr_hom ((δ j).naturality f) y).symm)
              i x I).symm) })
    (fun i => NatTrans.ext (funext fun V => ModuleCat.hom_ext (koszulDifferential_sq _
      (fun j k y => ConcreteCategory.congr_hom (congrArg (fun r => r.app V) (h k j)) y) i)))

/-- The Koszul complex in integral degrees, zero in negative degrees. -/
@[expose] def koszulCochains (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  (koszulPresheaf F δ h).extend ComplexShape.embeddingUpNat

/-- The terms of the Koszul complex are finite products of copies of the presheaf. -/
theorem koszulCochains_termExact {b : B} {S : Sieve b} (q : PairSquare S)
    {F : Bᵒᵖ ⥤ ModuleCat.{1} A} (hF : TermExact q F) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (i : ℤ) : TermExact q ((koszulCochains F δ h).X i) := by
  by_cases hi : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = i
  · obtain ⟨k, hk⟩ := hi
    exact (TermExact.product q fun _ : Fin k ↪o Fin n => hF).of_iso q
      ((koszulPresheaf F δ h).extendXIso ComplexShape.embeddingUpNat hk).symm
  · exact .of_isZero q ((koszulPresheaf F δ h).isZero_extend_X ComplexShape.embeddingUpNat i
      fun k hk => hi ⟨k, hk⟩)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The Koszul complex satisfies two-open descent if the
presheaf is exact on the covering. -/
theorem koszulCochains_descent {b : B} {S : Sieve b} (q : PairSquare S)
    {F : Bᵒᵖ ⥤ ModuleCat.{1} A} (hF : TermExact q F) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) : DescentAt S (Q.obj (koszulCochains F δ h)) :=
  descentAt_of_terms q _ (koszulCochains_termExact q hF δ h)

end Complex

end Masullo.Foundations.PrismaticSite.LocalizedTower
