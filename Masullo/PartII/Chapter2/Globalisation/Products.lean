module

public import Masullo.PartII.Chapter2.Globalisation.Classical
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Algebra.Homology.ConcreteCategory

/-! # Products on cochains and on derived reductions (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. The identifications
of Theorem II.2.3.2.1 'preserve products on cohomology'. This file has the algebra needed to say so:

* `CochainProduct K`: a bilinear product of cochains on `K` satisfying the Leibniz rule, and
  `CochainProduct.cup`, the product it gives on the cohomology of the object of the derived
  category represented by `K`;
* `CochainProduct.extend`, the product on `K ⊗_A B`, and `cochainReduction`, the canonical map
  from `K ⊗^L_A B` to `K ⊗_A B`;
* `CohomologyProduct`, products on the cohomology of an object of a derived category, their
  transport along a *given* isomorphism, and `PreservesCup`.

No product is ever chosen: each one used in `Globalisation.Functoriality` is a cup product of
cochains, or the wedge product of forms, carried along a canonical map.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

universe u w

attribute [local instance] HasDerivedCategory.standard

/-! ### Cohomology classes of cochains -/

section Classes

variable {S : Type u} [CommRing S]

/-- The object of the derived category of `S`-modules represented by a complex in nonnegative
degrees. -/
@[expose] def representedBy :
    CochainComplex (ModuleCat.{w} S) ℕ ⥤ DerivedCategory (ModuleCat.{w} S) :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Characterizing lemma for `representedBy`. -/
theorem representedBy_obj (K : CochainComplex (ModuleCat.{w} S) ℕ) :
    representedBy.obj K = DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) := by rfl

/-- The `n`th cohomology module of an object of the derived category of `S`-modules. -/
@[expose] def cohomologyAt (n : ℕ) : DerivedCategory (ModuleCat.{w} S) ⥤ ModuleCat.{w} S :=
  DerivedCategory.homologyFunctor (ModuleCat.{w} S) (n : ℤ)

/-- The cohomology of `representedBy.obj K` is the cohomology of the complex `K`. -/
@[expose] def cohomologyIso (K : CochainComplex (ModuleCat.{w} S) ℕ) (n : ℕ) :
    (cohomologyAt n).obj (representedBy.obj K) ≅ K.homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{w} S) (n : ℤ)).app
      (K.extend ComplexShape.embeddingUpNat) ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl

/-- The cochain `x` of degree `n` is a cocycle and its cohomology class is `ξ`. -/
@[expose] def HasClass (K : CochainComplex (ModuleCat.{w} S) ℕ) {n : ℕ} (x : K.X n)
    (ξ : (cohomologyAt n).obj (representedBy.obj K)) : Prop :=
  ∃ z : K.cycles n, (K.iCycles n).hom z = x ∧ (K.homologyπ n).hom z = (cohomologyIso K n).hom.hom ξ

/-- Every cohomology class is the class of a cocycle. -/
theorem exists_hasClass (K : CochainComplex (ModuleCat.{w} S) ℕ) {n : ℕ}
    (ξ : (cohomologyAt n).obj (representedBy.obj K)) : ∃ x : K.X n, HasClass K x ξ := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance
    ((cohomologyIso K n).hom.hom ξ)
  exact ⟨_, z, rfl, hz⟩

/-- A class in degree zero is the same as a cochain of degree zero with zero differential: the
inclusion `H⁰(K) ⟶ K⁰`. -/
@[expose] def zerothCocycle (K : CochainComplex (ModuleCat.{w} S) ℕ) :
    (cohomologyAt 0).obj (representedBy.obj K) ⟶ K.X 0 :=
  (cohomologyIso K 0).hom ≫ K.isoHomologyπ₀.inv ≫ K.iCycles 0

/-- Characterizing lemma for `zerothCocycle`: the value on the class of a cocycle is the cocycle. -/
theorem zerothCocycle_of_hasClass (K : CochainComplex (ModuleCat.{w} S) ℕ) {x : K.X 0}
    {ξ : (cohomologyAt 0).obj (representedBy.obj K)} (h : HasClass K x ξ) :
    (zerothCocycle K).hom ξ = x := by
  obtain ⟨z, rfl, hz⟩ := h
  have h₁ : (zerothCocycle K).hom ξ =
      (K.iCycles 0).hom (K.isoHomologyπ₀.inv.hom ((cohomologyIso K 0).hom.hom ξ)) := rfl
  rw [h₁, ← hz]
  exact congrArg (K.iCycles 0).hom (ConcreteCategory.congr_hom K.isoHomologyπ₀.hom_inv_id z)

end Classes

/-! ### Products of cochains -/

section CochainProduct

variable {S : Type u} [CommRing S]

/-- A product of cochains: `S`-bilinear maps `Kⁱ × Kʲ → Kⁿ`, `i + j = n`, satisfying the Leibniz
rule `d(x y) = dx · y + (-1)ⁱ x · dy`. -/
structure CochainProduct (K : CochainComplex (ModuleCat.{w} S) ℕ) where
  mul {i j n : ℕ} (h : i + j = n) : K.X i →ₗ[S] K.X j →ₗ[S] K.X n
  leibniz {i j n : ℕ} (h : i + j = n) (x : K.X i) (y : K.X j) :
    (K.d n (n + 1)).hom (mul h x y) =
      mul (show i + 1 + j = n + 1 by omega) ((K.d i (i + 1)).hom x) y +
        (-1 : ℤ) ^ i • mul (show i + (j + 1) = n + 1 by omega) x ((K.d j (j + 1)).hom y)

/-- Products on the cohomology of an object of the derived category of `S`-modules: a map
`Hⁱ × Hʲ → Hⁱ⁺ʲ` for all `i, j ≥ 0`. -/
@[expose] def CohomologyProduct (D : DerivedCategory (ModuleCat.{w} S)) : Type w :=
  ∀ i j : ℕ, (cohomologyAt i).obj D → (cohomologyAt j).obj D → (cohomologyAt (i + j)).obj D

open Classical in
/-- The product on cohomology given by a product of cochains: the class of the product of two
representing cocycles. (The value `0` is never used, see `CochainProduct.hasClass_cup`.) -/
@[expose] def CochainProduct.cup {K : CochainComplex (ModuleCat.{w} S) ℕ}
    (P : CochainProduct K) : CohomologyProduct (representedBy.obj K) := fun i j ξ η =>
  if h : ∃ ζ : (cohomologyAt (i + j)).obj (representedBy.obj K), ∃ (x : K.X i) (y : K.X j),
      HasClass K x ξ ∧ HasClass K y η ∧ HasClass K (P.mul rfl x y) ζ
  then h.choose else 0

section

private theorem hasClass_closed {K : CochainComplex (ModuleCat.{w} S) ℕ} {n : ℕ}
    {x : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) : (K.d n (n + 1)).hom x = 0 := by
  obtain ⟨z, rfl, _⟩ := hx
  exact ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) z

private theorem hasClass_opcycles {K : CochainComplex (ModuleCat.{w} S) ℕ} {n : ℕ}
    {x : K.X n} {ξ : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) :
    (K.homologyι n).hom ((cohomologyIso K n).hom.hom ξ) = (K.pOpcycles n).hom x := by
  obtain ⟨z, rfl, hz⟩ := hx
  rw [← hz]
  exact ConcreteCategory.congr_hom (K.homology_π_ι n) z

private theorem hasClass_eq_iff_opcycles {K : CochainComplex (ModuleCat.{w} S) ℕ} {n : ℕ}
    {x y : K.X n} {ξ η : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) :
    ξ = η ↔ (K.pOpcycles n).hom x = (K.pOpcycles n).hom y := by
  have h₁ := (ModuleCat.mono_iff_injective (cohomologyIso K n).hom).mp inferInstance
  have h₂ := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hasClass_opcycles hx, ← hasClass_opcycles hy]
  exact ⟨fun h => congrArg _ (congrArg _ h), fun h => h₁ (h₂ h)⟩

private theorem hasClass_eq_iff_boundary {K : CochainComplex (ModuleCat.{w} S) ℕ} {n : ℕ}
    {x y : K.X (n + 1)} {ξ η : (cohomologyAt (n + 1)).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) :
    ξ = η ↔ ∃ a : K.X n, (K.d n (n + 1)).hom a = x - y := by
  rw [hasClass_eq_iff_opcycles hx hy]
  have h := (K.sc (n + 1)).moduleCat_pOpcycles_eq_iff x y
  change (K.pOpcycles (n + 1)).hom x = (K.pOpcycles (n + 1)).hom y ↔
    ∃ a : K.X ((ComplexShape.up ℕ).prev (n + 1)),
      (K.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1)).hom a = x - y at h
  rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)] at h
  exact h

private theorem mul_hasClass_exists {K : CochainComplex (ModuleCat.{w} S) ℕ}
    (P : CochainProduct K) {i j n : ℕ} (h : i + j = n) {x : K.X i} {y : K.X j}
    {ξ : (cohomologyAt i).obj (representedBy.obj K)}
    {η : (cohomologyAt j).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) :
    ∃ ζ, HasClass K (P.mul h x y) ζ := by
  have hc : (K.d n (n + 1)).hom (P.mul h x y) = 0 := by
    rw [P.leibniz, hasClass_closed hx, hasClass_closed hy, LinearMap.map_zero₂,
      map_zero, smul_zero, add_zero]
  let z : K.cycles n := K.cyclesMk (P.mul h x y) (n + 1) (by simp) hc
  refine ⟨(cohomologyIso K n).inv.hom ((K.homologyπ n).hom z), z,
    K.i_cyclesMk _ _ _ _, ?_⟩
  exact (ConcreteCategory.congr_hom (cohomologyIso K n).inv_hom_id _).symm

/-- Changing the left cocycle by a coboundary leaves the product class unchanged. -/
private theorem mul_class_left {K : CochainComplex (ModuleCat.{w} S) ℕ}
    (P : CochainProduct K) {i j n : ℕ} (h : i + j = n)
    {x x' : K.X i} {y : K.X j}
    {ξ : (cohomologyAt i).obj (representedBy.obj K)}
    {η : (cohomologyAt j).obj (representedBy.obj K)}
    {ζ ζ' : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hx' : HasClass K x' ξ) (hy : HasClass K y η)
    (hp : HasClass K (P.mul h x y) ζ) (hp' : HasClass K (P.mul h x' y) ζ') : ζ = ζ' := by
  cases i with
  | zero =>
    have he := (zerothCocycle_of_hasClass K hx).symm.trans (zerothCocycle_of_hasClass K hx')
    subst x'
    exact (hasClass_eq_iff_opcycles hp hp').mpr rfl
  | succ i =>
    have hn : n = i + j + 1 := by omega
    subst hn
    obtain ⟨a, ha⟩ := (hasClass_eq_iff_boundary hx hx').mp rfl
    refine (hasClass_eq_iff_boundary hp hp').mpr ⟨P.mul rfl a y, ?_⟩
    rw [P.leibniz, ha, hasClass_closed hy, map_zero, smul_zero, add_zero, LinearMap.map_sub₂]

/-- Changing the right cocycle by a coboundary leaves the product class unchanged. -/
private theorem mul_class_right {K : CochainComplex (ModuleCat.{w} S) ℕ}
    (P : CochainProduct K) {i j n : ℕ} (h : i + j = n)
    {x : K.X i} {y y' : K.X j}
    {ξ : (cohomologyAt i).obj (representedBy.obj K)}
    {η : (cohomologyAt j).obj (representedBy.obj K)}
    {ζ ζ' : (cohomologyAt n).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) (hy' : HasClass K y' η)
    (hp : HasClass K (P.mul h x y) ζ) (hp' : HasClass K (P.mul h x y') ζ') : ζ = ζ' := by
  cases j with
  | zero =>
    have he := (zerothCocycle_of_hasClass K hy).symm.trans (zerothCocycle_of_hasClass K hy')
    subst y'
    exact (hasClass_eq_iff_opcycles hp hp').mpr rfl
  | succ j =>
    have hn : n = i + j + 1 := by omega
    subst hn
    obtain ⟨a, ha⟩ := (hasClass_eq_iff_boundary hy hy').mp rfl
    refine (hasClass_eq_iff_boundary hp hp').mpr ⟨(-1 : ℤ) ^ i • P.mul rfl x a, ?_⟩
    rw [map_zsmul, P.leibniz, hasClass_closed hx, LinearMap.map_zero₂, zero_add,
      ha, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, map_sub]

end

/-- Characterizing lemma for `CochainProduct.cup`: for all representing cocycles `x`, `y` of `ξ`,
`η`, the cochain `x y` is a cocycle with class `ξ η`. -/
theorem CochainProduct.hasClass_cup {K : CochainComplex (ModuleCat.{w} S) ℕ}
    (P : CochainProduct K) {i j : ℕ} {x : K.X i} {y : K.X j}
    {ξ : (cohomologyAt i).obj (representedBy.obj K)}
    {η : (cohomologyAt j).obj (representedBy.obj K)}
    (hx : HasClass K x ξ) (hy : HasClass K y η) :
    HasClass K (P.mul rfl x y) (P.cup i j ξ η) := by
  classical
  obtain ⟨ζ, hζ⟩ := mul_hasClass_exists P rfl hx hy
  have he : ∃ ζ : (cohomologyAt (i + j)).obj (representedBy.obj K),
      ∃ (x : K.X i) (y : K.X j),
        HasClass K x ξ ∧ HasClass K y η ∧ HasClass K (P.mul rfl x y) ζ :=
    ⟨ζ, x, y, hx, hy, hζ⟩
  rw [CochainProduct.cup, dite_eq_left he]
  obtain ⟨x', y', hx', hy', hprod⟩ := he.choose_spec
  obtain ⟨ζ', hζ'⟩ := mul_hasClass_exists P rfl hx' hy
  have hl := mul_class_left P rfl hx hx' hy hζ hζ'
  have hr := mul_class_right P rfl hx' hy hy' hζ' hprod
  exact (hl.trans hr) ▸ hζ

/-- The product of cochains on a complex lifted to a higher universe. -/
@[expose] def CochainProduct.lift {K : CochainComplex (ModuleCat.{u} S) ℕ}
    (P : CochainProduct K) : CochainProduct
      (((ModuleCat.uliftFunctor.{u + 1, u} S).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K) where
  mul {i j n} h := LinearMap.mk₂ S
    (fun (x : ULift.{u + 1} (K.X i)) (y : ULift.{u + 1} (K.X j)) =>
      (ULift.up (P.mul h x.down y.down) : ULift.{u + 1} (K.X n)))
    (fun _ _ _ => congrArg ULift.up (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => congrArg ULift.up (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => congrArg ULift.up (map_add _ _ _))
    (fun _ _ _ => congrArg ULift.up (map_smul _ _ _))
  leibniz h x y := congrArg ULift.up (P.leibniz h x.down y.down)

/-- Characterizing lemma for `CochainProduct.lift`. -/
theorem CochainProduct.lift_mul {K : CochainComplex (ModuleCat.{u} S) ℕ} (P : CochainProduct K)
    {i j n : ℕ} (h : i + j = n) (x : K.X i) (y : K.X j) :
    P.lift.mul h (ULift.up x) (ULift.up y) = ULift.up (P.mul h x y) := by rfl

end CochainProduct

/-! ### Comparison of products -/

section Compare

variable {S : Type u} [CommRing S] {D E : DerivedCategory (ModuleCat.{w} S)}

/-- Paper: Complete Theorem II.2.3.2.1, pp. 166–167. A map of `D(S)` preserves given products on
cohomology. -/
@[expose] def PreservesCup (a : D ⟶ E) (pD : CohomologyProduct D) (pE : CohomologyProduct E) :
    Prop :=
  ∀ (i j : ℕ) (x : (cohomologyAt i).obj D) (y : (cohomologyAt j).obj D),
    ((cohomologyAt (i + j)).map a).hom (pD i j x y) =
      pE i j (((cohomologyAt i).map a).hom x) (((cohomologyAt j).map a).hom y)

/-- A product on the cohomology of `E`, read on `D` through a given isomorphism `D ⟶ E`. -/
@[expose] def CohomologyProduct.transport (a : D ⟶ E) (_ha : IsIso a) (p : CohomologyProduct E) :
    CohomologyProduct D := fun i j x y =>
  ((cohomologyAt (i + j)).map (inv a)).hom
    (p i j (((cohomologyAt i).map a).hom x) (((cohomologyAt j).map a).hom y))

/-- Characterizing lemma for `CohomologyProduct.transport`: the given isomorphism preserves the
products. -/
theorem CohomologyProduct.preservesCup_transport (a : D ⟶ E) (ha : IsIso a)
    (p : CohomologyProduct E) : PreservesCup a (p.transport a ha) p := by
  intro i j x y
  have h : (cohomologyAt (i + j)).map (inv a) ≫ (cohomologyAt (i + j)).map a = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom h _

open Classical in
/-- The product on the cohomology of `E` induced from the products on a family of objects `D v`
mapping to `E`: two classes are represented at a common `v`, multiplied there, and mapped to `E`.
For a filtered colimit this is the product of the colimit. (The value `0` is not used when the
family is filtered with colimit `E`.) -/
@[expose] def CohomologyProduct.image {ι : Type*} (F : ι → DerivedCategory (ModuleCat.{w} S))
    (a : ∀ v, F v ⟶ E) (p : ∀ v, CohomologyProduct (F v)) : CohomologyProduct E := fun i j x y =>
  if h : ∃ z : (cohomologyAt (i + j)).obj E, ∃ (v : ι) (x' : (cohomologyAt i).obj (F v))
      (y' : (cohomologyAt j).obj (F v)), ((cohomologyAt i).map (a v)).hom x' = x ∧
        ((cohomologyAt j).map (a v)).hom y' = y ∧
          ((cohomologyAt (i + j)).map (a v)).hom (p v i j x' y') = z
  then h.choose else 0

end Compare

/-! ### Extension of scalars -/

section Extension

variable {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)

/-- Extension of scalars is additive. -/
theorem extendScalars_additive :
    (ModuleCat.extendScalars.{u, u, u + 1} g).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} g).left_adjoint_additive

attribute [local instance] extendScalars_additive

/-- Derived extension of scalars `- ⊗^L_A B` on modules in the universe of the crystalline
sections; compare `derivedBaseChange`. -/
@[expose] def liftedBaseChange :
    DerivedCategory (ModuleCat.{u + 1} A) ⥤ DerivedCategory (ModuleCat.{u + 1} B) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} g).functor

/-- Ordinary extension of scalars of a complex, degree by degree. -/
@[expose] def extendCochains :
    CochainComplex (ModuleCat.{u + 1} A) ℕ ⥤ CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  (ModuleCat.extendScalars.{u, u, u + 1} g).mapHomologicalComplex (ComplexShape.up ℕ)

/-- The canonical map `K ⊗^L_A B ⟶ K ⊗_A B` from derived to ordinary extension of scalars. -/
@[expose] def cochainReduction (K : CochainComplex (ModuleCat.{u + 1} A) ℕ) :
    (liftedBaseChange g).obj (representedBy.obj K) ⟶ representedBy.obj ((extendCochains g).obj K) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} g).comparison.app
      (K.extend ComplexShape.embeddingUpNat) ≫
    DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
      (ModuleCat.extendScalars.{u, u, u + 1} g) K ComplexShape.embeddingUpNat).inv

/-- The bilinear map `(M ⊗_A B) × (N ⊗_A B) → Q ⊗_A B` obtained from a bilinear map
`M × N → Q` by extension of scalars. -/
@[expose] def extendBilinear {M N Q : ModuleCat.{u + 1} A} (μ : M →ₗ[A] N →ₗ[A] Q) :
    (ModuleCat.extendScalars.{u, u, u + 1} g).obj M →ₗ[B]
      (ModuleCat.extendScalars.{u, u, u + 1} g).obj N →ₗ[B]
        (ModuleCat.extendScalars.{u, u, u + 1} g).obj Q :=
  letI := g.toAlgebra
  ((LinearMap.baseChangeHom A B N Q).comp μ).liftBaseChange B

/-- The inclusion `m ↦ m ⊗ 1` of a module in its extension of scalars. -/
@[expose] def extendOne (M : ModuleCat.{u + 1} A) (m : M) :
    (ModuleCat.extendScalars.{u, u, u + 1} g).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} g).unit.app M).hom m

/-- Characterizing lemma for `extendBilinear`. -/
theorem extendBilinear_one {M N Q : ModuleCat.{u + 1} A} (μ : M →ₗ[A] N →ₗ[A] Q) (m : M) (n : N) :
    extendBilinear g μ (extendOne g M m) (extendOne g N n) = extendOne g Q (μ m n) := by
  let := g.toAlgebra
  change ((LinearMap.baseChangeHom A B N Q).comp μ).liftBaseChange B (1 ⊗ₜ[A] m) (1 ⊗ₜ[A] n) =
    (1 : B) ⊗ₜ[A] μ m n
  simp

section

/-- A linear map out of an extended module is determined by its values on the unit. -/
private theorem extendLinear_ext {M : ModuleCat.{u + 1} A} {Q : ModuleCat.{u + 1} B}
    {f₁ f₂ : (ModuleCat.extendScalars.{u, u, u + 1} g).obj M →ₗ[B] Q}
    (h : ∀ m, f₁ (extendOne g M m) = f₂ (extendOne g M m)) : f₁ = f₂ := by
  have he : ModuleCat.ofHom (X := (ModuleCat.extendScalars g).obj M) (Y := Q) f₁ =
      ModuleCat.ofHom f₂ := ModuleCat.ExtendScalars.hom_ext (f := g) h
  exact congrArg ModuleCat.Hom.hom he

/-- A bilinear map on two extended modules is determined by pairs of unit images. -/
private theorem extendBilinear_ext {M N : ModuleCat.{u + 1} A} {Q : ModuleCat.{u + 1} B}
    {f₁ f₂ : (ModuleCat.extendScalars.{u, u, u + 1} g).obj M →ₗ[B]
      (ModuleCat.extendScalars.{u, u, u + 1} g).obj N →ₗ[B] Q}
    (h : ∀ m n, f₁ (extendOne g M m) (extendOne g N n) =
      f₂ (extendOne g M m) (extendOne g N n)) : f₁ = f₂ := by
  apply extendLinear_ext g (M := M)
    (Q := ModuleCat.of B ((ModuleCat.extendScalars g).obj N →ₗ[B] Q))
  intro m
  exact extendLinear_ext g (M := N) (h m)

private theorem extendCochains_d_one (K : CochainComplex (ModuleCat.{u + 1} A) ℕ)
    (n m : ℕ) (x : K.X n) :
    (((extendCochains g).obj K).d n m).hom (extendOne g (K.X n) x) =
      extendOne g (K.X m) ((K.d n m).hom x) :=
  (ConcreteCategory.congr_hom
    ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} g).unit.naturality (K.d n m)) x).symm

end

/-- The extended product satisfies the Leibniz rule. -/
theorem extendBilinear_leibniz {K : CochainComplex (ModuleCat.{u + 1} A) ℕ}
    (P : CochainProduct K) {i j n : ℕ} (h : i + j = n) (x : ((extendCochains g).obj K).X i)
    (y : ((extendCochains g).obj K).X j) :
    (((extendCochains g).obj K).d n (n + 1)).hom (extendBilinear g (P.mul h) x y) =
      extendBilinear g (P.mul (show i + 1 + j = n + 1 by omega))
          ((((extendCochains g).obj K).d i (i + 1)).hom x) y +
        (-1 : ℤ) ^ i • extendBilinear g (P.mul (show i + (j + 1) = n + 1 by omega)) x
          ((((extendCochains g).obj K).d j (j + 1)).hom y) := by
  let d (a b : ℕ) : (ModuleCat.extendScalars.{u, u, u + 1} g).obj (K.X a) →ₗ[B]
      (ModuleCat.extendScalars.{u, u, u + 1} g).obj (K.X b) :=
    (((extendCochains g).obj K).d a b).hom
  let L := (extendBilinear g (P.mul h)).compr₂ (d n (n + 1))
  let R := (extendBilinear g (P.mul (show i + 1 + j = n + 1 by omega))).comp
      (d i (i + 1)) +
    (-1 : ℤ) ^ i • (extendBilinear g (P.mul (show i + (j + 1) = n + 1 by omega))).compl₂
      (d j (j + 1))
  have he : L = R := by
    apply extendBilinear_ext g (M := K.X i) (N := K.X j)
      (Q := (ModuleCat.extendScalars g).obj (K.X (n + 1)))
    intro a b
    have hd (r s : ℕ) (z : K.X r) : d r s (extendOne g (K.X r) z) =
        extendOne g (K.X s) ((K.d r s).hom z) := extendCochains_d_one g K r s z
    simp only [L, R, LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.compl₂_apply]
    rw [extendBilinear_one, hd, hd, hd, extendBilinear_one, extendBilinear_one, P.leibniz]
    simp only [extendOne, map_add, map_zsmul]
    rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

/-- The product of cochains on `K ⊗_A B` extending a product on `K`. -/
@[expose] def CochainProduct.extend {K : CochainComplex (ModuleCat.{u + 1} A) ℕ}
    (P : CochainProduct K) : CochainProduct ((extendCochains g).obj K) where
  mul h := extendBilinear g (P.mul h)
  leibniz := extendBilinear_leibniz g P

end Extension

end Masullo.PartII.Chapter2
