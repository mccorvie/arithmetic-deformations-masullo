module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartIII.Chapter4.CompletedDeformation_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.4 ("The deformation and the order of the two
completions") through §III.4.2.4.1 ("The site of the deformation"), PDF pp. 321–322;
TeX lines 28927–29033.

Covers:
* The Milnor cochain models for derived completion `LΛ_t` and `LΛ_{(t₁, t₂)}` in any `Λ`-linear
  abelian category with countable products. Their termwise products compute the derived
  products for modules, and on étale sheaves they are applied to K-injective replacements.
* Theorem III.4.2.4.1 (`3lt:commute`, Commutation of completions and torsion, p. 321):
  colon ideal `(G_r : h^m) = b_r M_{max(r-m, 0)}` and `h^∞`-torsion `(E/G_r)[h^∞] = b_r E / G_r`
  `(III.4.2.4.1)` (`3lt:colons`); `h`-regularity on `E`, `Ê`, `E^h`, `(Ê)^h`, and
  `lim_r E^h / G_r E^h`; natural isomorphisms `Ê / h^m ≃ lim_r E / (h^m, G_r)` `(III.4.2.4.2)`
  (`3lt:modh`) and `(Ê)^h ≃ lim_m lim_r E / (h^m, G_r) ≃ lim_r E^h / G_r E^h` `(III.4.2.4.3)`
  (`3lt:commutations`); and agreement with derived `h`-completions and derived limits.
* §III.4.2.4.1 (p. 322): the presentation charts `T_{Y,U,a,r} = Spec(E(P^a, K^a)/G_r)`, the
  ringed deformation site `𝒮_G(X)` (`DeformationSiteObj`, `deformationSiteTopology`,
  `deformationStructureSheaf`), its derived global sections, and the comparison
  `RΓ(𝒮_G(X), 𝒪) ≃ C_Ad(X)` `(III.4.2.4.4)` (`3lt:deformedsite`).

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, etc.) are passed explicitly rather than via proposition-typed
`variable` binders. Continued in `Masullo.PartIII.Chapter4.DeformedDeRhamFiltration`
(§§III.4.2.4.2–III.4.2.4.3). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

/-! ### Functorial cochain-level derived completion `LΛ_t` and `LΛ_{(t₁, t₂)}` -/

section DerivedCompletion

variable {Λ : Type*} [CommRing Λ]
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

/-- Paper: Complete §III.4.2.4, pp. 321–323. Stage `m` of derived `t`-adic completion: the
mapping cone `K /ᴸ t^{m+1}` of multiplication by `t^{m+1}` on a cochain complex `K`. -/
@[expose] def derivedElemStage (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCone ((t ^ (m + 1)) • 𝟙 K)

/-- Canonical inclusion `K ⟶ K /ᴸ t^{m+1}` into stage `m` of derived `t`-adic completion. -/
def derivedElemInr (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    K ⟶ derivedElemStage t K m :=
  CochainComplex.mappingCone.inr ((t ^ (m + 1)) • 𝟙 K)

section DerivedElemStepHelpers

private theorem derivedElemStep_square (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    ((t ^ (m + 2)) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ ((t ^ (m + 1)) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul]
  congr 1
  ring

end DerivedElemStepHelpers

/-- Paper: Complete §III.4.2.4, pp. 321–323. Transition map `K /ᴸ t^{m+2} ⟶ K /ᴸ t^{m+1}`. -/
def derivedElemStep (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemStage t K (m + 1) ⟶ derivedElemStage t K m :=
  CochainComplex.mappingCone.map _ _ (t • 𝟙 K) (𝟙 K) (derivedElemStep_square t K m)

/-- Paper: Complete §III.4.2.4, pp. 321–323. The Milnor shift endomorphism on `∏_m (K /ᴸ t^{m+1})`. -/
def derivedElemOneMinusShift (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    (∏ᶜ derivedElemStage t K) ⟶ (∏ᶜ derivedElemStage t K) :=
  Pi.lift fun m ↦ Pi.π (derivedElemStage t K) m -
    Pi.π (derivedElemStage t K) (m + 1) ≫ derivedElemStep t K m

/-- The elementary transition is induced by multiplication by `t` and the identity. -/
theorem derivedElemStep_def (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemStep t K m =
      CochainComplex.mappingCone.map _ _ (t • 𝟙 K) (𝟙 K) (by
        simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (m + 1)]) := by
  rfl

/-- Projection of the elementary Milnor operator to stage `m`. -/
theorem derivedElemOneMinusShift_π (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemOneMinusShift t K ≫ Pi.π (derivedElemStage t K) m =
      Pi.π (derivedElemStage t K) m -
        Pi.π (derivedElemStage t K) (m + 1) ≫ derivedElemStep t K m :=
  Pi.lift_comp_π _ _

section DerivedElemAugmentHelpers

private theorem derivedElemInr_comp_step (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemInr t K (m + 1) ≫ derivedElemStep t K m = derivedElemInr t K m := by
  simp only [derivedElemInr, derivedElemStep, derivedElemStage, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.inr_desc, Category.id_comp]

private theorem derivedElemAugment_comp (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    (Pi.lift (derivedElemInr t K)) ≫ derivedElemOneMinusShift t K = 0 := by
  apply Pi.hom_ext
  intro m
  simp only [derivedElemOneMinusShift, Category.assoc, Pi.lift_comp_π,
    Preadditive.comp_sub, Pi.lift_comp_π_assoc, derivedElemInr_comp_step,
    sub_self, Limits.zero_comp]

end DerivedElemAugmentHelpers

/-- Paper: Complete §III.4.2.4, pp. 321–323. Cochain-level derived `t`-adic completion
`LΛ_t K = R lim_m (K /ᴸ t^{m+1})` realized as the Milnor mapping cocone. -/
@[expose] def derivedElemCompletion (t : Λ) (K : CochainComplex 𝒜 ℤ) : CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCocone (derivedElemOneMinusShift t K)

/-- Paper: Complete §III.4.2.4, pp. 321–323. Canonical completion morphism `K ⟶ LΛ_t K`. -/
def derivedElemCompletionMap (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    K ⟶ derivedElemCompletion t K :=
  CochainComplex.mappingCocone.lift _ (Pi.lift (derivedElemInr t K)) 0
    (by simp [derivedElemAugment_comp])

/-- The completion map is the Milnor lift of the cone inclusions. -/
theorem derivedElemCompletionMap_lift (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    ∃ h, derivedElemCompletionMap t K =
      CochainComplex.mappingCocone.lift (derivedElemOneMinusShift t K)
        (Pi.lift fun n : ℕ ↦ CochainComplex.mappingCone.inr ((t ^ (n + 1)) • 𝟙 K)) 0 h :=
  ⟨_, by rfl⟩

/-- Paper: Complete §III.4.2.4, pp. 321–323. Derived `t`-completeness of a cochain complex `K`:
the canonical completion map `K ⟶ LΛ_t K` is an isomorphism in `D(𝒜)`. -/
@[expose] def IsDerivedElemComplete [HasDerivedCategory 𝒜] (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    Prop :=
  IsIso (DerivedCategory.Q.map (derivedElemCompletionMap t K))

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Stage `m` of derived `(t₁, t₂)`-adic
completion: the iterated Koszul cone `K /ᴸ (t₁^{m+1}, t₂^{m+1})`. -/
@[expose] def derivedPairStage (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCone ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m))

/-- Canonical inclusion `K ⟶ K /ᴸ (t₁^{m+1}, t₂^{m+1})`. -/
def derivedPairInr (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    K ⟶ derivedPairStage t₁ t₂ K m :=
  derivedElemInr t₁ K m ≫
    CochainComplex.mappingCone.inr ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m))

section DerivedPairStepHelpers

private theorem derivedPairStep_square (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    ((t₂ ^ (m + 2)) • 𝟙 (derivedElemStage t₁ K (m + 1))) ≫ derivedElemStep t₁ K m =
      (t₂ • derivedElemStep t₁ K m) ≫ ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m)) := by
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul]
  congr 1
  ring

end DerivedPairStepHelpers

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Transition map between consecutive
stages of derived `(t₁, t₂)`-adic completion. -/
def derivedPairStep (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairStage t₁ t₂ K (m + 1) ⟶ derivedPairStage t₁ t₂ K m :=
  CochainComplex.mappingCone.map _ _
    (t₂ • derivedElemStep t₁ K m) (derivedElemStep t₁ K m)
    (derivedPairStep_square t₁ t₂ K m)

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Milnor shift endomorphism for
derived `(t₁, t₂)`-adic completion. -/
def derivedPairOneMinusShift (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    (∏ᶜ derivedPairStage t₁ t₂ K) ⟶ (∏ᶜ derivedPairStage t₁ t₂ K) :=
  Pi.lift fun m ↦ Pi.π (derivedPairStage t₁ t₂ K) m -
    Pi.π (derivedPairStage t₁ t₂ K) (m + 1) ≫ derivedPairStep t₁ t₂ K m

/-- The pair transition uses the first transition on both summands, scaled by `t₂`
on the shifted summand. -/
theorem derivedPairStep_def (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairStep t₁ t₂ K m =
      CochainComplex.mappingCone.map _ _ (t₂ • derivedElemStep t₁ K m)
        (derivedElemStep t₁ K m) (by
          simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id,
            smul_smul, pow_succ t₂ (m + 1)]) := by
  rfl

/-- Projection of the two-element Milnor operator to stage `m`. -/
theorem derivedPairOneMinusShift_π (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairOneMinusShift t₁ t₂ K ≫ Pi.π (derivedPairStage t₁ t₂ K) m =
      Pi.π (derivedPairStage t₁ t₂ K) m -
        Pi.π (derivedPairStage t₁ t₂ K) (m + 1) ≫ derivedPairStep t₁ t₂ K m :=
  Pi.lift_comp_π _ _

section DerivedPairAugmentHelpers

private theorem derivedPairAugment_comp (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    (Pi.lift (derivedPairInr t₁ t₂ K)) ≫ derivedPairOneMinusShift t₁ t₂ K = 0 := by
  apply Pi.hom_ext
  intro m
  simp only [derivedPairOneMinusShift, Category.assoc, Pi.lift_comp_π,
    Preadditive.comp_sub, Pi.lift_comp_π_assoc, Limits.zero_comp]
  apply sub_eq_zero.mpr
  symm
  simp only [derivedPairInr, derivedPairStep, derivedPairStage, Category.assoc,
    CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_desc]
  rw [← Category.assoc, derivedElemInr_comp_step]

end DerivedPairAugmentHelpers

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Cochain-level derived `(t₁, t₂)`-adic
completion `LΛ_{(t₁, t₂)} K = R lim_m (K /ᴸ (t₁^{m+1}, t₂^{m+1}))`. -/
@[expose] def derivedPairCompletion (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) : CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCocone (derivedPairOneMinusShift t₁ t₂ K)

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Canonical completion morphism
`K ⟶ LΛ_{(t₁, t₂)} K`. -/
def derivedPairCompletionMap (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    K ⟶ derivedPairCompletion t₁ t₂ K :=
  CochainComplex.mappingCocone.lift _ (Pi.lift (derivedPairInr t₁ t₂ K)) 0
    (by simp [derivedPairAugment_comp])

/-- The completion map is the Milnor lift of the two successive cone inclusions. -/
theorem derivedPairCompletionMap_lift (a b : Λ) (K : CochainComplex 𝒜 ℤ) :
    ∃ h, derivedPairCompletionMap a b K =
      CochainComplex.mappingCocone.lift (derivedPairOneMinusShift a b K)
        (Pi.lift (fun n : ℕ => CochainComplex.mappingCone.inr ((a ^ (n + 1)) • 𝟙 K) ≫
          CochainComplex.mappingCone.inr ((b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)))) 0 h := by
  have h : CochainComplex.HomComplex.δ (-1) 0 0 +
      CochainComplex.HomComplex.Cochain.ofHom
        (Pi.lift (derivedPairInr a b K) ≫ derivedPairOneMinusShift a b K) = 0 := by
    simp only [CochainComplex.HomComplex.δ_zero, derivedPairAugment_comp,
      CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]
  exact ⟨h, rfl⟩

end DerivedCompletion

/-! ### §III.4.2.4: Theorem III.4.2.4.1 (Commutation of completions and torsion) -/

section MilnorTowerModel

variable {Λ : Type} [CommRing Λ]

/-- The 2-term Milnor cochain complex computing `R lim_r X_r` of an inverse tower
`X_0 ← X_1 ← X_2 ← …` of `Λ`-modules, concentrated in degrees `0` and `1` with differential
`1 - T : (x_r) ↦ (x_r - step_r(x_{r+1}))`. -/
@[expose] def milnorTowerComplex (X : ℕ → ModuleCat.{0} Λ) (step : ∀ r : ℕ, X (r + 1) ⟶ X r) :
    CochainComplex (ModuleCat.{0} Λ) ℤ :=
  let P : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, X r)
  let oneMinusT : P ⟶ P := ModuleCat.ofHom
    { toFun := fun x r ↦ x r - (step r).hom (x (r + 1))
      map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]; abel
      map_smul' := fun a x ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub] }
  CochainComplex.mappingCocone
    (HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map oneMinusT)
      ComplexShape.embeddingUpNat)

/-- The Milnor complex of a decreasing ideal system, with the actual quotient transitions. -/
def systemMilnorComplex (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : CochainComplex (ModuleCat.{0} Λ) ℤ :=
  let X := fun n ↦ ModuleCat.of Λ (A ⧸ T.level n)
  let d : ∀ n : ℕ, X (n + 1) ⟶ X n := fun n ↦
    ModuleCat.ofHom (Ideal.quotientMapₐ (T.level n) (AlgHom.id Λ A)
      (T.anti (Nat.le_succ n))).toLinearMap
  milnorTowerComplex X d

/-- Paper: Complete Theorem III.4.2.4.1, pp. 321–322. A tower of quotient modules
with surjective quotient transitions has derived limit concentrated in degree zero. -/
def SystemDerivedAgreement (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} Λ)
  letI : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  Nonempty (DerivedCategory.Q.obj (systemMilnorComplex Λ A T) ≅
    (DerivedCategory.singleFunctor (ModuleCat.{0} Λ) 0).obj (ModuleCat.of Λ T.limit))

section SystemDerivedHelpers

private theorem systemMilnor_shortExact {A : Type} [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) :
    letI : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
    ∃ S₀ : ShortComplex (ModuleCat.{0} Λ), S₀.ShortExact ∧
      ∃ (_e : S₀.X₁ ≅ ModuleCat.of Λ T.limit),
        let F := CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙
          ComplexShape.embeddingUpNat.extendFunctor _
        CochainComplex.mappingCocone (F.map S₀.g) = systemMilnorComplex Λ A T := by
  let : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  let P := ModuleCat.of Λ (∀ n, A ⧸ T.level n)
  let ι : ModuleCat.of Λ T.limit ⟶ P := ModuleCat.ofHom
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, Algebra.smul_def]; rfl }
  let d : P ⟶ P := ModuleCat.ofHom
    { toFun := fun x n ↦ x n - T.step n (x (n + 1))
      map_add' := fun x y ↦ funext fun n ↦ by simp only [Pi.add_apply, map_add]; abel
      map_smul' := fun a x ↦ funext fun n ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
        congr 1
        exact map_smul (Ideal.quotientMapₐ (T.level n) (AlgHom.id Λ A)
          (T.anti (Nat.le_succ n))).toLinearMap a (x (n + 1)) }
  have hd (x : T.limit) (n : ℕ) : d (ι x) n = 0 :=
    sub_eq_zero.mpr (T.compat x (Nat.le_succ n)).symm
  have w : ι ≫ d = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x ↦ funext (hd x))
  refine ⟨ShortComplex.mk ι d w, ?_, Iso.refl _, rfl⟩
  apply ModuleCat.shortComplex_shortExact
  · intro x
    constructor
    · intro hx
      refine ⟨⟨x, TauCeti.mem_ringTowerLimit.mpr fun n ↦ ?_⟩, rfl⟩
      exact (sub_eq_zero.mp (congrFun hx n)).symm
    · rintro ⟨y, rfl⟩
      exact funext (hd y)
  · exact Subtype.val_injective
  · exact Stacks.InverseSystem.surjective_pi_sub_shift (fun n x ↦ T.step n x)
      (fun n ↦ Ideal.Quotient.factor_surjective (T.anti (Nat.le_succ n)))

end SystemDerivedHelpers

/-- Paper: Complete Theorem III.4.2.4.1, pp. 321–322. The derived limit of the
quotient tower is its ordinary limit in degree zero. -/
theorem system_derived (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : SystemDerivedAgreement Λ A T := by
  let := HasDerivedCategory.standard (ModuleCat.{0} Λ)
  let : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  obtain ⟨S₀, hS₀, e₀, he⟩ := systemMilnor_shortExact (Λ := Λ) T
  let F := CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _
  let e := ComplexShape.Embedding.singleUpNatCompExtendFunctorIso (ModuleCat.{0} Λ)
  have hS : (S₀.map F).ShortExact := ShortComplex.shortExact_of_iso
    (S₀.mapNatIso e.symm)
    (hS₀.map_of_exact (CochainComplex.singleFunctor _ 0))
  let f := CochainComplex.mappingCocone.liftShortComplex (S₀.map F)
  have hf : QuasiIso f := CochainComplex.mappingCocone.quasiIso_lift_of_shortExact hS
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf
  dsimp only [SystemDerivedAgreement]
  rw [← he]
  exact ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫
    DerivedCategory.Q.mapIso (e.app S₀.X₁) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e₀⟩

end MilnorTowerModel

section CommutationOfCompletions

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- Paper: Complete III.4.2.4, p. 321. The `h`-adic completion `E^h` of the global Adams envelope
`E = adamsEnvelope M K`. Structured type with `inferInstanceAs`. -/
@[expose] def adamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) : Type :=
  AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) (adamsEnvelope M K)

instance instCommRingAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    CommRing (adamsEnvelopeHAdic M K) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K)))

instance instAlgebraSAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    Algebra S (adamsEnvelopeHAdic M K) :=
  letI : Algebra S
      (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
        (adamsEnvelope M K)) :=
    ((algebraMap (adamsEnvelope M K)
        (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
          (adamsEnvelope M K))).comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  inferInstanceAs (Algebra S
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K)))

/-- Paper: Complete III.4.2.4, p. 321. Canonical `S`-algebra map `E →ₐ[S] E^h`. -/
def toAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    adamsEnvelope M K →ₐ[S] adamsEnvelopeHAdic M K where
  __ := algebraMap (adamsEnvelope M K)
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K))
  commutes' _ := rfl

/-- Paper: Complete III.4.2.4, p. 321. The `h`-adic completion `(Ê)^h` of the `h`-factorial
completion `Ê = factorialCompletion M K hh`. Structured type with `inferInstanceAs`. -/
@[expose] def factorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type :=
  AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
    (factorialCompletion M K hh)

instance instCommRingFactorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (factorialCompletionHAdic M K hh) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
      (factorialCompletion M K hh)))

instance instAlgebraSFactorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (factorialCompletionHAdic M K hh) :=
  letI : Algebra S
      (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
        (factorialCompletion M K hh)) :=
    ((algebraMap (factorialCompletion M K hh)
        (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
          (factorialCompletion M K hh))).comp
      (algebraMap S (factorialCompletion M K hh))).toAlgebra
  inferInstanceAs (Algebra S
    (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
      (factorialCompletion M K hh)))

section DoubleLimitSystems

/-- The factorial ideal decreases with level even after adding a fixed power of h. -/
theorem modHFactorialSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) :
    Antitone (fun r : ℕ ↦
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
        hFactorialFiltration M K hh r) := by
  intro i j hij
  apply sup_le_sup_left
  simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.2), p. 321. Filtration `r ↦ (h^m, G_r)` on `E`. -/
@[expose] def modHFactorialSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) : Masullo.System (adamsEnvelope M K) where
  level r := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
    hFactorialFiltration M K hh r
  anti := modHFactorialSystem_anti M K hh m

private theorem hAdicExtendedSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Antitone (fun r : ℕ ↦
      (hFactorialFiltration M K hh r).map (toAdamsEnvelopeHAdic M K).toRingHom) := by
  intro i j hij
  apply Ideal.map_mono
  simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. Extended `h`-factorial filtration
`r ↦ G_r E^h` on `E^h`. -/
def hAdicExtendedSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Masullo.System (adamsEnvelopeHAdic M K) where
  level r := (hFactorialFiltration M K hh r).map (toAdamsEnvelopeHAdic M K).toRingHom
  anti := hAdicExtendedSystem_anti M K hh

private theorem diagonalMixedSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Antitone (fun n : ℕ ↦
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
        hFactorialFiltration M K hh n) := by
  intro i j hij
  apply sup_le_sup
  · exact Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd _ (pow_dvd_pow PowerSeries.X hij))
  · simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. Diagonal system `n ↦ (h^n, G_n)` on `E`,
whose limit computes the iterated limit `lim_m lim_r E / (h^m, G_r)`. -/
def diagonalMixedSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Masullo.System (adamsEnvelope M K) where
  level n := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
    hFactorialFiltration M K hh n
  anti := diagonalMixedSystem_anti M K hh

/-- The diagonal chooses the same index for the power of `h` and the factorial level. -/
theorem diagonalMixedSystem_level {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) :
    (diagonalMixedSystem M K hh).level n = (modHFactorialSystem M K hh n).level n := by
  rfl

end DoubleLimitSystems

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. The completed envelope
`lim_r E^h / G_r E^h` (first `h`-adically completed, then `h`-factorially completed).
Structured type with `inferInstanceAs`. -/
@[expose] def hAdicThenFactorialCompletion {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type :=
  (hAdicExtendedSystem M K hh).limit

instance instCommRingHAdicThenFactorial {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (hAdicThenFactorialCompletion M K hh) :=
  inferInstanceAs (CommRing (hAdicExtendedSystem M K hh).limit)

instance instAlgebraSHAdicThenFactorial {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (hAdicThenFactorialCompletion M K hh) :=
  letI : Algebra S (hAdicExtendedSystem M K hh).limit :=
    ((hAdicExtendedSystem M K hh).of.comp (algebraMap S (adamsEnvelopeHAdic M K))).toAlgebra
  inferInstanceAs (Algebra S (hAdicExtendedSystem M K hh).limit)

section FactorialColon

-- Removing the constant term and dividing by h lowers the order by at most one.
private theorem cd342_difference {A : Type} [CommRing A] (K : Ideal A) (h : A)
    (hh : h ∈ K) (f : A →+* A) (hf : ∀ a, h ∣ a - f a) (n : ℕ) (p : A)
    (hp : p ∈ K ^ (n + 1)) : p - f p ∈ Ideal.span {h} * K ^ n := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top, Ideal.mem_span_singleton]
    exact hf p
  | succ n ih =>
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      have hd := Ideal.mem_span_singleton.mpr (hf a)
      have hfa := K.sub_mem ha (((Ideal.span_singleton_le_iff_mem K).mpr hh) hd)
      rw [sub_sub_cancel] at hfa
      rw [map_mul, ← sub_add_sub_cancel (a * b) (f a * b), ← sub_mul, ← mul_sub]
      apply Ideal.add_mem _ (Ideal.mul_mem_mul hd hb)
      have hm := Ideal.mul_mem_mul hfa (ih b hb)
      rwa [← mul_assoc, mul_comm K, mul_assoc, ← pow_succ'] at hm
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

private theorem cd342_poly_shift {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) (p : P[ι]) :
    MvPolynomial.C PowerSeries.X * p ∈ K ^ (n + 1) ↔ p ∈ K ^ n := by
  let f : P[ι] →+* P[ι] := MvPolynomial.map (PowerSeries.C.comp PowerSeries.constantCoeff)
  have hf (a : P[ι]) : MvPolynomial.C PowerSeries.X ∣ a - f a := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [PowerSeries.X_dvd_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, f,
      MvPolynomial.coeff_map, RingHom.comp_apply, map_sub, PowerSeries.constantCoeff_C, sub_self]
  constructor
  · intro hx
    have hd := cd342_difference K _ hh f hf n _ hx
    have hz : f (MvPolynomial.C PowerSeries.X) = 0 := by
      simp only [f, MvPolynomial.map_C, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
    rw [map_mul, hz, zero_mul, sub_zero, Ideal.mem_span_singleton_mul] at hd
    obtain ⟨q, hq, he⟩ := hd
    exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero) he ▸ hq
  · rw [pow_succ']
    exact Ideal.mul_mem_mul hh

-- Rational vanishing amounts to clearing a single scalar denominator.
private theorem cd342_rational_zero {A : Type} [CommRing A] [Algebra (𝓞 H) A] (I : Ideal A)
    (a : A) :
    (Ideal.Quotient.mk I a) ⊗ₜ[𝓞 H] (1 : H) = 0 ↔
      ∃ s : nonZeroDivisors (𝓞 H), s.val • a ∈ I := by
  have h := IsLocalizedModule.eq_zero_iff (nonZeroDivisors (𝓞 H))
    (TensorProduct.mk (𝓞 H) H (A ⧸ I) 1) (m := Ideal.Quotient.mk I a)
  rw [← (TensorProduct.comm (𝓞 H) (A ⧸ I) H).injective.eq_iff, map_zero,
    TensorProduct.comm_tmul]
  refine h.trans (exists_congr fun s ↦ ?_)
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem cd342_unit {A : Type} [CommRing A] (f : S →+* A) (d : S)
    (hx : IsNilpotent (f PowerSeries.X)) (hc : IsUnit (f (PowerSeries.C d.constantCoeff))) :
    IsUnit (f d) := by
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ hc (Commute.all _ _)
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem cd342_denom_unit {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) (s : allDenoms M ι) :
    IsUnit (evalOrderMap M K hh n (algebraMap _ _ s.val)) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ n) H
  let l : (P[ι] ⧸ K ^ n) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ n))
  rw [evalOrderMap_algebraMap]
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  have hd : d.constantCoeff ≠ 0 := by
    dsimp only [d]
    rw [M.divisionFactor_constantCoeff]
    apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
    intro h
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot
      ((c.generates v).symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have he : f (MvPolynomial.C (PowerSeries.C d.constantCoeff)) =
      t (algebraMap (𝓞 H) H d.constantCoeff) :=
    (l.commutes _).trans (t.commutes _).symm
  have hu := (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).mpr hd)).map t
  rw [← he] at hu
  apply cd342_unit (f.comp MvPolynomial.C) d _ hu
  refine ⟨n, ?_⟩
  rw [← map_pow]
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh n)
  rw [RingHom.comp_apply, map_pow]
  exact (congrArg l hz).trans (map_zero _)

-- Clear the Adams denominator first, then the scalar denominator from tensoring with H.
private theorem cd342_order_step {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) (x : adamsEnvelope M K) :
    algebraMap S (adamsEnvelope M K) PowerSeries.X * x ∈ orderIdeal M K hh (n + 1) ↔
      x ∈ orderIdeal M K hh n := by
  let a := algebraMap P[ι] (adamsEnvelope M K)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * a s.val = a p := Subtype.ext hs
  have clearDen (r : ℕ) (y : adamsEnvelope M K) (q : P[ι]) (hy : y * a s.val = a q) :
      y ∈ orderIdeal M K hh r ↔ ∃ b : nonZeroDivisors (𝓞 H), b.val • q ∈ K ^ r := by
    rw [orderIdeal, RingHom.mem_ker, ← (cd342_denom_unit M K hh r s).mul_left_inj,
      zero_mul, ← map_mul, hy, evalOrderMap_algebraMap]
    exact cd342_rational_zero (K ^ r) q
  have he' : algebraMap S (adamsEnvelope M K) PowerSeries.X * x * a s.val =
      a (MvPolynomial.C PowerSeries.X * p) := by
    rw [mul_assoc, he, map_mul]
    rfl
  rw [clearDen _ _ _ he', clearDen _ _ _ he]
  exact exists_congr fun b ↦ by rw [← mul_smul_comm, cd342_poly_shift K hh]

private theorem cd342_order_zero {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : orderIdeal M K hh 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, orderIdeal, RingHom.mem_ker,
    ← map_one (algebraMap P[ι] (adamsEnvelope M K)), evalOrderMap_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial), map_zero]

private theorem cd342_regular {ι : Type} (K : Ideal P[ι]) :
    IsLeftRegular (algebraMap S (adamsEnvelope M K) PowerSeries.X) := by
  have h : IsRegular (algebraMap P[ι] (Localization (allDenoms M ι))
      (MvPolynomial.C PowerSeries.X)) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (allDenoms M ι) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr
        (MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero), rfl⟩
  intro a b hab
  exact Subtype.ext (h.left (congrArg Subtype.val hab))

-- The special fibre is flat, so the nonzero constant term of bᵣ acts injectively there.
private theorem cd342_strict {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] (r : ℕ) (y : adamsEnvelope M K)
    (hy : algebraMap S (adamsEnvelope M K) PowerSeries.X ∣
      algebraMap S (adamsEnvelope M K) (factorialSeries M r) * y) :
    algebraMap S (adamsEnvelope M K) PowerSeries.X ∣ y := by
  let q := toSpecialFibreEnvelope M K
  let a := algebraMap S (adamsEnvelope M K)
  have he : q (a (factorialSeries M r)) = algebraMap (𝓞 H) (specialFibreEnvelope M K)
      (scalarFactorial M r) := by
    have hd : PowerSeries.X ∣ factorialSeries M r - PowerSeries.C (scalarFactorial M r) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, scalarFactorial, sub_self]
    suffices q (a (factorialSeries M r)) = q (a (PowerSeries.C (scalarFactorial M r))) from this
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    exact map_dvd a hd
  have hz : q (a (factorialSeries M r) * y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)
  rw [map_mul, he, ← Algebra.smul_def] at hz
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show q y = 0 from (smul_eq_zero.mp hz).resolve_left (scalarFactorial_ne_zero M r)))

-- Cancel h one factor at a time. Once the order reaches zero, only divisibility by b remains.
private theorem cd342_colon {A : Type} [CommRing A] (h b : A) (J : ℕ → Ideal A)
    (reg : IsLeftRegular h) (strict : ∀ y, h ∣ b * y → h ∣ y)
    (top : J 0 = ⊤) (step : ∀ n y, h * y ∈ J (n + 1) ↔ y ∈ J n)
    (m r : ℕ) (x : A) :
    h ^ m * x ∈ Ideal.span {b} * J r ↔ x ∈ Ideal.span {b} * J (r - m) := by
  have shift (n : ℕ) (y : A) : h * y ∈ J n ↔ y ∈ J (n - 1) := by
    cases n with
    | zero => simp only [Nat.zero_sub, top, Submodule.mem_top]
    | succ n => exact step n y
  induction m generalizing r with
  | zero => rw [pow_zero, one_mul, Nat.sub_zero]
  | succ m ih =>
    rw [pow_succ', mul_assoc, (by omega : r - (m + 1) = r - 1 - m)]
    refine Iff.trans ?_ (ih (r - 1))
    rw [Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨z, rfl⟩ := strict y ⟨_, he⟩
      rw [mul_left_comm] at he
      exact ⟨z, (shift r z).mp hy, reg he⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨h * z, (shift r z).mpr hz, by rw [mul_left_comm, he]⟩

end FactorialColon

/-- Paper: Complete Theorem III.4.2.4.1 (colon ideal & `h^∞`-torsion), (III.4.2.4.1), p. 321.
For a finite polynomial presentation `P = S[X_i] ↠ R` of a smooth `B`-algebra `R` and `m, r ≥ 1`:
`(G_r : h^m) = b_r M_{max(r - m, 0)}` and `(E / G_r)[h^∞] = b_r E / G_r`.
(Here `r - m` on `ℕ` equals `max(r - m, 0)` and `M_0 = orderIdeal M K hh 0 = ⊤`.) -/
theorem hFactorialFiltration_colon_and_torsion {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let E := adamsEnvelope M K
    let hE : E := algebraMap S E PowerSeries.X
    let br : E := algebraMap S E (factorialSeries M r)
    let Gr := hFactorialFiltration M K hh r
    (∀ x : E, hE ^ m * x ∈ Gr ↔ x ∈ Ideal.span {br} * orderIdeal M K hh (r - m)) ∧
    (∀ x : E ⧸ Gr, (∃ k : ℕ, (PowerSeries.X ^ k : S) • x = 0) ↔
      x ∈ (Ideal.span {br}).map (Ideal.Quotient.mk Gr)) := by
  intro K hh E hE br Gr
  -- The same calculation also works for zero indices.
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  have hc (k : ℕ) (x : E) :
      hE ^ k * x ∈ Gr ↔ x ∈ Ideal.span {br} * orderIdeal M K hh (r - k) :=
    cd342_colon hE br _ (cd342_regular M K) (cd342_strict M K r)
      (cd342_order_zero M K hh) (cd342_order_step M K hh) k r x
  refine ⟨hc m, fun x ↦ ?_⟩
  have hq (a : E) (k : ℕ) :
      (PowerSeries.X ^ k : S) • Ideal.Quotient.mk Gr a = 0 ↔ hE ^ k * a ∈ Gr := by
    dsimp only [hE]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_pow (algebraMap S E), ← Algebra.smul_def]
    rfl
  constructor
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rintro ⟨k, hk⟩
    exact Ideal.mem_map_of_mem _ (Ideal.mul_le_left ((hc k a).mp ((hq a k).mp hk)))
  · intro hx
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    refine ⟨r, (hq a r).mpr ((hc r a).mpr ?_)⟩
    rwa [Nat.sub_self, cd342_order_zero, Ideal.mul_top]

section CompletionRegularity

-- The base tower gives divisibility after multiplying by a power of X.
-- The nonzero constant term lets us cancel that power.
private theorem cd342_factorial_dvd {i j : ℕ} (hij : i ≤ j) :
    factorialSeries M i ∣ factorialSeries M j := by
  have h := (baseFactorialSystem M).anti hij
  rw [baseFactorialSystem_level, baseFactorialSystem_level,
    Ideal.span_singleton_le_span_singleton] at h
  obtain ⟨a, ha⟩ := (dvd_mul_left _ _).trans h
  have hn : ¬ PowerSeries.X ∣ factorialSeries M i := by
    rw [PowerSeries.X_dvd_iff]
    exact scalarFactorial_ne_zero M i
  obtain ⟨b, rfl⟩ := PowerSeries.prime_X.pow_dvd_of_dvd_mul_left j hn
    (show PowerSeries.X ^ j ∣ factorialSeries M i * a from ⟨_, ha.symm⟩)
  rw [mul_left_comm] at ha
  exact ⟨b, mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) ha⟩

private theorem cd342_shrinks {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m : ℕ) (hm : 1 ≤ m) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    (hFactorialSystem M K hh).ColonShrinks
      (algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)) := by
  intro K hh r
  refine ⟨r + m, Nat.le_add_right r m, fun x hx ↦ ?_⟩
  rw [hFactorialSystem_level, map_pow] at hx
  have ha := (hFactorialFiltration_colon_and_torsion M hR u hu m (r + m) hm
    (by omega)).1 x |>.mp hx
  rw [Nat.add_sub_cancel] at ha
  rw [hFactorialSystem_level, hFactorialFiltration]
  exact Ideal.mul_mono (Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd _ (cd342_factorial_dvd M (Nat.le_add_right r m)))) le_rfl ha

variable {A B : Type} [CommRing A] [CommRing B]

-- Reduce the coefficients of a finite sum in the extended ideal modulo h.
private theorem cd342_map_decompose (f : A →+* B) (h : A)
    (lift : ∀ b : B, ∃ a c, b = f a + f h * c) (I : Ideal A)
    (x : B) (hx : x ∈ I.map f) : ∃ a ∈ I, ∃ y ∈ I.map f, x = f a + f h * y := by
  refine Submodule.span_induction (hx := hx) ?_ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, 0, Ideal.zero_mem _, by rw [mul_zero, add_zero]⟩
  · exact ⟨0, I.zero_mem, 0, Ideal.zero_mem _, by rw [map_zero, mul_zero, add_zero]⟩
  · rintro _ _ _ _ ⟨a, ha, y, hy, rfl⟩ ⟨b, hb, z, hz, rfl⟩
    exact ⟨a + b, I.add_mem ha hb, y + z, Ideal.add_mem _ hy hz,
      by rw [map_add, mul_add, add_add_add_comm]⟩
  · rintro b _ _ ⟨a, ha, y, hy, rfl⟩
    obtain ⟨d, c, he⟩ := lift b
    refine ⟨d * a, I.mul_mem_left _ ha, c * f a + b * y,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f ha))
        (Ideal.mul_mem_left _ _ hy), ?_⟩
    rw [smul_eq_mul, map_mul, he]
    ring

private theorem cd342_adic_regular (h : A) (reg : IsLeftRegular h) :
    IsLeftRegular (algebraMap A (AdicCompletion (Ideal.span {h}) A) h) :=
  ((Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr reg).adicCompletion.left

-- Write h x in the extended ideal as f(a) + h y with y in that ideal.
-- Reducing modulo h shows h divides a already in A, where the colon bound applies.
private theorem cd342_extended_shrinks (D : Masullo.System A) (h : A) (reg : IsLeftRegular h)
    (hc : D.ColonShrinks h) (T : Masullo.System (AdicCompletion (Ideal.span {h}) A))
    (ht : ∀ n, T.level n = (D.level n).map (algebraMap A _)) :
    T.ColonShrinks (algebraMap A _ h) := by
  let I := Ideal.span {h}
  let f := algebraMap A (AdicCompletion I A)
  let q := (AdicCompletion.evalOneₐ I).toRingHom
  have eq (a : A) : q (f a) = Ideal.Quotient.mk I a :=
    RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) a
  have hz : q (f h) = 0 := (eq h).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self h))
  have lift (b : AdicCompletion I A) : ∃ a c, b = f a + f h * c := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q b)
    have hb : b - f a ∈ RingHom.ker q := by rw [RingHom.mem_ker, map_sub, eq, ha, sub_self]
    rw [AdicCompletion.ker_evalOneₐ_eq_map (Ideal.span {h}) (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hb
    obtain ⟨c, hbc⟩ := hb
    exact ⟨a, c, by rw [add_comm]; exact sub_eq_iff_eq_add.mp hbc⟩
  intro n
  obtain ⟨m, hnm, hm⟩ := hc n
  refine ⟨m, hnm, fun x hx ↦ ?_⟩
  rw [ht] at hx ⊢
  obtain ⟨a, ha, y, hy, he⟩ := cd342_map_decompose f h lift _ _ hx
  have hd := congrArg q he
  rw [map_mul, map_add, map_mul, hz, zero_mul, zero_mul, add_zero, eq] at hd
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd.symm)
  rw [map_mul, ← mul_add] at he
  rw [cd342_adic_regular h reg he]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem f (hm b ha)) (Ideal.map_mono (D.anti hnm) hy)

private theorem cd342_smul (t : A) [Algebra A B]
    (hr : IsLeftRegular (algebraMap A B t)) : IsSMulRegular B t :=
  (isSMulRegular_algebraMap_iff B).mp hr.isSMulRegular

end CompletionRegularity

/-- Paper: Complete Theorem III.4.2.4.1 (`h`-regularity), p. 321. Multiplication by `h` is
injective on `E`, `Ê`, `E^h`, `(Ê)^h`, and `lim_r E^h / G_r E^h`. -/
theorem h_isSMulRegular_completions {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    IsSMulRegular (adamsEnvelope M K) (PowerSeries.X : S) ∧
    IsSMulRegular (factorialCompletion M K hh) (PowerSeries.X : S) ∧
    IsSMulRegular (adamsEnvelopeHAdic M K) (PowerSeries.X : S) ∧
    IsSMulRegular (factorialCompletionHAdic M K hh) (PowerSeries.X : S) ∧
    IsSMulRegular (hAdicThenFactorialCompletion M K hh) (PowerSeries.X : S) := by
  intro K hh
  let h := algebraMap S (adamsEnvelope M K) PowerSeries.X
  have hc := cd342_shrinks M hR u hu 1 le_rfl
  rw [pow_one] at hc
  have hr := cd342_regular M K
  have hs : IsLeftRegular (algebraMap S (factorialCompletion M K hh) PowerSeries.X) :=
    (hFactorialSystem M K hh).regular_of_colonShrinks h hc
  have he := cd342_extended_shrinks (hFactorialSystem M K hh) h hr hc
    (hAdicExtendedSystem M K hh) (fun n ↦ by rw [hFactorialSystem_level]; rfl)
  exact ⟨cd342_smul _ hr, cd342_smul _ hs, cd342_smul _ (cd342_adic_regular h hr),
    cd342_smul _ (cd342_adic_regular _ hs),
    cd342_smul _ ((hAdicExtendedSystem M K hh).regular_of_colonShrinks _ he)⟩

section Reduction

variable {A : Type} [CommRing A]

private theorem cd342_add_eq (D T : Masullo.System A) (I : Ideal A)
    (h : ∀ n, T.level n = D.level n ⊔ I) : T = D.addIdeal I := by
  have he : T.level = (D.addIdeal I).level := funext h
  generalize D.addIdeal I = U at he ⊢
  cases T
  cases U
  cases he
  rfl

private theorem cd342_reduction (D T : Masullo.System A) (a : A) (hc : D.ColonShrinks a)
    (h : ∀ n, T.level n = D.level n ⊔ Ideal.span {a}) :
    ∃ e : (D.limit ⧸ Ideal.span {D.of a}) ≃+* T.limit,
      ∀ (x : D.limit) (n : ℕ), (e (Ideal.Quotient.mk _ x)).val n =
        Ideal.Quotient.factor (show D.level n ≤ T.level n by rw [h]; exact le_sup_left)
          (x.val n) := by
  have he := cd342_add_eq D T _ h
  subst T
  refine ⟨D.quotientAddIdealEquiv a hc, fun x n ↦ ?_⟩
  rw [D.quotientAddIdealEquiv_mk, D.addIdealMap_apply]

end Reduction

/-- Paper: Complete Theorem III.4.2.4.1 (reduction mod `h^m`), (III.4.2.4.2), p. 321. For
`m ≥ 1`, there is a natural `S`-algebra isomorphism `Ê / h^m Ê ≃ lim_r E / (h^m, G_r)`. -/
theorem factorialCompletion_mod_hPow_iso {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m : ℕ) (hm : 1 ≤ m) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    letI : Algebra S (modHFactorialSystem M K hh m).limit :=
      ((modHFactorialSystem M K hh m).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    ∃ e : (factorialCompletion M K hh ⧸
        Ideal.span {algebraMap S (factorialCompletion M K hh) (PowerSeries.X ^ m)}) ≃ₐ[S]
        (modHFactorialSystem M K hh m).limit,
      ∀ (x : factorialCompletion M K hh) (r : ℕ),
        (e (Ideal.Quotient.mk _ x)).val r =
          Ideal.Quotient.factor (show (hFactorialSystem M K hh).level r ≤
            (modHFactorialSystem M K hh m).level r from by
              rw [hFactorialSystem_level]; exact le_sup_right) (x.val r) := by
  intro K hh
  let D := hFactorialSystem M K hh
  let T := modHFactorialSystem M K hh m
  let a := algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)
  have ht (n : ℕ) : T.level n = D.level n ⊔ Ideal.span {a} := by
    dsimp only [D, T, modHFactorialSystem]
    rw [hFactorialSystem_level, sup_comm]
  obtain ⟨e, he⟩ := cd342_reduction D T a (cd342_shrinks M hR u hu m hm) ht
  have hcomm (s : S) : e (Ideal.Quotient.mk _ (D.of (algebraMap S _ s))) =
      T.of (algebraMap S _ s) := by
    apply Subtype.ext
    funext n
    rw [he]
    exact Ideal.Quotient.factor_mk _ _
  let : Algebra S D.limit := (D.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  let : Algebra S T.limit := (T.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  exact ⟨AlgEquiv.ofCommutes (R := S) e hcomm, he⟩

/-- Paper: Complete III.4.2.4, p. 322. The mixed quotient tower with fixed
factorial level `r` and varying `h`-adic level. -/
@[expose] def fixedFactorialSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Masullo.System (adamsEnvelope M K) where
  level m := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
    hFactorialFiltration M K hh r
  anti := fun _ _ hij ↦ sup_le_sup_right
    (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (pow_dvd_pow PowerSeries.X hij))) _

private theorem diagonalMixed_level_le {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (diagonalMixedSystem M K hh).level (max m r) ≤
      (modHFactorialSystem M K hh m).level r := by
  apply sup_le_sup
  · exact Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd _ (pow_dvd_pow PowerSeries.X (le_max_left m r)))
  · simpa only [hFactorialSystem_level] using
      (hFactorialSystem M K hh).anti (le_max_right m r)

/-- Paper: Complete Theorem III.4.2.4.1, (III.4.2.4.3), p. 321. Projection
from the cofinal diagonal to the mixed quotient at levels `(m,r)`. -/
def diagonalMixedProjection {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ)
    (x : (diagonalMixedSystem M K hh).limit) :
    adamsEnvelope M K ⧸ (modHFactorialSystem M K hh m).level r :=
  Ideal.Quotient.factor (diagonalMixed_level_le M K hh m r) (x.val (max m r))

/-- Projection from the ordinary adic quotient to a mixed quotient. -/
theorem adicPow_le_mixed {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X} ^ m ≤
      (fixedFactorialSystem M K hh r).level m := by
  rw [Ideal.span_singleton_pow, ← map_pow]
  exact le_sup_left

/-- Projection from the factorial quotient to a mixed quotient. -/
theorem factorial_level_le_mixed {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (hFactorialSystem M K hh).level r ≤ (modHFactorialSystem M K hh m).level r := by
  rw [hFactorialSystem_level]
  exact le_sup_right

section MixedLimits

variable {A B : Type} [CommRing A] [CommRing B]

private def cd342_powers (I : Ideal A) : Masullo.System A where
  level n := I ^ n
  anti := fun _ _ h ↦ Ideal.pow_le_pow_right h

-- Identify the two models of the power tower with their specified projections.
private theorem cd342_adic (I : Ideal A) :
    ∃ e : AdicCompletion I A ≃+* (cd342_powers I).limit,
      ∀ x n, (e x).val n = AdicCompletion.evalₐ I n x := by
  let D := cd342_powers I
  let p (n : ℕ) : D.limit →+* A ⧸ I ^ n := (Pi.evalRingHom _ n).comp D.limit.subtype
  have hp {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (p n) = p m :=
    RingHom.ext fun x ↦ D.compat x h
  let f := AdicCompletion.liftRingHom I p hp
  have hf (x : D.limit) (n : ℕ) : AdicCompletion.evalₐ I n (f x) = x.val n :=
    AdicCompletion.evalₐ_liftRingHom I p hp n x
  have hf' : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (funext fun n ↦ (hf x n).symm.trans (by rw [he, hf]))
    · intro y
      have h : (fun n ↦ AdicCompletion.evalₐ I n y) ∈ D.limit := by
        apply TauCeti.mem_ringTowerLimit.mpr
        intro n
        suffices Ideal.Quotient.factorPow I (Nat.le_succ n) (AdicCompletion.evalₐ I (n + 1) y) =
            AdicCompletion.evalₐ I n y from this
        induction y using AdicCompletion.induction_on with
        | _ c =>
          rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
          have hpow : (I ^ n • ⊤ : Ideal A) ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
          exact congrArg (Ideal.Quotient.factor hpow) (c.mk_eq_mk (Nat.le_succ n))
      exact ⟨⟨_, h⟩, AdicCompletion.ext_evalₐ (hf _)⟩
  let e := RingEquiv.ofBijective f hf'
  refine ⟨e.symm, fun x n ↦ (hf (e.symm x) n).symm.trans ?_⟩
  exact congrArg (AdicCompletion.evalₐ I n) (e.apply_symm_apply x)

private theorem cd342_ker_eval (I : Ideal A) (fg : I.FG) (n : ℕ) (x : AdicCompletion I A)
    (hx : AdicCompletion.evalₐ I n x = 0) :
    x ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
  have he : x ∈ (AdicCompletion.eval I A n).ker := by
    rw [LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval I x
      (by rw [smul_eq_mul, Ideal.mul_top]), hx, map_zero]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval fg] at he
  rw [Ideal.smul_top_eq_map] at he
  exact he

-- For G = b J, a compatible family locally in G is globally divisible by b.
-- The colon bound recovers the quotient modulo I ^ r, enough to test membership in J.
private theorem cd342_closed (I : Ideal A) (fg : I.FG) (b : A) (J : Ideal A)
    (hc : (cd342_powers I).ColonShrinks b) (r : ℕ) (hr : I ^ r ≤ J)
    (e : AdicCompletion I A ≃+* (cd342_powers I).limit)
    (he : ∀ x n, (e x).val n = AdicCompletion.evalₐ I n x) :
    let D := cd342_powers I
    let G := Ideal.span {b} * J
    let f := algebraMap A (AdicCompletion I A)
    RingHom.ker ((D.addIdealMap G).comp e.toRingHom) = G.map f := by
  intro D G f
  have ho (a : A) : e (f a) = D.of a := by
    apply Subtype.ext
    funext n
    rw [he]
    exact AdicCompletion.evalₐ_of I n a
  apply le_antisymm
  · intro x hx
    have hz : D.addIdealMap G (e x) = 0 := hx
    have rep (n : ℕ) : ∃ a ∈ J, (e x).val n = Ideal.Quotient.mk _ (b * a) := by
      obtain ⟨z, hz'⟩ := Ideal.Quotient.mk_surjective ((e x).val n)
      have h := congrArg (fun y : (D.addIdeal G).limit ↦ y.val n) hz
      rw [D.addIdealMap_apply, ← hz', Ideal.Quotient.factor_mk] at h
      obtain ⟨d, hd, g, hg, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.mp hg
      exact ⟨a, ha, by rw [← hz', map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hd, zero_add]⟩
    have hb : e x ∈ Ideal.span {D.of b} := by
      rw [← D.ker_addIdealMap_span b hc, RingHom.mem_ker]
      apply Subtype.ext
      funext n
      obtain ⟨a, _, ha⟩ := rep n
      rw [D.addIdealMap_apply, ha, Ideal.Quotient.factor_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right b a)))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨n, hrn, hn⟩ := hc r
    obtain ⟨a, ha, ha'⟩ := rep n
    obtain ⟨z, hz'⟩ := Ideal.Quotient.mk_surjective (y.val n)
    have hm : Ideal.Quotient.mk (D.level n) b * y.val n = Ideal.Quotient.mk _ (b * a) :=
      (congrArg (fun w : D.limit ↦ w.val n) hy.symm).trans ha'
    rw [← hz', ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hm
    have hzr : z ∈ J := (J.sub_mem_iff_left ha).mp (hr (hn _ hm))
    have hez : AdicCompletion.evalₐ I r (e.symm y - f z) = 0 := by
      rw [← he, map_sub, e.apply_symm_apply, ho]
      have he' := D.compat y hrn
      rw [← hz', Ideal.Quotient.factor_mk] at he'
      exact sub_eq_zero.mpr he'.symm
    have hmem := Ideal.map_mono (f := f) hr (cd342_ker_eval I fg r _ hez)
    have hxy : x = f b * e.symm y := e.injective (by rw [map_mul, ho, e.apply_symm_apply, hy])
    dsimp only [G]
    rw [hxy, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_, (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem f hzr)).mp hmem, rfl⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, ho, D.addIdealMap_of]
    exact Subtype.ext (funext fun n ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ha))

private theorem cd342_fixed (h b : A) (J : Ideal A) (r : ℕ)
    (hr : Ideal.span {h} ^ r ≤ J) (reg : IsLeftRegular h) (hs : ∀ a, h ∣ b * a → h ∣ a)
    (T : Masullo.System A) (ht : ∀ n, T.level n = Ideal.span {h} ^ n ⊔ Ideal.span {b} * J) :
    let I := Ideal.span {h}
    let G := Ideal.span {b} * J
    ∃ e : (AdicCompletion I A ⧸ G.map (algebraMap A _)) ≃+* T.limit,
      ∀ x n, (e (Ideal.Quotient.mk _ x)).val n =
        Ideal.Quotient.factor (show I ^ n ≤ T.level n by rw [ht]; exact le_sup_left)
          (AdicCompletion.evalₐ I n x) := by
  intro I G
  let D := cd342_powers I
  have hT := cd342_add_eq D T G ht
  subst T
  have hc : D.ColonShrinks b := by
    intro n
    refine ⟨n, le_rfl, fun a ha ↦ ?_⟩
    have cancel (k : ℕ) (z : A) (hz : h ^ k ∣ b * z) : h ^ k ∣ z := by
      induction k generalizing z with
      | zero => rw [pow_zero]; exact one_dvd _
      | succ k ih =>
        rw [pow_succ'] at hz ⊢
        obtain ⟨w, rfl⟩ := hs z ((dvd_mul_right _ _).trans hz)
        rw [mul_left_comm] at hz
        obtain ⟨v, hv⟩ := hz
        rw [mul_assoc] at hv
        exact mul_dvd_mul_left _ (ih w ⟨v, reg hv⟩)
    dsimp only [D, cd342_powers, I] at ha ⊢
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
    exact cancel _ _ ha
  obtain ⟨e, he⟩ := cd342_adic I
  let f := (D.addIdealMap G).comp e.toRingHom
  have hk : RingHom.ker f = G.map (algebraMap A _) :=
    cd342_closed I (Submodule.fg_span_singleton h) b J hc r hr e he
  have hf : Function.Surjective f := (D.addIdealMap_surjective G).comp e.surjective
  refine ⟨(Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf),
    fun x n ↦ ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact (D.addIdealMap_apply G (e x) n).trans (congrArg (Ideal.Quotient.factor _) (he x n))

-- Recover each row from the diagonal by projecting from the larger index.
private theorem cd342_diag_surjective {T : Masullo.System B} {L : Masullo.System A}
    (U : ℕ → Masullo.System A)
    (anti : ∀ {m n}, m ≤ n → ∀ r, (U n).level r ≤ (U m).level r)
    (diag : ∀ n, L.level n = (U n).level n)
    (le : ∀ m r, L.level (max m r) ≤ (U m).level r)
    (g : ∀ m, (B ⧸ T.level m) ≃+* (U m).limit)
    (hg : ∀ {m n} (h : m ≤ n) (x : B ⧸ T.level n) r,
      Ideal.Quotient.factor (anti h r) ((g n x).val r) =
        (g m (Ideal.Quotient.factor (T.anti h) x)).val r)
    (f : T.limit →+* L.limit) (hf : ∀ x m r,
      Ideal.Quotient.factor (le m r) ((f x).val (max m r)) = (g m (x.val m)).val r) :
    Function.Surjective f := by
  intro y
  let row (m : ℕ) : (U m).limit := ⟨fun r ↦ Ideal.Quotient.factor (le m r) (y.val (max m r)), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro r
    dsimp only [Masullo.System.step]
    rw [← L.compat y (max_le_max_left m (Nat.le_succ r)), Ideal.Quotient.factor_comp_apply,
      Ideal.Quotient.factor_comp_apply]⟩
  let x : T.limit := ⟨fun m ↦ (g m).symm (row m), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro m
    apply (g m).injective
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    funext r
    dsimp only [Masullo.System.step]
    rw [← hg (Nat.le_succ m), RingEquiv.apply_symm_apply]
    dsimp only [row]
    rw [← L.compat y (max_le_max_right r (Nat.le_succ m)), Ideal.Quotient.factor_comp_apply,
      Ideal.Quotient.factor_comp_apply]⟩
  refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
  have hh := hf x n n
  have hx : g n (x.val n) = row n := (g n).apply_symm_apply _
  rw [hx] at hh
  have hj := congrArg (Ideal.Quotient.factor (diag n).ge) hh
  dsimp only [row] at hj
  rw [Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply,
    L.compat _ (le_max_left _ _), L.compat _ (le_max_left _ _)] at hj
  exact hj
-- Take the diagonal of compatible rows. The formula for all pairs of indices
-- determines each row, hence gives injectivity.
private theorem cd342_diag {T : Masullo.System B} {L : Masullo.System A}
    (U : ℕ → Masullo.System A)
    (anti : ∀ {m n}, m ≤ n → ∀ r, (U n).level r ≤ (U m).level r)
    (diag : ∀ n, L.level n = (U n).level n)
    (le : ∀ m r, L.level (max m r) ≤ (U m).level r)
    (g : ∀ m, (B ⧸ T.level m) ≃+* (U m).limit)
    (hg : ∀ {m n} (h : m ≤ n) (x : B ⧸ T.level n) r,
      Ideal.Quotient.factor (anti h r) ((g n x).val r) =
        (g m (Ideal.Quotient.factor (T.anti h) x)).val r) :
    ∃ e : T.limit ≃+* L.limit, ∀ x m r,
      Ideal.Quotient.factor (le m r) ((e x).val (max m r)) = (g m (x.val m)).val r := by
  have comp (x : T.limit) {m n r s : ℕ} (hm : m ≤ n) (hr : r ≤ s) :
      Ideal.Quotient.factor (((U n).anti hr).trans (anti hm r)) ((g n (x.val n)).val s) =
        (g m (x.val m)).val r := by
    rw [← Ideal.Quotient.factor_comp_apply ((U n).anti hr) (anti hm r), (U n).compat _ hr,
      hg hm, T.compat _ hm]
  let p (n : ℕ) := Ideal.Quotient.factor (diag n).ge
  let f : T.limit →+* L.limit :=
    { toFun := fun x ↦ ⟨fun n ↦ p n ((g n (x.val n)).val n), by
        apply TauCeti.mem_ringTowerLimit.mpr
        intro n
        dsimp only [Masullo.System.step, p]
        rw [Ideal.Quotient.factor_comp_apply, ← comp x (Nat.le_succ n) (Nat.le_succ n),
          Ideal.Quotient.factor_comp_apply]⟩
      map_zero' := Subtype.ext (funext fun n ↦ by
        exact (congrArg (fun z : (U n).limit ↦ p n (z.val n)) (map_zero (g n))).trans (map_zero _))
      map_one' := Subtype.ext (funext fun n ↦ by
        exact (congrArg (fun z : (U n).limit ↦ p n (z.val n)) (map_one (g n))).trans (map_one _))
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦
        (congrArg (fun z : (U n).limit ↦ p n (z.val n)) (map_add (g n) (x.val n) (y.val n))).trans
          (map_add _ _ _))
      map_mul' := fun x y ↦ Subtype.ext (funext fun n ↦
        (congrArg (fun z : (U n).limit ↦ p n (z.val n)) (map_mul (g n) (x.val n) (y.val n))).trans
          (map_mul _ _ _)) }
  have hf (x : T.limit) (m r : ℕ) :
      Ideal.Quotient.factor (le m r) ((f x).val (max m r)) = (g m (x.val m)).val r := by
    dsimp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, p]
    rw [Ideal.Quotient.factor_comp_apply]
    exact comp x (le_max_left _ _) (le_max_right _ _)
  refine ⟨RingEquiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro x y h
    apply Subtype.ext
    funext m
    apply (g m).injective
    exact Subtype.ext (funext fun r ↦ by rw [← hf, ← hf, h])
  · exact cd342_diag_surjective U anti diag le g hg f hf

-- The formulas on representatives imply compatibility between rows and fix the base ring.
private theorem cd342_iterate (D : Masullo.System A) (T : Masullo.System B)
    (L : Masullo.System A) (U : ℕ → Masullo.System A)
    (anti : ∀ {m n}, m ≤ n → ∀ r, (U n).level r ≤ (U m).level r)
    (diag : ∀ n, L.level n = (U n).level n)
    (le : ∀ m r, L.level (max m r) ≤ (U m).level r)
    (inc : ∀ m r, D.level r ≤ (U m).level r)
    (π : ∀ n, B → A ⧸ D.level n) (f : A →+* B)
    (hπ : ∀ n a, π n (f a) = Ideal.Quotient.mk _ a)
    (g : ∀ m, (B ⧸ T.level m) ≃+* (U m).limit)
    (hg : ∀ m y r, (g m (Ideal.Quotient.mk _ y)).val r =
      Ideal.Quotient.factor (inc m r) (π r y)) :
    ∃ e : T.limit ≃+* L.limit, (∀ x m r,
      Ideal.Quotient.factor (le m r) ((e x).val (max m r)) = (g m (x.val m)).val r) ∧
      ∀ a, e (T.of (f a)) = L.of a := by
  have compat {m n} (h : m ≤ n) (x : B ⧸ T.level n) (r : ℕ) :
      Ideal.Quotient.factor (anti h r) ((g n x).val r) =
        (g m (Ideal.Quotient.factor (T.anti h) x)).val r := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, hg, hg, Ideal.Quotient.factor_comp_apply]
  obtain ⟨e, he⟩ := cd342_diag U anti diag le g compat
  refine ⟨e, he, fun a ↦ Subtype.ext (funext fun n ↦ ?_)⟩
  have h := (he (T.of (f a)) n n).trans (hg n (f a) n)
  rw [hπ, Ideal.Quotient.factor_mk] at h
  have h' := congrArg (Ideal.Quotient.factor (diag n).ge) h
  rw [Ideal.Quotient.factor_comp_apply, L.compat _ (le_max_left _ _), Ideal.Quotient.factor_mk] at h'
  exact h'

private theorem cd342_factor_eq (L : Masullo.System A) {i j : ℕ} (h : i = j)
    {J : Ideal A} (hi : L.level i ≤ J) (hj : L.level j ≤ J) (x : L.limit) :
    Ideal.Quotient.factor hi (x.val i) = Ideal.Quotient.factor hj (x.val j) := by
  subst j
  rfl

end MixedLimits

section CompletionOrder

private theorem cd342_left {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hc : ∀ m : ℕ, 1 ≤ m → (hFactorialSystem M K hh).ColonShrinks
      (algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m))) :
    let I := Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X}
    let L := diagonalMixedSystem M K hh
    letI : Algebra S L.limit := (L.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    ∃ e : factorialCompletionHAdic M K hh ≃ₐ[S] L.limit,
      ∀ x (y : factorialCompletion M K hh) m r,
        AdicCompletion.evalₐ I m x = Ideal.Quotient.mk _ y →
        diagonalMixedProjection M K hh m r (e x) =
          Ideal.Quotient.factor (factorial_level_le_mixed M K hh m r) (y.val r) := by
  intro I L
  let D := hFactorialSystem M K hh
  let U := modHFactorialSystem M K hh
  let J : Ideal D.limit := Ideal.span {D.of (algebraMap S _ PowerSeries.X)}
  let T := cd342_powers J
  have row (m : ℕ) : ∃ g : (D.limit ⧸ T.level m) ≃+* (U m).limit,
      ∀ y r, (g (Ideal.Quotient.mk _ y)).val r =
        Ideal.Quotient.factor (factorial_level_le_mixed M K hh m r) (y.val r) := by
    let a := algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)
    have ha : D.ColonShrinks a := by
      cases m with
      | zero =>
        intro r
        refine ⟨r, le_rfl, fun x hx ↦ ?_⟩
        simpa only [a, pow_zero, map_one, one_mul] using hx
      | succ m => exact hc _ (Nat.succ_pos _)
    have hT : T.level m = Ideal.span {D.of a} := by
      dsimp only [T, cd342_powers, J, a]
      rw [Ideal.span_singleton_pow, map_pow, map_pow]
    obtain ⟨g, hg⟩ := cd342_reduction D (U m) a ha (fun r ↦ by
      dsimp only [D, U, modHFactorialSystem]
      rw [hFactorialSystem_level, sup_comm])
    refine ⟨(Ideal.quotEquivOfEq hT).trans g, fun y r ↦ ?_⟩
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    exact hg y r
  choose g hg using row
  obtain ⟨e, he, ho⟩ := cd342_iterate D T L U
    (fun {_ _} h _ ↦ sup_le_sup_right (Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd _ (pow_dvd_pow PowerSeries.X h))) _) (diagonalMixedSystem_level M K hh)
    (diagonalMixed_level_le M K hh) (factorial_level_le_mixed M K hh)
    (fun n x ↦ x.val n) D.of (fun _ _ ↦ rfl) g hg
  obtain ⟨d, hd⟩ := cd342_adic J
  let : Algebra S L.limit := (L.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  let v : factorialCompletionHAdic M K hh ≃+* L.limit := d.trans e
  have hs (s : S) : v (algebraMap S (factorialCompletionHAdic M K hh) s) =
      algebraMap S L.limit s := by
    have h : d (AdicCompletion.of J _ (D.of (algebraMap S _ s))) = T.of (D.of (algebraMap S _ s)) :=
      Subtype.ext (funext fun n ↦ (hd _ n).trans (AdicCompletion.evalₐ_of J n _))
    exact (congrArg e h).trans (ho _)
  refine ⟨AlgEquiv.ofCommutes (R := S) v hs, fun x y m r hxy ↦ ?_⟩
  have he' : (d x).val m = Ideal.Quotient.mk (T.level m) y := (hd x m).trans hxy
  exact (he (d x) m r).trans (by rw [he']; exact hg m y r)

private theorem cd342_right_row {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) [Module.Flat (𝓞 H) (specialFibreEnvelope M K)]
    (r : ℕ) :
    let I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}
    let T := fixedFactorialSystem M K hh r
    letI : Algebra S T.limit := (T.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    ∃ e : (adamsEnvelopeHAdic M K ⧸ (hAdicExtendedSystem M K hh).level r) ≃ₐ[S] T.limit,
      ∀ x m, (e (Ideal.Quotient.mk _ x)).val m =
        Ideal.Quotient.factor (adicPow_le_mixed M K hh m r) (AdicCompletion.evalₐ I m x) := by
  intro I T
  let h := algebraMap S (adamsEnvelope M K) PowerSeries.X
  let b := algebraMap S (adamsEnvelope M K) (factorialSeries M r)
  have hr : Ideal.span {h} ^ r ≤ orderIdeal M K hh r := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    clear T I b
    induction r with
    | zero => rw [cd342_order_zero]; trivial
    | succ n ih => rw [pow_succ']; exact (cd342_order_step M K hh n _).mpr ih
  obtain ⟨e, he⟩ := cd342_fixed h b _ r hr (cd342_regular M K) (cd342_strict M K r) T
    (fun n ↦ by rw [Ideal.span_singleton_pow]; dsimp only [h, T, fixedFactorialSystem]; rw [map_pow]; rfl)
  let : Algebra S T.limit := (T.of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  let v : (adamsEnvelopeHAdic M K ⧸ (hAdicExtendedSystem M K hh).level r) ≃+* T.limit := e
  refine ⟨AlgEquiv.ofCommutes (R := S) v ?_, he⟩
  intro s
  apply Subtype.ext
  funext m
  exact (he (AdicCompletion.of I _ (algebraMap S _ s)) m).trans
    (by rw [AdicCompletion.evalₐ_of]; exact Ideal.Quotient.factor_mk _ _)

end CompletionOrder

/-- Paper: Complete Theorem III.4.2.4.1 (commutation of completions), (III.4.2.4.3), p. 321.
Natural `S`-algebra isomorphisms
`(Ê)^h ≃ lim_m lim_r E / (h^m, G_r) ≃ lim_r E^h / G_r E^h`,
together with closedness `E^h / G_r E^h ≃ lim_m E / (h^m, G_r)` at each level `r ≥ 1`. -/
theorem completions_commute_iso {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    letI : Algebra S (diagonalMixedSystem M K hh).limit :=
      ((diagonalMixedSystem M K hh).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    let E := adamsEnvelope M K
    let Ē := factorialCompletion M K hh
    let hE : Ideal E := Ideal.span {algebraMap S E PowerSeries.X}
    let hĒ : Ideal Ē := Ideal.span {algebraMap S Ē PowerSeries.X}
    letI (r : ℕ) : Algebra S (fixedFactorialSystem M K hh r).limit :=
      ((fixedFactorialSystem M K hh r).of.comp (algebraMap S E)).toAlgebra
    ∃ (eL : factorialCompletionHAdic M K hh ≃ₐ[S] (diagonalMixedSystem M K hh).limit)
      (eR : hAdicThenFactorialCompletion M K hh ≃ₐ[S] (diagonalMixedSystem M K hh).limit)
      (e : ∀ r : ℕ, (adamsEnvelopeHAdic M K ⧸ (hAdicExtendedSystem M K hh).level r) ≃ₐ[S]
        (fixedFactorialSystem M K hh r).limit),
      (∀ (x : factorialCompletionHAdic M K hh) (y : Ē) (m r : ℕ),
        AdicCompletion.evalₐ hĒ m x = Ideal.Quotient.mk _ y →
        diagonalMixedProjection M K hh m r (eL x) =
          Ideal.Quotient.factor (factorial_level_le_mixed M K hh m r) (y.val r)) ∧
      (∀ (x : hAdicThenFactorialCompletion M K hh) (m r : ℕ),
        diagonalMixedProjection M K hh m r (eR x) = (e r (x.val r)).val m) ∧
      (∀ (x : adamsEnvelopeHAdic M K) (m r : ℕ),
        (e r (Ideal.Quotient.mk _ x)).val m =
          Ideal.Quotient.factor (adicPow_le_mixed M K hh m r) (AdicCompletion.evalₐ hE m x)) := by
  intro K hh E Ē hE hĒ
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  let D := cd342_powers hE
  let T := hAdicExtendedSystem M K hh
  let L := diagonalMixedSystem M K hh
  let U := fixedFactorialSystem M K hh
  let : Algebra S L.limit := (L.of.comp (algebraMap S E)).toAlgebra
  let inst (r : ℕ) : Algebra S (U r).limit := ((U r).of.comp (algebraMap S E)).toAlgebra
  obtain ⟨eL, hL⟩ := cd342_left M K hh (cd342_shrinks M hR u hu)
  choose g hg using cd342_right_row M K hh
  have anti {m n : ℕ} (h : m ≤ n) (r : ℕ) : (U n).level r ≤ (U m).level r :=
    modHFactorialSystem_anti M K hh r h
  have le (m r : ℕ) : L.level (max m r) ≤ (U m).level r := by
    rw [max_comm]
    exact diagonalMixed_level_le M K hh r m
  obtain ⟨eR, hR', ho⟩ := cd342_iterate D T L U anti
    (diagonalMixedSystem_level M K hh) le (fun m r ↦ adicPow_le_mixed M K hh r m)
    (fun n x ↦ AdicCompletion.evalₐ hE n x) (algebraMap E (AdicCompletion hE E))
    (fun n a ↦ AdicCompletion.evalₐ_of hE n a) (fun r ↦ (g r).toRingEquiv) hg
  let v : hAdicThenFactorialCompletion M K hh ≃+* L.limit := eR
  refine ⟨eL, AlgEquiv.ofCommutes (R := S) v (fun s ↦ ho (algebraMap S E s)), g,
    hL, ?_, fun x m r ↦ hg r x m⟩
  intro x m r
  exact (cd342_factor_eq L (max_comm m r) (diagonalMixed_level_le M K hh m r)
    (le r m) (eR x)).trans (hR' x r m)

section DerivedAgreementHelpers

attribute [local instance] HasDerivedCategory.standard

section

open CountableMilnorTower CochainComplex

variable {Λ : Type} [CommRing Λ]

-- The Milnor comparison respects the specified augmentation, which is needed
-- to prove completeness as a statement about the canonical map.
private theorem cd356_compare {U V : Tower.{0, 0} (A := Λ)}
    (a : TowerAugmentation U) (b : TowerAugmentation V)
    (k : a.source ⟶ b.source) (f : U ⟶ V)
    (hf : ∀ n : ℕ, QuasiIso (f.app (op n))) (hb : QuasiIso b.augmentationMap)
    (h : ∀ n, k ≫ b.app n = a.app n ≫ f.app (op n))
    (d : towerProductObj U ⟶ towerProductObj U) (hd : d = oneMinusShift U)
    (w : HomComplex.δ (-1) 0 (0 : HomComplex.Cochain a.source (towerProductObj U) (-1)) +
      HomComplex.Cochain.ofHom (a.productLift ≫ d) = 0) :
    Nonempty (DerivedCategory.Q.obj (mappingCocone d) ≅ DerivedCategory.Q.obj b.source) ∧
      (IsIso k → IsIso (DerivedCategory.Q.map (mappingCocone.lift d a.productLift 0 w))) := by
  subst d
  let q : countableMilnorObj U ⟶ countableMilnorObj V := countableMilnorFunctor.map f
  have hq : QuasiIso q := map_quasiIso_and_milnor_triangle.1 f hf
  have hi : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).mpr hq
  have hj := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hb
  let e := asIso (DerivedCategory.Q.map q) ≪≫ (asIso (DerivedCategory.Q.map b.augmentationMap)).symm
  refine ⟨⟨e⟩, ?_⟩
  intro hk
  have eq : k ≫ b.augmentationMap = a.augmentationMap ≫ q :=
    a.augmentationMap_naturality b k f h
  have : IsIso (DerivedCategory.Q.map a.augmentationMap ≫ DerivedCategory.Q.map q) := by
    rw [← DerivedCategory.Q.map_comp a.augmentationMap q, ← eq, DerivedCategory.Q.map_comp k]
    infer_instance
  exact IsIso.of_isIso_comp_right (DerivedCategory.Q.map a.augmentationMap) (DerivedCategory.Q.map q)

private theorem cd356_milnor (t : Λ) (K : CoefficientComplex.{0, 0} (A := Λ))
    {V : Tower.{0, 0} (A := Λ)} (s : Cone V) (hs : IsLimit s)
    [∀ n : ℕ, Epi (V.map (homOfLE (Nat.le_succ n)).op)] (k : K ⟶ s.pt)
    (w : ∀ n : ℕ, ((t ^ (n + 1)) • 𝟙 K) ≫ (k ≫ s.π.app (op n)) = 0)
    (hex : ∀ n, (ShortComplex.mk _ _ (w n)).ShortExact) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t K) ≅ DerivedCategory.Q.obj s.pt) ∧
      (IsIso k → IsDerivedElemComplete t K) := by
  let U := Functor.ofOpSequence (X := derivedElemStage t K) (derivedElemStep t K)
  have tr (n : ℕ) : U.map (homOfLE (Nat.le_succ n)).op = derivedElemStep t K n :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  let a : TowerAugmentation U := ⟨K, derivedElemInr t K, fun n ↦ by
    rw [tr]; exact derivedElemInr_comp_step t K n⟩
  let D (n : ℕ) := ShortComplex.mk _ _ (w n)
  let f : U ⟶ V := NatTrans.ofOpSequence (F := U) (G := V)
    (fun n ↦ mappingCone.descShortComplex (D n)) (fun n ↦ by
      rw [tr]
      let g : D (n + 1) ⟶ D n := ShortComplex.homMk (t • 𝟙 K) (𝟙 K)
        (V.map (homOfLE (Nat.le_succ n)).op) (derivedElemStep_square t K n).symm
        (by dsimp only [D]; rw [Category.id_comp, Category.assoc, s.w])
      exact mappingCone.descShortComplex_naturality g)
  have hd : derivedElemOneMinusShift t K = oneMinusShift U := by
    apply Pi.hom_ext
    intro n
    have h := oneMinusShift_π U n
    rw [tr] at h
    exact (derivedElemOneMinusShift_π t K n).trans h.symm
  exact cd356_compare a (TowerAugmentation.ofCone s) k f
    (fun n ↦ mappingCone.quasiIso_descShortComplex (hex n))
    (quasiIso_augmentationMap_ofCone s hs) (fun n ↦ (mappingCone.inr_descShortComplex (D n)).symm)
    _ hd (by rw [hd]; simp only [TowerAugmentation.productLift_oneMinusShift,
      HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero, add_zero])

-- Drop the trivial zeroth quotient to match the positive powers in the cones.
private def cd356_cone (I : Ideal Λ) (X : ModuleCat.{0} Λ) :
    Cone (AdicCompletionTor.adicQuotientSystem I X) where
  pt := ModuleCat.of Λ (AdicCompletion I X)
  π :=
    { app n := ModuleCat.ofHom (AdicCompletion.eval I X (n.unop + 1))
      naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (AdicCompletion.transitionMap_comp_eval_apply I X
          (Nat.add_le_add_right (leOfHom f.unop) 1) x).symm) }

private def cd356_limit (I : Ideal Λ) (X : ModuleCat.{0} Λ) :
    IsLimit (cd356_cone I X) := by
  let a : ℕ → ℕ := Nat.succ
  have ha : StrictMono a := strictMono_nat_of_lt_succ (fun _ ↦ Nat.lt_succ_self _)
  let p (s : Cone (AdicCompletionTor.adicQuotientSystem I X)) (n : ℕ) :
      s.pt →ₗ[Λ] X ⧸ (I ^ (a n) • ⊤ : Submodule Λ X) := (s.π.app (op n)).hom
  have hp (s : Cone (AdicCompletionTor.adicQuotientSystem I X)) {n : ℕ} :
      Submodule.factorPow I X (ha.monotone n.le_succ) ∘ₗ p s (n + 1) = p s n :=
    LinearMap.ext fun x ↦ ConcreteCategory.congr_hom (s.w (homOfLE n.le_succ).op) x
  refine ⟨fun s ↦ ModuleCat.ofHom (AdicCompletion.lift I
    (IsAdicComplete.StrictMono.extend ha (p s))
    (IsAdicComplete.StrictMono.factorPow_comp_extend ha (p s) (hp s))), ?_, ?_⟩
  · intro s n
    exact ModuleCat.hom_ext (IsAdicComplete.StrictMono.extend_eq ha (p s) (hp s) n.unop)
  · intro s m hm
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
    cases n with
    | zero =>
      have : Subsingleton (X ⧸ (I ^ 0 • ⊤ : Submodule Λ X)) := by
        rw [pow_zero, one_smul]
        infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      exact (ConcreteCategory.congr_hom (hm (op n)) x).trans
        (LinearMap.congr_fun (IsAdicComplete.StrictMono.extend_eq ha (p s) (hp s) n).symm x)

private theorem cd356_exact (t : Λ) (X : ModuleCat.{0} Λ) (hr : IsSMulRegular X t)
    (n : ℕ) :
    let q := ModuleCat.ofHom (Submodule.mkQ (Ideal.span {t} ^ n • (⊤ : Submodule Λ X)))
    ∃ w : (t ^ n • 𝟙 X) ≫ q = 0, (ShortComplex.mk _ _ w).ShortExact := by
  intro q
  have hex : Function.Exact (fun x : X ↦ t ^ n • x) q.hom := by
    intro x
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, _, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦ ⟨y, Submodule.mem_top, h⟩⟩
  have w : (t ^ n • 𝟙 X) ≫ q = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hex _).mpr ⟨x, rfl⟩)
  exact ⟨w, ModuleCat.shortComplex_shortExact _ hex (hr.pow n) (Submodule.mkQ_surjective _)⟩

private theorem cd356_map_exact (G : ModuleCat.{0} Λ ⥤ CoefficientComplex.{0, 0} (A := Λ))
    [G.Linear Λ] [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (t : Λ) {X Y Z : ModuleCat.{0} Λ} (k : X ⟶ Y) (p : Y ⟶ Z)
    (hex : ∃ w : (t • 𝟙 X) ≫ (k ≫ p) = 0, (ShortComplex.mk _ _ w).ShortExact) :
    ∃ w : (t • 𝟙 (G.obj X)) ≫ (G.map k ≫ G.map p) = 0, (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨w, h⟩ := hex
  have h' : ∃ w' : G.map (t • 𝟙 X) ≫ G.map (k ≫ p) = 0,
      (ShortComplex.mk _ _ w').ShortExact :=
    ⟨(ShortComplex.map (ShortComplex.mk _ _ w) G).zero, h.map_of_exact G⟩
  have he : G.map (t • 𝟙 X) = t • 𝟙 (G.obj X) :=
    (G.map_smul t (𝟙 X)).trans (congrArg (fun f : G.obj X ⟶ G.obj X ↦ t • f) (G.map_id X))
  rw [he, G.map_comp k p] at h'
  exact h'

private theorem cd356_adic (G : ModuleCat.{0} Λ ⥤ CoefficientComplex.{0, 0} (A := Λ))
    [G.Linear Λ] [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesLimitsOfShape ℕᵒᵖ G]
    (t : Λ) (X : ModuleCat.{0} Λ) (hr : IsSMulRegular X t) :
    let I := Ideal.span {t}
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t (G.obj X)) ≅
      DerivedCategory.Q.obj (G.obj (ModuleCat.of Λ (AdicCompletion I X)))) ∧
      (IsAdicComplete I X → IsDerivedElemComplete t (G.obj X)) := by
  intro I
  let s := cd356_cone I X
  let k : X ⟶ s.pt := ModuleCat.ofHom (AdicCompletion.of I X)
  have epi (n : ℕ) :
      Epi (((AdicCompletionTor.adicQuotientSystem I X) ⋙ G).map (homOfLE (Nat.le_succ n)).op) := by
    have h : Epi ((AdicCompletionTor.adicQuotientSystem I X).map (homOfLE (Nat.le_succ n)).op) :=
      (ModuleCat.epi_iff_surjective _).mpr
        (AdicCompletionTor.surjective_adicQuotientSystem_map_succ I X n)
    exact G.map_epi _
  choose w hw using fun n : ℕ ↦ cd356_map_exact G (t ^ (n + 1)) k (s.π.app (op n))
    (cd356_exact t X hr (n + 1))
  obtain ⟨e, hc⟩ := cd356_milnor t (G.obj X) (G.mapCone s)
    (isLimitOfPreserves G (cd356_limit I X)) (G.map k) w hw
  refine ⟨e, fun h ↦ hc ?_⟩
  have : IsIso k := (AdicCompletion.ofLinearEquiv I X).toModuleIso.isIso_hom
  exact G.map_isIso k

private def cd356_single (Λ : Type) [CommRing Λ] :
    ModuleCat.{0} Λ ⥤ CoefficientComplex.{0, 0} (A := Λ) :=
  CochainComplex.single₀ _ ⋙ ComplexShape.embeddingUpNat.extendFunctor _

private theorem cd356_single_derived (t : Λ) (X : ModuleCat.{0} Λ) (hr : IsSMulRegular X t) :
    let G := cd356_single Λ
    let I := Ideal.span {t}
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t (G.obj X)) ≅
      DerivedCategory.Q.obj (G.obj (ModuleCat.of Λ (AdicCompletion I X)))) ∧
      (IsAdicComplete I X → IsDerivedElemComplete t (G.obj X)) := by
  let e : CochainComplex.singleFunctor (ModuleCat.{0} Λ) 0 ≅ cd356_single Λ :=
    (ComplexShape.Embedding.singleUpNatCompExtendFunctorIso _).symm
  have : Functor.Linear Λ (cd356_single Λ) := Functor.linear_of_iso Λ e
  have : PreservesFiniteLimits (cd356_single Λ) := preservesFiniteLimits_of_natIso e
  have : PreservesFiniteColimits (cd356_single Λ) := preservesFiniteColimits_of_natIso e
  have : PreservesLimitsOfShape ℕᵒᵖ (CochainComplex.singleFunctor (ModuleCat.{0} Λ) 0) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      (HomologicalComplex.single (ModuleCat.{0} Λ) (ComplexShape.up ℤ) 0))
  have : PreservesLimitsOfShape ℕᵒᵖ (cd356_single Λ) := preservesLimitsOfShape_of_natIso e
  have : (cd356_single Λ).PreservesZeroMorphisms :=
    inferInstanceAs (CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _).PreservesZeroMorphisms
  exact cd356_adic _ t X hr

-- Pass between the ideal in the coefficient ring and its extension to the algebra.
private theorem cd356_ring (t : Λ) (A B : Type) [CommRing A] [Algebra Λ A]
    [CommRing B] [Algebra Λ B] (hr : IsSMulRegular A t)
    (e : AdicCompletion (Ideal.span {algebraMap Λ A t}) A ≃ₐ[Λ] B) :
    let G := cd356_single Λ
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion t (G.obj (ModuleCat.of Λ A))) ≅
      DerivedCategory.Q.obj (G.obj (ModuleCat.of Λ B))) ∧ IsAdicComplete (Ideal.span {t}) B := by
  intro G
  let I := Ideal.span {t}
  have he : Nonempty (AdicCompletion I A ≃ₗ[Λ] AdicCompletion
      (Ideal.span {algebraMap Λ A t}) A) := by
    have h := AdicCompletion.mapAlgebraMapLinearEquiv I A A
    have hi : I.map (algebraMap Λ A) = Ideal.span {algebraMap Λ A t} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hi] at h
    exact ⟨h⟩
  let l := he.some.trans e.toLinearEquiv
  have : IsAdicComplete I (AdicCompletion I A) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton t)
  obtain ⟨u⟩ := (cd356_single_derived t (ModuleCat.of Λ A) hr).1
  exact ⟨⟨u ≪≫ DerivedCategory.Q.mapIso (G.mapIso l.toModuleIso)⟩, IsAdicComplete.of_linearEquiv l⟩

end

/-- Paper: Complete Theorem III.4.2.4.1 (derived completions and derived limits), p. 321.
The derived `h`-completions of `E` and `Ê`, and the derived inverse limits of the towers
`r ↦ E / G_r`, `r ↦ E / (h^m, G_r)`, and `r ↦ E^h / G_r E^h`, agree in `D(S)` with the
corresponding ordinary completions placed in degree `0`. -/
theorem completions_derived_agreement {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let single (A : Type) [CommRing A] [Algebra S A] : CochainComplex (ModuleCat.{0} S) ℤ :=
      ((CochainComplex.single₀ (ModuleCat.{0} S)).obj (ModuleCat.of S A)).extend
        ComplexShape.embeddingUpNat
    Nonempty (DerivedCategory.Q.obj
        (derivedElemCompletion (PowerSeries.X : S) (single (adamsEnvelope M K))) ≅
      DerivedCategory.Q.obj (single (adamsEnvelopeHAdic M K))) ∧
    Nonempty (DerivedCategory.Q.obj
        (derivedElemCompletion (PowerSeries.X : S) (single (factorialCompletion M K hh))) ≅
      DerivedCategory.Q.obj (single (factorialCompletionHAdic M K hh))) ∧
    IsDerivedElemComplete (PowerSeries.X : S) (single (factorialCompletionHAdic M K hh)) ∧
    IsDerivedElemComplete (PowerSeries.X : S) (single (hAdicThenFactorialCompletion M K hh)) ∧
    SystemDerivedAgreement S _ (hFactorialSystem M K hh) ∧
    (∀ m, SystemDerivedAgreement S _ (modHFactorialSystem M K hh m)) ∧
    SystemDerivedAgreement S _ (diagonalMixedSystem M K hh) ∧
    SystemDerivedAgreement S _ (hAdicExtendedSystem M K hh) ∧
    (∀ r, SystemDerivedAgreement S _ (fixedFactorialSystem M K hh r)) := by
  intro K hh single
  let t : S := PowerSeries.X
  obtain ⟨he, hf, _, hl, hr⟩ := h_isSMulRegular_completions M hR u hu
  obtain ⟨e, _⟩ := cd356_ring t (adamsEnvelope M K) (adamsEnvelopeHAdic M K) he
    (AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ ↦ rfl))
  obtain ⟨f, hc⟩ := cd356_ring t (factorialCompletion M K hh)
    (factorialCompletionHAdic M K hh) hf
    (AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ ↦ rfl))
  let : Algebra S (diagonalMixedSystem M K hh).limit :=
    ((diagonalMixedSystem M K hh).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  obtain ⟨eL, eR, _⟩ := completions_commute_iso M hR u hu
  have hc' : IsAdicComplete (Ideal.span {t}) (hAdicThenFactorialCompletion M K hh) :=
    IsAdicComplete.of_linearEquiv (eL.trans eR.symm).toLinearEquiv
  exact ⟨e, f, (cd356_single_derived t (ModuleCat.of S (factorialCompletionHAdic M K hh)) hl).2 hc,
    (cd356_single_derived t (ModuleCat.of S (hAdicThenFactorialCompletion M K hh)) hr).2 hc',
    system_derived _ _ _, fun _ ↦ system_derived _ _ _, system_derived _ _ _,
    system_derived _ _ _, fun _ ↦ system_derived _ _ _⟩

end DerivedAgreementHelpers

end CommutationOfCompletions

/-! ### §III.4.2.4.1: The site of the deformation `𝒮_G(X)` and `(III.4.2.4.4)` -/

section DeformationSite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "memH" => presentationMap_ker_mem_h (H := H)

/-- Paper: Complete III.4.2.4.1, p. 322. A chart index `(Y, U, a, r)` of the deformation site
`𝒮_G(X)`: an affine étale chart `Y = Spec R → X`, a finite generating set `U ⊂ R` over `B`,
a simplex degree `a ≥ 0`, and a factorial level `r ≥ 1`. -/
structure DeformationChart (X : (smoothBSchemes H).FullSubcategory) where
  Y : X.obj.left.AffineEtale
  U : Finset Y.left.unop
  gen :
    letI : Algebra (𝓞 H) Y.left.unop :=
      (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U : Set Y.left.unop) = ⊤
  a : SimplexCategory
  r : ℕ+

/-- Paper: Complete III.4.2.4.1, p. 322. An arrow of charts `(Y', U', a', r') ⟶ (Y, U, a, r)` in
the scheme direction: a morphism `Y' → Y` over `X` carrying `U` into `U'` on pullback, a simplex
arrow `θ : [a] ⟶ [a']`, and `r' ≤ r`. -/
@[ext] structure DeformationChartHom {X : (smoothBSchemes H).FullSubcategory}
    (c' c : DeformationChart X) where
  y : c'.Y ⟶ c.Y
  genMap : ∀ u ∈ c.U, y.left.unop.hom u ∈ c'.U
  θ : c.a ⟶ c'.a
  levelLE : c'.r ≤ c.r

instance instCategoryDeformationChart {X : (smoothBSchemes H).FullSubcategory} :
    Category.{0} (DeformationChart X) where
  Hom := DeformationChartHom
  id c := ⟨𝟙 c.Y, fun _ hu ↦ hu, 𝟙 c.a, le_rfl⟩
  comp f g := ⟨f.y ≫ g.y, fun u hu ↦ f.genMap _ (g.genMap u hu), g.θ ≫ f.θ,
    f.levelLE.trans g.levelLE⟩
  id_comp _ := DeformationChartHom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := DeformationChartHom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := DeformationChartHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

/-- Kernel ideal `K^a` of the repeated polynomial presentation `P^a = S[X_{j,u}] → R` for a
deformation chart `(Y, U, a, r)`. -/
@[expose] def deformationChartKer {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Ideal P[Fin (ch.a.len + 1) × ch.U] :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  RingHom.ker (presentationMap H fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val)

/-- Paper: Complete III.4.2.4.1, p. 322. Coordinate ring `E(P^a, K^a) / G_r` of the chart
`T_{Y,U,a,r}`. Structured type with `inferInstanceAs`. -/
def deformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Type :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val

instance instCommRingDeformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : CommRing (deformationChartRing M ch) :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  inferInstanceAs (CommRing (adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val))

instance instAlgebraSDeformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Algebra S (deformationChartRing M ch) :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  inferInstanceAs (Algebra S (adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val))

section ChartSubstitution

open LTCrystals

-- As in LubinTateCrystals.Basis, clear denominators to test rational order
-- on polynomials using the public evaluation formula.
private theorem cd329_divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem cd329_allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (cd329_divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem cd329_allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply cd329_allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

private theorem cd329_orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (cd329_allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

private theorem cd329_envelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (envelopeMap M φ hKL) := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine cd329_orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (envelopeMap M φ hKL)) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, envelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

private def cd329_substitution {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  __ := envelopeMap M φ hKL
  commutes' s := (envelopeMap_algebraMap M φ hKL (MvPolynomial.C s)).trans
    (congrArg (algebraMap P[κ] (adamsEnvelope M L)) (MvPolynomial.rename_C φ s))

private theorem cd329_filtration_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) {r s : ℕ} (hs : s ≤ r) :
    hFactorialFiltration M K hh r ≤
      (hFactorialFiltration M L hh' s).comap (cd329_substitution M φ hKL).toRingHom := by
  have hanti : hFactorialFiltration M K hh r ≤ hFactorialFiltration M K hh s := by
    simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hs
  refine hanti.trans ?_
  rw [← Ideal.map_le_iff_le_comap, hFactorialFiltration, hFactorialFiltration,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (cd329_envelopeMap_order_le M φ hh hh' hKL s))

private theorem cd329_presentationMap_rename_ker_le {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') (u : ι → R) (v : κ → R')
    (φ : ι → κ) (hφ : ∀ i, f (u i) = v (φ i)) :
    (RingHom.ker (presentationMap H u)).map (MvPolynomial.rename φ).toRingHom ≤
      RingHom.ker (presentationMap H v) := by
  have hcomp : (presentationMap H v).comp (MvPolynomial.rename φ).toRingHom =
      f.toRingHom.comp (presentationMap H u) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.C s)) =
        f (presentationMap H u (MvPolynomial.C s))
      rw [MvPolynomial.rename_C]
      simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.commutes]
    · intro i
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.X i)) =
        f (presentationMap H u (MvPolynomial.X i))
      rw [MvPolynomial.rename_X]
      simp only [presentationMap, MvPolynomial.eval₂Hom_X']
      exact (hφ i).symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ((presentationMap H v).comp (MvPolynomial.rename φ).toRingHom) a = 0
  rw [hcomp]
  change f (presentationMap H u a) = 0
  rw [show presentationMap H u a = 0 from ha, map_zero]

end ChartSubstitution

section ChartMapHelpers

private theorem exists_deformationChartRingHom {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) ch'.Y.left.unop :=
      (Scheme.Spec.preimage (ch'.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    let φ : Fin (ch.a.len + 1) × ch.U → Fin (ch'.a.len + 1) × ch'.U :=
      fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)
    let K := deformationChartKer ch
    let L := deformationChartKer ch'
    let G := hFactorialFiltration M K (memH _) ch.r.val
    let G' := hFactorialFiltration M L (memH _) ch'.r.val
    ∃! ψ : deformationChartRing M ch →ₐ[S] deformationChartRing M ch',
      ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
        (hρ : G ≤ G'.comap ρ.toRingHom)
        (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
        (∀ x : adamsEnvelope M K,
          (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
        (∀ p : P[Fin (ch.a.len + 1) × ch.U],
          ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
        ψ = Ideal.quotientMapₐ G' ρ hρ := by
  intro φ K L G G'
  let : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let : Algebra (𝓞 H) ch'.Y.left.unop :=
    (Scheme.Spec.preimage (ch'.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  have hw : f.y.left ≫ Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom) =
      Scheme.Spec.preimage (ch'.Y.hom ≫ X.obj.hom) := by
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
    have hy : Scheme.Spec.map f.y.left ≫ ch.Y.hom = ch'.Y.hom :=
      f.y.w.trans (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.obj.hom) hy)
  let a : ch.Y.left.unop →ₐ[𝓞 H] ch'.Y.left.unop :=
    { __ := f.y.left.unop.hom
      commutes' := fun b ↦ congrArg (fun k ↦ k.unop.hom b) hw }
  have hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L :=
    cd329_presentationMap_rename_ker_le a
      (fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val)
      (fun p : Fin (ch'.a.len + 1) × ch'.U ↦ p.2.val) φ (fun _ ↦ rfl)
  let ρ := cd329_substitution M φ hKL
  have hρ : G ≤ G'.comap ρ.toRingHom :=
    cd329_filtration_le M φ (memH _) (memH _) hKL f.levelLE
  refine ⟨Ideal.quotientMapₐ G' ρ hρ, ⟨ρ, hρ, LTCrystals.allDenoms_rename_le M φ,
    LTCrystals.envelopeMap_val M φ hKL, LTCrystals.envelopeMap_algebraMap M φ hKL, rfl⟩, ?_⟩
  rintro ψ ⟨ρ', hρ', hd, hv, _, hψ⟩
  have he : ρ' = ρ := by
    apply AlgHom.ext
    intro x
    exact Subtype.ext ((hv x).trans (LTCrystals.envelopeMap_val M φ hKL x).symm)
  subst ρ'
  exact hψ

end ChartMapHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. Induced `S`-algebra substitution map
`E(P^a, K^a)/G_r →ₐ[S] E(P'^{a'}, K'^{a'})/G_{r'}` sending each variable `X_{j,u}` to
`X_{θ(j), f*(u)}`. -/
def deformationChartRingHom {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    deformationChartRing M ch →ₐ[S] deformationChartRing M ch' :=
  (exists_deformationChartRingHom M f).exists.choose

/-- Paper: Complete III.4.2.4.1, p. 322. The affine scheme `T_{Y,U,a,r} = Spec(E(P^a, K^a)/G_r)`. -/
@[expose] def deformationChartScheme {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Scheme.{0} :=
  Scheme.Spec.obj (op (CommRingCat.of (deformationChartRing M ch)))

/-- Paper: Complete III.4.2.4.1, p. 322. Induced scheme morphism `T_{Y',U',a',r'} ⟶ T_{Y,U,a,r}`. -/
@[expose] def deformationChartSchemeMap {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    deformationChartScheme M ch' ⟶ deformationChartScheme M ch :=
  Scheme.Spec.map (CommRingCat.ofHom (deformationChartRingHom M f).toRingHom).op

section ChartArrowCongruence

-- Package the substitution with its source and target before comparing charts
-- over different bases. The existence witness is proof irrelevant.
private def arrowFromPresentation {ι κ : Type} (K : Ideal P[ι]) (L : Ideal P[κ])
    (r s : ℕ) (φ : ι → κ) (hK : MvPolynomial.C PowerSeries.X ∈ K)
    (hL : MvPolynomial.C PowerSeries.X ∈ L)
    (h : let G := hFactorialFiltration M K hK r
         let G' := hFactorialFiltration M L hL s
         ∃! ψ : (adamsEnvelope M K ⧸ G) →ₐ[S] (adamsEnvelope M L ⧸ G'),
           ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
             (hρ : G ≤ G'.comap ρ.toRingHom)
             (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
             (∀ x : adamsEnvelope M K,
               (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
             (∀ p : P[ι], ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
             ψ = Ideal.quotientMapₐ G' ρ hρ) : Arrow Scheme.{0} :=
  Arrow.mk (Scheme.Spec.map (@CommRingCat.ofHom
    (adamsEnvelope M K ⧸ hFactorialFiltration M K hK r)
    (adamsEnvelope M L ⧸ hFactorialFiltration M L hL s) _ _ h.exists.choose.toRingHom).op)

-- The three final arguments of arrowFromPresentation are all proofs.
private theorem arrowFromPresentation_congr
    {ι κ ι' κ' : Type} {K : Ideal P[ι]} {L : Ideal P[κ]} {r s : ℕ} {φ : ι → κ}
    {K' : Ideal P[ι']} {L' : Ideal P[κ']} {r' s' : ℕ} {φ' : ι' → κ'}
    (h : (⟨ι, κ, K, L, r, s, φ⟩ : Σ i j : Type, Ideal P[i] × Ideal P[j] × ℕ × ℕ × (i → j)) =
      ⟨ι', κ', K', L', r', s', φ'⟩)
    (hK hL hf hK' hL' hf') :
    arrowFromPresentation M K L r s φ hK hL hf =
      arrowFromPresentation M K' L' r' s' φ' hK' hL' hf' := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
  have ee := eq_of_heq e
  simp only [Prod.mk.injEq] at ee
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ee
  rfl

/-- The variable types, presentation kernels, factorial levels and variable substitution
determining a chart arrow, independent of the ambient smooth scheme. -/
@[expose] def chartArrowData {X : (smoothBSchemes H).FullSubcategory}
    {a b : DeformationChart X} (f : a ⟶ b) :
    Σ i j : Type, Ideal P[i] × Ideal P[j] × ℕ × ℕ × (i → j) :=
  ⟨Fin (b.a.len + 1) × b.U, Fin (a.a.len + 1) × a.U,
    deformationChartKer b, deformationChartKer a, b.r.val, a.r.val,
    fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)⟩

private theorem chartKer_mem {X : (smoothBSchemes H).FullSubcategory} (a : DeformationChart X) :
    MvPolynomial.C PowerSeries.X ∈ deformationChartKer a := by
  let : Algebra (𝓞 H) a.Y.left.unop :=
    (Scheme.Spec.preimage (a.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  exact presentationMap_ker_mem_h (H := H) (fun p : Fin (a.a.len + 1) × a.U ↦ p.2.val)

/-- Equal substitution data give equal bundled scheme arrows, even across base schemes. -/
theorem chartArrow_congr {X Y : (smoothBSchemes H).FullSubcategory}
    {a b : DeformationChart X} {a' b' : DeformationChart Y}
    (f : a ⟶ b) (f' : a' ⟶ b')
    (e : chartArrowData f = chartArrowData f') :
    Arrow.mk (deformationChartSchemeMap M f) = Arrow.mk (deformationChartSchemeMap M f') :=
  arrowFromPresentation_congr M e
    (chartKer_mem b) (chartKer_mem a) (exists_deformationChartRingHom M f)
    (chartKer_mem b') (chartKer_mem a') (exists_deformationChartRingHom M f')

end ChartArrowCongruence

section ChartSchemeFunctorHelpers

private theorem deformationChartSchemeMap_id {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) :
    deformationChartSchemeMap M (𝟙 ch) = 𝟙 (deformationChartScheme M ch) := by
  obtain ⟨ρ, hρ, hd, hval, _, hquot⟩ :=
    (exists_deformationChartRingHom M (𝟙 ch)).exists.choose_spec
  have hloc : IsLocalization.map _ _ hd =
      RingHom.id (Localization (allDenoms M (Fin (ch.a.len + 1) × ch.U))) := by
    apply IsLocalization.ringHom_ext (allDenoms M (Fin (ch.a.len + 1) × ch.U))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]
    have hφ : (fun p : Fin (ch.a.len + 1) × ch.U ↦
        ((𝟙 ch : ch ⟶ ch).θ.toOrderHom p.1,
          ⟨(𝟙 ch : ch ⟶ ch).y.left.unop.hom p.2.val,
            (𝟙 ch : ch ⟶ ch).genMap p.2.val p.2.property⟩)) = id := by
      funext i
      exact Prod.ext rfl (Subtype.ext rfl)
    rw [hφ]
    exact congrArg (algebraMap _ _) (MvPolynomial.rename_id_apply p)
  have hρid (x : adamsEnvelope M (deformationChartKer ch)) : ρ x = x :=
    Subtype.ext (by simpa only [hloc, RingHom.id_apply] using hval x)
  have hring : deformationChartRingHom M (𝟙 ch) =
      AlgHom.id S (deformationChartRing M ch) := by
    rw [deformationChartRingHom, hquot]
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (hρid y)
  rw [deformationChartSchemeMap, hring]
  exact CategoryTheory.Functor.map_id Scheme.Spec (op (CommRingCat.of (deformationChartRing M ch)))

private theorem deformationChartSchemeMap_comp {X : (smoothBSchemes H).FullSubcategory}
    {c₁ c₂ c₃ : DeformationChart X} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    deformationChartSchemeMap M (f ≫ g) =
      deformationChartSchemeMap M f ≫ deformationChartSchemeMap M g := by
  obtain ⟨ρf, hρf, hdf, hvf, _, hqf⟩ := (exists_deformationChartRingHom M f).exists.choose_spec
  obtain ⟨ρg, hρg, hdg, hvg, _, hqg⟩ := (exists_deformationChartRingHom M g).exists.choose_spec
  obtain ⟨ρfg, hρfg, hdfg, hvfg, _, hqfg⟩ :=
    (exists_deformationChartRingHom M (f ≫ g)).exists.choose_spec
  let ι (ch : DeformationChart X) := Fin (ch.a.len + 1) × ch.U
  let φ {c' c : DeformationChart X} (k : c' ⟶ c) : ι c → ι c' :=
    fun p ↦ (k.θ.toOrderHom p.1,
      ⟨k.y.left.unop.hom p.2.val, k.genMap p.2.val p.2.property⟩)
  let loc (ch : DeformationChart X) := Localization (allDenoms M (ι ch))
  let lf : loc c₂ →+* loc c₁ := IsLocalization.map (loc c₁) (MvPolynomial.rename (φ f)).toRingHom hdf
  let lg : loc c₃ →+* loc c₂ := IsLocalization.map (loc c₂) (MvPolynomial.rename (φ g)).toRingHom hdg
  let lfg : loc c₃ →+* loc c₁ :=
    IsLocalization.map (loc c₁) (MvPolynomial.rename (φ (f ≫ g))).toRingHom hdfg
  have hloc : lfg = lf.comp lg := by
    apply IsLocalization.ringHom_ext (allDenoms M (ι c₃))
    apply RingHom.ext
    intro p
    simp only [lfg, lf, lg, RingHom.comp_apply, IsLocalization.map_eq]
    have hφ : φ (f ≫ g) = φ f ∘ φ g := by
      funext q
      exact Prod.ext rfl (Subtype.ext rfl)
    have hrename : MvPolynomial.rename (φ (f ≫ g)) p =
        MvPolynomial.rename (φ f) (MvPolynomial.rename (φ g) p) := by
      rw [hφ, MvPolynomial.rename_rename]
    exact congrArg (algebraMap _ _) hrename
  have hρ (x : adamsEnvelope M (deformationChartKer c₃)) : ρfg x = ρf (ρg x) := by
    apply Subtype.ext
    exact (hvfg x).trans ((DFunLike.congr_fun hloc x.val).trans
      ((congrArg lf (hvg x).symm).trans (hvf (ρg x)).symm))
  have hring : deformationChartRingHom M (f ≫ g) =
      (deformationChartRingHom M f).comp (deformationChartRingHom M g) := by
    rw [show deformationChartRingHom M (f ≫ g) = _ from hqfg,
      show deformationChartRingHom M f = _ from hqf,
      show deformationChartRingHom M g = _ from hqg]
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (hρ y)
  rw [deformationChartSchemeMap, hring, deformationChartSchemeMap, deformationChartSchemeMap]
  exact CategoryTheory.Functor.map_comp Scheme.Spec
    (CommRingCat.ofHom (deformationChartRingHom M f).toRingHom).op
    (CommRingCat.ofHom (deformationChartRingHom M g).toRingHom).op

end ChartSchemeFunctorHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. An object of the deformation site `𝒮_G(X)`: a chart
`T_{Y,U,a,r}` together with an étale scheme `W → T_{Y,U,a,r}` over it. -/
structure DeformationSiteObj (X : (smoothBSchemes H).FullSubcategory) where
  chart : DeformationChart X
  etale : (deformationChartScheme M chart).Etale

/-- Paper: Complete III.4.2.4.1, p. 322. A morphism in `𝒮_G(X)`: an arrow of charts together with
a compatible morphism of étale schemes over it. -/
@[ext] structure DeformationSiteHom {X : (smoothBSchemes H).FullSubcategory}
    (o' o : DeformationSiteObj M X) where
  chartHom : o'.chart ⟶ o.chart
  schemeHom : o'.etale.left ⟶ o.etale.left
  comm : schemeHom ≫ o.etale.hom = o'.etale.hom ≫ deformationChartSchemeMap M chartHom

instance instCategoryDeformationSiteObj {X : (smoothBSchemes H).FullSubcategory} :
    Category.{0} (DeformationSiteObj M X) where
  Hom := DeformationSiteHom M
  id o := ⟨𝟙 o.chart, 𝟙 o.etale.left, by
    rw [Category.id_comp, deformationChartSchemeMap_id M o.chart]
    exact (Category.comp_id o.etale.hom).symm⟩
  comp f g := ⟨f.chartHom ≫ g.chartHom, f.schemeHom ≫ g.schemeHom, by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      deformationChartSchemeMap_comp M f.chartHom g.chartHom]⟩
  id_comp _ := DeformationSiteHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := DeformationSiteHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := DeformationSiteHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Paper: Complete III.4.2.4.1, p. 322. A sieve on an object `(chart, W)` of `𝒮_G(X)` contains
an étale covering at fixed index if it contains a jointly surjective family of étale maps
`W' → W` with identity chart arrow. -/
@[expose] def ContainsDeformationCover {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) (s : Sieve o) : Prop :=
  ∀ x : o.etale.left, ∃ (W' : (deformationChartScheme M o.chart).Etale)
    (f : DeformationSiteHom M ⟨o.chart, W'⟩ o),
    s f ∧ f.chartHom = 𝟙 o.chart ∧ AlgebraicGeometry.Etale f.schemeHom ∧
    x ∈ Set.range f.schemeHom.base

/-- Paper: Complete III.4.2.4.1, p. 322. The Grothendieck topology on `𝒮_G(X)` generated by
étale coverings at a fixed chart index. -/
@[expose] def deformationSiteTopology (X : (smoothBSchemes H).FullSubcategory) :
    GrothendieckTopology (DeformationSiteObj M X) :=
  sInf {J | ∀ (o : DeformationSiteObj M X) (s : Sieve o), ContainsDeformationCover M o s → s ∈ J o}

/-- Canonical `S = B⟦h⟧`-algebra structure ring homomorphism on `Γ(o.etale.left, ⊤)` for an
object `o` of `𝒮_G(X)`. -/
@[expose] def deformationObjAlgMap {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) : S →+* Γ(o.etale.left, ⊤) :=
  ((CommRingCat.ofHom (algebraMap S (deformationChartRing M o.chart))) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M o.chart))).inv ≫
    o.etale.hom.appTop).hom

section DeformationSheafHelpers

private theorem deformationObjAlgHom_comm {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : DeformationSiteHom M o' o) (s : S) :
    f.schemeHom.appTop.hom (deformationObjAlgMap M o s) = deformationObjAlgMap M o' s := by
  let R (ch : DeformationChart X) := CommRingCat.of (deformationChartRing M ch)
  let a (ch : DeformationChart X) : CommRingCat.of S ⟶ R ch :=
    CommRingCat.ofHom (algebraMap S (deformationChartRing M ch))
  let j : R o.chart ⟶ R o'.chart := CommRingCat.ofHom
    (deformationChartRingHom M f.chartHom).toRingHom
  let i (ch : DeformationChart X) := (Scheme.ΓSpecIso (R ch)).inv
  have ha : a o.chart ≫ j = a o'.chart :=
    CommRingCat.hom_ext (RingHom.ext (deformationChartRingHom M f.chartHom).commutes)
  have hi : i o.chart ≫ (deformationChartSchemeMap M f.chartHom).appTop = j ≫ i o'.chart :=
    (Scheme.ΓSpecIso_inv_naturality j).symm
  have hc : o.etale.hom.appTop ≫ f.schemeHom.appTop =
      (deformationChartSchemeMap M f.chartHom).appTop ≫ o'.etale.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun k ↦ k.appTop) f.comm
  have he : (a o.chart ≫ i o.chart ≫ o.etale.hom.appTop) ≫ f.schemeHom.appTop =
      a o'.chart ≫ i o'.chart ≫ o'.etale.hom.appTop := by
    let t := (deformationChartSchemeMap M f.chartHom).appTop
    calc
      _ = a o.chart ≫ i o.chart ≫ (o.etale.hom.appTop ≫ f.schemeHom.appTop) :=
        (Category.assoc _ _ _).trans (congrArg (a o.chart ≫ ·) (Category.assoc _ _ _))
      _ = a o.chart ≫ i o.chart ≫ t ≫ o'.etale.hom.appTop :=
        congrArg (fun k ↦ a o.chart ≫ i o.chart ≫ k) hc
      _ = a o.chart ≫ (i o.chart ≫ t) ≫ o'.etale.hom.appTop :=
        congrArg (a o.chart ≫ ·) (Category.assoc _ _ _).symm
      _ = a o.chart ≫ (j ≫ i o'.chart) ≫ o'.etale.hom.appTop :=
        congrArg (fun k ↦ a o.chart ≫ k ≫ o'.etale.hom.appTop) hi
      _ = (a o.chart ≫ j) ≫ i o'.chart ≫ o'.etale.hom.appTop :=
        (congrArg (a o.chart ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ i o'.chart ≫ o'.etale.hom.appTop) ha
  exact congrArg (fun k : CommRingCat.of S ⟶ Γ(o'.etale.left, ⊤) ↦ k.hom s) he

private def deformationObjAlgHom {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : DeformationSiteHom M o' o) :
    letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
    letI : Algebra S Γ(o'.etale.left, ⊤) := (deformationObjAlgMap M o').toAlgebra
    Γ(o.etale.left, ⊤) →ₐ[S] Γ(o'.etale.left, ⊤) :=
  letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
  letI : Algebra S Γ(o'.etale.left, ⊤) := (deformationObjAlgMap M o').toAlgebra
  { f.schemeHom.appTop.hom with commutes' := deformationObjAlgHom_comm M f }

private def deformationStructureObj {X : (smoothBSchemes H).FullSubcategory}
    (o : (DeformationSiteObj M X)ᵒᵖ) : ModuleCat.{1} (ULift.{1} S) :=
  letI : Algebra S Γ(o.unop.etale.left, ⊤) := (deformationObjAlgMap M o.unop).toAlgebra
  letI : Module S Γ(o.unop.etale.left, ⊤) := Algebra.toModule
  (moduleCatLift S).obj (ModuleCat.of S Γ(o.unop.etale.left, ⊤))

private def deformationStructureMap {X : (smoothBSchemes H).FullSubcategory}
    {o₁ o₂ : (DeformationSiteObj M X)ᵒᵖ} (f : o₁ ⟶ o₂) :
    deformationStructureObj M o₁ ⟶ deformationStructureObj M o₂ :=
  letI : Algebra S Γ(o₁.unop.etale.left, ⊤) := (deformationObjAlgMap M o₁.unop).toAlgebra
  letI : Algebra S Γ(o₂.unop.etale.left, ⊤) := (deformationObjAlgMap M o₂.unop).toAlgebra
  letI : Module S Γ(o₁.unop.etale.left, ⊤) := Algebra.toModule
  letI : Module S Γ(o₂.unop.etale.left, ⊤) := Algebra.toModule
  (moduleCatLift S).map
    (ModuleCat.ofHom (R := S) (X := ModuleCat.of S Γ(o₁.unop.etale.left, ⊤))
      (Y := ModuleCat.of S Γ(o₂.unop.etale.left, ⊤))
      (deformationObjAlgHom M f.unop).toLinearMap)

private theorem deformationStructurePresheaf_id {X : (smoothBSchemes H).FullSubcategory}
    (o : (DeformationSiteObj M X)ᵒᵖ) :
    deformationStructureMap M (𝟙 o) = 𝟙 (deformationStructureObj M o) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  apply ULift.ext
  exact ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := o.unop.etale.left)) x

private theorem deformationStructurePresheaf_comp {X : (smoothBSchemes H).FullSubcategory}
    {o₁ o₂ o₃ : (DeformationSiteObj M X)ᵒᵖ} (f : o₁ ⟶ o₂) (g : o₂ ⟶ o₃) :
    deformationStructureMap M (f ≫ g) =
      deformationStructureMap M f ≫ deformationStructureMap M g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  apply ULift.ext
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g.unop.schemeHom f.unop.schemeHom) x

end DeformationSheafHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. The structure presheaf `𝒪 : o ↦ Γ(W, 𝒪_W)` on `𝒮_G(X)`
valued in `ModuleCat.{1} (ULift S)`. -/
def deformationStructurePresheaf (X : (smoothBSchemes H).FullSubcategory) :
    (DeformationSiteObj M X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S) where
  obj := deformationStructureObj M
  map := deformationStructureMap M
  map_id := deformationStructurePresheaf_id M
  map_comp := deformationStructurePresheaf_comp M

section ChartDescent

variable {X : (smoothBSchemes H).FullSubcategory}

-- Pull back a fixed-chart arrow along any site arrow. The new object is
-- étale over the source chart via the first projection.
private theorem cd329_square {A T : DeformationSiteObj M X} (f : A ⟶ T)
    {W : (deformationChartScheme M T.chart).Etale}
    (g : DeformationSiteHom M ⟨T.chart, W⟩ T) (hi : g.chartHom = 𝟙 T.chart)
    (he : AlgebraicGeometry.Etale g.schemeHom) :
    ∃ (V : (deformationChartScheme M A.chart).Etale)
      (p : DeformationSiteHom M ⟨A.chart, V⟩ A)
      (q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩),
      p ≫ f = q ≫ g ∧ p.chartHom = 𝟙 A.chart ∧ AlgebraicGeometry.Etale p.schemeHom ∧
      IsPullback p.schemeHom q.schemeHom f.schemeHom g.schemeHom := by
  let u := pullback.fst f.schemeHom g.schemeHom
  let v := pullback.snd f.schemeHom g.schemeHom
  have hu : AlgebraicGeometry.Etale u :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.fst f.schemeHom g.schemeHom))
  let V : (deformationChartScheme M A.chart).Etale :=
    MorphismProperty.Over.mk ⊤ (u ≫ A.etale.hom) inferInstance
  have hg : g.schemeHom ≫ T.etale.hom = W.hom := by
    rw [g.comm, hi, deformationChartSchemeMap_id]
    exact Category.comp_id W.hom
  have huv : u ≫ f.schemeHom = v ≫ g.schemeHom := pullback.condition
  let p : DeformationSiteHom M ⟨A.chart, V⟩ A :=
    ⟨𝟙 A.chart, u, by
      rw [deformationChartSchemeMap_id]
      exact (Category.comp_id (u ≫ A.etale.hom)).symm⟩
  let q : DeformationSiteHom M ⟨A.chart, V⟩ ⟨T.chart, W⟩ :=
    ⟨f.chartHom, v, by
      change v ≫ W.hom = (u ≫ A.etale.hom) ≫ deformationChartSchemeMap M f.chartHom
      rw [← hg, ← Category.assoc, ← huv, Category.assoc, f.comm, Category.assoc]⟩
  refine ⟨V, p, q, DeformationSiteHom.ext ?_ huv, rfl, hu, IsPullback.of_hasPullback _ _⟩
  change 𝟙 A.chart ≫ f.chartHom = f.chartHom ≫ g.chartHom
  rw [hi, Category.id_comp, Category.comp_id]

private theorem cd329_pullbackCover {A T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) (f : A ⟶ T) :
    ContainsDeformationCover M A (s.pullback f) := by
  intro x
  obtain ⟨W, g, hg, hi, he, y, hy⟩ := hs (f.schemeHom.base x)
  obtain ⟨V, p, q, h, hp, ep, H⟩ := cd329_square M f g hi he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨V, p, ?_, hp, ep, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private def cd329_ambient (X : (smoothBSchemes H).FullSubcategory) :
    DeformationSiteObj M X ⥤ Scheme.{0} where
  obj T := T.etale.left
  map f := f.schemeHom
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem cd329_cover {T : DeformationSiteObj M X}
    {W : T.etale.left → (deformationChartScheme M T.chart).Etale}
    (f : ∀ i, DeformationSiteHom M ⟨T.chart, W i⟩ T)
    (he : ∀ i, AlgebraicGeometry.Etale (f i).schemeHom)
    (hc : ∀ i, i ∈ Set.range (f i).schemeHom.base) :
    Presieve.IsSheafFor (Scheme.Γ ⋙ forget CommRingCat)
      (Presieve.ofArrows (fun i ↦ (W i).left) (fun i ↦ (f i).schemeHom)) := by
  apply Stacks.Sites.isSheaf_fpqcTopology_globalSections.isSheafFor
  apply Scheme.fppfTopology_le_fpqcTopology
  apply Precoverage.generate_mem_toGrothendieck
  apply (Scheme.ofArrows_mem_precoverage_iff
    (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation)).2
  refine ⟨fun i ↦ ⟨i, hc i⟩, fun i ↦ ?_⟩
  have := he i
  exact ⟨inferInstance, inferInstance⟩

private theorem cd329_separated {T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) :
    Presieve.IsSeparatedFor ((cd329_ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  choose W f hf hi he hc using hs
  intro x a b ha hb
  apply (cd329_cover M f he hc).isSeparatedFor.ext (t₁ := a) (t₂ := b)
  rintro _ _ ⟨i⟩
  exact (ha (f i) (hf i)).trans (hb (f i) (hf i)).symm

private theorem cd329_restrictFromSquare (P : Scheme.{0}ᵒᵖ ⥤ Type)
    {A B D T Z : Scheme.{0}} {p : D ⟶ A} {q : D ⟶ B} {f : A ⟶ T} {g : B ⟶ T}
    (H : IsPullback p q f g) (a : Z ⟶ A) (b : Z ⟶ B) (hab : a ≫ f = b ≫ g)
    (x : P.obj (op A)) (y : P.obj (op B)) (hm : P.map p.op x = P.map q.op y) :
    P.map a.op x = P.map b.op y := by
  obtain ⟨l, ha, hb⟩ := H.exists_lift a b hab
  rw [← ha, ← hb, op_comp, op_comp, P.map_comp, P.map_comp,
    types_comp_apply, types_comp_apply, hm]

-- Glue over a point-indexed family. Separatedness on its pullbacks
-- ensures that the glued section agrees on every arrow of the sieve.
private theorem cd329_descent {T : DeformationSiteObj M X} (s : Sieve T)
    (hs : ContainsDeformationCover M T s) :
    Presieve.IsSheafFor ((cd329_ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  let P := Scheme.Γ.{0} ⋙ forget CommRingCat
  let Q := (cd329_ambient M X).op ⋙ P
  choose W f hf hi he hc using hs
  let R := Presieve.ofArrows (fun i ↦ (⟨T.chart, W i⟩ : DeformationSiteObj M X)) f
  have hR : R ≤ s.arrows := by rintro _ _ ⟨i⟩; exact hf i
  have hgen : (Sieve.generate R).arrows ≤ s.arrows := (Sieve.generate_le_iff R s).2 hR
  have hcov : ContainsDeformationCover M T (Sieve.generate R) :=
    fun i ↦ ⟨W i, f i, Sieve.le_generate R _ _ (.mk i), hi i, he i, hc i⟩
  refine Presieve.isSheafFor_subsieve_aux Q hgen ?_
    (fun _ k _ ↦ cd329_separated M _ (cd329_pullbackCover M _ hcov k))
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro x hx
  apply (Presieve.isSheafFor_arrows_iff _ _).mp (cd329_cover M f he hc) x
  intro i j Z a b hab
  obtain ⟨V, p, q, h, _, _, H⟩ := cd329_square M (f i) (f j) (hi j) (he j)
  exact cd329_restrictFromSquare P H a b hab (x i) (x j) (hx i j _ p q h)

end ChartDescent

/-- Paper: Complete III.4.2.4.1, p. 322. The structure presheaf on `𝒮_G(X)` is a sheaf for
`deformationSiteTopology`. -/
theorem deformationStructurePresheaf_isSheaf (X : (smoothBSchemes H).FullSubcategory) :
    Presheaf.IsSheaf (deformationSiteTopology M X) (deformationStructurePresheaf M X) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  let Q := (cd329_ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  have le : deformationSiteTopology M X ≤ Sheaf.finestTopologySingle Q := by
    apply sInf_le
    intro T s hs A f
    exact cd329_descent M _ (cd329_pullbackCover M s hs f)
  intro T s hs
  have h := le T hs T (𝟙 T)
  rw [Sieve.pullback_id] at h
  exact Presieve.isSheafFor_of_nat_equiv (P₁ := Q)
    (P₂ := deformationStructurePresheaf M X ⋙ forget _)
    (fun {_} ↦ Equiv.ulift.symm) (fun _ _ _ _ ↦ rfl) h

/-- Paper: Complete III.4.2.4.1, p. 322. The structure sheaf `𝒪` on `𝒮_G(X)`. -/
def deformationStructureSheaf (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  ⟨deformationStructurePresheaf M X, deformationStructurePresheaf_isSheaf M X⟩

section DeformationCohomology

attribute [local instance] HasDerivedCategory.standard

/-- Existence of an injective resolution of a sheaf of `S`-modules on `𝒮_G(X)`. -/
theorem exists_deformationSite_injectiveResolution (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    ∃ (I : CochainComplex (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) ℕ)
      (ι : (CochainComplex.single₀ _).obj ℱ ⟶ I), QuasiIso ι ∧ ∀ n, Injective (I.X n) := by
  let J := deformationSiteTopology M X
  let A := ModuleCat.{1} (ULift.{1} S)
  have : IsGrothendieckAbelian.{1, 1, 2} (Sheaf J A) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : EnoughInjectives (Sheaf J A) := IsGrothendieckAbelian.enoughInjectives.{1}
  let I := InjectiveResolution.of ℱ
  exact ⟨I.cocomplex, I.ι, I.quasiIso, I.injective⟩

private instance instDeformationGammaZero (X : (smoothBSchemes H).FullSubcategory) :
    (sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙
      lim).PreservesZeroMorphisms where
  map_zero ℱ 𝒢 := by
    apply limit.hom_ext
    intro o
    simp only [Functor.comp_map, lim_map, limMap_π, Limits.zero_comp]
    change limit.π _ o ≫ (0 : ℱ.obj.obj o ⟶ 𝒢.obj.obj o) = 0
    exact Limits.comp_zero

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Cochain complex computing derived global
sections `RΓ(𝒮_G(X), ℱ)` via an injective resolution on `𝒮_G(X)`. -/
def deformationSiteSheafComplex (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ :=
  let Γ := sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙ lim
  let I := (exists_deformationSite_injectiveResolution M X ℱ).choose
  ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Derived global sections
`RΓ(𝒮_G(X), 𝒪)` in `D(ULift S)`. -/
def deformationSiteCohomology (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  DerivedCategory.Q.obj (deformationSiteSheafComplex M X (deformationStructureSheaf M X))

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. For smooth `X / B`, the ringed
deformation site `𝒮_G(X)` computes `C_Ad(X)`: `RΓ(𝒮_G(X), 𝒪) ≃ C_Ad(X)`. -/
theorem deformationSite_comparison (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (deformationSiteCohomology M X ≅
      (moduleCatLift S).mapDerivedCategory.obj
        (etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M))) := by sorry

end DeformationCohomology

end DeformationSite

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

section LineWitness

local notation "B" => 𝓞 ℚ
local notation "S" => PowerSeries (𝓞 ℚ)

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)

-- A B-point gives a rational point on the first quotient that kills h.
private theorem cd342_point {R ι : Type} [CommRing R] [Algebra B R] (u : ι → R) (ε : R →ₐ[B] B) :
    let K := RingHom.ker (presentationMap ℚ u)
    let hh := presentationMap_ker_mem_h (H := ℚ) u
    let G := hFactorialFiltration M K hh 1
    ∃ q : (adamsEnvelope M K ⧸ G) →+* ℚ,
      q (Ideal.Quotient.mk _ (algebraMap S (adamsEnvelope M K) PowerSeries.X)) = 0 := by
  intro K hh G
  let P := MvPolynomial ι S
  let f : P →ₐ[B] B :=
    { __ := ε.toRingHom.comp (presentationMap ℚ u)
      commutes' b := by
        change ε (presentationMap ℚ u (MvPolynomial.C (PowerSeries.C b))) = _
        simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          PowerSeries.constantCoeff_C, ε.commutes] }
  have hf : K ^ 1 ≤ RingHom.ker f.toRingHom := by
    rw [pow_one]
    intro a ha
    exact (congrArg ε (RingHom.mem_ker.mp ha)).trans (map_zero ε)
  let f₀ := Ideal.Quotient.liftₐ (K ^ 1) f hf
  let t := Algebra.TensorProduct.lift ((Algebra.ofId B ℚ).comp f₀) (AlgHom.id B ℚ)
    fun _ _ ↦ Commute.all _ _
  let φ := evalOrderMap M K hh 1
  have hg : G ≤ RingHom.ker φ := Ideal.mul_le_right
  refine ⟨t.toRingHom.comp (Ideal.Quotient.lift G φ hg), ?_⟩
  have hx : φ (algebraMap P (adamsEnvelope M K) (MvPolynomial.C PowerSeries.X)) = 0 := by
    dsimp only [φ]
    rw [evalOrderMap_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show MvPolynomial.C PowerSeries.X ∈ K ^ 1 by rwa [pow_one]), map_zero]
  exact (congrArg t hx).trans (map_zero t)

private theorem cd342_nonzero {R ι : Type} [CommRing R] [Algebra B R] (u : ι → R) (ε : R →ₐ[B] B) :
    let K := RingHom.ker (presentationMap ℚ u)
    let hh := presentationMap_ker_mem_h (H := ℚ) u
    (1 : factorialCompletionHAdic M K hh) ≠ 0 := by
  intro K hh
  let D := hFactorialSystem M K hh
  let I := Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X}
  obtain ⟨q, hq⟩ := cd342_point M u ε
  let f : factorialCompletion M K hh →+* ℚ :=
    (q.comp (Ideal.Quotient.factor (hFactorialSystem_level M K hh 1).le)).comp
      ((Pi.evalRingHom (fun n ↦ adamsEnvelope M K ⧸ D.level n) 1).comp D.limit.subtype)
  have hf : I ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hq
  let z := (Ideal.Quotient.lift I f hf).comp (AdicCompletion.evalOneₐ I).toRingHom
  intro h
  exact one_ne_zero ((map_one z).symm.trans ((congrArg z h).trans (map_zero z)))

private theorem cd342_surj :
    Function.Surjective (presentationMap ℚ (fun _ : Unit ↦ (Polynomial.X : Polynomial B))) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n b =>
    refine ⟨MvPolynomial.C (PowerSeries.C b) * MvPolynomial.X () ^ n, ?_⟩
    simp only [presentationMap, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, PowerSeries.constantCoeff_C, MvPolynomial.eval₂Hom_X',
      Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

private theorem cd342_chart {X : (smoothBSchemes ℚ).FullSubcategory}
    (Y : X.obj.left.AffineEtale) (hy : IsIso Y.hom) (U : Finset Y.left.unop)
    (gen : letI : Algebra B Y.left.unop :=
        (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin B (U : Set Y.left.unop) = ⊤)
    (point : letI : Algebra B Y.left.unop :=
        (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Nonempty (Y.left.unop →ₐ[B] B)) :
    ∃ o : DeformationSiteObj M X, IsIso o.chart.Y.hom ∧ IsIso o.etale.hom ∧ Nonempty o.etale.left ∧
      ContainsDeformationCover M o ⊤ ∧ o.chart.a = ⦋0⦌ ∧ o.chart.r = 1 := by
  let : Algebra B Y.left.unop := (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  let ch : DeformationChart X := ⟨Y, U, gen, ⦋0⦌, 1⟩
  let Z := deformationChartScheme M ch
  let o : DeformationSiteObj M X := ⟨ch, MorphismProperty.Over.mk ⊤ (𝟙 Z) inferInstance⟩
  obtain ⟨q, _⟩ := cd342_point M (fun p : Fin 1 × U ↦ p.2.val) point.some
  have : Nontrivial (deformationChartRing M ch) := q.domain_nontrivial
  refine ⟨o, hy, inferInstanceAs (IsIso (𝟙 Z)),
    inferInstanceAs (Nonempty (Spec (CommRingCat.of (deformationChartRing M ch)))), ?_, rfl, rfl⟩
  intro x
  refine ⟨o.etale, 𝟙 o, trivial, rfl, inferInstanceAs (Etale (𝟙 Z)), x, ?_⟩
  change (𝟙 Z : Z ⟶ Z).base x = x
  rw [Scheme.Hom.id_base]
  rfl

private theorem cd342_line (R : (smoothBAlgebras ℚ).FullSubcategory)
    (x : R.obj) (hx : Algebra.adjoin B ({x} : Set R.obj) = ⊤) (ε : R.obj →ₐ[B] B) :
    ∃ (X : (smoothBSchemes ℚ).FullSubcategory) (o : DeformationSiteObj M X),
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      IsIso o.chart.Y.hom ∧ IsIso o.etale.hom ∧ Nonempty o.etale.left ∧
      ContainsDeformationCover M o ⊤ ∧ o.chart.a = ⦋0⦌ ∧ o.chart.r = 1 := by
  let f := CommRingCat.ofHom (algebraMap B R.obj)
  let X : (smoothBSchemes ℚ).FullSubcategory := ⟨Over.mk (Scheme.Spec.map f.op),
    (specBFunctor_obj ℚ (op R)) ▸ specBFunctor_smooth ℚ R⟩
  let Y : X.obj.left.AffineEtale :=
    @Scheme.AffineEtale.mk (Spec (CommRingCat.of R.obj)) (CommRingCat.of R.obj) (𝟙 _) inferInstance
  have he : Scheme.Spec.preimage (Y.hom ≫ X.obj.hom) = f.op := by
    apply Scheme.Spec.map_injective
    rw [Functor.map_preimage]
    exact Category.id_comp _
  have hp : letI : Algebra B R.obj := (algebraMap B R.obj).toAlgebra
      Algebra.adjoin B (({x} : Finset R.obj) : Set R.obj) = ⊤ ∧ Nonempty (R.obj →ₐ[B] B) := by
    rw [toAlgebra_algebraMap, Finset.coe_singleton]
    exact ⟨hx, ⟨ε⟩⟩
  have hgen : letI : Algebra B Y.left.unop := (Scheme.Spec.preimage
      (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
      Algebra.adjoin B (({x} : Finset Y.left.unop) : Set Y.left.unop) = ⊤ := by
    rw [he]
    exact hp.1
  obtain ⟨o, ho⟩ := cd342_chart M Y (inferInstanceAs (IsIso (𝟙 X.obj.left))) {x} hgen
    (by rw [he]; exact hp.2)
  exact ⟨X, o, (specBFunctor_obj ℚ (op R)).symm, ho⟩

end LineWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4 through §III.4.2.4.1:
over `F = H = ℚ` at any rational prime `p`, on the smooth affine line `X = Spec B[x]`, the
hypotheses of Theorem III.4.2.4.1 are jointly satisfied with `h` regular on `E`, `Ê`, `E^h`,
`(Ê)^h`, and `lim_r E^h / G_r E^h`. The nonzero double completion is derived `h`-complete,
the factorial tower has derived and ordinary limits in agreement, and the deformation site
`𝒮_G(X)` is inhabited by a chart object `(Y, {x}, [0], 1)`. -/
theorem completedDeformation_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (R : (smoothBAlgebras ℚ).FullSubcategory)
      (X : (smoothBSchemes ℚ).FullSubcategory)
      (u : Unit → R.obj) (o : DeformationSiteObj M X),
      let K := RingHom.ker (presentationMap ℚ u)
      let hh := presentationMap_ker_mem_h (H := ℚ) u
      let h := (PowerSeries.X : PowerSeries (𝓞 ℚ))
      let single (A : Type) [CommRing A] [Algebra (PowerSeries (𝓞 ℚ)) A] :=
        ((CochainComplex.single₀ (ModuleCat.{0} (PowerSeries (𝓞 ℚ)))).obj
          (ModuleCat.of _ A)).extend ComplexShape.embeddingUpNat
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      (1 : R.obj) ≠ 0 ∧
      Function.Surjective (presentationMap ℚ u) ∧
      IsSMulRegular (adamsEnvelope M K) h ∧
      IsSMulRegular (factorialCompletion M K hh) h ∧
      IsSMulRegular (adamsEnvelopeHAdic M K) h ∧
      IsSMulRegular (factorialCompletionHAdic M K hh) h ∧
      IsSMulRegular (hAdicThenFactorialCompletion M K hh) h ∧
      (1 : factorialCompletionHAdic M K hh) ≠ 0 ∧
      IsDerivedElemComplete h (single (factorialCompletionHAdic M K hh)) ∧
      SystemDerivedAgreement (PowerSeries (𝓞 ℚ)) (adamsEnvelope M K) (hFactorialSystem M K hh) ∧
      IsIso o.chart.Y.hom ∧ IsIso o.etale.hom ∧ Nonempty o.etale.left ∧
      ContainsDeformationCover M o ⊤ ∧
      o.chart.a = ⦋0⦌ ∧ o.chart.r = 1 := by
  obtain ⟨g, c, _, _, M, _⟩ := multiplicativeGroup_divisionSeries_witness p hp
  let P := Polynomial (𝓞 ℚ)
  have hs : Algebra.Smooth (𝓞 ℚ) P := ⟨inferInstance, inferInstance⟩
  let R : (smoothBAlgebras ℚ).FullSubcategory := ⟨CommAlgCat.of (𝓞 ℚ) P, hs⟩
  let x : R.obj := Polynomial.X
  let ε : R.obj →ₐ[𝓞 ℚ] 𝓞 ℚ := Polynomial.aeval 0
  let u : Unit → R.obj := fun _ ↦ x
  have hu : Function.Surjective (presentationMap ℚ u) := cd342_surj
  obtain ⟨X, o, hX, ho⟩ := cd342_line M R x Polynomial.adjoin_X ε
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h_isSMulRegular_completions M hs u hu
  exact ⟨g, c, M, R, X, u, o, hX, one_ne_zero, hu, h₁, h₂, h₃, h₄, h₅,
    cd342_nonzero M u ε, (completions_derived_agreement M hs u hu).2.2.1,
    system_derived _ _ _, ho⟩

end NonVacuityWitness


section DeformationSitePublicAPI

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "memH" => presentationMap_ker_mem_h (H := H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing `S`-algebra equivalence identifying
`deformationChartRing M ch` with the quotient of `adamsEnvelope M (deformationChartKer ch)` by
`hFactorialFiltration`. -/
def deformationChartRingEquiv {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    (adamsEnvelope M (deformationChartKer ch) ⧸
      hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val) ≃ₐ[S]
      deformationChartRing M ch :=
  AlgEquiv.refl

/-- Paper: Complete III.4.2.4.1, p. 322. The chart map is chosen as the quotient of
the substitution on the localized envelopes, via the canonical quotient identifications. -/
theorem deformationChartRingHom_def {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) ch'.Y.left.unop :=
      (Scheme.Spec.preimage (ch'.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    let φ : Fin (ch.a.len + 1) × ch.U → Fin (ch'.a.len + 1) × ch'.U :=
      fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)
    let K := deformationChartKer ch
    let L := deformationChartKer ch'
    let G := hFactorialFiltration M K (memH _) ch.r.val
    let G' := hFactorialFiltration M L (memH _) ch'.r.val
    have h : ∃ ψ : deformationChartRing M ch →ₐ[S] deformationChartRing M ch',
      ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
        (hρ : G ≤ G'.comap ρ.toRingHom)
        (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
        (∀ x : adamsEnvelope M K,
          (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
        (∀ p : MvPolynomial (Fin (ch.a.len + 1) × ch.U) S,
          ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
        ψ = (deformationChartRingEquiv M ch').toAlgHom.comp
          ((Ideal.quotientMapₐ G' ρ hρ).comp (deformationChartRingEquiv M ch).symm.toAlgHom) :=
      by exact (exists_deformationChartRingHom M f).exists
    deformationChartRingHom M f = h.choose := by rfl

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing isomorphism identifying the sections of
`deformationStructureSheaf M X` at `o` with `Γ(o.etale.left, ⊤)` lifted to `ModuleCat.{1}`. -/
def deformationStructureSheaf_obj_iso {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) :
    letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
    letI : Module S Γ(o.etale.left, ⊤) := Algebra.toModule
    (deformationStructureSheaf M X).obj.obj (op o) ≅
      (moduleCatLift S).obj (ModuleCat.of S Γ(o.etale.left, ⊤)) :=
  Iso.refl _

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing formula for the restriction maps of
`deformationStructureSheaf M X`. -/
theorem deformationStructureSheaf_map_apply {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : o' ⟶ o)
    (x : (deformationStructureSheaf M X).obj.obj (op o)) :
    ((deformationStructureSheaf_obj_iso M o').hom
      ((deformationStructureSheaf M X).obj.map f.op x)).down =
      f.schemeHom.appTop.hom ((deformationStructureSheaf_obj_iso M o).hom x).down := by
  rfl

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Characterizing specification of
`deformationSiteSheafComplex M X ℱ` via an injective resolution of `ℱ` on `𝒮_G(X)`. -/
theorem deformationSiteSheafComplex_spec (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    ∃ (I : CochainComplex (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) ℕ)
      (ι : (CochainComplex.single₀ _).obj ℱ ⟶ I),
      QuasiIso ι ∧ (∀ n, Injective (I.X n)) ∧
      Nonempty (deformationSiteSheafComplex M X ℱ ≅
        (((sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙
          lim).mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
            ComplexShape.embeddingUpNat) := by
  let h := exists_deformationSite_injectiveResolution M X ℱ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2, ⟨Iso.refl _⟩⟩

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Characterizing equality for
`deformationSiteCohomology`. -/
theorem deformationSiteCohomology_def (X : (smoothBSchemes H).FullSubcategory) :
    deformationSiteCohomology M X =
      DerivedCategory.Q.obj (deformationSiteSheafComplex M X (deformationStructureSheaf M X)) := by
  rfl

end DeformationSitePublicAPI

end Masullo.ADIII
