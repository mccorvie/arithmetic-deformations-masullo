module

public import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomBijectiveOfInjective
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon
import Masullo.PartIII.Chapter4.EtaleComparison.EtaleRealization_Imports

/-! Complete, Part III, Chapter 4, §III.4.4.3 ("The étale comparison and the work of Marks"),
pp. 339–342.

* `comparisonSchemes`: the smooth, quasi-compact and separated `B`-schemes to which
  Proposition III.4.4.3.1 and Theorem III.4.4.3.3 apply (p. 339).
* `adamsSchemeComplex`, `deformedDeRhamSmall`, `primeCompletion`, `localFactor`: the global
  complex `C_Ad(X)`, its derived `h`-adic completion `GΩ_X` on a small functorial model, the
  completion `LΛ_{𝔭_v}` at a finite place of `F`, and the local factor
  `K_w(X) = LΛ_{(w,h)} GΩ_X` of (III.4.4.3.1), p. 339.
* `twistedFibreLevel`: the twisted formal fibre `𝔛'_w = (X ×_{B,σ_v} D/(t))^∧_ϖ` of
  (III.4.4.3.1), level by level in `ϖ`.
* Two explicitly partial lemmas toward Proposition III.4.4.3.1 (completion at a finite place),
  (III.4.4.3.2), p. 339: the objectwise product decomposition `primeCompletion_product_objectwise`
  and the affine prismatic description `localFactor_prismatic_affine`. The proposition itself
  (functorial in `X`, with the semilinear prismatic action) is *not* stated: its target is
  recorded in a `TODO(later)` comment below.
* `prismLaurentRing`, `laurentAt`, `IsFixedFibre`, `LaurentFCrystal`: the Laurent coefficients
  `𝒜_Δ = (𝒪_Δ[1/ℐ])^∧_ϖ`, the functor `ℒ_{t_0}(M) = LΛ_ϖ(M[1/t_0])`, the derived Frobenius
  fixed points `M^{φ=1} = fib(φ - 1)` of (III.4.4.3.3), p. 340, and Laurent `F`-crystals with
  invertible Frobenius linearization.
* `DivisionTower`: the perfection `D_∞` of the base prism and the identification
  `D_∞/tD_∞ ≃ 𝒪_{K_∞}` of (III.4.4.3.9), p. 341, with the levels tied to `D_∞` through the
  Frobenius preimages and the twisted coefficient action.
* `towerLaurent`, `towerLaurentFixed`: the Laurent object `ℒ_t(K_w(X))` over `D` itself
  (III.4.4.3.5), (III.4.4.3.7).

Not stated (see the `TODO(later)` comments at the end of the file and `.agent/REPORT.md`):
Theorem III.4.4.3.2 (Marks's absolute comparison, (III.4.4.3.4)), Theorem III.4.4.3.3 in its
two realizations (III.4.4.3.7), (III.4.4.3.8), the second equivalence of (III.4.4.3.6) and the
`(φ, Γ_K)`-module description §III.4.4.3.4, (III.4.4.3.10), pp. 341–342, which recalls
[KR, Theorem (1.6)], [Mar, Theorems 5.16 and 5.20], [KV, Theorem A] and [Herr, Théorème 2.1].
They need the absolute `L`-prismatic site, the adic pro-étale site of a formal scheme, and
continuous group cochains with the weak topology of [KV, Definitions 3.2.1 and 3.2.6]. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze Masullo.ADII.Higher Pretriangulated
open scoped TensorProduct ChangeOfRings

-- The standard construction is given the lowest priority so that it never competes with
-- instances coming from Grothendieck abelianness on sheaf categories.
attribute [local instance 0] HasDerivedCategory.standard

/-! ### The local factor of the global complex (III.4.4.3.1) -/

section CompletionLift

open CochainComplex

variable {A : Type} [CommRing A]

local notation "F" => (moduleCatLift A)
local notation "L" => (Functor.mapHomologicalComplex (moduleCatLift A) (ComplexShape.up ℤ))

private theorem lift_scalar (K : CochainComplex (ModuleCat.{0} A) ℤ) (t : A) :
    (L).map (t • 𝟙 K) = ULift.up t • 𝟙 ((L).obj K) := by
  ext n x
  rfl

private theorem lift_scalar_pow (K : CochainComplex (ModuleCat.{0} A) ℤ) (t : A) (n : ℕ) :
    (L).map (t ^ n • 𝟙 K) = (ULift.up t) ^ n • 𝟙 ((L).obj K) := by
  rw [lift_scalar]
  rfl

private theorem map_cone_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {K : CochainComplex C ℤ} (s t x y : K ⟶ K)
    (w : s ≫ y = x ≫ t)
    (v : (G.mapHomologicalComplex (.up ℤ)).map s ≫ (G.mapHomologicalComplex (.up ℤ)).map y =
      (G.mapHomologicalComplex (.up ℤ)).map x ≫ (G.mapHomologicalComplex (.up ℤ)).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private def stageIso (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    derivedElemStage (ULift.up t) ((L).obj K) n ≅ (L).obj (derivedElemStage t K n) :=
  eqToIso (congrArg (fun f : (L).obj K ⟶ (L).obj K => mappingCone f)
    (lift_scalar_pow K t (n + 1)).symm) ≪≫
    (mappingCone.mapHomologicalComplexIso (t ^ (n + 1) • 𝟙 K) F).symm

private theorem cone_transport {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} {s t x y s' t' x' y' : K ⟶ K}
    (w : s ≫ y = x ≫ t) (w' : s' ≫ y' = x' ≫ t')
    (hs : s = s') (ht : t = t') (hx : x = x') (hy : y = y') :
    mappingCone.map s t x y w ≫ eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) ht) =
      eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) hs) ≫ mappingCone.map s' t' x' y' w' := by
  subst s' t' x' y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem stageIso_natural (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    derivedElemStep (ULift.up t) ((L).obj K) n ≫ (stageIso t K n).hom =
      (stageIso t K (n + 1)).hom ≫ (L).map (derivedElemStep t K n) := by
  rw [derivedElemStep_def, derivedElemStep_def]
  have w : (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
    simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1)]
  have v := congrArg (L).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  simp only [stageIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, derivedElemStage]
  rw [← Category.assoc, cone_transport _ v (lift_scalar_pow K t (n + 2)).symm
      (lift_scalar_pow K t (n + 1)).symm (lift_scalar K t).symm ((L).map_id K).symm,
      Category.assoc, map_cone_square F _ _ _ _ w v, Category.assoc]

private theorem lift_preserves_products :
    PreservesLimitsOfShape (Discrete ℕ) F := by
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
    (ModuleCat.uliftFunctor.{1, 0} A ⋙ ModuleCat.restrictScalars
      (ULift.ringEquiv (R := A)).toRingHom))

private def stageProductIso (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (∏ᶜ derivedElemStage (ULift.up t) ((L).obj K)) ≅ (L).obj (∏ᶜ derivedElemStage t K) := by
  letI := lift_preserves_products (A := A)
  exact (Pi.mapIso (stageIso t K)) ≪≫
    (PreservesProduct.iso L (derivedElemStage t K)).symm

private theorem stageProductIso_comp (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (stageProductIso t K).hom ≫ (L).map (Pi.π (derivedElemStage t K) n) =
      Pi.π (derivedElemStage (ULift.up t) ((L).obj K)) n ≫ (stageIso t K n).hom := by
  have := lift_preserves_products (A := A)
  simp only [stageProductIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← piComparison_comp_π L (derivedElemStage t K) n, ← PreservesProduct.iso_hom,
    Iso.inv_hom_id_assoc]
  exact Pi.mapIso_hom_π _ _

private theorem lift_milnor_square (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    derivedElemOneMinusShift (ULift.up t) ((L).obj K) ≫ (stageProductIso t K).hom =
      (stageProductIso t K).hom ≫ (L).map (derivedElemOneMinusShift t K) := by
  have := lift_preserves_products (A := A)
  apply (cancel_mono (PreservesProduct.iso L (derivedElemStage t K)).hom).mp
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, stageProductIso_comp]
  rw [← (L).map_comp, derivedElemOneMinusShift_π, (L).map_sub, (L).map_comp,
    Preadditive.comp_sub, stageProductIso_comp, ← Category.assoc,
    ← Category.assoc ((stageProductIso t K).hom), stageProductIso_comp,
    derivedElemOneMinusShift_π, Preadditive.sub_comp, Category.assoc, stageIso_natural]
  simp only [Category.assoc]

private def coneIso {C : Type*} [Category* C] [Abelian C]
    {K M : CochainComplex C ℤ} {f : K ⟶ K} {g : M ⟶ M}
    (e : K ≅ M) (w : f ≫ e.hom = e.hom ≫ g) : mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g e.hom e.hom w
  inv := mappingCone.map g f e.inv e.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, w, e.inv_hom_id_assoc])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [e.inv_hom_id, mappingCone.map_id]

/-- The countable Milnor completion commutes with lifting the coefficient universe. -/
private def lift_completion_iso (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (L).obj (derivedElemCompletion t K) ≅ derivedElemCompletion (ULift.up t) ((L).obj K) := by
  simp only [derivedElemCompletion, CochainComplex.mappingCocone]
  exact ((L).commShiftIso (-1 : ℤ)).app (mappingCone (derivedElemOneMinusShift t K)) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso (derivedElemOneMinusShift t K) F ≪≫
        (coneIso (stageProductIso t K) (lift_milnor_square t K)).symm)

private theorem completion_lower_bound (t : A)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) [K.IsStrictlyGE 0] :
    (derivedElemCompletion t K).IsStrictlyGE (-1) := by
  have ht (n : ℕ) : (derivedElemStage t K n).IsStrictlyGE (-1) :=
    isStrictlyGE_mappingCone ((t ^ (n + 1)) • 𝟙 K) 0 0 (-1)
  have hp : (∏ᶜ derivedElemStage t K).IsStrictlyGE (-1) := by
    rw [isStrictlyGE_iff]
    intro a ha
    have hz (n : ℕ) : Subsingleton ((derivedElemStage t K n).X a) :=
      ModuleCat.isZero_iff_subsingleton.mp ((derivedElemStage t K n).isZero_of_isStrictlyGE (-1) a ha)
    let e := PreservesProduct.iso (HomologicalComplex.eval _ _ a) (derivedElemStage t K) ≪≫
      ModuleCat.piIsoPi _
    exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (∀ n : ℕ, (derivedElemStage t K n).X a)))) e
  let f := derivedElemOneMinusShift t K
  have := isStrictlyGE_mappingCone f (-1) (-1) (-2)
  exact (mappingCone f).isStrictlyGE_shift (-2) (-1) (-1) (by decide)

/-- A lifted derived isomorphism with bounded-below target descends to the small category. -/
private theorem small_iso_of_lift (K J : DerivedCategory (ModuleCat.{0} A))
    (n : ℤ) [J.IsGE n]
    (e : (F).mapDerivedCategory.obj K ≅ (F).mapDerivedCategory.obj J) :
    Nonempty (K ≅ J) := by
  let U := ModuleCat.uliftFunctor.{1, 0} A ⋙ ModuleCat.restrictScalars
    (ULift.ringEquiv (R := A)).toRingHom
  have : (F).Full := inferInstanceAs U.Full
  have : (F).Faithful := inferInstanceAs U.Faithful
  have : (F).PreservesInjectiveObjects := inferInstanceAs U.PreservesInjectiveObjects
  obtain ⟨f, hf⟩ := ((F).mapDerivedCategory_map_bijective_of_isGE K J n).surjective e.hom
  have hfi : IsIso ((F).mapDerivedCategory.map f) := by rw [hf]; infer_instance
  have hi : IsIso f := by
    rw [DerivedCategory.isIso_iff]
    intro a
    have := ((F).isIso_mapDerivedCategory_map_iff f).mp hfi a
    exact isIso_of_fully_faithful F _
  exact ⟨asIso f⟩

end CompletionLift

section ShiftCompleteness

open CochainComplex

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Stacks.DerivedProducts.preservesLimitsOfShape_Q

universe u v
variable {A : Type u} [CommRing A]

private theorem complete_iff_shift_quasiIso (K : CochainComplex (ModuleCat.{v} A) ℤ) (b : A) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj K) b ↔ QuasiIso (oneSubSmulShift K b) := by
  rw [isDerivedCompleteAt_iff_isIso, ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let p := piComparison (DerivedCategory.Q (C := ModuleCat.{v} A)) (fun _ : ℕ ↦ K)
  have hc : DerivedCategory.Q.map (oneSubSmulShift K b) ≫ p =
      p ≫ oneSubSmulShift (DerivedCategory.Q.obj K) b := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp, oneSubSmulShift_π,
      Functor.map_sub, Functor.map_smul, Category.assoc, oneSubSmulShift_π,
      Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [← isIso_comp_left_iff p, ← hc, isIso_comp_right_iff]
end ShiftCompleteness

section LiftComplete

open CochainComplex

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Stacks.DerivedProducts.preservesLimitsOfShape_Q

variable {A : Type} [CommRing A]

local notation "F" => (moduleCatLift A)
local notation "L" => (Functor.mapHomologicalComplex (moduleCatLift A) (ComplexShape.up ℤ))

private theorem complete_of_lift (K : CochainComplex (ModuleCat.{0} A) ℤ) (b : A)
    (hK : IsDerivedCompleteAt (DerivedCategory.Q.obj ((L).obj K)) (ULift.up b)) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj K) b := by
  have := lift_preserves_products (A := A)
  let p := piComparison L (fun _ : ℕ ↦ K)
  have hsmul {J₁ J₂ : CochainComplex (ModuleCat.{0} A) ℤ} (f : J₁ ⟶ J₂) :
      (L).map (b • f) = ULift.up b • (L).map f := by
    ext n x
    rfl
  have hc : (L).map (oneSubSmulShift K b) ≫ p =
      p ≫ oneSubSmulShift ((L).obj K) (ULift.up b) := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp, oneSubSmulShift_π,
      Functor.map_sub, hsmul, Category.assoc, oneSubSmulShift_π,
      Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  have hq := (complete_iff_shift_quasiIso _ _).mp hK
  have hq' : QuasiIso ((L).map (oneSubSmulShift K b)) := by
    apply (quasiIso_iff_comp_right _ p).mp
    rw [hc]
    infer_instance
  have : (F).Full := inferInstanceAs (ModuleCat.uliftFunctor.{1, 0} A ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).toRingHom).Full
  have : (F).Faithful := inferInstanceAs (ModuleCat.uliftFunctor.{1, 0} A ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).toRingHom).Faithful
  exact (complete_iff_shift_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology (oneSubSmulShift K b) F).mp hq')

end LiftComplete

section CompletionTransport

open CochainComplex

universe u v
variable {A : Type u} [CommRing A]
variable {K L : CochainComplex (ModuleCat.{v} A) ℤ}

private theorem etale_cone_qi {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{v} A) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map φ₁ φ₂ a b comm) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap φ₁ φ₂ a b comm))
    (DerivedCategory.mappingCone_triangle_distinguished φ₁)
    (DerivedCategory.mappingCone_triangle_distinguished φ₂)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map b)))

private def etale_scalarConeMap (a : A) (f : K ⟶ L) :
    mappingCone (a • 𝟙 K) ⟶ mappingCone (a • 𝟙 L) :=
  mappingCone.map _ _ f f (by simp only [Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id])

private theorem etale_scalarConeMap_qi (a : A) (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (etale_scalarConeMap a f) := by
  exact etale_cone_qi _ _ f f _

/-- The finite scalar cone depends only on the derived object. -/
private theorem etale_scalarCone_iso (a : A)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (mappingCone (a • 𝟙 K)) ≅
      DerivedCategory.Q.obj (mappingCone (a • 𝟙 L))) := by
  obtain ⟨J, s, hs, f, hf⟩ := DerivedCategory.right_fac e.hom
  have hf' : IsIso (DerivedCategory.Q.map f) := by
    rw [show DerivedCategory.Q.map f = DerivedCategory.Q.map s ≫ e.hom by
      rw [hf, IsIso.hom_inv_id_assoc]]
    infer_instance
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mp hf'
  have : QuasiIso (etale_scalarConeMap a s) := etale_scalarConeMap_qi a s
  have : QuasiIso (etale_scalarConeMap a f) := etale_scalarConeMap_qi a f
  exact ⟨(asIso (DerivedCategory.Q.map (etale_scalarConeMap a s))).symm ≪≫
    asIso (DerivedCategory.Q.map (etale_scalarConeMap a f))⟩

private theorem etale_elemStep_naturality (a : A) (f : K ⟶ L) (m : ℕ) :
    derivedElemStep a K m ≫ etale_scalarConeMap (a ^ (m + 1)) f =
      etale_scalarConeMap (a ^ (m + 2)) f ≫ derivedElemStep a L m := by
  rw [derivedElemStep_def, derivedElemStep_def]
  dsimp only [etale_scalarConeMap, derivedElemStage]
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private def etale_elemMap (a : A) (f : K ⟶ L) (n : ℕ) :
    derivedElemStage a K n ⟶ derivedElemStage a L n :=
  etale_scalarConeMap (a ^ (n + 1)) f

private theorem etale_elemMap_qi (a : A) (f : K ⟶ L) (n : ℕ) [QuasiIso f] :
    QuasiIso (etale_elemMap a f n) := etale_scalarConeMap_qi _ _

private def etale_pairMap (a b : A) (f : K ⟶ L) (n : ℕ) :
    derivedPairStage a b K n ⟶ derivedPairStage a b L n :=
  etale_scalarConeMap (b ^ (n + 1)) (etale_elemMap a f n)

private theorem etale_pairStep_naturality (a b : A) (f : K ⟶ L) (m : ℕ) :
    derivedPairStep a b K m ≫ etale_pairMap a b f m =
      etale_pairMap a b f (m + 1) ≫ derivedPairStep a b L m := by
  rw [derivedPairStep_def, derivedPairStep_def]
  dsimp only [etale_pairMap, etale_scalarConeMap, derivedPairStage]
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [Linear.smul_comp, Linear.comp_smul]
  have h : derivedElemStep a K m ≫ etale_elemMap a f m =
      etale_elemMap a f (m + 1) ≫ derivedElemStep a L m :=
    etale_elemStep_naturality a f m
  simp only [h]

private theorem etale_milnor_qi
    {X Y : ℕ → CochainComplex (ModuleCat.{v} A) ℤ}
    (s : ∀ n, X (n + 1) ⟶ X n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (f : ∀ n, X n ⟶ Y n) (hf : ∀ n, QuasiIso (f n))
    (h : ∀ n, s n ≫ f n = f (n + 1) ≫ t n) :
    Nonempty (DerivedCategory.Q.obj (mappingCocone (Pi.lift fun n =>
      Pi.π X n - Pi.π X (n + 1) ≫ s n)) ≅
      DerivedCategory.Q.obj (mappingCocone (Pi.lift fun n =>
      Pi.π Y n - Pi.π Y (n + 1) ≫ t n))) := by
  let px : (∏ᶜ X) ⟶ ∏ᶜ X := Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ s n
  let py : (∏ᶜ Y) ⟶ ∏ᶜ Y := Pi.lift fun n => Pi.π Y n - Pi.π Y (n + 1) ≫ t n
  let p : (∏ᶜ X) ⟶ ∏ᶜ Y := Limits.Pi.map f
  have hp : QuasiIso p := by
    let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
      (A := ModuleCat.{v} A) (I := ℕ)
    let nt : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans fun j => f j.as
    exact MorphismProperty.limMap
      (W := HomologicalComplex.quasiIso (ModuleCat.{v} A) (ComplexShape.up ℤ))
      nt (fun j => hf j.as)
  have hc : px ≫ p = p ≫ py := by
    apply Pi.hom_ext
    intro n
    simp only [px, py, p, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc,
      Preadditive.comp_sub, Preadditive.sub_comp, Pi.lift_comp_π, Limits.Pi.map_π_assoc, h n]
  let g := mappingCone.map px py p p hc
  have hg : QuasiIso g := etale_cone_qi px py p p hc
  have hshift : QuasiIso (g⟦(-1 : ℤ)⟧') := inferInstance
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ (g⟦(-1 : ℤ)⟧')).mpr hshift
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Q.map (g⟦(-1 : ℤ)⟧')) hi⟩

private theorem etale_elem_qi (a : A) (f : K ⟶ L) [QuasiIso f] :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
      DerivedCategory.Q.obj (derivedElemCompletion a L)) := by
  have hop (J : CochainComplex (ModuleCat.{v} A) ℤ) :
      derivedElemOneMinusShift a J = Pi.lift (fun n =>
        Pi.π (derivedElemStage a J) n -
          Pi.π (derivedElemStage a J) (n + 1) ≫ derivedElemStep a J n) := by
    apply Pi.hom_ext
    intro n
    rw [derivedElemOneMinusShift_π, Pi.lift_comp_π]
  simp only [derivedElemCompletion, hop]
  exact etale_milnor_qi (derivedElemStep a K) (derivedElemStep a L)
    (etale_elemMap a f) (fun n => etale_elemMap_qi a f n) (etale_elemStep_naturality a f)

/-- Elementary completion is invariant under derived isomorphisms. -/
private theorem etale_elem_iso (a : A) (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
      DerivedCategory.Q.obj (derivedElemCompletion a L)) := by
  obtain ⟨J, s, hs, f, hf⟩ := DerivedCategory.right_fac e.hom
  have hf' : IsIso (DerivedCategory.Q.map f) := by
    rw [show DerivedCategory.Q.map f = DerivedCategory.Q.map s ≫ e.hom by
      rw [hf, IsIso.hom_inv_id_assoc]]
    infer_instance
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mp hf'
  obtain ⟨es⟩ := etale_elem_qi a s
  obtain ⟨ef⟩ := etale_elem_qi a f
  exact ⟨es.symm ≪≫ ef⟩

private theorem etale_pair_qi (a b : A) (f : K ⟶ L) [QuasiIso f] :
    Nonempty (DerivedCategory.Q.obj (derivedPairCompletion a b K) ≅
      DerivedCategory.Q.obj (derivedPairCompletion a b L)) := by
  have hop (J : CochainComplex (ModuleCat.{v} A) ℤ) :
      derivedPairOneMinusShift a b J = Pi.lift (fun n =>
        Pi.π (derivedPairStage a b J) n -
          Pi.π (derivedPairStage a b J) (n + 1) ≫ derivedPairStep a b J n) := by
    apply Pi.hom_ext
    intro n
    rw [derivedPairOneMinusShift_π, Pi.lift_comp_π]
  simp only [derivedPairCompletion, hop]
  refine etale_milnor_qi (derivedPairStep a b K) (derivedPairStep a b L)
    (etale_pairMap a b f) ?_ ?_
  · intro n
    let : QuasiIso (etale_elemMap a f n) := etale_elemMap_qi a f n
    exact etale_scalarConeMap_qi (b ^ (n + 1)) (etale_elemMap a f n)
  · exact etale_pairStep_naturality a b f

/-- The two-element completion is invariant under derived isomorphisms. -/
private theorem etale_pair_iso (a b : A) (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj (derivedPairCompletion a b K) ≅
      DerivedCategory.Q.obj (derivedPairCompletion a b L)) := by
  obtain ⟨J, s, hs, f, hf⟩ := DerivedCategory.right_fac e.hom
  have hf' : IsIso (DerivedCategory.Q.map f) := by
    rw [show DerivedCategory.Q.map f = DerivedCategory.Q.map s ≫ e.hom by
      rw [hf, IsIso.hom_inv_id_assoc]]
    infer_instance
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mp hf'
  obtain ⟨es⟩ := etale_pair_qi a b s
  obtain ⟨ef⟩ := etale_pair_qi a b f
  exact ⟨es.symm ≪≫ ef⟩

end CompletionTransport

-- The coefficient and disc quotient identifications follow the compatible CRT construction
-- of sweep 1667. The flatness criterion is the one used in HodgeTateFibre.
section primeCRT_CoefficientQuotient

open Function

variable {R : Type*} [CommRing R]

private theorem primeCRT_powerSeries_map_quotient_ker (a : R) :
    RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {a}))) =
      Ideal.span {PowerSeries.C a} := by
  classical
  ext f
  simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    have hd (i : ℕ) : a ∣ PowerSeries.coeff i f := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa only [PowerSeries.coeff_map, map_zero] using congrArg (PowerSeries.coeff i) hf
    choose b hb using hd
    refine ⟨PowerSeries.mk b, PowerSeries.ext (fun i ↦ ?_)⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hb i]
  · rintro ⟨q, rfl⟩
    rw [map_mul, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self a), map_zero, zero_mul]

private noncomputable def primeCRT_powerSeriesQuotient (a : R) :
    (PowerSeries R ⧸ Ideal.span {PowerSeries.C a}) ≃+* PowerSeries (R ⧸ Ideal.span {a}) :=
  (Ideal.quotEquivOfEq (primeCRT_powerSeries_map_quotient_ker a).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective))

private theorem primeCRT_powerSeriesQuotient_mk (a : R) (f : PowerSeries R) :
    primeCRT_powerSeriesQuotient a (Ideal.Quotient.mk _ f) =
      PowerSeries.map (Ideal.Quotient.mk _) f := by
  rw [primeCRT_powerSeriesQuotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

private noncomputable def primeCRT_powerSeriesPi {ι : Type*} (R : ι → Type*)
    [∀ i, CommRing (R i)] : PowerSeries (∀ i, R i) ≃+* ∀ i, PowerSeries (R i) :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ PowerSeries.map (Pi.evalRingHom R i)) (by
    constructor
    · intro f g h
      ext n i
      simpa only [RingHom.pi_apply, PowerSeries.coeff_map, Pi.evalRingHom_apply] using
        congrArg (fun u ↦ PowerSeries.coeff n (u i)) h
    · intro f
      refine ⟨PowerSeries.mk (fun n i ↦ PowerSeries.coeff n (f i)), ?_⟩
      funext i
      ext n
      rw [RingHom.pi_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rfl)

private theorem primeCRT_powerSeriesPi_apply {ι : Type*} (R : ι → Type*)
    [∀ i, CommRing (R i)] (f : PowerSeries (∀ i, R i)) (i : ι) :
    primeCRT_powerSeriesPi R f i = PowerSeries.map (Pi.evalRingHom R i) f := by
  rfl

end primeCRT_CoefficientQuotient

section primeCRT_PrimeQuotient

open Function

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 F))

local notation "OverV" => {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal}

private noncomputable def primeCRT_primesOver : OverV ≃ v.asIdeal.primesOver (𝓞 H) :=
  (Equiv.subtypeEquivRight fun w ↦ Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).trans
    (HeightOneSpectrum.equivPrimesOver _ v.ne_bot)

private theorem primeCRT_pi_prime_powers (n : ℕ) :
    Ideal.span {c.pi v ^ n} = ⨅ u : OverV, u.val.asIdeal ^ n := by
  classical
  let : Fintype OverV := Fintype.ofEquiv _ (primeCRT_primesOver (H := H) v).symm
  have hp : (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) =
      ∏ u : OverV, u.val.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot, ← Finset.prod_set_coe]
    symm
    apply Fintype.prod_equiv (primeCRT_primesOver v)
    intro u
    let := g.unramified u.val
    change u.val.asIdeal = u.val.asIdeal ^ u.val.asIdeal.ramificationIdx (𝓞 F)
    rw [Ideal.ramificationIdx_eq_one, pow_one]
  have hcop : Pairwise (IsCoprime on fun u : OverV ↦ u.val.asIdeal ^ n) := by
    intro u z hne
    have hne' : u.val.asIdeal ≠ z.val.asIdeal :=
      fun h ↦ hne (Subtype.ext (HeightOneSpectrum.ext h))
    let := u.val.isMaximal
    let := z.val.isMaximal
    exact (Ideal.isCoprime_of_isMaximal hne').pow
  rw [← Ideal.span_singleton_pow, c.generates, hp, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (fun _ _ _ _ h ↦ hcop h)]
  simp only [Finset.mem_univ, iInf_pos]

private noncomputable def primeCRT_coeff (n : ℕ) :
    (𝓞 H ⧸ Ideal.span {c.pi v ^ n}) ≃+*
      ∀ u : OverV, u.val.adicCompletionIntegers H ⧸
        (IsLocalRing.maximalIdeal (u.val.adicCompletionIntegers H)) ^ n := by
  classical
  let : Fintype OverV := Fintype.ofEquiv _ (primeCRT_primesOver (H := H) v).symm
  refine (Ideal.quotEquivOfEq (primeCRT_pi_prime_powers c v n)).trans
    ((Ideal.quotientInfRingEquivPiQuotient _ ?_).trans (RingEquiv.piCongrRight fun u ↦
      RingEquiv.ofBijective _ (u.val.quotientMap_maximalIdeal_pow_bijective (K := H) n)))
  intro u z hne
  have hne' : u.val.asIdeal ≠ z.val.asIdeal :=
    fun h ↦ hne (Subtype.ext (HeightOneSpectrum.ext h))
  let := u.val.isMaximal
  let := z.val.isMaximal
  exact (Ideal.isCoprime_of_isMaximal hne').pow

private theorem primeCRT_coeff_mk (n : ℕ) (b : 𝓞 H) (u : OverV) :
    primeCRT_coeff c v n (Ideal.Quotient.mk _ b) u =
      Ideal.Quotient.mk _ (algebraMap (𝓞 H) (u.val.adicCompletionIntegers H) b) := by
  simp only [primeCRT_coeff, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

private noncomputable def primeCRT_localCoeffQuotient (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal},
      LocalGround g v u.val) (hϖ : Irreducible ϖ)
    (n : ℕ) (u : OverV) :
    (PowerSeries (u.val.adicCompletionIntegers H) ⧸
      Ideal.span {localUniformizerSeries (sfam u) ϖ ^ n}) ≃+*
        PowerSeries (u.val.adicCompletionIntegers H ⧸
          IsLocalRing.maximalIdeal (u.val.adicCompletionIntegers H) ^ n) :=
  let a := (sfam u).intMap ϖ
  let e := Ideal.quotEquivOfEq (show Ideal.span {a ^ n} = _ from
    (Ideal.span_singleton_pow a n).symm.trans
      (congrArg (· ^ n) (localUniformizer_span_eq_maximalIdeal (sfam u) ϖ hϖ)))
  (Ideal.quotEquivOfEq (show Ideal.span {localUniformizerSeries (sfam u) ϖ ^ n} =
    Ideal.span {PowerSeries.C (a ^ n)} from
      congrArg (fun x ↦ Ideal.span {x}) (map_pow PowerSeries.C a n).symm)).trans
    ((primeCRT_powerSeriesQuotient (a ^ n)).trans
      (RingEquiv.ofBijective (PowerSeries.map e.toRingHom)
        ⟨PowerSeries.map_injective _ e.injective, PowerSeries.map_surjective _ e.surjective⟩))

private theorem primeCRT_localCoeffQuotient_mk (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal},
      LocalGround g v u.val) (hϖ : Irreducible ϖ)
    (n : ℕ) (u : OverV)
    (f : PowerSeries (u.val.adicCompletionIntegers H)) (i : ℕ) :
    PowerSeries.coeff i (primeCRT_localCoeffQuotient v ϖ sfam hϖ n u (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (u.val.adicCompletionIntegers H) ^ n)
        (PowerSeries.coeff i f) := by
  simp only [primeCRT_localCoeffQuotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    primeCRT_powerSeriesQuotient_mk, RingEquiv.ofBijective_apply, PowerSeries.coeff_map,
    RingEquiv.toRingHom_eq_coe]
  exact Ideal.quotEquivOfEq_mk _ _

private noncomputable def primeCRT_disc (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal},
      LocalGround g v u.val) (hϖ : Irreducible ϖ)
    (n : ℕ) :
    (PowerSeries (𝓞 H) ⧸ Ideal.span {PowerSeries.C (c.pi v) ^ n}) ≃+*
      ∀ u : OverV, PowerSeries (u.val.adicCompletionIntegers H) ⧸
        Ideal.span {localUniformizerSeries (sfam u) ϖ ^ n} :=
  (Ideal.quotEquivOfEq (show Ideal.span {PowerSeries.C (c.pi v) ^ n} =
    Ideal.span {PowerSeries.C (c.pi v ^ n)} from
      congrArg (fun x ↦ Ideal.span {x}) (map_pow PowerSeries.C (c.pi v) n).symm)).trans
    ((primeCRT_powerSeriesQuotient (c.pi v ^ n)).trans
      ((RingEquiv.ofBijective (PowerSeries.map (primeCRT_coeff c v n).toRingHom)
        ⟨PowerSeries.map_injective _ (primeCRT_coeff c v n).injective,
          PowerSeries.map_surjective _ (primeCRT_coeff c v n).surjective⟩).trans
        ((primeCRT_powerSeriesPi _).trans (RingEquiv.piCongrRight fun (u : OverV) ↦
          (primeCRT_localCoeffQuotient v ϖ sfam hϖ n u).symm))))

private theorem primeCRT_disc_mk (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal},
      LocalGround g v u.val) (hϖ : Irreducible ϖ)
    (n : ℕ) (f : PowerSeries (𝓞 H)) (u : OverV) :
    primeCRT_disc c v ϖ sfam hϖ n (Ideal.Quotient.mk _ f) u =
      Ideal.Quotient.mk (Ideal.span {localUniformizerSeries (sfam u) ϖ ^ n})
        (localDiscMap u.val f) := by
  apply (primeCRT_localCoeffQuotient v ϖ sfam hϖ n u).injective
  ext i
  rw [primeCRT_localCoeffQuotient_mk]
  simp only [primeCRT_disc, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    primeCRT_powerSeriesQuotient_mk, RingEquiv.piCongrRight_apply, RingEquiv.apply_symm_apply,
    primeCRT_powerSeriesPi_apply, RingEquiv.ofBijective_apply,
    localDiscMap, PowerSeries.coeff_map, Pi.evalRingHom_apply,
    RingEquiv.toRingHom_eq_coe]
  exact primeCRT_coeff_mk c v n (PowerSeries.coeff i f) u

private theorem local_span_eq (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : OverV, LocalGround g v u.val) (hϖ : Irreducible ϖ) (u : OverV) :
    Ideal.span {localDiscMap u.val (PowerSeries.C (c.pi v))} =
      Ideal.span {localUniformizerSeries (sfam u) ϖ} := by
  have h := congrArg (Ideal.map (PowerSeries.C (R := u.val.adicCompletionIntegers H)))
    (localUniformizer_span_eq_pi (c := c) (sfam u) ϖ hϖ)
  simpa only [Ideal.map_span, Set.image_singleton, localDiscMap, PowerSeries.map_C,
    localUniformizerSeries] using h

private def primeCRT (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : OverV, LocalGround g v u.val) (hϖ : Irreducible ϖ) :
    (PowerSeries (𝓞 H) ⧸ Ideal.span {PowerSeries.C (c.pi v)}) ≃+*
      ∀ u : OverV, PowerSeries (u.val.adicCompletionIntegers H) ⧸
        Ideal.span {localDiscMap u.val (PowerSeries.C (c.pi v))} :=
  (Ideal.quotEquivOfEq (by rw [pow_one])).trans
    ((primeCRT_disc c v ϖ sfam hϖ 1).trans (RingEquiv.piCongrRight fun u =>
      Ideal.quotEquivOfEq (by rw [pow_one, local_span_eq c v ϖ sfam hϖ u])))

private theorem primeCRT_mk (ϖ : v.adicCompletionIntegers F)
    (sfam : ∀ u : OverV, LocalGround g v u.val) (hϖ : Irreducible ϖ)
    (x : PowerSeries (𝓞 H)) (u : OverV) :
    primeCRT c v ϖ sfam hϖ (Ideal.Quotient.mk _ x) u =
      Ideal.Quotient.mk _ (localDiscMap u.val x) := by
  simp only [primeCRT, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingEquiv.piCongrRight_apply, primeCRT_disc_mk]

end primeCRT_PrimeQuotient

section PrimeDiscFlatness

open scoped Pointwise in
private theorem primeCRT_flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem primeCRT_powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := primeCRT_flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem primeCRT_localDiscFlat {H : Type} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) : (localDiscMap w).Flat :=
  primeCRT_powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

end PrimeDiscFlatness

section LocalFactor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Sdisc" => PowerSeries (𝓞 H)
local notation "Dw" => PowerSeries (w.adicCompletionIntegers H)
local notation "bch" => derivedBaseChangeFunctor

/-- Paper: Complete §III.4.4.3.1, p. 339. The smooth `B`-schemes `X` that are also
quasi-compact and separated over `B`, to which Proposition III.4.4.3.1 and Theorem III.4.4.3.3
apply. (`smoothBSchemes` records smoothness only: it contains, for instance, infinite disjoint
unions of points and the line with doubled origin.) -/
@[expose] def comparisonSchemes (H : Type) [Field H] [NumberField H] :
    ObjectProperty (smoothBSchemes H).FullSubcategory :=
  fun X ↦ QuasiCompact X.obj.hom ∧ IsSeparated X.obj.hom

/-- Paper: Complete §III.4.4.3.1, p. 339. The global complex `C_Ad(X)` of (III.4.2.4.3) for a
smooth, quasi-compact and separated `B`-scheme `X`, formed with the `h`-factorial filtration:
étale hypercohomology of the Adams complexes of the affine charts. The definition makes sense
for every smooth `X`; the comparison theorems below restrict to `comparisonSchemes`. -/
@[expose] def adamsSchemeComplex (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{0} Sdisc) :=
  etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)

/-- Paper: Complete §III.4.4.3.1, p. 339. The deformed de Rham object `GΩ_X` of a smooth
`B`-scheme, on the small functorial model of Theorem III.4.2.4.2: the derived `h`-adic
completion of `C_Ad(X)`, written over `S` itself rather than over `ULift S`. -/
@[expose] def deformedDeRhamSmall (C : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory) : DerivedCategory (ModuleCat.{0} Sdisc) :=
  (C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of Sdisc) ⋙ DerivedCategory.Q).obj (op X)

/-- Paper: Complete §III.4.4.3.1, p. 339. The small model computes `GΩ_X`.

This is the identification `C.underlying` of Theorem III.4.2.4.2 of the image of the model `C`
under `moduleCatLift` with `GΩ_X`, after exchanging the lift with the localization functor
`Q`; it changes only the universe of the underlying module category. -/
theorem deformedDeRhamSmall_comparison (C : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty ((moduleCatLift Sdisc).mapDerivedCategory.obj (deformedDeRhamSmall M C X) ≅
      deformedDeRham M X) :=
  ⟨((moduleCatLift Sdisc).mapDerivedCategoryFactors.app _).trans (C.underlying X)⟩

/-- Paper: Complete (III.4.4.3.2), p. 339. The derived completion `LΛ_{𝔭_v} K` at a finite
place `v` of `F`.

Deviation: `𝔭_v B` is principal, generated by the prime generator `c.pi v` of
Definition III.1.2.1.2; we complete at that element, which is the single Koszul tower used in
the proof of Proposition III.4.4.3.1. -/
@[expose] def primeCompletion (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 F))
    (K : DerivedCategory (ModuleCat.{0} Sdisc)) : DerivedCategory (ModuleCat.{0} Sdisc) :=
  DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.C (c.pi v))
    (DerivedCategory.Q.objPreimage K))

/-- Paper: Complete (III.4.4.3.1), p. 339. The local factor
`K_w(X) = LΛ_{(w,h)} GΩ_X` of the global complex at a place `w` of `H` over `v`. -/
@[expose] def localFactor (C : DeformedDeRhamAlgebraModel M) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{0} Dw) :=
  localCompletionAt (g := g) s ϖ (deformedDeRhamSmall M C X)

/-- Paper: Complete (III.4.4.3.1), p. 339. The coefficient homomorphism
`b ↦ σ_v(b) mod t` of the twisted fibre product, read modulo `ϖ^{n+1}`. -/
@[expose] def twistedLevelMap (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (n : ℕ) :
    𝓞 H →+* (Dw ⧸ (Ideal.span {M.localDivisionFactor v w 1} ⊔
      Ideal.span {localUniformizerSeries s ϖ ^ (n + 1)})) :=
  ((Ideal.Quotient.mk _).comp (localDiscMap w)).comp
    (PowerSeries.C.comp (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)

/-- Paper: Complete (III.4.4.3.1), p. 339. The twisted formal fibre
`𝔛'_w = (X ×_{B,σ_v} D/(t))^∧_ϖ`, recorded by the scheme at each `ϖ`-level: the fibre
product of `X` with `Spec(D/(t, ϖ^{n+1}))` over `Spec B` along `b ↦ σ_v(b) mod t`. -/
@[expose] def twistedFibreLevel (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (X : (smoothBSchemes H).FullSubcategory) (n : ℕ) : Scheme.{0} :=
  pullback X.obj.hom
    (Scheme.Spec.map (CommRingCat.ofHom (twistedLevelMap M s ϖ n)).op)

section AffineCompletionHelpers

open CochainComplex

private theorem etale_localCompletion_congr (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (K L : DerivedCategory (ModuleCat.{0} Sdisc)) (e : K ≅ L) :
    Nonempty (localCompletionAt (g := g) s ϖ K ≅ localCompletionAt (g := g) s ϖ L) := by
  let B := derivedBaseChangeFunctor (localDiscMap w)
  let ec := (DerivedCategory.Q.objObjPreimageIso (B.obj K)) ≪≫ B.mapIso e ≪≫
    (DerivedCategory.Q.objObjPreimageIso (B.obj L)).symm
  exact etale_pair_iso (localUniformizerSeries s ϖ) (PowerSeries.X : Dw) ec

/-- The small model is the h-completion of any nonnegative cochain representative
of the Adams scheme complex. -/
private theorem small_model_completion (C : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory)
    (K : CochainComplex (ModuleCat.{0} Sdisc) ℤ) [K.IsStrictlyGE 0]
    (e : adamsSchemeComplex M X ≅ DerivedCategory.Q.obj K) :
    Nonempty (deformedDeRhamSmall M C X ≅
      DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : Sdisc) K)) := by
  let U := moduleCatLift Sdisc
  let t : Sdisc := PowerSeries.X
  let J := deformationSiteSheafComplex M X (deformationStructureSheaf M X)
  let K' := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  obtain ⟨e₀⟩ := deformationSite_comparison M X
  rw [deformationSiteCohomology_def] at e₀
  have e₁ : DerivedCategory.Q.obj J ≅ DerivedCategory.Q.obj K' :=
    e₀ ≪≫ U.mapDerivedCategory.mapIso e ≪≫ U.mapDerivedCategoryFactors.app K
  obtain ⟨ec⟩ := etale_elem_iso (ULift.up t) e₁
  obtain ⟨ed⟩ := deformedDeRhamSmall_comparison M C X
  rw [deformedDeRham_def, deformedDeRhamComplex_def] at ed
  have hbound := completion_lower_bound t K
  exact small_iso_of_lift _ _ (-1 : ℤ)
    (ed ≪≫ ec ≪≫ DerivedCategory.Q.mapIso (lift_completion_iso t K).symm ≪≫
      (U.mapDerivedCategoryFactors.app (derivedElemCompletion t K)).symm)

end AffineCompletionHelpers

section PrimeCompletionHelpers

open PrimeCompletionAlgebra

local instance primeRealizationCountableProducts :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} Sdisc)) :=
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Paper: Complete Proposition III.4.4.3.1, p. 339. The finite derived reductions of the
Adams scheme complex are derived complete along `h`. The printed proof uses the
annihilator `h^r b_r` at factorial level `r`, then passes to the limits and global
sections defining the complex. -/
private theorem adamsScheme_primeReduction_complete
    (X : (comparisonSchemes H).FullSubcategory) (v : HeightOneSpectrum (𝓞 F))
    (K : CochainComplex (ModuleCat.{0} Sdisc) ℤ)
    (e : adamsSchemeComplex M X.obj ≅ DerivedCategory.Q.obj K) (n : ℕ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemStage (PowerSeries.C (c.pi v)) K n))
      (PowerSeries.X : Sdisc) := by
  let U := moduleCatLift Sdisc
  let P := deformationSiteSheafComplex M X.obj (deformationStructureSheaf M X.obj)
  let K' := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  obtain ⟨e₀⟩ := deformationSite_comparison M X.obj
  rw [deformationSiteCohomology_def] at e₀
  have e₁ : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K' :=
    e₀ ≪≫ U.mapDerivedCategory.mapIso e ≪≫ U.mapDerivedCategoryFactors.app K
  let a : Sdisc := PowerSeries.C (c.pi v)
  let b : Sdisc := PowerSeries.X
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} Sdisc))) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  have hc := deformationSite_primeReduction_complete M X.obj v n
  obtain ⟨e₂⟩ := etale_scalarCone_iso ((ULift.up a) ^ (n + 1)) e₁
  have e₃ : DerivedCategory.Q.obj (derivedElemStage (ULift.up a) P n) ≅
      DerivedCategory.Q.obj (derivedElemStage (ULift.up a) K' n) := e₂
  have h := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e₃ (ULift.up b)).mp hc
  have h' := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (DerivedCategory.Q.mapIso (stageIso a K n)) (ULift.up b)).mp h
  exact complete_of_lift (derivedElemStage a K n) b h'

private theorem primeCompletion_local_product (v : HeightOneSpectrum (𝓞 F))
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal}, LocalGround g v u.val)
    (K : DerivedCategory (ModuleCat.{0} Sdisc))
    (hK : IsDerivedCompleteAt K (PowerSeries.X : Sdisc)) :
    ∃ cn : Fan (fun u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal} ↦
      (ModuleCat.restrictScalars (localDiscMap u.val)).mapDerivedCategory.obj
        (localCompletionAt (g := g) (sfam u) ϖ K)),
      Nonempty (IsLimit cn) ∧ Nonempty (primeCompletion c v K ≅ cn.pt) := by
  classical
  let J := {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal}
  let : Fintype (v.asIdeal.primesOver (𝓞 H)) :=
    (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  let : Fintype J := Fintype.ofEquiv _ (primeCRT_primesOver (H := H) v).symm
  let : HasProductsOfShape J (DerivedCategory (ModuleCat.{0} Sdisc)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let K₀ := DerivedCategory.Q.objPreimage K
  let e₀ := DerivedCategory.Q.objObjPreimageIso K
  have hK₀ := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e₀
    (PowerSeries.X : Sdisc)).mpr hK
  let f (u : J) := localDiscMap u.val
  let a' (u : J) := localUniformizerSeries (sfam u) ϖ
  obtain ⟨L, hL, ⟨e⟩⟩ := PrimeCompletionAlgebra.completion_product f
    (PowerSeries.C (c.pi v)) PowerSeries.X a'
    (primeCRT c v ϖ sfam hϖ) (primeCRT_mk c v ϖ sfam hϖ)
    (fun u => primeCRT_localDiscFlat u.val)
    (local_span_eq c v ϖ sfam hϖ) K₀ hK₀
  let V (u : J) := (ModuleCat.restrictScalars (f u)).mapDerivedCategory.obj
    (localCompletionAt (g := g) (sfam u) ϖ K)
  have hfactor (u : J) : Nonempty (
      (ModuleCat.restrictScalars (f u)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (derivedPairCompletion (a' u) (f u PowerSeries.X) (L u))) ≅
        V u) := by
    let B := derivedBaseChangeFunctor (f u)
    obtain ⟨eL⟩ := hL u
    let e' := eL.symm ≪≫ B.mapIso e₀ ≪≫ (DerivedCategory.Q.objObjPreimageIso (B.obj K)).symm
    obtain ⟨ep⟩ := etale_pair_iso (a' u) (f u PowerSeries.X) e'
    have hx : f u PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
    rw [hx] at ep ⊢
    exact ⟨(ModuleCat.restrictScalars (f u)).mapDerivedCategory.mapIso ep⟩
  let E (u : J) := Classical.choice (hfactor u)
  exact ⟨Fan.mk (∏ᶜ V) (Pi.π V), ⟨productIsProduct V⟩, ⟨e ≪≫ Pi.mapIso E⟩⟩

end PrimeCompletionHelpers

/-- Paper: Complete (III.4.4.3.2), p. 339. **Partial, objectwise lemma** toward the proposition
on completion at a finite place; it is *not* the printed Proposition III.4.4.3.1. For a fixed
smooth, quasi-compact and separated `B`-scheme `X`, the distinction between `C_Ad(X)` and
`GΩ_X` disappears after completing at `𝔭_v`, and the result is the product of the local factors
over the places of `H` above `v`:

`LΛ_{𝔭_v} C_Ad(X) ≃ LΛ_{𝔭_v} GΩ_X ≃ ∏_{w|v} K_w(X)`.

The product is formed in `D(S)`, each factor being restricted along `S → D_w`.

Deviation: the printed proposition gives equivalences of functors on all such `X` (and hence the
semilinear prismatic action on the local factors). Here the isomorphisms are chosen for each `X`
separately, so naturality is not asserted: even on two isomorphic copies of `Spec B` one could
negate the comparison on one copy and keep every objectwise assertion. The functorial target is
recorded in the `TODO(later)` below. -/
theorem primeCompletion_product_objectwise (C : DeformedDeRhamAlgebraModel M)
    (X : (comparisonSchemes H).FullSubcategory) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (sfam : ∀ u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal},
      LocalGround g v u.val) :
    Nonempty (primeCompletion c v (adamsSchemeComplex M X.obj) ≅
        primeCompletion c v (deformedDeRhamSmall M C X.obj)) ∧
      ∃ cn : Fan (fun u : {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal} ↦
          (ModuleCat.restrictScalars (localDiscMap u.val)).mapDerivedCategory.obj
            (localFactor M C (sfam u) ϖ X.obj)),
        Nonempty (IsLimit cn) ∧
          Nonempty (primeCompletion c v (deformedDeRhamSmall M C X.obj) ≅ cn.pt) := by
  let Y := X.obj.obj.left
  let Yid : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
  let Γ := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{0} Sdisc) ⋙
    (evaluation _ _).obj (op Yid)
  obtain ⟨_, _, I, _, _, _, _, _, _, _, hI⟩ :=
    etaleHypercohomology_spec X.obj ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)
  let K : CochainComplex (ModuleCat.{0} Sdisc) ℤ :=
    ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat
  have hK : K.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat) 0)
  let eA : adamsSchemeComplex M X.obj ≅ DerivedCategory.Q.obj K := eqToIso hI
  obtain ⟨eG⟩ := small_model_completion M C _ K eA
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} Sdisc)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let a : Sdisc := PowerSeries.C (c.pi v)
  let b : Sdisc := PowerSeries.X
  have hc := PrimeCompletionAlgebra.elem_complete_of_stages a b K
    (adamsScheme_primeReduction_complete M X v K eA)
  obtain ⟨e⟩ := PrimeCompletionAlgebra.elem_after_elem_iso a b K hc
  obtain ⟨ea⟩ := etale_elem_iso a
    (DerivedCategory.Q.objObjPreimageIso (adamsSchemeComplex M X.obj) ≪≫ eA)
  obtain ⟨eg⟩ := etale_elem_iso a
    (DerivedCategory.Q.objObjPreimageIso (deformedDeRhamSmall M C X.obj) ≪≫ eG)
  refine ⟨⟨ea ≪≫ e ≪≫ eg.symm⟩, ?_⟩
  have hG := (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso eG b).mpr
    (PrimeCompletionAlgebra.elem_complete b K)
  exact primeCompletion_local_product (c := c) v ϖ hϖ sfam (deformedDeRhamSmall M C X.obj) hG

-- TODO(later): Proposition III.4.4.3.1, pp. 339–340, in its printed (functorial) form. With
-- `OverV := {u : HeightOneSpectrum (𝓞 H) // u.asIdeal.LiesOver v.asIdeal}` and
-- `Dw u := PowerSeries (u.val.adicCompletionIntegers H)`, the target is, for functors on
-- `(comparisonSchemes H).FullSubcategoryᵒᵖ`,
--   `A = LΛ_{𝔭_v} C_Ad`, `G = LΛ_{𝔭_v} GΩ` (the two prime-completed section functors),
--   `K u = K_u` (the local factors, valued in `D(Dw u)`), and
--   `Δ u =` derived sections of `𝒪_Δ` on the twisted relative site over `(Dw u, (t))` with its
--   sheaf Frobenius (obtained from the affine case by descent),
-- the conclusion
--   `Nonempty (A ≅ G) ∧
--      (∃ cn : Fan (fun u : OverV ↦ K u ⋙
--          (ModuleCat.restrictScalars (localDiscMap u.val)).mapDerivedCategory),
--        Nonempty (IsLimit cn) ∧ Nonempty (G ≅ cn.pt)) ∧
--      ∀ u : OverV, Nonempty (K u ⋙ (moduleCatLift (Dw u)).mapDerivedCategory ≅ Δ u)`,
-- with the Frobenius on `Δ u` transported through the last natural isomorphism. The functors
-- must be constructed (not quantified over freely, which would supply none of the maps).
-- Prerequisites: (i) an endofunctor `LΛ_t` of `D(S)` (only its action on objects and, for
-- cochain maps, `derivedElemCompletionMapF` exist); (ii) a functorial model of `C_Ad`
-- (`etaleHypercohomology` is defined on objects only, by a choice of injective resolution of
-- the étale sheaf); (iii) the relative sections functor on all `X ∈ comparisonSchemes`, by
-- descent over the twisted levels. Until these exist the proposition is not attributed to any
-- declaration.

/-- Paper: Complete (III.4.4.3.2), p. 339. **Partial, affine lemma** toward the comparison of
the local factors with the relative prismatic cohomology in Proposition III.4.4.3.1; it is *not*
the printed proposition. For a smooth affine chart `R` (the only objects it accepts: it cannot
be instantiated on `ℙ¹` over `B`), the prismatic description of the local factor

`K_w(R) ≃ RΓ((𝔛'_w/D)_{Δ_L}, 𝒪_Δ)`

is Theorem III.4.4.2.1 applied to the chart (for the prism `(D, (t))` with its actual
Frobenius `φ_w`). The isomorphism is chosen for each `R` and is not claimed natural or
Frobenius-compatible; the functorial statement on all `X ∈ comparisonSchemes` is the
`TODO(later)` above. -/
theorem localFactor_prismatic_affine (hw : w.asIdeal.LiesOver v.asIdeal)
    (C : DeformedDeRhamAlgebraModel M) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (P : IsLTypicalPrism (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}))
    (hP : P.deltaRing.frob = M.localFrobenius s) :
    Nonempty ((moduleCatLift Dw).mapDerivedCategory.obj
        (localFactor M C s ϖ ((smoothSpecB (H := H)).obj R).unop) ≅
      relativePrismCohomology (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
        (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}) P
        (twistedFormalFibre M v w s ϖ R.obj)) := by
  let K := (adamsComplexExtFunctor M).obj R.obj
  have hK : K.IsStrictlyGE 0 := by
    simp only [K, adamsComplexExtFunctor, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
    infer_instance
  obtain ⟨e⟩ := adamsComplex_etaleHypercohomology_affine M R
  have e' : adamsSchemeComplex M ((smoothSpecB (H := H)).obj R).unop ≅
      DerivedCategory.Q.obj K := by
    rw [smoothSpecB_obj_eq, unop_op, smoothAffineBScheme_def]
    exact e
  obtain ⟨e₀⟩ := small_model_completion M C _ K e'
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := relativeSite_comparison M hw s ϖ hϖ R P hP
  obtain ⟨e₃⟩ := etale_localCompletion_congr s ϖ _ _ e₀
  exact ⟨(moduleCatLift Dw).mapDerivedCategory.mapIso (e₃ ≪≫ e₁.symm) ≪≫ e₂⟩

end LocalFactor

/-! ### Laurent coefficients (III.4.4.3.3) -/

section Laurent

local notation "bch" => derivedBaseChangeFunctor

/-- Paper: Complete (III.4.4.3.3), p. 340; [Mar, Definition 5.9]. The Laurent coefficients
`𝒜_Δ = (𝒪_Δ[1/ℐ])^∧_ϖ` of a bounded `L`-typical prism `(A, I)`: invert a generator of the
prism ideal, then complete `ϖ`-adically. -/
@[expose] def prismLaurentRing {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A : Type}
    [CommRing A] {ι : VL →+* A} {I : Ideal A} (P : IsLTypicalPrism VL ϖ Q A ι I) : Type :=
  letI := P.principal
  AdicCompletion (Ideal.span {(algebraMap A
      (Localization.Away (Submodule.IsPrincipal.generator I)) (ι ϖ))})
    (Localization.Away (Submodule.IsPrincipal.generator I))

instance instCommRingPrismLaurentRing {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A : Type}
    [CommRing A] {ι : VL →+* A} {I : Ideal A} (P : IsLTypicalPrism VL ϖ Q A ι I) :
    CommRing (prismLaurentRing P) :=
  letI := P.principal
  inferInstanceAs (CommRing (AdicCompletion (Ideal.span {(algebraMap A
      (Localization.Away (Submodule.IsPrincipal.generator I)) (ι ϖ))})
    (Localization.Away (Submodule.IsPrincipal.generator I))))

instance instAlgebraPrismLaurentRing {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A : Type}
    [CommRing A] {ι : VL →+* A} {I : Ideal A} (P : IsLTypicalPrism VL ϖ Q A ι I) :
    Algebra A (prismLaurentRing P) :=
  letI := P.principal
  inferInstanceAs (Algebra A (AdicCompletion (Ideal.span {(algebraMap A
      (Localization.Away (Submodule.IsPrincipal.generator I)) (ι ϖ))})
    (Localization.Away (Submodule.IsPrincipal.generator I))))

/-- Paper: Complete (III.4.4.3.3), p. 340. The structural map `A → 𝒜_Δ(A, I)`. -/
@[expose] def toPrismLaurentRing {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A : Type}
    [CommRing A] {ι : VL →+* A} {I : Ideal A} (P : IsLTypicalPrism VL ϖ Q A ι I) :
    A →+* prismLaurentRing P :=
  algebraMap A (prismLaurentRing P)

/-- Paper: Complete (III.4.4.3.3), p. 340; [Mar, Definition 5.9]. A Laurent `F`-crystal on a
single bounded `L`-typical prism: a finite projective `𝒜_Δ`-module with an isomorphism from
its Frobenius pullback. By [Mar, Lemma 5.10] a Laurent `F`-crystal on a site is a compatible
system of these on the individual prisms (with pullback isomorphisms respecting composition and
Frobenius); only the data on one prism is recorded here.

Deviation: the Frobenius of `𝒜_Δ` is recorded as data lifting `φ` along `A → 𝒜_Δ`. The
isomorphism from the Frobenius pullback is recorded by the `φ`-semilinear map together with its
`𝒜_Δ`-linearization `φ^* M → M` (the map out of the extension of scalars along `φ`, sending
the image `1 ⊗ x` of `x` under the unit of the extension–restriction adjunction to `ψ x`), which is required to be an isomorphism: finiteness alone would not suffice
(on `k × k` the endomorphism `(a, b) ↦ (a, a)` has a spanning semilinear map with a linearization
that is not invertible). -/
structure LaurentFCrystal {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A : Type}
    [CommRing A] {ι : VL →+* A} {I : Ideal A} (P : IsLTypicalPrism VL ϖ Q A ι I) where
  /-- The Frobenius of the Laurent coefficients, lifting `φ` of the prism. -/
  frob : prismLaurentRing P →+* prismLaurentRing P
  frob_lift (a : A) : frob (toPrismLaurentRing P a) =
    toPrismLaurentRing P (P.deltaRing.frob a)
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleStructure : Module (prismLaurentRing P) carrier]
  [finite : Module.Finite (prismLaurentRing P) carrier]
  [projective : Module.Projective (prismLaurentRing P) carrier]
  /-- The `φ`-semilinear map underlying the isomorphism from the Frobenius pullback. -/
  semilinear : carrier →ₛₗ[frob] carrier
  /-- Its linearization `φ^* M → M` on the Frobenius pullback. -/
  linearization : (ModuleCat.extendScalars frob).obj
      (ModuleCat.of (prismLaurentRing P) carrier) ⟶ ModuleCat.of (prismLaurentRing P) carrier
  linearization_unit (x : carrier) :
    ((ModuleCat.restrictScalars frob).map linearization).hom
      (((ModuleCat.extendRestrictScalarsAdj frob).unit.app
        (ModuleCat.of (prismLaurentRing P) carrier)).hom x) = semilinear x
  /-- The linearization is invertible. -/
  linearization_isIso : IsIso linearization

attribute [instance] LaurentFCrystal.addCommGroup LaurentFCrystal.moduleStructure
  LaurentFCrystal.finite LaurentFCrystal.projective

/-- Paper: Complete (III.4.4.3.5), p. 340. The Laurent functor
`ℒ_{t_0}(M) = LΛ_ϖ(M[1/t_0])`: invert `t_0` first, then complete `ϖ`-adically, the underlying
complex being written over the original ring. -/
@[expose] def laurentAt {A : Type} [CommRing A] (π t : A)
    (K : DerivedCategory (ModuleCat.{0} A)) : DerivedCategory (ModuleCat.{0} A) :=
  let f := algebraMap A (Localization.Away t)
  DerivedCategory.Q.obj (derivedElemCompletion π (DerivedCategory.Q.objPreimage
    ((ModuleCat.restrictScalars f).mapDerivedCategory.obj ((bch f).obj K))))

/-- Paper: Complete (III.4.4.3.3), p. 340. The derived Frobenius fixed points
`M^{φ=1} = fib(φ - 1 : M → M)`, with the printed sign. The endomorphism `ψ` is an input: it
must be the Frobenius transported from the relative structure sheaf, never an existentially
chosen operator. -/
@[expose] def IsFixedFibre {A : Type} [CommRing A]
    (E J : DerivedCategory (ModuleCat.{0} A)) (ψ : J ⟶ J) : Prop :=
  ∃ (ι : E ⟶ J) (δ : J ⟶ E⟦(1 : ℤ)⟧), Triangle.mk ι (ψ - 𝟙 J) δ ∈ distTriang _

end Laurent

/-! ### The division tower and the Laurent object (III.4.4.3.5)–(III.4.4.3.9) -/

section Tower

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Sdisc" => PowerSeries (𝓞 H)
local notation "Vw" => w.adicCompletionIntegers H
local notation "Dw" => PowerSeries (w.adicCompletionIntegers H)
local notation "VL" => v.adicCompletionIntegers F
local notation "bch" => derivedBaseChangeFunctor

/-- Paper: Complete (III.4.4.3.9), p. 341; [Mar, Definition 3.13 and Proposition 3.14]. The
perfection `D_∞` of the base prism `(D, (t))` together with the identification

`D_∞/tD_∞ = (colim_a D/(d_{v,a+1}))^∧_ϖ ≃ 𝒪_{K_∞}`, `K_∞ = (⋃_{a≥1} H_w(t_a))^∧`.

In the `a`-th copy of `D` the element `t` of the first copy is `φ^a(t) = d_{v,a+1}`, and the
isomorphisms of the levels to the rings of integers are the maps `ι_{a+1}` of
Theorem III.4.4.2.1 (acting on `V` by `σ_v^{-(a+1)}` and sending `h` to the division point
`t_{a+1}`), compatible on transition because `ι_{a+2} φ = ι_{a+1}`.

Deviation: the completed colimit `D_∞ = (colim_φ D)^∧_{(ϖ,t)}` is recorded by its
characterizing properties rather than by a construction: `D_∞` is `(ϖ, t)`-adically complete,
the images `φ^{-a}(inc D)` are `(ϖ, t)`-adically dense (as in the proof of
Theorem III.4.4.3.3, p. 341, where the direct limit is completed for `(ϖ, t)`; only the quotient
by `t` carries the `ϖ`-completion displayed in (III.4.4.3.9)) and `D ⊂ D_∞` is `ϖ`-saturated
(the transition maps of the direct system are injective modulo every power of `ϖ`). The maps `level a` out of
`D/(d_{v,a+1})` are tied to `D_∞` through `quotEquiv` and the Frobenius preimages
(`level_quot`), to the twisted coefficient action (`level_coeff`), are injective and reflect the
`ϖ`-adic topology, and their images are `ϖ`-adically dense in `𝒪_{K_∞}`, which is
`ϖ`-adically complete. -/
structure DivisionTower (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) where
  /-- The perfection `D_∞` of the base prism. -/
  Dinf : Type
  [commRingDinf : CommRing Dinf]
  inc : PowerSeries (w.adicCompletionIntegers H) →+* Dinf
  frob : Dinf ≃+* Dinf
  frob_inc (z : PowerSeries (w.adicCompletionIntegers H)) :
    frob (inc z) = inc (M.localFrobenius s z)
  /-- `D_∞` is `(ϖ, t)`-adically complete. -/
  completeDinf : IsAdicComplete
    (Ideal.span {inc (localUniformizerSeries s ϖ), inc (M.localDivisionFactor v w 1)}) Dinf
  /-- The Frobenius preimages of `D` are `(ϖ, t)`-adically dense in `D_∞`. -/
  dense (x : Dinf) (m : ℕ) :
    ∃ (a : ℕ) (z : PowerSeries (w.adicCompletionIntegers H)),
      x - (frob.symm ^ a) (inc z) ∈
        Ideal.span {inc (localUniformizerSeries s ϖ), inc (M.localDivisionFactor v w 1)} ^ (m + 1)
  /-- `D` is `ϖ`-saturated in `D_∞`: the transition maps are injective modulo `ϖ^m`. -/
  inc_saturated (z : PowerSeries (w.adicCompletionIntegers H)) (m : ℕ) :
    inc z ∈ Ideal.span {inc (localUniformizerSeries s ϖ)} ^ m →
      z ∈ Ideal.span {localUniformizerSeries s ϖ} ^ m
  /-- `(D_∞, (t))` is a perfect bounded `L`-typical prism. -/
  prism : IsLTypicalPrism (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dinf
    (inc.comp (localCoeff s)) (Ideal.span {inc (M.localDivisionFactor v w 1)})
  prism_frob : prism.deltaRing.frob = frob.toRingHom
  prism_perfect : prism.IsPerfect
  /-- The coefficient ring `𝒪_L`, fixed by the Frobenius. -/
  coeff : v.adicCompletionIntegers F →+* Dinf
  coeff_eq : coeff = inc.comp (PowerSeries.C.comp s.intMap)
  coeff_fixed (a : v.adicCompletionIntegers F) : frob (coeff a) = coeff a
  /-- `𝒪_{K_∞}`, the integers of the completed division tower. -/
  OKinf : Type
  [commRingOK : CommRing OKinf]
  [algebraVOK : Algebra (w.adicCompletionIntegers H) OKinf]
  [algebraBOK : Algebra (𝓞 H) OKinf]
  [towerOK : IsScalarTower (𝓞 H) (w.adicCompletionIntegers H) OKinf]
  /-- `D_∞/tD_∞ ≃ 𝒪_{K_∞}`. -/
  quotEquiv : (Dinf ⧸ Ideal.span {inc (M.localDivisionFactor v w 1)}) ≃+* OKinf
  /-- The level `D/(d_{v,a+1}) ≃ 𝒪_{H_w(t_{a+1})}` of the tower, given by `ι_{a+1}`. -/
  level (a : ℕ) :
    (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w (a + 1)}) →+* OKinf
  level_injective (a : ℕ) : Function.Injective (level a)
  level_frob (a : ℕ) (z : PowerSeries (w.adicCompletionIntegers H)) :
    level (a + 1) (Ideal.Quotient.mk _ (M.localFrobenius s z)) =
      level a (Ideal.Quotient.mk _ z)
  /-- The level `a` is `D/(d_{v,a+1}) = φ^a(D/t) → D_∞/t` through `φ^{-a}`, followed by
  `quotEquiv`. -/
  level_quot (a : ℕ) (z : PowerSeries (w.adicCompletionIntegers H)) :
    level a (Ideal.Quotient.mk _ z) =
      quotEquiv (Ideal.Quotient.mk _ ((frob.symm ^ a) (inc z)))
  /-- The level `a` acts on the coefficients `V` by `σ_v^{-(a+1)}` (the map `ι_{a+1}`); only
  `ι_1` directly cancels the single twist of (III.4.4.3.1). -/
  level_coeff (a : ℕ) (b : w.adicCompletionIntegers H) :
    level a (Ideal.Quotient.mk _ (PowerSeries.C b)) =
      algebraMap _ OKinf ((s.tauInt.symm ^ (a + 1)) b)
  /-- The levels reflect the `ϖ`-adic topology of `𝒪_{K_∞}`. -/
  level_reflects (a : ℕ)
      (y : PowerSeries (w.adicCompletionIntegers H) ⧸
        Ideal.span {M.localDivisionFactor v w (a + 1)}) (m : ℕ) :
    level a y ∈ Ideal.span {algebraMap (w.adicCompletionIntegers H) OKinf (s.intMap ϖ)} ^ m →
      y ∈ Ideal.span {Ideal.Quotient.mk _ (localUniformizerSeries s ϖ)} ^ m
  approx (x : OKinf) (m : ℕ) :
    ∃ (a : ℕ) (y : PowerSeries (w.adicCompletionIntegers H)),
      x - level a (Ideal.Quotient.mk _ y) ∈
        Ideal.span {((algebraMap (w.adicCompletionIntegers H) OKinf (s.intMap ϖ)) ^ (m + 1))}
  completeOK : IsAdicComplete
    (Ideal.span {(algebraMap (w.adicCompletionIntegers H) OKinf (s.intMap ϖ))}) OKinf

attribute [instance] DivisionTower.commRingDinf DivisionTower.commRingOK
  DivisionTower.algebraVOK DivisionTower.algebraBOK DivisionTower.towerOK

/-- Paper: Complete (III.4.4.3.9), p. 341. The perfection of the base prism exists, and the
quotient of the perfected base by `t` is `𝒪_{K_∞}`: reduction by `t` may be performed before
derived completion by its two-term resolution, the maps of the direct system are injective
modulo `ϖ` by the power substitution, and the divisors `d_{v,a+1}` are Eisenstein up to a unit
by (III.4.1.2.4), so that the quotients are `ϖ`-flat and ordinary completion suffices. -/
theorem exists_divisionTower (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ) :
    Nonempty (DivisionTower M v w s ϖ) := by sorry

variable {s : LocalGround g v w} {ϖ : v.adicCompletionIntegers F}

/-- Paper: Complete (III.4.4.3.5), p. 340. The ideal of the `ϖ`-adic completion in
`𝔛_{K_∞} = (X ×_B 𝒪_{K_∞})^∧_ϖ`. The coefficient map `B → 𝒪_{K_∞}` is the untwisted one: the
first level `ι_1` acts on `V` by `σ_v^{-1}`, which cancels the single twist in (III.4.4.3.1);
the level `ι_{a+1}` acts by `σ_v^{-(a+1)}`. -/
@[expose] def towerFormalFibreIdeal (T : DivisionTower M v w s ϖ) (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] : Ideal (TensorProduct (𝓞 H) T.OKinf R) :=
  Ideal.span {(algebraMap T.OKinf (TensorProduct (𝓞 H) T.OKinf R)
    (algebraMap (w.adicCompletionIntegers H) T.OKinf (s.intMap ϖ)))}

/-- Paper: Complete (III.4.4.3.5), p. 340. The formal fibre
`𝒪(𝔛_{K_∞}) = (R ⊗_B 𝒪_{K_∞})^∧_ϖ` over the division tower. -/
@[expose] def towerFormalFibre (T : DivisionTower M v w s ϖ) (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] : Type :=
  AdicCompletion (towerFormalFibreIdeal M T R) (TensorProduct (𝓞 H) T.OKinf R)

instance instCommRingTowerFormalFibre (T : DivisionTower M v w s ϖ) (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] : CommRing (towerFormalFibre M T R) :=
  inferInstanceAs (CommRing (AdicCompletion (towerFormalFibreIdeal M T R)
    (TensorProduct (𝓞 H) T.OKinf R)))

instance instAlgebraTowerFormalFibre (T : DivisionTower M v w s ϖ) (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] : Algebra T.OKinf (towerFormalFibre M T R) :=
  inferInstanceAs (Algebra T.OKinf (AdicCompletion (towerFormalFibreIdeal M T R)
    (TensorProduct (𝓞 H) T.OKinf R)))

/-- Paper: Complete (III.4.4.3.5), p. 340. The uniformizer `ϖ` in the formal fibre over the
division tower, the element inverted on its adic generic fibre. -/
@[expose] def towerFormalUniformizer (T : DivisionTower M v w s ϖ) (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] : towerFormalFibre M T R :=
  algebraMap T.OKinf (towerFormalFibre M T R)
    (algebraMap (w.adicCompletionIntegers H) T.OKinf (s.intMap ϖ))

/-- Paper: Complete (III.4.4.3.5), p. 340. The Laurent object `ℒ_t(K_w(X))` of the local
factor: the localization at `t = d_{v,1}` and `ϖ`-adic completion of `K_w(X)` are formed over
`D` itself, as on the page (not after extension to the perfected base `D_∞`). -/
@[expose] def towerLaurent (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (K : DerivedCategory (ModuleCat.{0} Dw)) : DerivedCategory (ModuleCat.{0} Dw) :=
  laurentAt (localUniformizerSeries s ϖ) (M.localDivisionFactor v w 1) K

/-- Paper: Complete (III.4.4.3.7), p. 341. The Laurent object of the local factor read over
the fixed coefficient ring `𝒪_L`, where the Frobenius becomes a linear operator. -/
@[expose] def towerLaurentFixed (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (K : DerivedCategory (ModuleCat.{0} Dw)) :
    DerivedCategory (ModuleCat.{0} (v.adicCompletionIntegers F)) :=
  (ModuleCat.restrictScalars (PowerSeries.C.comp s.intMap)).mapDerivedCategory.obj
    (towerLaurent M s ϖ K)

-- TODO(later): III.4.4.3.2, p. 340 (Marks's absolute comparison, (III.4.4.3.4)) requires the
-- absolute L-prismatic site, Laurent F-crystals and perfect complexes, and the adic pro-étale
-- site. The eventual comparison must use the image of each crystal under the equivalence and
-- the fibre of its induced Frobenius minus identity.

-- TODO(later): use Spa(A[1/ϖ], A⁺) on formal affines, glue,
-- and take Rlim_n RΓ_proét(−, 𝒪_L/ϖ^(n+1)) with reduction maps, with `A⁺` the integral closure
-- of the ring of definition, to state `RΓ((𝔛_{K_∞})_{η,proét}, 𝒪_L)` of (III.4.4.3.7) and
-- `RΓ((𝔛_ℂ)_{η,proét}, 𝒪_L)` of (III.4.4.3.8); the Frobenius `φ` on `ℒ_t(K_w(X))` must be
-- transported from the relative structure sheaf (extended on fractions by
-- `x/t^r ↦ φ(x)/φ(t)^r` modulo each `ϖ`-power, and taken to the derived limit) and used as the
-- fixed endomorphism in `IsFixedFibre E J φ`, with no existential choice of operator; the
-- second equivalence of (III.4.4.3.6) is the inverse pullback.

end Tower

end Masullo.ADIII
