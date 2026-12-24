module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.PartIII.Chapter4.LubinTateSite_Reduction_Imports

/-! Ordinary reduction and the cohomology of a cone, for Complete III.4.2.2.
This follows the regular reduction calculation of Part I, TaylorModel.Reduction,
stopping at invertibility of the parameter. The argument for total complexes
extends EtaleDescent.Affine.AdditiveReduction to an arbitrary coefficient map. -/

public section
noncomputable section
namespace Masullo.ADIII.LubinTateReduction

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard

private theorem base_additive {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) :
    (ModuleCat.extendScalars.{0,0,0} φ).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{0} φ).left_adjoint_additive

attribute [local instance] base_additive

section Regular

variable {R : Type} [CommRing R] {t : R}

private theorem extend_regular (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (n : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X n) t := by
  by_cases hn : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hi).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)

private theorem cone_regular (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hL : ∀ n, IsSMulRegular (L.X n) t) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) t := by
  apply (ModuleCat.mono_iff_injective (t • 𝟙 ((mappingCone f).X n))).mp
  constructor
  intro Z u v he
  have aux {Y : ModuleCat.{0} R} (p : (mappingCone f).X n ⟶ Y)
      (hy : IsSMulRegular Y t) : u ≫ p = v ≫ p := by
    have hm : Mono (t • 𝟙 Y) := (ModuleCat.mono_iff_injective _).mpr hy
    rw [← cancel_mono (t • 𝟙 Y)]
    have hp := congrArg (· ≫ p) he
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id] using hp
  exact mappingCone.ext_to f n (n+1) rfl (aux _ (hK _)) (aux _ (hL _))

private theorem cone_zero_iff :
    IsZero (DerivedCategory.Q.obj (mappingCone f)) ↔ QuasiIso f :=
  (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished f)).trans
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f)

end Regular

section Reduction

variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (t : R)

/-- The adjunction unit for a surjective ring map is the ordinary
quotient map. We use this for individual terms of the mapping cone. -/
private theorem unit_quotient (hs : Function.Surjective φ) (M : ModuleCat.{0} R) :
    let U := ModuleCat.restrictScalars φ
    let E := ModuleCat.extendScalars φ
    ∃ e : U.obj (E.obj M) ≃ₗ[R] M ⧸ (RingHom.ker φ • (⊤ : Submodule R M)),
      ∀ x : M, e ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M x) =
        Submodule.Quotient.mk x := by
  let B := (ModuleCat.restrictScalars φ).obj (ModuleCat.of T T)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : B ≃ₗ[R] R ⧸ RingHom.ker φ := {
    a.toAddEquiv with
    map_smul' := by
      intro r x
      let y : T := x
      change a (φ r * y) = r • a y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }
  let u : B := (1 : T)
  have hu : b u = 1 := map_one a
  let q := TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker φ)
  refine ⟨(TensorProduct.congr b (LinearEquiv.refl R M)).trans q, fun x => ?_⟩
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  change q (TensorProduct.congr b (LinearEquiv.refl R M) (u ⊗ₜ[R] x)) = _
  rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker φ) x

private def unitMap (M : ModuleCat.{0} R) : M → (ModuleCat.extendScalars φ).obj M :=
  (ModuleCat.extendRestrictScalarsAdj φ).unit.app M

private theorem unit_surjective (hs : Function.Surjective φ) (M : ModuleCat.{0} R) :
    Function.Surjective (unitMap φ M) := by
  obtain ⟨e, he⟩ := unit_quotient φ hs M
  intro y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem unit_kernel (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t})
    (M : ModuleCat.{0} R) (x : M) :
    unitMap φ M x = 0 ↔ ∃ y : M, t • y = x := by
  obtain ⟨e, he⟩ := unit_quotient φ hs M
  change (ModuleCat.extendRestrictScalarsAdj φ).unit.app M x = 0 ↔ _
  rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
    Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private theorem reduction_exact (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t})
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ n, IsSMulRegular (K.X n) t) :
    let E := (ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)
    ∃ (π : K ⟶ E.obj K) (w : (t • 𝟙 K) ≫ π = 0),
      (ShortComplex.mk (t • 𝟙 K) π w).ShortExact := by
  let E := (ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)
  let η := (ModuleCat.extendRestrictScalarsAdj φ).unit
  let π : K ⟶ E.obj K := {
    f := fun n => η.app (K.X n)
    comm' := fun i j _ => (η.naturality (K.d i j)).symm }
  have hπ (n : ℤ) (x : K.X n) : π.f n x = 0 ↔ ∃ y : K.X n, t • y = x :=
    unit_kernel φ t hs hk (K.X n) x
  have w : (t • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.Hom.ext
    exact funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => (hπ n _).mpr ⟨x, rfl⟩)
  refine ⟨π, w, shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  let s := (ShortComplex.mk (t • 𝟙 K) π w).map (HomologicalComplex.eval _ _ n)
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective s.f).mpr (hK n)) ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (hπ n x).mp hx
  · apply (ModuleCat.epi_iff_surjective s.g).mpr
    exact unit_surjective φ hs _

end Reduction

section Detection

variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (t : R)

/-- Restrict scalars on the reduced quasi-isomorphism to work in the
same derived category as the original map. -/
private theorem restrict_reduction {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso (((ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex
      (.up ℤ)).map f) := by
  let E := (ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)
  let U := ModuleCat.restrictScalars φ
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (ModuleCat.extendScalars φ ⋙ U)) (.up ℤ)
  have h : QuasiIso ((E ⋙ U.mapHomologicalComplex (.up ℤ)).map f) :=
    quasiIso_map_of_preservesHomology (E.map f) U
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app K) (e.app L)
    (e.hom.naturality f).symm)).mp h

private theorem extend_reduction {K L : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map
      (extendMap f ComplexShape.embeddingUpNat)) := by
  let E := ModuleCat.extendScalars φ
  let i := ComplexShape.embeddingUpNat
  have he := (quasiIso_extendMap_iff ((E.mapHomologicalComplex (.up ℕ)).map f) i).mpr hr
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (mapHomologicalComplexExtendIso E K i).symm (mapHomologicalComplexExtendIso E L i).symm
    (mapHomologicalComplexExtendIso_inv_naturality E K f i).symm)).mpr he

/-- Paper: Complete Theorem III.4.2.2.1, p. 313. An equivalence on the
ordinary fibre makes the parameter invertible on the cohomology of the cone. -/
theorem cone_bijective (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {t}) {K L : CochainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)).map f)) (i : ℤ) :
    Function.Bijective (fun z : (mappingCone (extendMap f ComplexShape.embeddingUpNat)).homology i ↦
      t • z) := by
  let g := extendMap f ComplexShape.embeddingUpNat
  let E := ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ
  let C := mappingCone g
  have hg := restrict_reduction φ g (extend_reduction φ f hr)
  have hz : IsZero (DerivedCategory.Q.obj ((E.mapHomologicalComplex (.up ℤ)).obj C)) :=
    ((cone_zero_iff _).mpr hg).of_iso
      (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso g E))
  obtain ⟨π, w, hse⟩ := reduction_exact φ t hs hk C
    (cone_regular g (extend_regular K hK) (extend_regular L hL))
  have hi : IsIso (DerivedCategory.Q.map (t • 𝟙 C)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hse)).mp hz
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hi
  have hi' := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq.quasiIsoAt i)
  rw [homologyMap_smul_id_of_linear] at hi'
  exact ConcreteCategory.bijective_of_isIso (t • 𝟙 (C.homology i))

end Detection

open AlgebraicTopology HomologicalComplex₂ Masullo.ADII.Descent
open scoped Simplicial
attribute [local instance] Masullo.ADII.ToricPresentation.affineTensorSigns
variable {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
local notation "upN" => ComplexShape.up ℕ
local notation "base" => ModuleCat.extendScalars φ
local notation "red" => Functor.mapHomologicalComplex base upN

-- The coproduct comparison goes from the total of the reduced bicomplex
-- to the reduction of the total. Scalar extension is a left adjoint.
private def totalComparison :
    (red).mapHomologicalComplex upN ⋙ totalFunctor (ModuleCat.{0} T) upN upN upN ≅
      totalFunctor (ModuleCat.{0} R) upN upN upN ⋙ red :=
  NatIso.ofComponents (fun B => TotalMap.totalIso (c₁₂ := upN) base B)
    (fun {B _} f => TotalMap.totalMap_naturality (c₁₂ := upN) base B f)

/-- Paper: Theorem I.3.2.1.4, p. 84. Reduction of the first-quadrant simple
complex is naturally isomorphic to totalizing the termwise reduction.
The horizontal differential is the alternating sum of cofaces and the
vertical differential has the sign `(-1)^p` in column `p`. -/
private def additiveTotalReductionIso :
    additiveTotal R ⋙ red ≅
      (Functor.whiskeringRight SimplexCategory _ _).obj red ⋙ additiveTotal T :=
  Functor.isoWhiskerLeft (alternatingCofaceMapComplex _) (totalComparison φ).symm ≪≫
    Functor.isoWhiskerRight
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso red)
      (totalFunctor _ upN upN upN)

variable (D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)

/-- On each summand the inverse comparison is scalar extension of
the corresponding inclusion, with no change of bidegree. -/
private theorem ι_additiveTotalReductionIso_inv (p q n : ℕ) (hpq : p + q = n) :
    (additiveBicomplex (D ⋙ red)).ιTotal upN p q n hpq ≫
      ((additiveTotalReductionIso φ).app D).inv.f n =
        (base).map ((additiveBicomplex D).ιTotal upN p q n hpq) := by
  let e : TotalMap.mapBicomplex base (additiveBicomplex D) ≅ additiveBicomplex (D ⋙ red) :=
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso red).app D
  change _ ≫ (total.map e.inv upN ≫ TotalMap.totalMap base (additiveBicomplex D)).f n = _
  rw [HomologicalComplex.comp_f, ← Category.assoc, ιTotal_map]
  have he : (e.inv.f p).f q = 𝟙 _ := rfl
  erw [he, Category.id_comp]
  exact TotalMap.ι_totalMapf (c₁₂ := upN) base (additiveBicomplex D) n p q hpq

/-- Reduction followed by the comparison takes the original inclusion
to the inclusion of the reduced summand. -/
private theorem map_ι_additiveTotalReductionIso_hom (p q n : ℕ) (hpq : p + q = n) :
    (base).map ((additiveBicomplex D).ιTotal upN p q n hpq) ≫
      ((additiveTotalReductionIso φ).app D).hom.f n =
        (additiveBicomplex (D ⋙ red)).ιTotal upN p q n hpq := by
  apply (HomologicalComplex.Hom.isoApp ((additiveTotalReductionIso φ).app D) n).eq_comp_inv.mp
  exact (ι_additiveTotalReductionIso_inv φ D p q n hpq).symm

variable {D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {K : CochainComplex (ModuleCat.{0} R) ℕ}

/-- Paper: Theorem I.3.2.1.4, p. 84. Reducing the edge map of an augmented
diagram gives the edge map of the reduced diagram. -/
private theorem additiveTotalReductionIso_augmentation (a : (Functor.const SimplexCategory).obj K ⟶ D) :
    (red).map (totalAugmentation a) ≫ ((additiveTotalReductionIso φ).app D).hom =
      totalAugmentation ((Functor.constComp SimplexCategory K red).inv ≫
        Functor.whiskerRight a red) := by
  apply HomologicalComplex.hom_ext
  intro q
  have ha : ((Functor.constComp SimplexCategory K red).inv ≫
      Functor.whiskerRight a red).app ⦋0⦌ = (red).map (a.app ⦋0⦌) :=
    Category.id_comp _
  rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    totalAugmentation_f, totalAugmentation_f, ha]
  erw [Functor.map_comp, Category.assoc]
  exact congrArg ((base).map ((a.app ⦋0⦌).f q) ≫ ·)
    (map_ι_additiveTotalReductionIso_hom φ D 0 q q (Nat.zero_add q))

/-- Reducing the augmentation commutes with first-quadrant totalization. -/
theorem reduce_total (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (h : QuasiIso (totalAugmentation ((Functor.constComp SimplexCategory K red).inv ≫
      Functor.whiskerRight a red))) : QuasiIso ((red).map (totalAugmentation a)) := by
  rw [← quasiIso_iff_comp_right _ ((additiveTotalReductionIso φ).app D).hom,
    additiveTotalReductionIso_augmentation]
  exact h

section Localization

/-- A flat extension which kills a module kills each element by a
denominator nonzero in the target. Apply flatness to the cyclic submodule. -/
private theorem flat_denominator {A T : Type} [CommRing A] [CommRing T] [Nontrivial T]
    (g : A →+* T) (hg : g.Flat) (N : ModuleCat.{0} A)
    (hN : IsZero ((ModuleCat.extendScalars g).obj N)) (z : N) :
    ∃ a : A, g a ≠ 0 ∧ a • z = 0 := by
  let : Algebra A T := g.toAlgebra
  have : Module.Flat A T := hg
  let f := LinearMap.toSpanSingleton A N z
  have hs : Subsingleton (T ⊗[A] N) := ModuleCat.subsingleton_of_isZero hN
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map f)
    ((1 : T) ⊗ₜ[A] (1 : A))).mp (Subsingleton.elim _ _)
  by_contra! hn
  have he : (TensorProduct.rid A T) ((LinearMap.ker f).subtype.lTensor T w) = 0 := by
    clear hw
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul b a =>
      have ha : g a.val = 0 := by
        by_contra h
        exact hn a.val h a.property
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      change g a.val * b = 0
      rw [ha, zero_mul]
  rw [hw, TensorProduct.rid_tmul, one_smul] at he
  exact one_ne_zero he

variable {R T : Type} [CommRing R] [CommRing T] [Nontrivial T] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "E" => ModuleCat.extendScalars q

private theorem flat_reduction_zero (g : (R ⧸ Ideal.span {t}) →+* T) (hg : g.Flat)
    (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (hz : IsZero (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars (g.comp q)).mapHomologicalComplex (.up ℤ)).obj C))) (i : ℤ) :
    IsZero ((ModuleCat.extendScalars g).obj ((((E).mapHomologicalComplex (.up ℤ)).obj C).homology i)) := by
  let G := ModuleCat.extendScalars g
  have : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let D := ((E).mapHomologicalComplex (.up ℤ)).obj C
  let e := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp q g).symm (.up ℤ)).app C
  have h := hz.of_iso (DerivedCategory.Q.mapIso e)
  have h' : IsZero (((G.mapHomologicalComplex (.up ℤ)).obj D).homology i) :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) i).map_isZero h).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} T) i).app _).symm
  exact h'.of_iso ((D.sc i).mapHomologyIso G).symm

private theorem reduction_denominator (g : (R ⧸ Ideal.span {t}) →+* T) (hg : g.Flat)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (hC : ∀ n, IsSMulRegular (C.X n) t)
    (hz : IsZero (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars (g.comp q)).mapHomologicalComplex (.up ℤ)).obj C)))
    (i : ℤ) (z : C.homology i) :
    ∃ a : R, g (q a) ≠ 0 ∧ ∃ y : C.homology i, t • y = a • z := by
  let D := ((E).mapHomologicalComplex (.up ℤ)).obj C
  let U := ModuleCat.restrictScalars q
  obtain ⟨π, w, hse⟩ := reduction_exact q t Ideal.Quotient.mk_surjective
    Ideal.mk_ker C hC
  let e : ((U.mapHomologicalComplex (.up ℤ)).obj D).homology i ≅ U.obj (D.homology i) :=
    (D.sc i).mapHomologyIso U
  let x := homologyMap π i z
  obtain ⟨a, ha, hax⟩ := flat_denominator g hg _ (flat_reduction_zero t g hg C hz i) (e.hom x)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : homologyMap π i (b • z) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    rw [map_smul, map_smul, map_zero]
    exact hax
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hse.homology_exact₂ i) _ hx
  change homologyMap (t • 𝟙 C) i y = b • z at hy
  rw [homologyMap_smul_id_of_linear] at hy
  exact ⟨b, ha, y, hy⟩

/-- Paper: Complete Theorem III.4.2.2.1, pp. 313–314. A comparison on
one flat extension of a principal fibre gives divisibility of cone classes
after clearing a denominator nonzero on that fibre. -/
theorem cone_denominator (φ : R →+* T)
    (hφ : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp q = φ)
    {K L : CochainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hr : QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℕ)).map f))
    (i : ℤ) (z : (mappingCone (extendMap f ComplexShape.embeddingUpNat)).homology i) :
    ∃ a : R, φ a ≠ 0 ∧ ∃ y : (mappingCone (extendMap f ComplexShape.embeddingUpNat)).homology i,
      t • y = a • z := by
  obtain ⟨g, hg, rfl⟩ := hφ
  let u := extendMap f ComplexShape.embeddingUpNat
  let F := ModuleCat.extendScalars (g.comp q)
  have hz : IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone u))) :=
    ((cone_zero_iff _).mpr (extend_reduction _ f hr)).of_iso
      (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso u F))
  exact reduction_denominator t g hg _ (cone_regular u (extend_regular K hK)
    (extend_regular L hL)) hz i z

end Localization

end Masullo.ADIII.LubinTateReduction
