module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Category

/-! # Derived sections after quotient by a regular scalar

Complete, Proposition II.2.3.1.2, p. 165. For a nonnegative complex with a
termwise regular scalar, tensoring derived sections with the principal quotient
computes derived sections of the ordinary quotient. Its zeroth cohomology is
the kernel of the first differential on sections.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Six
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.DerivedTensor
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
variable {C : Type*} [Category* C] [Abelian C]

section
variable [EnoughInjectives C] (H : C ⥤ ModuleCat.{0} R) [H.Additive]

private def cyclesAtZero (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    K.homology 0 ≅ kernel (K.d 0 1) :=
  (K.isoHomologyπ (-1) 0 (by simp) ((K.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _)).symm ≪≫
    (K.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso (limit.isLimit _)

private def leftExact [PreservesFiniteLimits H] (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    ((H.mapHomologicalComplex _).obj K).homology 0 ≅ H.obj (K.homology 0) :=
  let L : CochainComplex (ModuleCat.{0} R) ℤ := (H.mapHomologicalComplex _).obj K
  have : L.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff L 0).mpr
    fun i hi => H.map_isZero (K.isZero_of_isStrictlyGE 0 i hi)
  cyclesAtZero L ≪≫ (PreservesKernel.iso H (K.d 0 1)).symm ≪≫ H.mapIso (cyclesAtZero K).symm

private theorem degree_zero [PreservesFiniteLimits H]
    (K : CochainComplex.Plus C) [K.obj.IsStrictlyGE 0] :
    Nonempty ((cohomologyModule 0).obj (Plus.ι.obj (H.rightDerivedFunctorPlus.obj
      (Plus.Q.obj K))) ≅ ModuleCat.of R (LinearMap.ker (H.map (K.obj.d 0 1)).hom)) := by
  obtain ⟨I, hI, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have : L.obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff I.obj (InjectiveObject.ι C) 0).mpr hI
  have : IsIso (Plus.Q.map a) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) a ha
  have : IsIso (H.rightDerivedFunctorPlusUnit.app L) := inferInstanceAs
    (IsIso (H.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))
  let e := Plus.ι.mapIso (H.rightDerivedFunctorPlus.mapIso (asIso (Plus.Q.map a)) ≪≫
    (asIso (H.rightDerivedFunctorPlusUnit.app L)).symm)
  let b : K.obj.homology 0 ≅ L.obj.homology 0 :=
    ((homologyFunctorFactors _ 0).app K.obj).symm ≪≫
    (homologyFunctor C 0).mapIso (Plus.ι.mapIso (asIso (Plus.Q.map a))) ≪≫
    (homologyFunctorFactors _ 0).app L.obj
  exact ⟨(cohomologyModule 0).mapIso e ≪≫
    (homologyFunctorFactors _ 0).app ((H.mapHomologicalComplex _).obj L.obj) ≪≫
    leftExact H L.obj ≪≫ H.mapIso (b.symm ≪≫ cyclesAtZero K.obj) ≪≫
    PreservesKernel.iso H (K.obj.d 0 1) ≪≫ ModuleCat.kernelIsoKer _⟩

end

section
variable [Linear R C] [EnoughInjectives C] (H : C ⥤ ModuleCat.{0} R) [H.Additive] [H.Linear R]

private theorem plusLinear {D : Type*} [Category* D] [Abelian D] [Linear R D] :
    (Plus.Q (C := D)).Linear R := by
  rw [Functor.linear_iff]
  intro Z a
  apply Plus.ι.map_injective
  exact (Functor.linear_iff (R := R) Q).mp inferInstance Z.obj a

-- The unit is invertible on the injective model, so naturality there
-- identifies the scalar endomorphism of the derived functor.
private theorem derived_scalar (K : CochainComplex.Plus C) (s : R) :
    let W := H.rightDerivedFunctorPlus ⋙ Plus.ι
    W.map (s • 𝟙 (Plus.Q.obj K)) = s • 𝟙 (W.obj (Plus.Q.obj K)) := by
  intro W
  have := plusLinear (R := R) (D := C)
  have := plusLinear (R := R) (D := ModuleCat.{0} R)
  have : H.mapCochainComplexPlus.Linear R := by
    rw [Functor.linear_iff]
    intro P r
    apply (CochainComplex.Plus.ι _).map_injective
    exact (Functor.linear_iff (R := R) (H.mapHomologicalComplex _)).mp inferInstance P.obj r
  let I := injectiveModel K
  have := isIso_unit_injectiveModel H K
  have hi : H.rightDerivedFunctorPlus.map (s • 𝟙 (Plus.Q.obj I)) =
      s • 𝟙 (H.rightDerivedFunctorPlus.obj (Plus.Q.obj I)) := by
    apply (cancel_epi (H.rightDerivedFunctorPlusUnit.app I)).mp
    have h := H.rightDerivedFunctorPlusUnit.naturality (s • 𝟙 I)
    simp only [Functor.comp_map, Functor.map_smul, CategoryTheory.Functor.map_id,
      Linear.smul_comp] at h
    rw [← h, Linear.comp_smul]
    exact congrArg (s • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)
  have := isIso_Q_toInjectiveModel K
  let g := Plus.Q.map (toInjectiveModel K)
  have hk : H.rightDerivedFunctorPlus.map (s • 𝟙 (Plus.Q.obj K)) =
      s • 𝟙 (H.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) := by
    rw [← cancel_mono (H.rightDerivedFunctorPlus.map g), ← Functor.map_comp,
      Linear.smul_comp, Category.id_comp, ← Category.comp_id g, ← Linear.comp_smul,
      Functor.map_comp, hi, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
  rw [Functor.comp_map, hk, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

omit [EnoughInjectives C] in
private theorem quotient_triangle (K V : CochainComplex.Plus C) (s : R)
    (p : K.obj ⟶ V.obj) (w : (s • 𝟙 K.obj) ≫ p = 0)
    (hs : (ShortComplex.mk _ p w).ShortExact)
    {Z : Plus C} {g : Plus.Q.obj K ⟶ Z} {d : Z ⟶ (Plus.Q.obj K)⟦(1:ℤ)⟧}
    (hd : Triangle.mk (s • 𝟙 (Plus.Q.obj K)) g d ∈ distTriang _) :
    Nonempty (Z ≅ Plus.Q.obj V) := by
  have h₁ := Plus.ι.map_distinguished _ hd
  have h₂ := triangleOfSES_distinguished hs
  refine ⟨Plus.ι.preimageIso ((Triangle.π₃ (C := DerivedCategory C)).mapIso
    (isoTriangleOfIso₁₂ _ _ h₁ h₂ (Iso.refl _) (Iso.refl _) ?_))⟩
  change Plus.ι.map (s • 𝟙 (Plus.Q.obj K)) ≫ 𝟙 _ = 𝟙 _ ≫ Q.map (s • 𝟙 K.obj)
  rw [Category.comp_id, Category.id_comp, Functor.map_smul, CategoryTheory.Functor.map_id,
    Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

local notation "T" => canonicalDerivedTensorProduct R

private theorem reduce (K V : CochainComplex.Plus C) (s : R) (hs : IsLeftRegular s)
    (p : K.obj ⟶ V.obj) (w : (s • 𝟙 K.obj) ≫ p = 0)
    (hS : (ShortComplex.mk _ p w).ShortExact)
    (hc : ∀ B : DerivedCategory (ModuleCat.{0} R),
      let U := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
      let F := (canonicalDerivedTensorProductFunctor R).obj B
      F.map (s • 𝟙 U) = s • 𝟙 (F.obj U)) :
    Nonempty ((derivedReduceBy (Ideal.span {s})).obj
      (H.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) ≅
      Plus.ι.obj (H.rightDerivedFunctorPlus.obj (Plus.Q.obj V))) := by
  let W := H.rightDerivedFunctorPlus ⋙ Plus.ι
  let U := W.obj (Plus.Q.obj K)
  let F := (T).tensor.obj U
  let := (T).commShift_right U
  let := (T).exact_right U
  obtain ⟨Z, g, d, hd⟩ := distinguished_cocone_triangle (s • 𝟙 (Plus.Q.obj K))
  obtain ⟨e⟩ := quotient_triangle K V s p w hS hd
  have hspan : Ideal.span {s} = s • (⊤ : Submodule R R) :=
    (Ideal.mul_top _).symm.trans (Submodule.ideal_span_singleton_smul s ⊤)
  rw [derivedReduceBy_def, derivedTensorModule_obj, hspan]
  have hR := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R R) hs
  have h₁ := F.map_distinguished _ hR.singleTriangle_distinguished
  have h₂ := W.map_distinguished _ hd
  let u := derivedTensorProductRightUnitorIso U
  refine ⟨(Triangle.π₃ (C := DerivedCategory (ModuleCat.{0} R))).mapIso
    (isoTriangleOfIso₁₂ _ _ h₁ h₂ u u ?_) ≪≫ W.mapIso e⟩
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} R) 0
  change F.map (S.map (s • 𝟙 (ModuleCat.of R R))) ≫ u.hom =
    u.hom ≫ W.map (s • 𝟙 (Plus.Q.obj K))
  rw [S.map_smul, S.map_id, show F.map _ = _ from hc U,
    show W.map _ = _ from derived_scalar H K s, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- A nonzero c-torsion cocycle in degree zero of the ordinary quotient
detects torsion after derived reduction. The scalar compatibility on the
tensor unit is the only tensor computation needed. -/
public theorem torsion [PreservesFiniteLimits H] (K V : CochainComplex.Plus C)
    [V.obj.IsStrictlyGE 0] (s c : R) (hs : IsLeftRegular s)
    (p : K.obj ⟶ V.obj) (w : (s • 𝟙 K.obj) ≫ p = 0)
    (hS : (ShortComplex.mk _ p w).ShortExact)
    (hc : ∀ B : DerivedCategory (ModuleCat.{0} R),
      let U := (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
      let F := (canonicalDerivedTensorProductFunctor R).obj B
      F.map (s • 𝟙 U) = s • 𝟙 (F.obj U))
    (hx : ∃ x : H.obj (V.obj.X 0), x ≠ 0 ∧ c • x = 0 ∧ H.map (V.obj.d 0 1) x = 0) :
    Submodule.torsionBy R ((cohomologyModule 0).obj
      ((derivedReduceBy (Ideal.span {s})).obj
        (H.rightDerivedFunctorPlus.obj (Plus.Q.obj K)))) c ≠ ⊥ := by
  obtain ⟨e⟩ := reduce H K V s hs p w hS hc
  obtain ⟨b⟩ := degree_zero H V
  let d := ((cohomologyModule 0).mapIso e ≪≫ b).toLinearEquiv
  obtain ⟨x, hn, hc', hd⟩ := hx
  let z : LinearMap.ker (H.map (V.obj.d 0 1)).hom := ⟨x, hd⟩
  have hz : c • z = 0 := Subtype.ext hc'
  have hm : d.symm z ∈ Submodule.torsionBy R _ c :=
    (Submodule.mem_torsionBy_iff _ _).mpr
      ((d.symm.map_smul c z).symm.trans ((congrArg d.symm hz).trans d.symm.map_zero))
  intro h
  rw [h, Submodule.mem_bot] at hm
  exact hn (congrArg Subtype.val ((d.symm.map_eq_zero_iff).mp hm))

end
end Masullo.PartII.Chapter2.Six
