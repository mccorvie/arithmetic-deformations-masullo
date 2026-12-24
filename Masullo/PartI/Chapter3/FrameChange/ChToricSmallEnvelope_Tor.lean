module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.Homology.TorAmplitude.CanonicalCertificate
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Tor_Imports

/-! # Comparing the two formulations of complete Tor amplitude -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open StacksDraft.TorAmplitude Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

section
variable {A B : Type} [CommRing A] [CommRing B]

local notation "single" => DerivedCategory.singleFunctor _ 0
local notation "res(" f ")" => ModuleCat.restrictScalars f
local notation "tc(" M ")" => Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ)
local notation "H(" n ")" => DerivedCategory.homologyFunctor _ n

-- Resolve both variables to compare Tor (derived in its second variable)
-- with the base change of the resolution in the first variable.
private def balance (M N : ModuleCat.{0} A) (i : ℤ) :
    ((tc(N)).obj (ProjectiveResolution.of M).cochainComplex).homology i ≅
      ((tc(M)).obj (ProjectiveResolution.of N).cochainComplex).homology i := by
  let P := ProjectiveResolution.of M
  let Q := ProjectiveResolution.of N
  letI : QuasiIso ((TrightCochain P.cochainComplex).map Q.π') :=
    quasiIso_tright_map _ (CochainComplex.KFlat.kFlat_projectiveResolution P) Q.π'
  letI : QuasiIso ((TrightCochain Q.cochainComplex).map P.π') :=
    quasiIso_tright_map _ (CochainComplex.KFlat.kFlat_projectiveResolution Q) P.π'
  exact (HomologicalComplex.homologyMapIso
      (TotalTensorComplex.SingleTensor.singleTensorIso N P.cochainComplex) i).symm ≪≫
    (isoOfQuasiIsoAt ((TrightCochain P.cochainComplex).map Q.π') i).symm ≪≫
    HomologicalComplex.homologyMapIso (tensorFlipIso Q.cochainComplex P.cochainComplex) i ≪≫
    isoOfQuasiIsoAt ((TrightCochain Q.cochainComplex).map P.π') i ≪≫
    HomologicalComplex.homologyMapIso
      (TotalTensorComplex.SingleTensor.singleTensorIso M Q.cochainComplex) i

private def computeTor (M N : ModuleCat.{0} A) (i : ℕ) :
    ((tc(N)).obj (ProjectiveResolution.of M).cochainComplex).homology (-(i : ℤ)) ≅
      ((Tor (ModuleCat A) i).obj M).obj N := by
  let Q := ProjectiveResolution.of N
  let C := ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  exact balance M N _ ≪≫
    HomologicalComplex.homologyMapIso (HomologicalComplex.mapHomologicalComplexExtendIso
      (tensorLeft M) Q.complex ComplexShape.embeddingDownNat).symm _ ≪≫
    HomologicalComplex.extendHomologyIso C ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f i = -(i : ℤ) from rfl) ≪≫
    (Q.isoLeftDerivedObj (tensorLeft M) i).symm

open CochainComplex.KFlat.ScalarBaseChange in
private def proj (f : A →+* B) (N : ModuleCat.{0} B) :
    ModuleCat.extendScalars f ⋙ tensorLeft N ⋙ res(f) ≅ tensorLeft ((res(f)).obj N) :=
  NatIso.ofComponents (projectionFormulaIso f N)
    (fun g => projectionFormulaIso_natural_right f N g)

private theorem restrict_iff (f : A →+* B) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (N : ModuleCat.{0} B) (i : ℤ) :
    IsZero (((tc(N)).obj ((CochainComplex.extendScalars f).obj P)).homology i) ↔
      IsZero (((tc((res(f)).obj N)).obj P).homology i) := by
  let K := (tc(N)).obj ((CochainComplex.extendScalars f).obj P)
  rw [← FaithfullyFlat.isZero_restrictScalars_iff f (K.homology i)]
  exact ((ShortComplex.mapHomologyIso (K.sc i) (res(f))).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((NatIso.mapHomologicalComplex (proj f N) (ComplexShape.up ℤ)).app P) i).isZero_iff

private def extendedResolution (f : A →+* B) (M : ModuleCat.{0} A) :
    (totalDerivedExtensionScalars.{0,0,0} f).functor.obj ((single).obj M) ≅
      DerivedCategory.Q.obj ((CochainComplex.extendScalars f).obj
        (ProjectiveResolution.of M).cochainComplex) := by
  let P := ProjectiveResolution.of M
  let L := totalDerivedExtensionScalars.{0,0,0} f
  have hi := L.comparison_isIso_of_kFlat _ (CochainComplex.KFlat.kFlat_projectiveResolution P)
  exact L.functor.mapIso (asIso (DerivedCategory.Q.map P.π')).symm ≪≫
    @asIso _ _ _ _ _ hi

private def computeExtended (f : A →+* B) (M : ModuleCat.{0} A) (N : ModuleCat.{0} B) (i : ℤ) :
    (H(i)).obj (((canonicalDerivedTensorProductFunctor B).obj
      ((totalDerivedExtensionScalars.{0,0,0} f).functor.obj ((single).obj M))).obj
      ((single).obj N)) ≅
    ((tc(N)).obj ((CochainComplex.extendScalars f).obj
      (ProjectiveResolution.of M).cochainComplex)).homology i := by
  letI := f.toAlgebra
  let P := (ProjectiveResolution.of M).cochainComplex
  let Q := (CochainComplex.extendScalars f).obj P
  have hflat (j : ℤ) : Module.Flat B (Q.X j) := by
    have : Module.Projective A (P.X j) := ModuleCat.projective_of_module_projective _
    have := Module.Flat.baseChange A B (P.X j)
    exact Module.Flat.of_linearEquiv (FaithfullyFlat.extendScalarsCarrierEquiv A B (P.X j))
  have hb (j : ℤ) (hj : 0 < j) : IsZero (Q.X j) :=
    (ModuleCat.extendScalars f).map_isZero (P.isZero_of_isStrictlyLE 0 j hj)
  exact (DerivedCategory.homologyFunctor _ i).mapIso
      (((canonicalDerivedTensorProductFunctor B).mapIso (extendedResolution f M)).app _) ≪≫
    certifiedTensorHomologyIsoOfFlat (canonicalTensorComparison B)
      (canonicalTensorIsLeftDerived B) Q ⟨0,hb⟩ hflat N i ≪≫
    HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex
      (BraidedCategory.tensorLeftIsoTensorRight N) (ComplexShape.up ℤ)).symm.app Q) i

private theorem killed (I : Ideal A) (N : ModuleCat.{0} A)
    (h : ∀ a ∈ I, ∀ y : N, a • y = 0) :
    ∃ V : ModuleCat.{0} (A ⧸ I), Nonempty ((res(Ideal.Quotient.mk I)).obj V ≅ N) := by
  let u := Ideal.Quotient.lift I (Module.toAddMonoidEnd A N)
    (fun a ha => AddMonoidHom.ext (h a ha))
  let : Module (A ⧸ I) N := Module.compHom N u
  let V := ModuleCat.of (A ⧸ I) N
  let e : ((res(Ideal.Quotient.mk I)).obj V) ≃ₗ[A] N :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨V, ⟨e.toModuleIso⟩⟩

/-- Paper: BS Definition 16.2, p. 106. Testing Tor on modules killed by I
is equivalent to testing the derived reduction against all quotient modules. -/
theorem finiteCompleteTor_iff (I : Ideal A) (M : ModuleCat.{0} A) :
    finiteCompleteTor A I M ↔ HasFiniteTorDimensionCanonical (A ⧸ I)
      ((totalDerivedExtensionScalars.{0,0,0} (Ideal.Quotient.mk I)).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat A) 0).obj M)) := by
  let f := Ideal.Quotient.mk I
  let K := (totalDerivedExtensionScalars.{0,0,0} f).functor.obj ((single).obj M)
  let P := (ProjectiveResolution.of M).cochainComplex
  rw [hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨-(k : ℤ),0,(hasTorAmplitudeIn_canonical_iff _ K _ _).mp ?_⟩
    intro V i hi
    apply (computeExtended f M V i).isZero_iff.mpr
    apply (restrict_iff f P V i).mpr
    let N := (res(f)).obj V
    rcases hi with hi|hi
    · have hN (a : A) (ha : a ∈ I) (y : N) : a • y = 0 := by
        change Ideal.Quotient.mk I a • (y : V) = (0 : V)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
        rfl
      obtain ⟨n,hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
      subst i
      exact (computeTor M N n).isZero_iff.mpr (h N hN n (by omega))
    · exact ShortComplex.isZero_homology_of_isZero_X₂ _
        ((tensorLeft N).map_isZero (P.isZero_of_isStrictlyLE 0 i hi))
  rintro ⟨a,b,h⟩
  refine ⟨(-a).toNat, fun N hn n hlt => ?_⟩
  obtain ⟨V,⟨e⟩⟩ := killed I N hn
  apply (((Tor (ModuleCat A) n).obj M).mapIso e).isZero_iff.mp
  apply (computeTor M ((res(f)).obj V) n).isZero_iff.mp
  apply (restrict_iff f P V _).mp
  apply (computeExtended f M V _).isZero_iff.mp
  exact (hasTorAmplitudeIn_canonical_iff _ K a b).mpr h V _ (.inl (by omega))

end
end Masullo.ADII.Scholze.PComplete.ChEnvelope
