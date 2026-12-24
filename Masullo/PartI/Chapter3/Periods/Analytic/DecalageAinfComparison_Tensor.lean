module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Bockstein
public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein.Regular

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

open CochainComplex.DerivedTensor Masullo.ADII.Hab

variable {A : Type} [CommRing A] {f : A}

/-- Compatibility with the representative-based décalage of Complete §I.3.1.3. -/
public theorem moduleLEta_isLEta (hf : IsSMulRegular A f)
    (X : DerivedCategory (ModuleCat.{0} A)) : IsLEta f X ((moduleLEta f).obj X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  obtain ⟨_,P,hP,⟨a⟩,⟨b⟩⟩ := leta_isLEta hf K
  exact ⟨hf,P,hP,⟨a ≪≫ e⟩,⟨b ≪≫ (moduleLEtaResolve f).app K ≪≫ (moduleLEta f).mapIso e⟩⟩

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The Koszul reduction
of an arbitrary complex represents the project's derived tensor with A/f
when f is regular. -/
public theorem koszulMod_tensor (hf : IsSMulRegular A f)
    (X : DerivedCategory (ModuleCat.{0} A)) :
    Nonempty ((((canonicalDerivedTensorProductFunctor A).obj X).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
        (ModuleCat.of A (A ⧸ Ideal.span {f})))) ≅ (koszulMod f).obj X) := by
  obtain ⟨_,P,hP,⟨e⟩,_⟩ := moduleLEta_isLEta hf X
  obtain ⟨v⟩ := derivedTensor_regular_quotient hf P hP
  have h : (ShortComplex.mk _ _ (cokernel.condition (f • 𝟙 P))).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := HomologicalComplex.mono_of_mono_f _ fun i =>
        (ModuleCat.mono_iff_injective _).mpr (hP i) }
  obtain ⟨a,b,ht⟩ := koszulMod_triangle f X
  refine ⟨((canonicalDerivedTensorProductFunctor A).mapIso e.symm).app _ ≪≫ v ≪≫
    (Triangle.π₃ (C := DerivedCategory (ModuleCat.{0} A))).mapIso
      (isoTriangleOfIso₁₂ _ _ (triangleOfSES_distinguished h) ht e e ?_)⟩
  change Q.map (f • 𝟙 P) ≫ e.hom = e.hom ≫ (f • 𝟙 X)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- Paper: BMS Proposition 6.12, in the canonical derived tensor model.
For naturality use the Koszul model and `bmsDecalageQuotientNatIso`. -/
public theorem bmsDecalageQuotient_tensor (hf : IsSMulRegular A f)
    (X : DerivedCategory (ModuleCat.{0} A)) :
    Nonempty ((((canonicalDerivedTensorProductFunctor A).obj ((moduleLEta f).obj X)).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).obj
        (ModuleCat.of A (A ⧸ Ideal.span {f})))) ≅ (derivedBockstein f).obj X) := by
  obtain ⟨e⟩ := koszulMod_tensor hf ((moduleLEta f).obj X)
  exact ⟨e ≪≫ (bmsDecalageQuotientNatIso f).app X⟩

end Masullo.Foundations.PrismaticSite.AOmega
