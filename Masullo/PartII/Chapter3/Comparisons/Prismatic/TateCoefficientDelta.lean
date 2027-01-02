module

public import StacksFrontier.Algebra.Homology.DerivedCategory.HorseshoeConnectingMorphism
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-!
# The first connecting morphism computed on a chosen resolution

Complete II.3.8.1.2, p. 207. The map out of the quotient is read
with a minus sign. A lift in a horseshoe is the difference between
the middle augmentation and the extension of the first augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology Stacks.Cohomology.HigherDirectImagePresheaf
open Stacks.Cohomology.RightDerivedDelta

attribute [local instance] HasDerivedCategory.standard

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (G : C ⥤ D) [G.Additive] {S : ShortComplex C}

private theorem boundary_horseshoe (hS : S.ShortExact) (H : Horseshoe S) :
    G.toRightDerivedZero.app S.X₃ ≫ (CechDelta.rightDerivedDeltaFunctor G).δ hS 0 ≫
        (H.J₁.isoRightDerivedObj G 1).hom =
      H.J₃.toRightDerivedZero' G ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.J₃.cocomplex).homologyπ 0 ≫
        (H.shortExact_mapSequence G).δ 0 1 rfl := by
  have hc : (derivedPlusToStandard G 1).hom.app S.X₁ ≫
      (H.J₁.isoRightDerivedObj G 1).hom = (resolutionHomologyIso G H.J₁ 1).hom := by
    erw [← Iso.app_hom, derivedPlusToStandard_app_eq G H.J₁ 1,
      derivedPlusToStandardObjOfResolution_eq_trans, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hd : (CechDelta.rightDerivedDeltaFunctor G).δ hS 0 =
      (derivedPlusToStandard G 0).inv.app S.X₃ ≫ CechDelta.rightDerivedPlusδ G hS 0 ≫
        (derivedPlusToStandard G 1).hom.app S.X₁ := by rfl
  have he := resolutionHomologyIso_conj_rightDerivedPlusδ G hS H.J₁ H.J₂ H.J₃ H.f H.g H.w
    H.comm₁ H.comm₂ H.shortExact (H.shortExact_mapSequence G) 0
  erw [hd, Category.assoc ((derivedPlusToStandard G 0).inv.app S.X₃),
    Category.assoc (CechDelta.rightDerivedPlusδ G hS 0), hc,
    ← Category.assoc (H.J₃.toRightDerivedZero' G), ← toRightDerivedZero_comp_resolutionHomologyIso,
    ← he, Category.assoc (G.toRightDerivedZero.app S.X₃),
    Category.assoc ((derivedPlusToStandard G 0).inv.app S.X₃), Iso.hom_inv_id_assoc]

private theorem boundary_lift (hS : S.ShortExact) (H : Horseshoe S)
    (a : S.X₂ ⟶ H.J₁.cocomplex.X 0) (ha : S.f ≫ a = H.J₁.ι.f 0)
    (w : S.X₃ ⟶ H.J₁.cocomplex.X 1) (hw : S.g ≫ w = a ≫ H.J₁.cocomplex.d 0 1) :
    ∃ b : S.X₃ ⟶ H.J₂.cocomplex.X 0, b ≫ H.g.f 0 = H.J₃.ι.f 0 ∧
      (-w) ≫ H.f.f 1 = b ≫ H.J₂.cocomplex.d 0 1 := by
  have := hS.epi_g
  have e : S.f ≫ ((show S.X₂ ⟶ H.J₂.cocomplex.X 0 from H.J₂.ι.f 0) - a ≫ H.f.f 0) = 0 := by
    erw [Preadditive.comp_sub, ← Category.assoc, ha, H.comm₁, sub_self]
  refine ⟨hS.exact.desc _ e, ?_, ?_⟩
  · have hg : H.f.f 0 ≫ H.g.f 0 = 0 := congrArg (fun u => u.f 0) H.w
    erw [← cancel_epi S.g, ← Category.assoc, hS.exact.g_desc, Preadditive.sub_comp,
      Category.assoc, hg, comp_zero, sub_zero, H.comm₂]
  · erw [← cancel_epi S.g, ← Category.assoc S.g (-w), Preadditive.comp_neg, hw,
      ← Category.assoc S.g,
      hS.exact.g_desc, Preadditive.sub_comp, H.J₂.ι_f_zero_comp_complex_d, zero_sub,
      Preadditive.neg_comp, Category.assoc, Category.assoc, H.f.comm]


private theorem boundary_chosen (hS : S.ShortExact) (H : Horseshoe S)
    (a : S.X₂ ⟶ H.J₁.cocomplex.X 0) (ha : S.f ≫ a = H.J₁.ι.f 0)
    (w : S.X₃ ⟶ H.J₁.cocomplex.X 1) (hw : S.g ≫ w = a ≫ H.J₁.cocomplex.d 0 1) :
    ∃ z : G.obj S.X₃ ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.J₁.cocomplex).cycles 1,
      z ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.J₁.cocomplex).iCycles 1 = G.map (-w) ∧
      G.toRightDerivedZero.app S.X₃ ≫ (CechDelta.rightDerivedDeltaFunctor G).δ hS 0 ≫
        (H.J₁.isoRightDerivedObj G 1).hom =
      z ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj H.J₁.cocomplex).homologyπ 1 := by
  obtain ⟨b, hb, he⟩ := boundary_lift hS H a ha w hw
  have e₁ : G.map (H.J₃.ι.f 0) ≫ G.map (H.J₃.cocomplex.d 0 1) = 0 := by
    rw [← G.map_comp, H.J₃.ι_f_zero_comp_complex_d, G.map_zero]
  have e₂ : G.map b ≫ G.map (H.g.f 0) = G.map (H.J₃.ι.f 0) :=
    (G.map_comp _ _).symm.trans (congrArg G.map hb)
  have e₃ : G.map (-w) ≫ G.map (H.f.f 1) = G.map b ≫ G.map (H.J₂.cocomplex.d 0 1) := by
    rw [← G.map_comp, he, G.map_comp]
  have e := (H.shortExact_mapSequence G).δ_eq 0 1 rfl
    (G.map (H.J₃.ι.f 0)) e₁ (G.map b) e₂ (G.map (-w)) e₃ 2 (by simp)
  refine ⟨_, ?_, (boundary_horseshoe G hS H).trans e⟩
  exact HomologicalComplex.liftCycles_i _ _ _ _ _

/-- The connecting morphism is represented on any given resolution by
the negative of the descended differential. -/
theorem coefficient_delta (hS : S.ShortExact) (I : InjectiveResolution S.X₁)
    (a : S.X₂ ⟶ I.cocomplex.X 0) (ha : S.f ≫ a = I.ι.f 0)
    (w : S.X₃ ⟶ I.cocomplex.X 1) (hw : S.g ≫ w = a ≫ I.cocomplex.d 0 1) :
    ∃ z : G.obj S.X₃ ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).cycles 1,
      z ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).iCycles 1 = G.map (-w) ∧
      G.toRightDerivedZero.app S.X₃ ≫ (CechDelta.rightDerivedDeltaFunctor G).δ hS 0 ≫
        (I.isoRightDerivedObj G 1).hom =
      z ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyπ 1 := by
  let H := horseshoe hS
  let l := InjectiveResolution.desc (𝟙 S.X₁) H.J₁ I
  have hl : I.ι.f 0 ≫ l.f 0 = H.J₁.ι.f 0 :=
    (InjectiveResolution.desc_commutes_zero _ _ _).trans (Category.id_comp _)
  have hc : S.g ≫ w ≫ l.f 1 = (a ≫ l.f 0) ≫ H.J₁.cocomplex.d 0 1 := by
    rw [← Category.assoc, hw, Category.assoc, ← l.comm, Category.assoc]
  obtain ⟨z, hz, he⟩ := boundary_chosen G hS H (a ≫ l.f 0) (by
    rw [← Category.assoc, ha, hl]) (w ≫ l.f 1) hc
  let R := G.mapHomologicalComplex (ComplexShape.up ℕ)
  let D₀ := R.map l
  let T := (HomologicalComplex.homologyFunctor _ _ 1).map D₀
  have ht := InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 S.X₁) I H.J₁ l
    (InjectiveResolution.desc_commutes_zero _ _ _) G 1
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at ht
  have hwz : (-w) ≫ I.cocomplex.d 1 2 = 0 := by
    have := hS.epi_g
    rw [Preadditive.neg_comp, ← cancel_epi S.g, Preadditive.comp_neg, ← Category.assoc,
      hw, Category.assoc, HomologicalComplex.d_comp_d, comp_zero, neg_zero, comp_zero]
  let y := (R.obj I.cocomplex).liftCycles (G.map (-w)) 2 (by simp)
    (show G.map (-w) ≫ G.map (I.cocomplex.d 1 2) = 0 by rw [← G.map_comp, hwz, G.map_zero])
  have ey : y ≫ (R.obj I.cocomplex).iCycles 1 = G.map (-w) :=
    HomologicalComplex.liftCycles_i _ _ _ _ _
  refine ⟨y, ey, ?_⟩
  have hzy : y ≫ HomologicalComplex.cyclesMap D₀ 1 = z := by
    rw [← cancel_mono ((R.obj H.J₁.cocomplex).iCycles 1), Category.assoc,
      HomologicalComplex.cyclesMap_i, ← Category.assoc, ey]
    erw [hz, ← G.map_comp (-w) (l.f 1), Preadditive.neg_comp]
  have hT : T = (I.isoRightDerivedObj G 1).inv ≫ (H.J₁.isoRightDerivedObj G 1).hom := by
    erw [ht, Iso.inv_hom_id_assoc]
    rfl
  have : IsIso T := hT.symm ▸ inferInstanceAs
    (IsIso ((I.isoRightDerivedObj G 1).inv ≫ (H.J₁.isoRightDerivedObj G 1).hom))
  erw [← cancel_mono T, Category.assoc (G.toRightDerivedZero.app S.X₃),
    Category.assoc ((CechDelta.rightDerivedDeltaFunctor G).δ hS 0), Category.assoc y]
  change _ ≫ _ ≫ _ ≫ HomologicalComplex.homologyMap D₀ 1 =
    y ≫ (R.obj I.cocomplex).homologyπ 1 ≫ HomologicalComplex.homologyMap D₀ 1
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc y, hzy]
  erw [← ht]
  exact he

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
