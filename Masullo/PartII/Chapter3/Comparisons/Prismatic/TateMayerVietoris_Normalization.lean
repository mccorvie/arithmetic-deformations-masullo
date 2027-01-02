module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Edge

public import Mathlib.CategoryTheory.Abelian.Injective.Extend

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard

open Masullo.ADIV.TateTwist HodgeTateChart HodgeTate

variable {S : Type u} [CommRing S]

section Tail

/-- The positive tail, before shifting it to resolve the quotient. -/
@[expose] def tailInclusion (K : CochainComplex (ModuleCat.{u + 1} S) ℤ) :
    K.stupidTrunc (ComplexShape.embeddingUpIntGE 1) ⟶ K :=
  K.ιStupidTrunc (ComplexShape.embeddingUpIntGE 1)

/-- A cycle in degree one represents a section of the shifted positive tail. -/
theorem tail_lift (K : CochainComplex (ModuleCat.{u + 1} S) ℤ) (x : K.X 1) (hx : K.d 1 2 x = 0) :
    let A := K.stupidTrunc (ComplexShape.embeddingUpIntGE 1)
    ∃ (t : A.X 1) (q : (homologyFunctor (ModuleCat.{u + 1} S) 0).obj (Q.obj (A⟦(1 : ℤ)⟧))),
      (tailInclusion K).f 1 t = x ∧ HodgeTateBockstein.Represents (A⟦(1 : ℤ)⟧) 0 t q := by
  let A := K.stupidTrunc (ComplexShape.embeddingUpIntGE 1)
  let ι := tailInclusion K
  have : IsIso (ι.f 1) := K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE 1) (i := 0) rfl
  obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective (ι.f 1)).mp inferInstance x
  have hd : A.d 1 2 t = 0 := by
    have : Mono (ι.f 2) := inferInstanceAs
      (Mono ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE 1)).f 2))
    exact (ModuleCat.mono_iff_injective (ι.f 2)).mp this
      ((ConcreteCategory.congr_hom (ι.comm 1 2) t).symm.trans (hx.trans (map_zero _).symm))
  have hz : (A⟦(1 : ℤ)⟧).d 0 (0 + 1) t = 0 := by
    have e : (A⟦(1 : ℤ)⟧).d 0 1 = -A.d 1 2 := by
      rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
      rfl
    erw [e]
    exact (congrArg Neg.neg hd).trans neg_zero
  obtain ⟨q, hq⟩ := HodgeTateBockstein.Represents.of_cocycle (C := A⟦(1 : ℤ)⟧) (n := 0) hz
  exact ⟨t, q, rfl, hq⟩

end Tail

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

section Resolution

variable (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S))

/-- First two terms and the quotient from the chosen injective resolution. -/
@[expose] def coefficients : ShortComplex (Sheaf (JEt Y) (ModuleCat.{u + 1} S)) :=
  ShortComplex.mk ((injectiveResolution F).ι.f 0) (cokernel.π _) (cokernel.condition _)

theorem coefficients_exact : (coefficients F).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono ((injectiveResolution F).ι.f 0))
  epi_g := inferInstanceAs (Epi (cokernel.π ((injectiveResolution F).ι.f 0)))

/-- The cochain model used in the comparison with right derived sections. -/
@[expose] def resolutionDiagram : CochainComplex ((FormalEt Y)ᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ :=
  ((sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (injectiveResolution F).cochainComplex

/-- The model isomorphism before evaluation. -/
@[expose] def resolutionIso :
    (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj ((singleFunctor _ 0).obj F) ≅
      Q.obj (resolutionDiagram F) :=
  let I := injectiveResolution F
  let U := sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)
  have : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  U.rightDerivedFunctor.mapIso
    ((singleFunctorIsoCompQ _ 0).app F ≪≫ asIso (Q.map I.ι')) ≪≫
      U.rightDerivedFunctorObjIso I.cochainComplex

/-- Inclusion of the quotient into degree one. -/
@[expose] def quotientCycle :
    (coefficients F).X₃ ⟶ (injectiveResolution F).cochainComplex.X 1 :=
  let I := injectiveResolution F
  cokernel.desc (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d ≫
    (I.cochainComplexXIso 1 1 rfl).inv

theorem quotientCycle_factor :
    (injectiveResolution F).cocomplex.d 0 1 ≫
        ((injectiveResolution F).cochainComplexXIso 1 1 rfl).inv =
      (coefficients F).g ≫ quotientCycle F :=
  (cokernel.π_desc_assoc _ _ _ _).symm

theorem quotientCycle_d : quotientCycle F ≫ (injectiveResolution F).cochainComplex.d 1 2 = 0 := by
  let I := injectiveResolution F
  have := (coefficients_exact F).epi_g
  rw [← cancel_epi (coefficients F).g, ← Category.assoc, ← quotientCycle_factor,
    I.cochainComplex_d 1 2 1 2 rfl rfl]
  erw [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.d_comp_d_assoc,
    zero_comp, comp_zero]
  rfl

end Resolution

variable {W V₀ V₁ V₀₁ : FormalEt Y}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

theorem resolution_exact (h : TwoCharts (JEt Y) f₀ f₁ a b) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) :
    (h.sequence ((resolutionDiagram F)⟦(-1 : ℤ)⟧)).ShortExact := by
  let I := (injectiveResolution F).cochainComplex
  have : ∀ i, Injective ((I⟦(-1 : ℤ)⟧).X i) :=
    fun i => inferInstanceAs (Injective ((injectiveResolution F).cochainComplex.X (i + -1)))
  exact h.sequence_shortExact (I⟦(-1 : ℤ)⟧)

section Normalize

local notation "Ev" Z:arg => Functor.mapHomologicalComplex
  (Functor.obj (evaluation (FormalEt Y)ᵒᵖ (ModuleCat S)) (op Z)) (ComplexShape.up ℤ)

/-- Every overlap section gives a pair of lifts and a global quotient section. -/
theorem quotient_section (h : TwoCharts (JEt Y) f₀ f₁ a b) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S))
    (s : F.obj.obj (op V₀₁)) : ∃ q, Represents f₀ f₁ a b (coefficients F) s q := by
  let T := coefficients F
  have : Mono b := h.square.mono_snd_of_mono h.mono₀
  have : Injective T.X₂ := inferInstanceAs (Injective ((injectiveResolution F).cocomplex.X 0))
  obtain ⟨y, hy⟩ := injective_restrict_surjective b T.X₂ (T.f.hom.app (op V₀₁) s)
  have hz : T.g.hom.app (op V₀₁) (T.f.hom.app (op V₀₁) s) = 0 :=
    congrArg (fun m : T.X₁ ⟶ T.X₃ => m.hom.app (op V₀₁) s) T.zero
  obtain ⟨q, ⟨hx, hq⟩, -⟩ := h.glue T.X₃ 0 (T.g.hom.app (op V₁) y) (by
    rw [map_zero]
    exact (hz.symm.trans (congrArg (T.g.hom.app _) hy.symm)).trans
      (ConcreteCategory.congr_hom (T.g.hom.naturality b.op) y))
  exact ⟨q, 0, y, by rw [map_zero]; exact hx.symm, hq.symm,
    by erw [hy, map_zero, sub_zero]⟩

/-- The degree-zero comparison needed on one chart. -/
@[expose] def AugmentationClass (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (Z : FormalEt Y)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((chartSections Y S Z).obj ((singleFunctor _ 1).obj F)))
    (s : F.obj.obj (op Z)) : Prop :=
  HodgeTateBockstein.Represents ((Ev Z).obj ((resolutionDiagram F)⟦(-1 : ℤ)⟧)) 1
    (((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv.hom.app (op Z)
      ((coefficients F).f.hom.app (op Z) s))
    ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel
      (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (resolutionIso F)) Z).hom z)

/-- The classical coefficient comparison on a single object, with no choice of
cover or of lifts. It compares the delta functor to the rotated cone on the tail. -/
@[expose] def CoefficientComparison (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (Z : FormalEt Y) : Prop :=
  let K := (Ev Z).obj (resolutionDiagram F)
  let A := K.stupidTrunc (ComplexShape.embeddingUpIntGE 1)
  ∀ (q : (coefficients F).X₃.obj.obj (op Z)) (t : A.X 1)
    (qt : (homologyFunctor (ModuleCat.{u + 1} S) 0).obj (Q.obj (A⟦(1 : ℤ)⟧))),
    (tailInclusion K).f 1 t = (quotientCycle F).hom.app (op Z) q →
    HodgeTateBockstein.Represents (A⟦(1 : ℤ)⟧) 0 t qt →
    (homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (resolutionIso F) Z).hom
        ((chartCohomologyIso S Z F 1).inv (connecting Z (coefficients_exact F) q)) =
      (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap
        (triangleOfSESδ (cone_shortExact (tailInclusion K))) 0 1 rfl qt

/-- On the actual injective resolution the shift and coefficient signs cancel.
The only comparison required on the global chart is the coefficient formula. -/
theorem singleEdge_eq (h : TwoCharts (JEt Y) f₀ f₁ a b) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S))
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((chartSections Y S V₀₁).obj ((singleFunctor _ 1).obj F)))
    (s : F.obj.obj (op V₀₁)) (hz : AugmentationClass F V₀₁ z s)
    (hc : CoefficientComparison F W) :
    h.singleEdge F z = twoChartClass F h s := by
  obtain ⟨q, hq⟩ := h.quotient_section F s
  let K := (Ev W).obj (resolutionDiagram F)
  have hd : K.d 1 2 ((quotientCycle F).hom.app (op W) q) = 0 :=
    congrArg (fun m => (sectionsAt (JEt Y) S W).map m q) (quotientCycle_d F)
  obtain ⟨t, qt, ht, hqt⟩ := tail_lift K _ hd
  have he : ((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv ≫
      (injectiveResolution F).cochainComplex.d 0 1 = (coefficients F).g ≫ quotientCycle F := by
    erw [(injectiveResolution F).cochainComplex_d 0 1 0 1 rfl rfl, Iso.inv_hom_id_assoc]
    exact quotientCycle_factor F
  exact h.singleEdge_eq_of_coefficient (coefficients_exact F) (resolutionIso F)
    (h.resolution_exact F) ((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv.hom
    (quotientCycle F).hom (congrArg (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).map he) z s q hq hz
    (tailInclusion K) t qt hqt ht (hc q t qt ht hqt)

/-- Every overlap section gives a unique derived class via the augmentation. -/
theorem augmentation_existsUnique (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (Z : FormalEt Y)
    (s : F.obj.obj (op Z)) : ∃! z, AugmentationClass F Z z s := by
  let I := injectiveResolution F
  let j := (I.cochainComplexXIso 0 0 rfl).inv
  let x := j.hom.app (op Z) (I.ι.f 0 |>.hom.app (op Z) s)
  let K := (Ev Z).obj ((resolutionDiagram F)⟦(-1 : ℤ)⟧)
  have hd : I.ι.f 0 ≫ j ≫ I.cochainComplex.d 0 1 = 0 := by
    erw [I.cochainComplex_d 0 1 0 1 rfl rfl, Iso.inv_hom_id_assoc, ← Category.assoc,
      I.ι_f_zero_comp_complex_d, zero_comp]
  have hd₁ : ((resolutionDiagram F).d 0 1).app (op Z) x = 0 :=
    congrArg (fun m => (sectionsAt (JEt Y) S Z).map m s) hd
  have hz : K.d 1 (1 + 1) x = 0 := by
    have e : ((resolutionDiagram F)⟦(-1 : ℤ)⟧).d 1 2 = -(resolutionDiagram F).d 0 1 := by
      rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_neg, Int.negOnePow_one,
        Units.neg_smul, one_smul]
      rfl
    change (((resolutionDiagram F)⟦(-1 : ℤ)⟧).d 1 2).app (op Z) x = 0
    rw [e]
    exact (congrArg Neg.neg hd₁).trans neg_zero
  let e := (homologyFunctor (ModuleCat.{u + 1} S) 1).mapIso (atModel
    (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (resolutionIso F)) Z)
  obtain ⟨w, hw⟩ := HodgeTateBockstein.Represents.of_cocycle (C := K) (n := 1) hz
  refine ⟨e.inv w, ?_, ?_⟩
  · exact (congrArg (HodgeTateBockstein.Represents K 1 x)
      (ConcreteCategory.congr_hom e.inv_hom_id w)).mpr hw
  · intro z h
    exact (ConcreteCategory.congr_hom e.hom_inv_id z).symm.trans
      (congrArg e.inv (HodgeTateBockstein.Represents.unique h hw))

/-- Conversely every derived class in the first possible degree is represented
by a section of the sheaf via the augmentation. -/
theorem exists_augmentation (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (Z : FormalEt Y)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((chartSections Y S Z).obj ((singleFunctor _ 1).obj F))) :
    ∃ s, AugmentationClass F Z z s := by
  let I := injectiveResolution F
  let j := I.cochainComplexXIso 0 0 rfl
  let K := (Ev Z).obj ((resolutionDiagram F)⟦(-1 : ℤ)⟧)
  let G := sectionsAt (JEt Y) S Z
  let e := (homologyFunctor (ModuleCat.{u + 1} S) 1).mapIso (atModel
    (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor (resolutionIso F)) Z)
  obtain ⟨x, hx, hd⟩ := HodgeTateBockstein.Represents.exists_rep (C := K) (n := 1) (e.hom z)
  have h₀ : G.map (I.cochainComplex.d 0 1) x = 0 := by
    have he : ((resolutionDiagram F)⟦(-1 : ℤ)⟧).d 1 2 = -(resolutionDiagram F).d 0 1 := by
      rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_neg, Int.negOnePow_one,
        Units.neg_smul, one_smul]
      rfl
    change (((resolutionDiagram F)⟦(-1 : ℤ)⟧).d 1 2).app (op Z) x = 0 at hd
    rw [he] at hd
    exact neg_eq_zero.mp hd
  have h₁ : G.map (I.cocomplex.d 0 1) (G.map j.hom x) = 0 := by
    have he : I.cochainComplex.d 0 1 ≫ (I.cochainComplexXIso 1 1 rfl).hom =
        j.hom ≫ I.cocomplex.d 0 1 := by
      erw [I.cochainComplex_d 0 1 0 1 rfl rfl, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h := congrArg G.map he
    rw [G.map_comp, G.map_comp] at h
    exact (ConcreteCategory.congr_hom h x).symm.trans
      ((congrArg (G.map (I.cochainComplexXIso 1 1 rfl).hom) h₀).trans (map_zero _))
  have hex := I.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (G.map j.hom x) h₁
  have he : G.map j.inv (G.map (I.ι.f 0) s) = x :=
    (congrArg (G.map j.inv) hs).trans (ConcreteCategory.congr_hom
      ((G.map_comp j.hom j.inv).symm.trans ((congrArg G.map j.hom_inv_id).trans (G.map_id _))) x)
  exact ⟨s, (congrArg (fun t => HodgeTateBockstein.Represents K 1 t (e.hom z)) he).mpr hx⟩

local notation "Γ" V:arg => chartSections Y S V

/-- Paper: Complete, II.3.8.1.2, p. 207. The degree-one boundary followed by the
degree-two edge, under the two one-object comparison formulas. The first identifies
the augmentation with sheafification on the overlap. The second identifies the
classical coefficient boundary on the whole space. -/
theorem edge_eq_twoChartClass (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} S))) (hk : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 0).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 2).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 3).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (haug : ∀ w, AugmentationClass ((homologyFunctor _ 1).obj K) V₀₁ w
      (overlapSection _ V₀₁ w))
    (hc : CoefficientComparison ((homologyFunctor _ 1).obj K) W)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj K)) :
    (chartCohomologyIso S W _ 1).hom
      ((edgeIso (Γ W) (chartSections_ge Y S W) hk h₀₂ h₂₀ h₃₀).hom (h.chartBoundary K z)) =
        twoChartClass ((homologyFunctor _ 1).obj K) h
          ((toCohomologySheaf Y S K 1).app (op V₀₁) z) := by
  obtain ⟨w, hw, he⟩ := h.edge_boundary K hk h₀₂ h₂₀ h₃₀ z
  exact he.trans ((h.singleEdge_eq _ w _ (haug w) hc).trans
    (congrArg (twoChartClass _ h) hw))

end Normalize

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
