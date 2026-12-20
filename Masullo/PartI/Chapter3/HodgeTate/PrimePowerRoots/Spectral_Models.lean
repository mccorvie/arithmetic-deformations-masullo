module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Models_Imports
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete Proposition I.3.1.4.2, p. 81. The affine diagram and the geometric
comparisons needed for the localized Hodge–Tate spectral sequences. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.ADIV.Interpolation HodgeTateSpectral
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "t[" c "]" => algebraMap (Polynomial ℤ) Habiro c

private def modelTerm (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : Scheme.{0}) (i j : ℕ) :
    ModuleCat.{0} (localCycl p n) :=
  let O := localCycl p n
  let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
  let g := Limits.pullback.snd (specZIsTerminal.from Y) base
  let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
  let forms := (CochainComplex.single₀ _).obj (Ω.X j)
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
    (_root_.Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g forms)
  ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))

/-- The specified completed étale abutment, after base change. -/
private def modelTarget (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Descent.smoothSchemes.FullSubcategory) (d : ℕ) : ModuleCat.{0} (localCycl p n) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
    (localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧))

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section FormsDescent

variable (R : Type) [CommRing R] (Y : Scheme.{0})

local notation "bR" => Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
local notation "fZ" => specZIsTerminal.from Y
local notation "Ybase" => pullback fZ bR
local notation "gR" => pullback.snd fZ bR
local notation "qR" => pullback.fst fZ bR

/-- Preimages of affine opens of the original scheme under base change. -/
private def pulledBackOpens : (↥Y.affineOpens)ᵒᵈ ⥤ (Ybase).Opensᵒᵖ where
  obj U := op (qR ⁻¹ᵁ (OrderDual.ofDual U).val)
  map f := ((TopologicalSpace.Opens.map (qR).base).map
    (homOfLE (show _ ≤ _ from leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem pulledBack_affine (U : (↥Y.affineOpens)ᵒᵈ) :
    IsAffineOpen ((pulledBackOpens R Y).obj U).unop := by
  exact IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback fZ bR)
    (isAffineOpen_top _) (OrderDual.ofDual U).property (fun _ _ => trivial) (isAffineOpen_top _)
    (fun _ _ => trivial) (by simp [pulledBackOpens])

private theorem pulledBack_neighborhood (x : (Ybase).carrier) (U : Y.Opens) (hx : qR x ∈ U) :
    ∃ V : Y.affineOpens, qR x ∈ V.val ∧ V.val ≤ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := qR x) hx U.isOpen
  exact ⟨⟨V, hV⟩, hy, hVU⟩

private theorem pulledBack_filtered (x : (Ybase).carrier) :
    IsFiltered {i : (↥Y.affineOpens)ᵒᵈ // x ∈ ((pulledBackOpens R Y).obj i).unop} where
  nonempty := by
    obtain ⟨V, hV, _⟩ := pulledBack_neighborhood R Y x ⊤ trivial
    exact ⟨⟨OrderDual.toDual V, hV⟩⟩
  cocone_objs A B := by
    obtain ⟨V, hV, hle⟩ := pulledBack_neighborhood R Y x
      ((OrderDual.ofDual A.val).val ⊓ (OrderDual.ofDual B.val).val) ⟨A.property, B.property⟩
    exact ⟨⟨OrderDual.toDual V, hV⟩, homOfLE (hle.trans inf_le_left),
      homOfLE (hle.trans inf_le_right), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

open Stacks.Cohomology.ModuleComparison in
private theorem local_forms_acyclic {T : Type} [CommRing T] {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of T)) (U : X.Opens) (hU : IsAffineOpen U) (j : ℕ) :
    letI : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
      IsGrothendieckAbelian.enoughInjectives
    let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) (op U)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic ((Masullo.ADIV.relativeDeRhamComplex g).X j) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro n hn
  let M := g.relativeDifferentialForms (j : ℤ)
  have : M.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup (formBaseRing g) U n _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen X M U hU n hn).of_iso
    (hgroupRestrictScalarsIso ψ U n M)

/-- The diagram of untwisted forms on the preimages of affine opens. -/
private def affineOpenForms (j : ℕ) : (↥Y.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} R :=
  (coverEvaluation (pulledBackOpens R Y) (formBaseRing gR) (globalAction gR)).obj
    ((Masullo.ADIV.relativeDeRhamComplex gR).X j)

private theorem affineOpenForms_descent (j : ℕ) :
    Nonempty (derivedRow (affineOpenForms R Y j) ≅
      resolvedHypercohomology gR ((CochainComplex.single₀ _).obj
        ((Masullo.ADIV.relativeDeRhamComplex gR).X j))) := by
  let : EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing gR)) :=
    IsGrothendieckAbelian.enoughInjectives
  let M := (Masullo.ADIV.relativeDeRhamComplex gR).X j
  let h := formResolution gR ((CochainComplex.single₀ _).obj M)
  have := h.choose_spec.2.choose_spec
  exact cover_descent (pulledBackOpens R Y) (formBaseRing gR) (globalAction gR) M h.choose
    (pulledBack_filtered R Y) (fun i => local_forms_acyclic gR _ (pulledBack_affine R Y i) j)
    h.choose_spec.1 h.choose_spec.2.choose

end FormsDescent

section Twists

private theorem twist_trivial (p : Nat.Primes) (n : ℕ) [NeZero n] (j : ℕ) :
    Nonempty ((_root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)) : Type) ≃ₗ[localCycl p n] localCycl p n) := by
  let O := localCycl p n
  cases j with
  | zero => exact ⟨LinearEquiv.refl O O⟩
  | succ j =>
    let b := (conormalLine_basis p n).choose.dualBasis
    let e := b.equivFun.trans (LinearEquiv.funUnique Unit O O)
    exact ⟨(PiTensorProduct.congr (fun _ : Fin (j+1) => e)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (j+1)) O).toLinearEquiv⟩

private theorem affineOpenForms_term (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Scheme.{0}) (i j : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor _ (i : ℤ)).obj
      (derivedRow (affineOpenForms (localCycl p n) Y j)) ≅ modelTerm p n Y i j) := by
  dsimp only [modelTerm]
  let O := localCycl p n
  let g := pullback.snd (specZIsTerminal.from Y) (Spec.map (CommRingCat.ofHom (algebraMap ℤ O)))
  let M := (Masullo.ADIV.relativeDeRhamComplex g).X j
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)
  let W := H.obj (resolvedHypercohomology g ((CochainComplex.single₀ _).obj M))
  obtain ⟨e⟩ := affineOpenForms_descent O Y j
  obtain ⟨l⟩ := twist_trivial p n j
  exact ⟨H.mapIso e ≪≫ ((TensorProduct.congr (LinearEquiv.refl O W) l).trans
    (TensorProduct.rid O W)).toModuleIso.symm⟩

end Twists

section TopologyComparison

open Masullo.Complete.Globalisation CochainComplex.DerivedExtensionScalars
private theorem localFibre_zariski_etale (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {Y : Descent.smoothSchemes.FullSubcategory} (T : ThreeValues Y) :
    Nonempty (localFibre p n T.zar.sections ≅
      localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧)) := by
  let G := (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).functor
  have hc : cycl n ∈ primePowerScalars := by
    have h := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
    rwa [pow_one, ← hn] at h
  have hi : IsIso (G.map T.zariskiToEtale) :=
    TaylorBaseChange.isIso_extend_of_reduction (localPoint p n) t[cycl n]
      (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn ▸ p.property.one_lt, rfl⟩)).left
      ((localPoint_algebraMap p n (cycl n)).trans (evalLocal_cycl p n)) T.zariskiToEtale
      (zariskiToEtale_reduction T hc)
  obtain ⟨e⟩ := T.et_iso_etaleSections
  exact ⟨@asIso _ _ _ _ _ hi ≪≫ G.mapIso e⟩

end TopologyComparison


section AffineModel

open Descent.SmallCharts
open Masullo.Complete.Globalisation

attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

/-- The inclusion of the small category of smooth affine schemes in the finite-type schemes. -/
private def includeCharts : C ⥤ SchFT :=
  ObjectProperty.lift (fun Y : Descent.smoothSchemes.FullSubcategory =>
    QuasiCompact (specZIsTerminal.from Y.obj))
      (Descent.smoothSchemes.lift U smooth_U)
      (fun c => inferInstanceAs (QuasiCompact (specZIsTerminal.from (U.obj c))))

/-- Localize the original alternating Čech–Alexander diagram on smooth affine charts. -/
private def chartInput (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (localCycl p n)) ℕ :=
  equiv.functor.leftOp ⋙ Original.ordinary ⋙
    (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)

/-- Ordinary forms over the base-changed affine algebras, with geometric substitutions. -/
private def chartForms (R : Type) [CommRing R] (j : ℕ) : Cᵒᵖ ⥤ ModuleCat.{0} R :=
  equiv.functor.leftOp ⋙ Masullo.ADII.Affine.deRham ⋙
    (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
    HomologicalComplex.eval _ _ j

private def chartRan (R : Type) [CommRing R] :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ (SchFTᵒᵖ ⥤ ModuleCat.{0} R) :=
  includeCharts.op.ran

private instance chartRan_additive (R : Type) [CommRing R] : (chartRan R).Additive := by
  dsimp only [chartRan]
  infer_instance

private def chartPlus (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Plus (Cᵒᵖ ⥤ ModuleCat.{0} (localCycl p n)) :=
  diagramPlus (chartInput p n)

private instance chartPlus_connective (p : Nat.Primes) (n : ℕ) [NeZero n] :
    (chartPlus p n).IsGE 0 := by
  rw [← Plus.isGE_ι_obj_iff]
  change (Q.obj ((diagramComplex (chartInput p n)).extend ComplexShape.embeddingUpNat)).IsGE 0
  infer_instance

section ChartHomology

private def evaluationIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    F ⋙ HomologicalComplex.homologyFunctor _ _ j ≅ (diagramComplex F).homology j := by
  let D := (diagramComplex F).sc j
  let ev := evaluation Cᵒᵖ (ModuleCat.{0} R)
  refine NatIso.ofComponents (fun t => D.mapHomologyIso (ev.obj t)) ?_
  intro a b i
  change ShortComplex.homologyMap (D.mapNatTrans (ev.map i)) ≫
      (D.mapHomologyIso (ev.obj b)).hom =
    (D.mapHomologyIso (ev.obj a)).hom ≫ (ev.map i).app D.homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def homologyDiagramIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    (Plus.homologyFunctor _ j).obj (diagramPlus F) ≅
      F ⋙ HomologicalComplex.homologyFunctor _ _ j :=
  (homologyFunctorFactors _ j).app ((diagramComplex F).extend ComplexShape.embeddingUpNat) ≪≫
    (diagramComplex F).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    (evaluationIso F j).symm

end ChartHomology

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, equation (I.3.1.4.3). In the basis of the
conormal line given by the class of the cyclotomic divisor, the homology of the specialized
affine nerve identifies with the ordinary form diagram, naturally for ring substitutions.
This is the additive part of the affine Hodge–Tate comparison. -/
private theorem localChart_homology_forms (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) (j : ℕ) :
    Nonempty (chartInput p n ⋙ HomologicalComplex.homologyFunctor _ _ j ≅
      chartForms (localCycl p n) j) := by
  sorry

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. The derived right Kan extension
of the ordinary form diagram along the affine inclusion is computed on each scheme
by the derived limit of its sections on the inverse images of affine opens.
The coefficient ring here is any base change of ℤ. -/
private theorem chartForms_derivedSections (R : Type) [CommRing R] (Y : SchFT) (i j : ℕ) :
    Nonempty (((Plus.homologyFunctor _ i).obj ((chartRan R).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj (chartForms R j)))).obj (op Y) ≅
      (DerivedCategory.homologyFunctor _ (i : ℤ)).obj
        (derivedRow (affineOpenForms R Y.obj.obj j))) := by
  sorry

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. The cohomology of the derived
right Kan extension of the specialized original affine nerve computes the localized
Zariski hypercohomology of the completed affine rule. This comparison incorporates
the affine derived reduction, Zariski descent, and commutation with localization on
a quasi-compact and quasi-separated scheme. -/
private theorem chartFibre_zariskiSections (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) {Y : SchFT} (T : ThreeValues Y.obj) (d : ℕ) :
    Nonempty (((Plus.homologyFunctor _ d).obj
      ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj (chartPlus p n))).obj (op Y) ≅
      (DerivedCategory.homologyFunctor _ (d : ℤ)).obj (localFibre p n T.zar.sections)) := by
  sorry

private theorem chartRows (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (i j : ℕ) (Y : SchFT) :
    Nonempty (((Plus.homologyFunctor _ i).obj ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj (chartPlus p n))))).obj
        (op Y) ≅ modelTerm p n Y.obj.obj i j) := by
  let R := localCycl p n
  obtain ⟨e⟩ := localChart_homology_forms p n hn j
  let f := homologyDiagramIso (chartInput p n) j ≪≫ e
  let F := Plus.singleFunctor (Cᵒᵖ ⥤ ModuleCat.{0} R) 0 ⋙
    (chartRan R).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ i
  obtain ⟨g⟩ := chartForms_derivedSections R Y i j
  obtain ⟨h⟩ := affineOpenForms_term p n Y.obj.obj i j
  exact ⟨((evaluation _ _).obj (op Y)).mapIso (F.mapIso f) ≪≫ g ≪≫ h⟩

private theorem chartTotal (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (d : ℕ) (Y : SchFT) :
    Nonempty (((Plus.homologyFunctor _ d).obj
      ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj (chartPlus p n))).obj
        (op Y) ≅ modelTarget p n Y.obj d) := by
  obtain ⟨T⟩ := exists_threeValues Y.obj
  obtain ⟨e⟩ := chartFibre_zariskiSections p n hn T d
  obtain ⟨f⟩ := localFibre_zariski_etale p n hn T
  exact ⟨e ≪≫ (DerivedCategory.homologyFunctor _ (d : ℤ)).mapIso f⟩

private theorem objectwise_model (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (Y : SchFT) :
    let O := localCycl p n
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ modelTerm p n Y.obj.obj i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (modelTarget p n Y.obj d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  let ev := (evaluation SchFTᵒᵖ (ModuleCat.{0} (localCycl p n))).obj (op Y)
  obtain ⟨E, h₂, hF⟩ := evaluated_hypercohomology (chartRan _) (chartPlus p n) ev
    (modelTarget p n Y.obj) (fun d => chartTotal p n hn d Y)
  exact ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ (chartRows p n hn i j Y).some⟩, hF⟩


/-- Paper: Complete Proposition I.3.1.4.2, p. 81, equation (I.3.1.4.7). The
objectwise truncation construction with the ordinary twisted form cohomology and the
localized completed étale abutment. -/
public theorem objectwise_from_charts (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (Y : SchFT) :
    let O := localCycl p n
    let P := fun i j : ℕ =>
      let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
      let g := pullback.snd (specZIsTerminal.from Y.obj.obj) base
      let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
      let forms := (CochainComplex.single₀ _).obj (Ω.X j)
      let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
        (resolvedHypercohomology g forms)
      ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))
    let M := fun d : ℕ => (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (d : ℤ)).obj
      (localFibre p n ((Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧))
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (M d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  exact objectwise_model p n hn Y

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The same construction in the
abelian category of contravariant diagrams gives natural comparisons and filtrations. -/
public theorem natural_from_charts (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    let O := localCycl p n
    let P₀ := fun (i j : ℕ) (Y : SchFT) =>
      let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
      let g := pullback.snd (specZIsTerminal.from Y.obj.obj) base
      let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
      let forms := (CochainComplex.single₀ _).obj (Ω.X j)
      let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
        (resolvedHypercohomology g forms)
      ModuleCat.of O (H ⊗[O] _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ)))
    let T₀ := fun (d : ℕ) (Y : SchFT) =>
      (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (d : ℤ)).obj
        (localFibre p n ((Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧))
    ∃ (P : ℕ → ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O))
      (T : ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O)),
      (∀ (i j : ℕ) (Y : SchFT), Nonempty ((P i j).obj (op Y) ≅ P₀ i j Y)) ∧
      (∀ (d : ℕ) (Y : SchFT), Nonempty ((T d).obj (op Y) ≅ T₀ d Y)) ∧
      ∃ E : E₂CohomologicalSpectralSequenceNat (SchFTᵒᵖ ⥤ ModuleCat.{0} O),
        (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
        ∀ d : ℕ, ∃ (F : ℕ → Subobject (T d)) (hF : Antitone F), F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
          ∀ i j : ℕ, i + j = d →
            Nonempty ((E.page (d+2)).X (i, j) ≅ cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let G := chartRan (localCycl p n)
  let K := chartPlus p n
  obtain ⟨E, h₂, hF⟩ := diagram_hypercohomology G K
  exact ⟨fun i j => (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj K))),
    fun d => (Plus.homologyFunctor _ d).obj (G.rightDerivedFunctorPlus.obj K),
    chartRows p n hn, chartTotal p n hn, E, h₂, hF⟩

end AffineModel

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
