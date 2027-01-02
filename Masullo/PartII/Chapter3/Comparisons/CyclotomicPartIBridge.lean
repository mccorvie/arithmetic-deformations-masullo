module

public import Masullo.PartII.Chapter3.Comparisons.CyclotomicPartIBridgeEnvelope
import Masullo.Foundations.ChartSite.NormalizedLimit
import StacksFrontier.Homology.HomologyColimit
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The affine comparison for prime-power fractions

Complete II.3.3.3.3, pp. 180–181. Descend the normalized comparison through the
presentation colimit, then apply the derived cyclotomic completion unit.
-/

public section
noncomputable section
namespace Masullo.ADIV.CyclotomicPartI

open CategoryTheory Limits ADII ADII.Hab ADII.Affine
open AlgebraicTopology
open Masullo.PartII.Chapter2
open Masullo.PartII.Chapter3.UncompletedHodgeTate (CyclotomicBase)
open CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sm" => smoothRings.FullSubcategory

variable {G : AllOrders.Prism S} {N : AllOrders.Normalized G}

local notation "Res" => ModuleCat.restrictScalars (algebraMap S Habiro)
local notation "HMod" => modules Habiro ⋙ Res
local notation "PP" => AllOrders.Choice.primePower
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat S)

section Cofinality

/-- Paper: Complete II.3.3.3.3, p. 181. The Part I generating sets as presentations
of the Part II residue algebra. -/
@[expose] def charts (b : CyclotomicBase G N) (R : Sm) :
    generatingSets R.obj ⥤ Presentation (S ⧸ G.I) where
  obj := chart b R
  map {V W} i := relabel b (𝟙 R) V W (fun _ h => leOfHom i h)
  map_id _ := Presentation.Hom.ext rfl
  map_comp _ _ := Presentation.Hom.ext rfl

/-- Paper: Complete II.3.3.3.3, p. 181. The inclusion in the category computing
the pointwise left Kan extension at R. -/
@[expose] def inclusion (b : CyclotomicBase G N) (R : Sm) :
    generatingSets R.obj ⥤ CostructuredArrow (Presentation.projection (S ⧸ G.I)) (base b R) where
  obj V := CostructuredArrow.mk (Y := chart b R V) (𝟙 (base b R))
  map i := CostructuredArrow.homMk ((charts b R).map i) (Category.comp_id _)
  map_id V := CostructuredArrow.hom_ext _ _ ((charts b R).map_id V)
  map_comp i j := CostructuredArrow.hom_ext _ _ ((charts b R).map_comp i j)

/-- Paper: Complete II.3.3.3.3, p. 181. Any incoming presentation factors through one
of these constant lifts by adjoining the finitely many image labels. -/
theorem inclusion_final (b : CyclotomicBase G N) (R : Sm) : (inclusion b R).Final := by
  classical
  have := generatingSets_filtered R
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {d V} s t => ?_)
  · obtain ⟨W⟩ := (generatingSets_filtered R).nonempty
    let g : d.left.R.ring → R.obj := SmoothAlgebra.map d.hom
    let Z := W.val ∪ d.left.V.image g
    have h : (W.val : Set R.obj) ⊆ (Z : Set R.obj) := Finset.subset_union_left
    let V : generatingSets R.obj := ⟨Z, top_unique
      (W.property.symm.trans_le (Algebra.adjoin_mono h))⟩
    let u : d.left ⟶ chart b R V :=
      ⟨d.hom, fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem g hx)⟩
    exact ⟨V, ⟨CostructuredArrow.homMk u (Category.comp_id d.hom)⟩⟩
  · have he : s = t := CostructuredArrow.hom_ext _ _
      (Presentation.Hom.ext ((Category.comp_id _).symm.trans
        ((CostructuredArrow.w s).trans ((CostructuredArrow.w t).symm.trans (Category.comp_id _)))))
    exact ⟨V, 𝟙 V, by rw [he]⟩

/-- Paper: Complete II.3.3.3.3, pp. 180–181. The actual normalized Part II complex,
with no derived completion at q = 1. -/
@[expose] def affine (b : CyclotomicBase G N) : Sm ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
  baseFunctor b ⋙ (smoothCochains N PP).asFunctor

/-- Paper: Complete II.3.3.3.3, p. 181. The canonical cocone of normalized complexes. -/
@[expose] def presentations (b : CyclotomicBase G N) (R : Sm) :
    Cocone (charts b R ⋙ (presentationCochains N PP).asFunctor) where
  pt := (affine b).obj R
  ι :=
    { app := fun V => (presentationToSmooth N PP).app (chart b R V)
      naturality := fun V W i => by
        have e := (presentationToSmooth N PP).naturality ((charts b R).map i)
        change _ ≫ _ = _ ≫ (smoothCochains N PP).asFunctor.map (𝟙 (base b R)) at e
        erw [CategoryTheory.Functor.map_id, Category.comp_id] at e
        exact e.trans (Category.comp_id _).symm }

/-- Paper: Complete II.3.3.3.3, p. 181. In every degree the Kan extension unit
exhibits the filtered colimit, hence also the colimit of complexes. -/
def presentationsColimit (b : CyclotomicBase G N) (R : Sm) :
    IsColimit (presentations b R) := by
  have := inclusion_final b R
  refine HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)
  let D := (presentationCochains N PP).X n
  let L := Presentation.projection (S ⧸ G.I)
  let E := Functor.LeftExtension.mk (L.lan.obj D) (L.lanUnit.app D)
  have h : IsColimit (E.coconeAt (base b R)) :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (L.lanUnit.app D) _
  refine IsColimit.ofIsoColimit
    ((Functor.Final.isColimitWhiskerEquiv (inclusion b R) _).symm h)
    (Cocone.ext (Iso.refl _) (fun V => ?_))
  change ((L.lanUnit.app D).app (chart b R V) ≫
    (L.lan.obj D).map (𝟙 (base b R))) ≫ 𝟙 _ =
      ((L.lanAdjunction (ModuleCat.{0} S)).unit.app D).app _
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Functor.lanAdjunction_unit]

end Cofinality
local notation "Total" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (HMod) ⋙ Alt

section Normalization

private def compareNorm {B : Type} [CommRing B] {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (ModuleCat.{0} B)) :
    (normalizedCochains F).asFunctor ⟶ F ⋙ alternatingCofaceMapComplex (ModuleCat B) where
  app d := (Foundations.ChartSite.NormalizedLimit.normalizedCochainsEval F d).hom ≫
    Foundations.ChartSite.NormalizedLimit.inclusion (F.obj d)
  naturality _ _ _ := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem compareNorm_quasi {B : Type} [CommRing B] {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (ModuleCat.{0} B)) (d : D) :
    QuasiIso ((compareNorm F).app d) := by
  have := Foundations.ChartSite.NormalizedLimit.inclusion_quasiIso (F.obj d)
  exact quasiIso_comp (Foundations.ChartSite.NormalizedLimit.normalizedCochainsEval F d).hom
    (Foundations.ChartSite.NormalizedLimit.inclusion (F.obj d))

local notation "II(" M ")" => Presentation.completedAlgebras M PP ⋙
  Masullo.PartII.Chapter2.cosimplicialModule

/-- Paper: Complete II.3.3.3.3, pp. 180–181. Include the normalized complex and use
the inverse of multiplication on the completed envelopes. -/
def stageComparison (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    (presentationCochains N PP).asFunctor.obj (chart b R V) ⟶
      (Total).obj (cech habiroData (stage R V)) :=
  (compareNorm (II(N))).app (chart b R V) ≫ (Alt).map (nerve b R V).inv

/-- The normalization inclusion is a homotopy equivalence by dual Dold–Kan. -/
theorem stageComparison_quasiIso (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    QuasiIso (stageComparison b R V) := by
  have := compareNorm_quasi (II(N)) (chart b R V)
  exact quasiIso_comp ((compareNorm (II(N))).app (chart b R V)) ((Alt).map (nerve b R V).inv)

/-- The normalized comparison respects each change of presentation. -/
theorem stageComparison_natural (b : CyclotomicBase G N) {R T : Sm} (f : R ⟶ T)
    (V : generatingSets R.obj) (W : generatingSets T.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (presentationCochains N PP).asFunctor.map (relabel b f V W hw) ≫ stageComparison b T W =
      stageComparison b R V ≫ (Total).map (Hab.stageMap habiroData f V W hw) := by
  let g := relabel b f V W hw
  let u := Functor.whiskerRight (Hab.stageMap habiroData f V W hw) (HMod)
  have h : (II(N)).map g ≫ (nerve b T W).inv = (nerve b R V).inv ≫ u := by
    apply (cancel_epi (nerve b R V).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← nerve_natural, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hn := (compareNorm (II(N))).naturality g
  unfold stageComparison
  erw [← Category.assoc, hn, Category.assoc, Category.assoc]
  exact congrArg ((compareNorm (II(N))).app (chart b R V) ≫ ·)
    (((Alt).map_comp _ _).symm.trans ((congrArg (Alt).map h).trans ((Alt).map_comp _ _)))

end Normalization

section Descent

private theorem preservesModules (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (modules Habiro) := by
  have h : PreservesFilteredColimits (modules Habiro ⋙ forget (ModuleCat Habiro)) :=
    inferInstanceAs (PreservesFilteredColimits
      ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙ Under.forget _ ⋙
        forget CommRingCat.{0}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat Habiro))

private def totalColimit (R : Sm) :
    IsColimit ((Total).mapCocone (colimit.cocone (Hab.stages habiroData R))) := by
  have := generatingSets_filtered R
  have := preservesModules (generatingSets R.obj)
  refine HomologicalComplex.isColimitOfEval _ _ fun n => ?_
  exact isColimitOfPreserves (HMod)
    (isColimitOfPreserves ((evaluation _ _).obj (SimplexCategory.mk n))
      (colimit.isColimit (Hab.stages habiroData R)))

private theorem quasiDesc {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J]
    {D E : J ⥤ CochainComplex (ModuleCat.{0} B) ℕ} {c : Cocone D} {d : Cocone E}
    (hc : IsColimit c) (hd : IsColimit d) (u : D ⟶ E) (hu : ∀ i, QuasiIso (u.app i)) :
    QuasiIso (hc.map d u) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape J H :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ _
  let v : D ⋙ H ⟶ E ⋙ H := Functor.whiskerRight u H
  have (i : J) : IsIso (v.app i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hu i) n)
  have : IsIso v := NatIso.isIso_of_isIso_app _
  let p := isColimitOfPreserves H hc
  let q := isColimitOfPreserves H hd
  let e := p.coconePointsIsoOfNatIso q (asIso v)
  have he : H.map (hc.map d u) = e.hom := by
    refine p.hom_ext fun i => ?_
    change H.map (c.ι.app i) ≫ H.map (hc.map d u) = _
    rw [← Functor.map_comp, hc.ι_map, Functor.map_comp]
    exact (p.ι_map (H.mapCocone d) v i).symm
  change IsIso (H.map (hc.map d u))
  rw [he]
  infer_instance

private def stageMaps (b : CyclotomicBase G N) (R : Sm) :
    charts b R ⋙ (presentationCochains N PP).asFunctor ⟶ Hab.stages habiroData R ⋙ Total where
  app V := stageComparison b R V
  naturality V W i := stageComparison_natural b (𝟙 R) V W (fun _ h => leOfHom i h)

/-- Paper: Complete II.3.3.3.3, p. 181. Descend to the total complex of the
degreewise colimit of the Part I envelopes. -/
def comparisonMap (b : CyclotomicBase G N) (R : Sm) :
    (affine b).obj R ⟶ (Total).obj (Hab.common habiroData R) :=
  (presentationsColimit b R).map ((Total).mapCocone (colimit.cocone (Hab.stages habiroData R)))
    (stageMaps b R)

/-- The actual Kan extension units are taken to the comparison on their own labels. -/
theorem comparisonMap_leg (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    (presentationToSmooth N PP).app (chart b R V) ≫ comparisonMap b R =
      stageComparison b R V ≫ (Total).map (colimit.ι (Hab.stages habiroData R) V) :=
  (presentationsColimit b R).ι_map _ (stageMaps b R) V

/-- Paper: Complete II.3.3.3.3, p. 181. Exact filtered colimits preserve the
normalization quasi-isomorphism. -/
theorem comparisonMap_quasiIso (b : CyclotomicBase G N) (R : Sm) :
    QuasiIso (comparisonMap b R) := by
  have := generatingSets_filtered R
  exact quasiDesc (presentationsColimit b R) (totalColimit R) (stageMaps b R)
    (stageComparison_quasiIso b R)

private theorem paste {C : Type*} [Category* C] {X Y P Q M L : C}
    {i : X ⟶ P} {j : Y ⟶ Q} {f : P ⟶ Q} {g : M ⟶ L}
    {u : X ⟶ Y} {v : X ⟶ M} {w : Y ⟶ L} {s : P ⟶ M} {t : Q ⟶ L}
    (hi : i ≫ f = u ≫ j) (hs : i ≫ s = v) (ht : j ≫ t = w)
    (h : u ≫ w = v ≫ g) : i ≫ f ≫ t = i ≫ s ≫ g := by
  rw [← Category.assoc, hi, Category.assoc, ht, h, ← Category.assoc, hs]

/-- Paper: Complete II.3.3.3.3, p. 180. The map of total complexes is natural
even when several generators acquire the same image. -/
def comparison (b : CyclotomicBase G N) :
    affine b ⟶ commonFunctor habiroData ⋙ Total where
  app := comparisonMap b
  naturality R T f := by
    apply (presentationsColimit b R).hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    refine paste ((presentationToSmooth N PP).naturality (relabel b f V W hw)).symm
      (comparisonMap_leg b R V) (comparisonMap_leg b T W) ?_
    let K := (Total)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ K.map (colimit.ι (Hab.stages habiroData T) W))
        (stageComparison_natural b f V W hw)).trans
        ((Category.assoc _ _ _).trans ((congrArg (stageComparison b R V ≫ ·)
          (((K.map_comp _ _).symm.trans (congrArg K.map
            (Hab.ι_commonMap habiroData f V W hw).symm)).trans (K.map_comp _ _))).trans
              (Category.assoc _ _ _).symm)))

end Descent

section Derived

private def altRestriction (X : CosimplicialObject (ModuleCat.{0} Habiro)) :
    (Alt).obj (X ⋙ Res) ≅
      ((Res).mapHomologicalComplex (.up ℕ)).obj
        ((alternatingCofaceMapComplex (ModuleCat Habiro)).obj X) := by
  symm
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  · intro i j h
    obtain rfl : i+1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ((Alt).obj (X ⋙ Res)).d i (i+1) = (Res).map
      (((alternatingCofaceMapComplex (ModuleCat Habiro)).obj X).d i (i+1))
    refine (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (X ⋙ Res)) i).trans ?_
    refine Eq.trans ?_ (congrArg (Res).map
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i)).symm
    simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl

/-- The alternating cofaces commute with restriction from ℋ to ℤ[q]. -/
def restriction :
    commonFunctor habiroData ⋙ Total ≅
      totalComplexFunctor habiroData ⋙ (Res).mapHomologicalComplex (.up ℕ) :=
  NatIso.ofComponents (fun R => altRestriction (Hab.cosimplicialModule habiroData R)) (by
    intro R T f
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private def restrictDerived :
    (Res).mapHomologicalComplex (.up ℕ) ⋙ representedBy ≅
      representedBy ⋙ (Res).mapDerivedCategory :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
        (Res) K ComplexShape.embeddingUpNat).symm)
      (fun f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
        (Res) _ f ComplexShape.embeddingUpNat) :
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro) ⋙
          (Res).mapHomologicalComplex (.up ℤ) ≅
        (Res).mapHomologicalComplex (.up ℕ) ⋙
          ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} S)).symm
    DerivedCategory.Q ≪≫
    Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro))
      (Res).mapDerivedCategoryFactors.symm

/-- Paper: Complete II.3.3.3.3, pp. 180–181. The Part II Kan extension computes
the underlying ℤ[q]-complex of the Part I totalization, before its final completion. -/
def totalIso (b : CyclotomicBase G N) :
    affine b ⋙ representedBy ≅ derivedTotalFunctor habiroData ⋙ (Res).mapDerivedCategory := by
  let u := Functor.whiskerRight (comparison b) representedBy
  have hi (R : Sm) : IsIso (u.app R) := by
    change IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (comparisonMap b R) ComplexShape.embeddingUpNat))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]
    exact comparisonMap_quasiIso b R
  have : IsIso u := NatIso.isIso_of_isIso_app _
  exact asIso u ≪≫ Functor.isoWhiskerRight restriction representedBy ≪≫
    Functor.isoWhiskerLeft (totalComplexFunctor habiroData) restrictDerived

/-- Paper: Complete II.3.3.3.3, p. 180. Identify the Part II normalized colimit
with the restriction of the prime-power Adams model. -/
def adamsIso (b : CyclotomicBase G N) :
    affine b ⋙ representedBy ≅ cyclotomicCohomology ⋙ (Res).mapDerivedCategory :=
  totalIso b ≪≫ Functor.isoWhiskerRight nerveComparisonDerived (Res).mapDerivedCategory

/-- Paper: Complete II.3.3.3.3, p. 180. From Part II to Part I, with scalars
restricted along ℤ[q] → ℋ. No further h-completion is taken. -/
def partIComparison (b : CyclotomicBase G N) :
    affine b ⋙ representedBy ≅ habiroCohomology ⋙ (Res).mapDerivedCategory :=
  adamsIso b ≪≫ Functor.isoWhiskerRight cyclotomicComparison (Res).mapDerivedCategory

/-- The map is precisely the one from totalization followed by the completion unit. -/
theorem partIComparison_hom (b : CyclotomicBase G N) :
    (partIComparison b).hom = (totalIso b).hom ≫
      Functor.whiskerRight habiroCohomologyUnit (Res).mapDerivedCategory := by
  rw [partIComparison, adamsIso, cyclotomicComparison_def]
  apply NatTrans.ext
  funext R
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app_assoc]

end Derived

section HabiroScalars

local notation "RCh" => Functor.mapHomologicalComplex (Res) (ComplexShape.up ℕ)
local notation "HAlg" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (modules Habiro)
local notation "NH" => HomologicalComplex.asFunctor (normalizedCochains (HAlg))
local notation "AH" => HAlg ⋙ alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "NS" => HomologicalComplex.asFunctor
  (normalizedCochains (𝟭 (CosimplicialObject (ModuleCat S))))

open Foundations.ChartSite (cosimplicialNormSubmodule mem_cosimplicialNormSubmodule_succ)

private theorem norm_mem (X : CosimplicialObject (ModuleCat.{0} Habiro)) (n : ℕ)
    (x : X.obj (.mk n)) :
    x ∈ cosimplicialNormSubmodule (X ⋙ Res) n ↔ x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact (mem_cosimplicialNormSubmodule_succ (X ⋙ Res) n x).trans
      (mem_cosimplicialNormSubmodule_succ X n x).symm

private def normalizedRestriction (D : CosimplicialObject (CommAlgCat.{0} Habiro)) :
    (NS).obj (D ⋙ HMod) ≅ (RCh).obj ((NH).obj D) := by
  let X := (HAlg).obj D
  let e (n : ℕ) : ((NS).obj (D ⋙ HMod)).X n ≃ₗ[S] ((RCh).obj ((NH).obj D)).X n :=
    { toFun := fun x => ⟨x.val, (norm_mem X n x.val).mp x.property⟩
      invFun := fun x => ⟨x.val, (norm_mem X n x.val).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) ?_
  intro i j hij
  let u := (compareNorm (𝟭 (CosimplicialObject (ModuleCat S)))).app (D ⋙ HMod) ≫
    (altRestriction X).hom
  let v := (RCh).map ((compareNorm (HAlg)).app D)
  have he (n : ℕ) : (e n).toModuleIso.hom ≫ v.f n = u.f n :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hm : Mono (v.f j) := (ModuleCat.mono_iff_injective _).mpr fun _ _ h => Subtype.ext h
  apply (cancel_mono (v.f j)).mp
  erw [Category.assoc, ← v.comm i j, ← Category.assoc, he i,
    Category.assoc _ (e j).toModuleIso.hom, he j]
  exact u.comm i j

/-- Paper: Complete II.3.3.3.3, p. 180. The identification on joint kernels of
codegeneracies, before passing to alternating cochains. -/
def normalizedStage (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    (presentationCochains N PP).asFunctor.obj (chart b R V) ≅
      (RCh).obj ((NH).obj (cech habiroData (stage R V))) :=
  Foundations.ChartSite.NormalizedLimit.normalizedCochainsEval
    (Presentation.completedAlgebras N PP ⋙ Masullo.PartII.Chapter2.cosimplicialModule)
    (chart b R V) ≪≫
  (Foundations.ChartSite.NormalizedLimit.normalizedCochainsEval
    (𝟭 (CosimplicialObject (ModuleCat S))) ((Presentation.completedAlgebras N PP ⋙
      Masullo.PartII.Chapter2.cosimplicialModule).obj (chart b R V))).symm ≪≫
  (NS).mapIso (nerve b R V).symm ≪≫ normalizedRestriction _

/-- The maps on normalized complexes respect all substitutions on labels. -/
theorem normalizedStage_natural (b : CyclotomicBase G N) {R T : Sm} (f : R ⟶ T)
    (V : generatingSets R.obj) (W : generatingSets T.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (presentationCochains N PP).asFunctor.map (relabel b f V W hw) ≫ (normalizedStage b T W).hom =
      (normalizedStage b R V).hom ≫ (RCh).map ((NH).map (Hab.stageMap habiroData f V W hw)) := by
  let g := relabel b f V W hw
  let u := Functor.whiskerRight (Hab.stageMap habiroData f V W hw) (HMod)
  have h : (Presentation.completedAlgebras N PP ⋙
      Masullo.PartII.Chapter2.cosimplicialModule).map g ≫ (nerve b T W).inv =
      (nerve b R V).inv ≫ u := by
    apply (cancel_epi (nerve b R V).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← nerve_natural, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (.mk n)) h) x.val

/-- Paper: Complete II.3.3.3.3, p. 181. The filtered diagram of normalized complexes
with the ℋ-action from the factorial completions. -/
@[expose] def normalizedDiagram (R : Sm) :
    generatingSets R.obj ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  Hab.stages habiroData R ⋙ NH

private def normalizedStages (b : CyclotomicBase G N) (R : Sm) :
    charts b R ⋙ (presentationCochains N PP).asFunctor ≅ normalizedDiagram R ⋙ RCh :=
  NatIso.ofComponents (normalizedStage b R) fun {V W} i =>
    normalizedStage_natural b (𝟙 R) V W (fun _ h => leOfHom i h)

/-- Paper: Complete II.3.3.3.3, p. 181. The actual complex of Part II, lifted to
ℋ-modules by the chartwise identifications, agrees after restriction in every degree. -/
def normalizedColimit (b : CyclotomicBase G N) (R : Sm) :
    (affine b).obj R ≅ (RCh).obj (colimit (normalizedDiagram R)) :=
  (presentationsColimit b R).coconePointsIsoOfNatIso
    (isColimitOfPreserves (RCh) (colimit.isColimit (normalizedDiagram R))) (normalizedStages b R)

private def habiroColimit (R : Sm) :
    IsColimit ((AH).mapCocone (colimit.cocone (Hab.stages habiroData R))) := by
  have := generatingSets_filtered R
  have := preservesModules (generatingSets R.obj)
  refine HomologicalComplex.isColimitOfEval _ _ fun n => ?_
  exact isColimitOfPreserves (modules Habiro)
    (isColimitOfPreserves ((evaluation _ _).obj (SimplexCategory.mk n))
      (colimit.isColimit (Hab.stages habiroData R)))

/-- Paper: Complete II.3.3.3.3, p. 181. The ℋ-linear map from the normalized colimit
to the totalization of the degreewise colimit. -/
def normalizedTotal (R : Sm) :
    colimit (normalizedDiagram R) ⟶ (totalComplexFunctor habiroData).obj R :=
  (colimit.isColimit (normalizedDiagram R)).map
    ((AH).mapCocone (colimit.cocone (Hab.stages habiroData R)))
    (Functor.whiskerLeft (Hab.stages habiroData R) (compareNorm (HAlg)))

/-- The change from normalized to alternating cochains is an equivalence over ℋ. -/
theorem normalizedTotal_quasiIso (R : Sm) : QuasiIso (normalizedTotal R) := by
  have := generatingSets_filtered R
  exact quasiDesc (colimit.isColimit (normalizedDiagram R)) (habiroColimit R)
    (Functor.whiskerLeft (Hab.stages habiroData R) (compareNorm (HAlg)))
    (fun V => compareNorm_quasi (HAlg) _)

private theorem normalized_leg (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    (presentationToSmooth N PP).app (chart b R V) ≫ (normalizedColimit b R).hom =
      (normalizedStage b R V).hom ≫ (RCh).map (colimit.ι (normalizedDiagram R) V) :=
  (presentationsColimit b R).ι_map
    ((RCh).mapCocone (colimit.cocone (normalizedDiagram R))) (normalizedStages b R).hom V

private theorem total_leg (R : Sm) (V : generatingSets R.obj) :
    colimit.ι (normalizedDiagram R) V ≫ normalizedTotal R =
      (compareNorm (HAlg)).app (cech habiroData (stage R V)) ≫
        (AH).map (colimit.ι (Hab.stages habiroData R) V) :=
  (colimit.isColimit (normalizedDiagram R)).ι_map
    ((AH).mapCocone (colimit.cocone (Hab.stages habiroData R)))
    (Functor.whiskerLeft (Hab.stages habiroData R) (compareNorm (HAlg))) V

/-- The ℋ-linear totalization map restricts to the actual comparison of Part II
complexes. This equality holds before inverting quasi-isomorphisms. -/
theorem normalizedTotal_restrict (b : CyclotomicBase G N) (R : Sm) :
    (normalizedColimit b R).hom ≫ (RCh).map (normalizedTotal R) =
      comparisonMap b R ≫ restriction.hom.app R := by
  apply (presentationsColimit b R).hom_ext
  intro V
  erw [← Category.assoc, normalized_leg, Category.assoc, ← Functor.map_comp,
    total_leg, ← Category.assoc _ (comparisonMap b R), comparisonMap_leg]
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Paper: Complete II.3.3.3.3, p. 180. The comparison over ℋ itself, starting
from the normalized filtered colimit. The last map is the Part I completion unit. -/
def habiroLinearComparison (R : Sm) :
    representedBy.obj (colimit (normalizedDiagram R)) ≅ habiroCohomology.obj R := by
  have hi : IsIso (representedBy.map (normalizedTotal R)) := by
    change IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (normalizedTotal R) ComplexShape.embeddingUpNat))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]
    exact normalizedTotal_quasiIso R
  exact asIso (representedBy.map (normalizedTotal R)) ≪≫
    nerveComparisonDerived.app R ≪≫ cyclotomicComparison.app R

end HabiroScalars

section Completion

/-- Paper: Complete II.3.3.3.3, p. 180. At every precision the base ideal and
the ideal defining the Part I derived quotient both give (h^r [r]_q!). -/
theorem completionLevels (b : CyclotomicBase G N) (r : ℕ) :
    G.I ^ r * AllOrders.factorialIdeal G r = Ideal.span {h ^ r * d r} ∧
      Ideal.span {algebraMap S Habiro (Hab.a r)} =
        Ideal.span {algebraMap S Habiro (h ^ r * d r)} := by
  constructor
  · rw [b.equation, weight_cyclotomic N b.generator, cyclotomicFactorial_eq,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    rfl
  · rw [Hab.a_eq, neg_pow, mul_assoc, map_mul]
    exact Ideal.span_singleton_mul_left_unit
      (((isUnit_neg_one (α := S)).pow r).map (algebraMap S Habiro)) _

/-- The transition maps in the printed factorial tower exist in every degree. -/
theorem factorial_dvd (r : ℕ) : h ^ r * d r ∣ h ^ (r + 1) * d (r + 1) := by
  apply mul_dvd_mul (h_pow_dvd_succ r)
  rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ]
  exact dvd_mul_right _ _

private def idealTower (I : ℕ → Ideal Habiro) (hi : ∀ r, I (r+1) ≤ I r) :
    ℕᵒᵖ ⥤ ModuleCat.{0} Habiro :=
  Functor.ofOpSequence (X := fun r => ModuleCat.of Habiro (Habiro ⧸ I r))
    (fun r => ModuleCat.ofHom (Ideal.Quotient.factorₐ Habiro (hi r)).toLinearMap)

private theorem idealTower_congr {I J : ℕ → Ideal Habiro}
    (hi : ∀ r, I (r+1) ≤ I r) (hj : ∀ r, J (r+1) ≤ J r) (he : I = J) :
    idealTower I hi = idealTower J hj := by
  subst J
  rfl

/-- Paper: Complete II.3.3.3.3, p. 180. The derived quotients agree as inverse
systems, including the transition maps and the quotient at precision zero. -/
theorem completionTower (b : CyclotomicBase G N) (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    derivedQuotientTower K Hab.a a_dvd_succ =
      derivedQuotientTower K (fun r => h ^ r * d r) factorial_dvd := by
  have he : quotientTower Hab.a a_dvd_succ =
      quotientTower (fun r => h ^ r * d r) factorial_dvd :=
    idealTower_congr (I := fun r => Ideal.span {algebraMap S Habiro (Hab.a r)})
      (J := fun r => Ideal.span {algebraMap S Habiro (h ^ r * d r)})
      (fun r => Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (a_dvd_succ r)))
      (fun r => Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (factorial_dvd r)))
      (funext fun r => (completionLevels b r).2)
  unfold derivedQuotientTower
  rw [he]

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete II.3.3.3.3, pp. 180–181. The normalized prime-power complex
of II.2.3.1 compares naturally to the Part I derived limit of I.1.6.1.1, with
restriction along ℤ[q] → ℋ. The second equivalence records the ℋ-linear lift. -/
theorem cyclotomicPartIBridge (b : CyclotomicBase G N) :
    Nonempty (affine b ⋙ representedBy ≅ habiroCohomology ⋙ (Res).mapDerivedCategory) ∧
    ∀ R : Sm, Nonempty (representedBy.obj (colimit (normalizedDiagram R)) ≅
      habiroCohomology.obj R) ∧
      Pretriangulated.IsDerivedLimit (derivedQuotientTower (derivedTotal habiroData R)
        (fun r => h ^ r * d r) factorial_dvd) (habiroCohomology.obj R) := by
  refine ⟨⟨partIComparison b⟩, fun R => ⟨⟨habiroLinearComparison R⟩, ?_⟩⟩
  rw [← completionTower b]
  exact habiroCohomology_isCyclotomicCompletion R

/-- The stated comparison is realized by the normalized cyclotomic prism on ℤ[q]. -/
theorem cyclotomicPartIBridge_exists :
    ∃ (P : AllOrders.Prism S) (M : AllOrders.Normalized P) (b : CyclotomicBase P M),
      Nonempty (affine b ⋙ representedBy ≅ habiroCohomology ⋙ (Res).mapDerivedCategory) := by
  obtain ⟨P, M, b⟩ := PartII.Chapter3.UncompletedHodgeTate.exists_cyclotomicBase
  exact ⟨P, M, b, (cyclotomicPartIBridge b).1⟩

end Completion

end Masullo.ADIV.CyclotomicPartI
