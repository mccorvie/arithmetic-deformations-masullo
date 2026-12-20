module

public import Masullo.AppendixA.Globalisation.EtaleDescent
import Masullo.AppendixA.Globalisation.FramedTheoremExact_Imports

/-! The comparison of the totalizations in Complete (A.5.8.28). The derived
diagram is represented by sections of the global sheaf complex on the special
fibres of the levels. Its product projections are the actual restrictions
followed by the framed chart comparisons. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI (Chart)
open Masullo.ADI.AffineDiagram (qis)
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences derivedConst)
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => qis Sh
local notation "L" => MorphismProperty.Q (diagramEquivalences W SimplexCategory)
local notation "Δconst" => derivedConst W SimplexCategory

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem A.5.8.22, p. 557. An étale hypercover of the
smooth scheme, with the affine summands and their chosen étale coordinates
in each degree of (A.5.8.28). The augmentation in the small étale site is
given by the structure maps to its terminal object. -/
structure FramedEtaleHypercover (f : X ⟶ Spec (CommRingCat.of S)) where
  /-- The simplicial scheme over the base. -/
  cover : SimplexCategoryᵒᵖ ⥤ X.Etale
  /-- The matching maps are étale-locally surjective. -/
  fills : localFill cover
  /-- The set of affine summands in each degree. -/
  index : SimplexCategory → Type
  /-- The framed affine charts over the base. -/
  chart : ∀ n, index n → EtaleChartOver f
  /-- The inclusions of the summands. -/
  inclusion : ∀ n i,
    @Scheme.Etale.mk _ _ (chart n i).map (chart n i).etale ⟶ cover.obj (op n)
  /-- The inclusions exhibit a disjoint union of schemes. -/
  coproduct : ∀ n, Nonempty (IsColimit
    (Cofan.mk (cover.obj (op n)).left (fun i ↦ (inclusion n i).left)))

namespace FramedEtaleHypercover

/-- Paper: Complete Theorem A.5.8.22, p. 557. The coherent diagram in
(A.5.8.28), represented by the derived sections of the global sheaf complex
over the special fibres of the levels, with pullbacks given by restriction. -/
@[expose] def sectionsDiagram (M : GlobalModel f) (U : FramedEtaleHypercover f) :
    SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  U.cover.rightOp ⋙ cqPresheaf f M

/-- Paper: Complete Theorem A.5.8.22, p. 557. The pullback of the coherent
sections diagrams along a refinement of hypercovers. -/
@[expose] def refinement (M : GlobalModel f) {U V : FramedEtaleHypercover f}
    (r : V.cover ⟶ U.cover) : sectionsDiagram M U ⟶ sectionsDiagram M V :=
  Functor.whiskerRight r.rightOp (cqPresheaf f M)

/-- Paper: Complete Theorem A.5.8.22, p. 557. The restriction of global
sections to the special fibres of the levels of a hypercover. -/
@[expose] def augmentation (M : GlobalModel f) (U : FramedEtaleHypercover f) :
    (Functor.const SimplexCategory).obj (Cq M) ⟶ sectionsDiagram M U where
  app n := (secFunctor Sh M.I).map (toTop
    ((fibreEtale f).obj (U.cover.obj (op n)))).op
  naturality n m a := by
    let F := secFunctor Sh M.I
    let B := fibreEtale f
    change 𝟙 _ ≫ F.map (toTop (B.obj (U.cover.obj (op m)))).op =
      F.map (toTop (B.obj (U.cover.obj (op n)))).op ≫ F.map (B.map (U.cover.map a.op)).op
    rw [Category.id_comp, ← F.map_comp]
    exact congrArg F.map (congrArg Quiver.Hom.op (toTop_comp (B.map (U.cover.map a.op))).symm)

/-- Paper: Complete Theorem A.5.8.22, p. 557. The augmentation considered
as a coherent cone in the localization of the category of diagrams. -/
@[expose] def derivedAugmentation (M : GlobalModel f) (U : FramedEtaleHypercover f) :
    (Δconst).obj ((W).Q.obj (Cq M)) ⟶ (L).obj (sectionsDiagram M U) :=
  let fac : (W).Q ⋙ Δconst = Functor.const SimplexCategory ⋙ L :=
    Localization.Construction.fac _ _
  eqToHom (Functor.congr_obj fac (Cq M)) ≫ (L).map (augmentation M U)

/-- Paper: Complete Theorem A.5.8.22, p. 557. The identification of the
quotient-ring special fibre of a chart with its base change in the étale site. -/
@[expose] def chartFibreIso (c : EtaleChartOver f) :
    c.fibreObj ≅ (fibreEtale f).obj (@Scheme.Etale.mk _ _ c.map c.etale) :=
  MorphismProperty.Over.isoMk c.isPullback_fibreTo.isoPullback
    c.isPullback_fibreTo.isoPullback_hom_snd

/-- Paper: Complete Theorem A.5.8.22, p. 557. The projection in degree
`n` to the factor for the chart `i` in (A.5.8.28) restricts sections
and then applies the specified affine comparison. -/
@[expose] def projection (M : GlobalModel f) (U : FramedEtaleHypercover f)
    (n : SimplexCategory) (i : U.index n) :
    DerivedCategory.Q.obj ((sectionsDiagram M U).obj n) ⟶ (U.chart n i).toAffineChart.object :=
  sectionsMap M.I ((chartFibreIso (U.chart n i)).hom ≫
    (fibreEtale f).map (U.inclusion n i)) ≫ (M.chartIso (U.chart n i)).hom

end FramedEtaleHypercover

open FramedEtaleHypercover

/-- Paper: Complete Theorem A.5.8.22, p. 557. A representative of the
totalization in (A.5.8.28) with its universal coherent cone. -/
structure FramedTotalization (M : GlobalModel f) (U : FramedEtaleHypercover f) where
  /-- A complex representing the derived totalization. -/
  complex : CochainComplex (ModuleCat.{0} Sh) ℤ
  /-- The cone on the coherent cosimplicial diagram. -/
  cone : (Δconst).obj ((W).Q.obj complex) ⟶ (L).obj (sectionsDiagram M U)
  /-- The cone represents coherent cones from all test complexes. -/
  universal : IsUniversalCone cone

/-- Paper: Complete Theorem A.5.8.22, p. 557. The map to a totalization
induced by a coherent cone, including the maps from global sections and
from a totalization along a refinement. -/
def FramedTotalization.lift {M : GlobalModel f} {U : FramedEtaleHypercover f}
    (T : FramedTotalization M U) {B : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (Δconst).obj ((W).Q.obj B) ⟶ (L).obj (sectionsDiagram M U)) :
    (W).Q.obj B ⟶ (W).Q.obj T.complex :=
  ((T.universal B).surjective π).choose

/-- Paper: Complete Theorem A.5.8.22, p. 557. The induced map is the
preimage of the given cone under the totalization's universal bijection. -/
theorem FramedTotalization.lift_def {M : GlobalModel f} {U : FramedEtaleHypercover f}
    (T : FramedTotalization M U) {B : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (Δconst).obj ((W).Q.obj B) ⟶ (L).obj (sectionsDiagram M U)) :
    T.lift π = ((T.universal B).surjective π).choose := by rfl

/-- Paper: Complete Theorem A.5.8.22, p. 557. The induced map is characterized
by its composite with the universal coherent cone. -/
theorem FramedTotalization.lift_fac {M : GlobalModel f} {U : FramedEtaleHypercover f}
    (T : FramedTotalization M U) {B : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (Δconst).obj ((W).Q.obj B) ⟶ (L).obj (sectionsDiagram M U)) :
    (Δconst).map (T.lift π) ≫ T.cone = π :=
  ((T.universal B).surjective π).choose_spec

section

private theorem sw331_92_fibre_square {E E' : X.Etale} (j : E' ⟶ E) :
    let p := pullback.fst f (EtaleSite.base 0)
    IsPullback ((fibreEtale f).map j).left (pullback.fst E'.hom p)
      (pullback.fst E.hom p) j.left := by
  intro p
  let t := ((fibreEtale f).map j).left
  have h₁ : t ≫ pullback.fst E.hom p = pullback.fst E'.hom p ≫ j.left :=
    pullback.lift_fst _ _ _
  have h₂ : t ≫ pullback.snd E.hom p = pullback.snd E'.hom p :=
    pullback.lift_snd _ _ _
  have outer : IsPullback (t ≫ pullback.snd E.hom p) (pullback.fst E'.hom p)
      p (j.left ≫ E.hom) := by
    rw [h₂, MorphismProperty.Over.w j]
    exact (IsPullback.of_hasPullback E'.hom p).flip
  exact outer.of_right h₁ (IsPullback.of_hasPullback E.hom p).flip

private theorem sw331_92_fibre_coproduct {ι : Type} {E : X.Etale} {Y : ι → X.Etale}
    (j : ∀ i, Y i ⟶ E) (hj : IsColimit (Cofan.mk E.left (fun i ↦ (j i).left))) :
    Nonempty (IsColimit (Cofan.mk ((fibreEtale f).obj E).left
      (fun i ↦ ((fibreEtale f).map (j i)).left))) := by
  let Z := fun i ↦ (Y i).left
  let e : (∐ Z) ≅ E.left := (coproductIsCoproduct Z).coconePointUniqueUpToIso hj
  have he (i : ι) : Sigma.ι Z i ≫ e.hom = (j i).left :=
    (coproductIsCoproduct Z).comp_coconePointUniqueUpToIso_hom hj ⟨i⟩
  let (i : ι) : IsOpenImmersion (j i).left := by
    rw [← he i]
    infer_instance
  let k := fun i ↦ ((fibreEtale f).map (j i)).left
  let p := pullback.fst f (EtaleSite.base 0)
  have square (i : ι) : IsPullback (k i) (pullback.fst (Y i).hom p)
      (pullback.fst E.hom p) (j i).left := sw331_92_fibre_square (f := f) (j i)
  let (i : ι) : IsOpenImmersion (k i) := by
    have : IsOpenImmersion (j i).left := ‹∀ i, IsOpenImmersion (j i).left› i
    exact MorphismProperty.of_isPullback (square i).flip ‹_›
  have ranges (i : ι) :
      (k i).opensRange = pullback.fst E.hom (pullback.fst f (EtaleSite.base 0)) ⁻¹ᵁ
        (j i).left.opensRange := by
    have : IsOpenImmersion (j i).left := ‹∀ i, IsOpenImmersion (j i).left› i
    apply TopologicalSpace.Opens.ext
    let b := (square i).isoPullback
    let t := pullback.fst (pullback.fst E.hom p) (j i).left
    have hb : Function.Surjective b.hom := fun y ↦
      ⟨b.inv y, by rw [← Scheme.Hom.comp_apply, b.inv_hom_id]; rfl⟩
    change Set.range (k i) = _
    rw [← (square i).isoPullback_hom_fst]
    change Set.range (t ∘ b.hom) = _
    have hr : Set.range (t ∘ b.hom) = Set.range t := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨b.hom y, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨z, rfl⟩ := hb y
        exact ⟨z, rfl⟩
    exact hr.trans (IsOpenImmersion.range_pullbackFst _ _)
  refine nonempty_isColimit_cofanMk_of k ?_ ?_
  · rw [eq_top_iff]
    intro x _
    let y := pullback.fst E.hom p x
    obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk Z).surjective (e.inv y)
    have hy : (j i).left z = y := by
      rw [← he i, Scheme.Hom.comp_apply, ← sigmaMk_mk, hz, ← Scheme.Hom.comp_apply,
        e.inv_hom_id]
      rfl
    simp only [TopologicalSpace.Opens.iSup_mk, TopologicalSpace.Opens.mem_mk, Set.mem_iUnion]
    exact ⟨i, by rw [ranges i]; exact ⟨z, hy⟩⟩
  · intro i j' hij
    change Disjoint (k i).opensRange (k j').opensRange
    rw [ranges i, ranges j']
    apply TopologicalSpace.Opens.coe_disjoint.mp
    apply Disjoint.preimage
    change Disjoint (Set.range (j i).left) (Set.range (j j').left)
    rw [← he i, ← he j']
    change Disjoint (Set.range (e.hom ∘ Sigma.ι Z i))
      (Set.range (e.hom ∘ Sigma.ι Z j'))
    rw [Set.range_comp, Set.range_comp]
    exact Set.disjoint_image_of_injective e.hom.isOpenEmbedding.injective
      (TopologicalSpace.Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι Z i j' hij))

private theorem sw331_92_sections_product {Z : Scheme.{0}} {ι : Type} {E : Z.Etale}
    {Y : ι → Z.Etale} (j : ∀ i, Y i ⟶ E)
    (hj : IsColimit (Cofan.mk E.left (fun i ↦ (j i).left)))
    (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) :
    Nonempty (IsLimit (Fan.mk (DerivedCategory.Q.obj ((secFunctor Sh I).obj (op E)))
      (fun i ↦ sectionsMap I (j i)))) := by
  let F := secFunctor Sh I
  let K := fun i ↦ F.obj (op (Y i))
  let c := Fan.mk (F.obj (op E)) (fun i ↦ F.map (j i).op)
  have hc : IsLimit c := by
    apply HomologicalComplex.isLimitOfEval
    intro d
    exact (Fan.isLimitMapConeEquiv (HomologicalComplex.eval _ _ d) K c).symm
      (Masullo.ADII.Descent.etaleCoproductSectionsIsLimit (I.X d) j hj)
  let := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat.{0} Sh) (I := ι)
  exact ⟨Fan.isLimitMapConeEquiv DerivedCategory.Q K c (isLimitOfPreserves _ hc)⟩

private theorem sw331_92_chart_fibre_natural {c d : Basis f} (v : d ⟶ c) :
    let u : @Scheme.Etale.mk _ _ d.map d.etale ⟶ @Scheme.Etale.mk _ _ c.map c.etale :=
      MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom v.1.toRingHom)) v.2 trivial
    (chartFibreIso d).hom ≫ (fibreEtale f).map u =
      basisFibreMap v ≫ (chartFibreIso c).hom := by
  intro u
  let p := pullback.fst f (EtaleSite.base 0)
  let B := fibreEtale f
  let q (a : Basis f) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal a.R)))
  have hc : (chartFibreIso c).hom.left ≫ pullback.fst c.map p = q c :=
    c.isPullback_fibreTo.isoPullback_hom_fst
  have hd : (chartFibreIso d).hom.left ≫ pullback.fst d.map p = q d :=
    d.isPullback_fibreTo.isoPullback_hom_fst
  have hu : (B.map u).left ≫ pullback.fst c.map p =
      pullback.fst d.map p ≫ u.left := pullback.lift_fst _ _ _
  have hquot : (fibreHom v.1).comp (Ideal.Quotient.mk (hIdeal c.R)) =
      (Ideal.Quotient.mk (hIdeal d.R)).comp v.1.toRingHom :=
    Ideal.quotientMap_comp_mk _
  have hq : (basisFibreMap v).left ≫ q c = q d ≫ u.left := by
    change Spec.map (CommRingCat.ofHom (fibreHom v.1)) ≫ q c =
      q d ≫ Spec.map (CommRingCat.ofHom v.1.toRingHom)
    dsimp only [q]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hquot]
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change ((chartFibreIso d).hom.left ≫ (B.map u).left) ≫ pullback.fst c.map p =
      ((basisFibreMap v).left ≫ (chartFibreIso c).hom.left) ≫ pullback.fst c.map p
    exact (Category.assoc _ _ _).trans
      ((congrArg ((chartFibreIso d).hom.left ≫ ·) hu).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.left) hd).trans
          (hq.symm.trans ((congrArg ((basisFibreMap v).left ≫ ·) hc.symm).trans
            (Category.assoc _ _ _).symm)))))
  · let α : d.fibreObj ⟶ B.obj (@Scheme.Etale.mk _ _ c.map c.etale) :=
      (chartFibreIso d).hom ≫ B.map u
    let β : d.fibreObj ⟶ B.obj (@Scheme.Etale.mk _ _ c.map c.etale) :=
      basisFibreMap v ≫ (chartFibreIso c).hom
    exact (MorphismProperty.Over.w α).trans (MorphismProperty.Over.w β).symm

end

/-- Paper: Complete Theorem A.5.8.22, p. 557. The levels of the sections
diagram, with the specified chart projections, are the products of the
framed affine complexes in (A.5.8.28). -/
theorem framedq_tot_level_product (M : GlobalModel f) (U : FramedEtaleHypercover f)
    (n : SimplexCategory) :
    Nonempty (IsLimit (Fan.mk (DerivedCategory.Q.obj ((sectionsDiagram M U).obj n))
      (projection M U n))) := by
  let B := fibreEtale f
  let j := fun i ↦ B.map (U.inclusion n i)
  obtain ⟨hj⟩ := sw331_92_fibre_coproduct (f := f) (U.inclusion n) (U.coproduct n).some
  obtain ⟨hc⟩ := sw331_92_sections_product j hj M.I
  let e : Discrete.functor (fun i ↦ DerivedCategory.Q.obj
      ((secFunctor Sh M.I).obj (op (B.obj (@Scheme.Etale.mk _ _
        (U.chart n i).map (U.chart n i).etale))))) ≅
      Discrete.functor (fun i ↦ (U.chart n i).toAffineChart.object) :=
    Discrete.natIso (fun i : Discrete (U.index n) ↦
    DerivedCategory.Q.mapIso ((secFunctor Sh M.I).mapIso
      (chartFibreIso (U.chart n i.as)).op) ≪≫ M.chartIso (U.chart n i.as))
  refine ⟨(IsLimit.postcomposeHomEquiv e _).symm hc |>.ofIsoLimit ?_⟩
  refine Fan.ext (Iso.refl _) (fun i ↦ ?_)
  let k := (chartFibreIso (U.chart n i)).hom
  let F := secFunctor Sh M.I
  change DerivedCategory.Q.map (F.map (j i).op) ≫
      (DerivedCategory.Q.map (F.map k.op) ≫ (M.chartIso (U.chart n i)).hom) =
    𝟙 _ ≫ (DerivedCategory.Q.map (F.map (k ≫ j i).op) ≫ (M.chartIso (U.chart n i)).hom)
  rw [Category.id_comp]
  exact ((F ⋙ DerivedCategory.Q).map_comp_assoc (j i).op k.op
    (M.chartIso (U.chart n i)).hom).symm

/-- Paper: Complete Theorem A.5.8.22, p. 557. The level pullback along a face,
degeneracy, or refinement acts by the specified affine pullback wherever
the inclusion of a summand factors through a target chart. For the identity
on the underlying ring this is the prescribed change of étale coordinates. -/
theorem framedq_tot_chart_pullback (M : GlobalModel f) (U V : FramedEtaleHypercover f)
    {n m : SimplexCategory} (i : U.index n) (j : V.index m)
    (u : V.cover.obj (op m) ⟶ U.cover.obj (op n))
    (φ : (U.chart n i).R →ₐ[S] (V.chart m j).R)
    (hu : (V.inclusion m j).left ≫ u.left =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (U.inclusion n i).left) :
    DerivedCategory.Q.map ((cqPresheaf f M).map u.op) ≫ projection M V m j =
      projection M U n i ≫
        AffineChart.map (X := (U.chart n i).toAffineChart) (Y := (V.chart m j).toAffineChart) φ := by
  let c : Basis f := U.chart n i
  let d : Basis f := V.chart m j
  let s := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map := by
    exact (congrArg (s ≫ ·) (MorphismProperty.Over.w (U.inclusion n i))).symm.trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (U.cover.obj (op n)).hom) hu.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg ((V.inclusion m j).left ≫ ·) (MorphismProperty.Over.w u)).trans
              (MorphismProperty.Over.w (V.inclusion m j))))))
  let v : d ⟶ c := ⟨φ, hφ⟩
  let a : @Scheme.Etale.mk _ _ d.map d.etale ⟶ @Scheme.Etale.mk _ _ c.map c.etale :=
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) hφ trivial
  have ha : V.inclusion m j ≫ u = a ≫ U.inclusion n i := MorphismProperty.Over.Hom.ext hu
  let B := fibreEtale f
  let k := (chartFibreIso c).hom ≫ B.map (U.inclusion n i)
  let k' := (chartFibreIso d).hom ≫ B.map (V.inclusion m j)
  have hk : k' ≫ B.map u = basisFibreMap v ≫ k := by
    calc
      _ = (chartFibreIso d).hom ≫ B.map (V.inclusion m j ≫ u) := by
        dsimp only [k']; rw [B.map_comp, Category.assoc]
      _ = _ := by
        rw [ha, B.map_comp, ← Category.assoc, sw331_92_chart_fibre_natural v, Category.assoc]
  let F := secFunctor Sh M.I ⋙ DerivedCategory.Q
  have hmap : sectionsMap M.I (basisFibreMap v) ≫ (M.chartIso d).hom =
      (M.chartIso c).hom ≫ AffineChart.map (X := c.toAffineChart) (Y := d.toAffineChart) φ :=
    M.chartIso_map c d φ hφ (basisFibreMap v) rfl
  change F.map (B.map u).op ≫ (F.map k'.op ≫ (M.chartIso d).hom) =
    (F.map k.op ≫ (M.chartIso c).hom) ≫
      AffineChart.map (X := c.toAffineChart) (Y := d.toAffineChart) φ
  calc
    _ = F.map (k' ≫ B.map u).op ≫ (M.chartIso d).hom :=
      (F.map_comp_assoc (B.map u).op k'.op (M.chartIso d).hom).symm
    _ = F.map (basisFibreMap v ≫ k).op ≫ (M.chartIso d).hom :=
      congrArg (fun t ↦ F.map t.op ≫ (M.chartIso d).hom) hk
    _ = F.map k.op ≫ (F.map (basisFibreMap v).op ≫ (M.chartIso d).hom) :=
      F.map_comp_assoc k.op (basisFibreMap v).op (M.chartIso d).hom
    _ = _ := (congrArg (F.map k.op ≫ ·) hmap).trans (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem A.5.8.22, p. 557. The totalization formula
(A.5.8.28) is independent of the hypercover and of all chosen étale
coordinates through the displayed identifications. The augmentations from
the common derived global sections are isomorphisms. They determine one
comparison, and every refinement induces that same comparison on the
coherent cones. -/
theorem framedq_tot_independent (_hf : Smooth f) (M : GlobalModel f) :
    (∀ U : FramedEtaleHypercover f, Nonempty (FramedTotalization M U)) ∧
      ∀ (U V : FramedEtaleHypercover f) (T : FramedTotalization M U)
        (T' : FramedTotalization M V),
        let α := T.lift (derivedAugmentation M U)
        let β := T'.lift (derivedAugmentation M V)
        IsIso α ∧ IsIso β ∧
          ∃! e : (W).Q.obj T.complex ⟶ (W).Q.obj T'.complex,
            IsIso e ∧ α ≫ e = β ∧
            ∀ r : V.cover ⟶ U.cover,
              ((Δconst).map e ≫ T'.cone = T.cone ≫ (L).map (refinement M r)) ∧
              ∀ (n : SimplexCategory) (i : U.index n) (j : V.index n)
                (φ : (U.chart n i).R →ₐ[S] (V.chart n j).R),
                (V.inclusion n j).left ≫ (r.app (op n)).left =
                    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (U.inclusion n i).left →
                  DerivedCategory.Q.map ((refinement M r).app n) ≫ projection M V n j =
                    projection M U n i ≫ AffineChart.map
                      (X := (U.chart n i).toAffineChart) (Y := (V.chart n j).toAffineChart) φ := by
  sorry

/-- Paper: Complete Theorem A.5.8.22, p. 557. A joint witness on the
affine line, with the constant hypercover in the identity and translated
coordinates. The degree-zero affine factor and both totalizations are nonzero. -/
theorem framedq_tot_independent_joint :
    let R := CommAlgCat.of S (MvPolynomial (Fin 1) S)
    let X := Spec (CommRingCat.of R)
    let f := Spec.map (CommRingCat.ofHom (algebraMap S R))
    let c (g : Chart S R 1) : EtaleChartOver f :=
      ⟨R, 1, g, 𝟙 X, inferInstance, Category.id_comp _⟩
    ∃ (M : GlobalModel f) (g g' : Chart S R 1)
      (U V : FramedEtaleHypercover f)
      (T : FramedTotalization M U) (T' : FramedTotalization M V),
      Smooth f ∧ U.cover = (Functor.const SimplexCategoryᵒᵖ).obj (topEtale X) ∧
      V.cover = U.cover ∧
      (∀ n, ∃ i, U.chart n i = c g) ∧ (∀ n, ∃ j, V.chart n j = c g') ∧
      g.map = AlgHom.id S R ∧ g'.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      AffineChart.change g g' ≠ 0 ∧ ¬ IsZero (DerivedCategory.Q.obj (Cq M)) ∧
      ¬ IsZero (DerivedCategory.Q.obj T.complex) ∧
      ¬ IsZero (DerivedCategory.Q.obj T'.complex) := by
  intro R X f c
  obtain ⟨M, _, _, _, _, _, hf, _, _, hfill, hnz⟩ := globalComplexes_joint
  obtain ⟨g, g', hg, hg', _, hchange, _⟩ := AffineChart.translation_witness
  let U (a : Chart S R 1) : FramedEtaleHypercover f :=
    { cover := (Functor.const SimplexCategoryᵒᵖ).obj (topEtale X)
      fills := hfill
      index := fun _ ↦ Unit
      chart := fun _ _ ↦ c a
      inclusion := fun _ _ ↦ 𝟙 _
      coproduct := fun _ ↦ ⟨(colimitCoconeOfUnique (fun _ : Unit ↦ X)).isColimit⟩ }
  obtain ⟨hEx, hInd⟩ := framedq_tot_independent hf M
  obtain ⟨T⟩ := hEx (U g)
  obtain ⟨T'⟩ := hEx (U g')
  obtain ⟨hα, hβ, _⟩ := hInd (U g) (U g') T T'
  let Q := DerivedCategory.Q (C := ModuleCat.{0} Sh)
  have : Q.IsLocalization W :=
    inferInstanceAs (DerivedCategory.Q.IsLocalization (HomologicalComplex.quasiIso _ _))
  let E := Localization.equivalenceFromModel Q W
  let eq := Localization.qCompEquivalenceFromModelFunctorIso Q W
  have nonzero {N : CochainComplex (ModuleCat.{0} Sh) ℤ}
      (a : (W).Q.obj (Cq M) ⟶ (W).Q.obj N) (ha : IsIso a) : ¬ IsZero (Q.obj N) :=
    fun hN ↦ hnz (hN.of_iso ((eq.app _).symm ≪≫ E.functor.mapIso (asIso a) ≪≫ eq.app _))
  exact ⟨M, g, g', U g, U g', T, T', hf, rfl, rfl, fun _ ↦ ⟨(), rfl⟩,
    fun _ ↦ ⟨(), rfl⟩, hg, hg', hchange, hnz, nonzero _ hα, nonzero _ hβ⟩

end Masullo.ADI.Globalization
