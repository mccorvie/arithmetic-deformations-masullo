module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Rows

/-!
# The unmarked chart limit

Paper: Complete Theorem II.3.8.2.1, p. 208. Localize the actual maps to
rooted strings. Reindex once by the equivalence of chart categories.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open _root_.Masullo.ADIV.PrimeComparison.CechCochains AlgebraicTopology
attribute [local instance] HasDerivedCategory.standard

universe u
variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R]

local notation "E₊" => ComplexShape.embeddingUpNat

section
variable {K L : J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ}

private def localizeDiagram (α : K ⟶ L) (h : ∀ i, QuasiIso (α.app i)) :
    largeObject R K ≅ largeObject R L := by
  let a : transposeLarge R K ⟶ transposeLarge R L :=
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (α.app i).comm n m) }
  have hq : QuasiIso a := (quasiIso_iff_evaluation _).mpr fun i => h i
  have : QuasiIso (extendMap a E₊) := (quasiIso_extendMap_iff a E₊).mpr hq
  exact @asIso _ _ _ _ (Q.map (extendMap a E₊)) ((isIso_Q_map_iff_quasiIso _ _).mpr this)

end

/-- The diagram comparison defined by the two specified arrows into rooted strings. -/
def rootedSourceIso {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
    {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
    {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
    (F : FrameFamily V D) :
    Plus.ι.obj (sectionDiagram P V) ≅ largeObject P.obj.carrier (cofaceModels D) :=
  localizeDiagram F.fromSections F.fromSections_quasiIso ≪≫
    (localizeDiagram F.fromCofaces F.fromCofaces_quasiIso).symm

section
attribute [local instance] openLimits chartEnough chartAdd chartConst
variable (e : J ≌ I)

private def reindexLimit (K : CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R)) :
    chartLimit K ≅ Plus.ι.obj ((diagramRlim R J).obj
      (Plus.Q.obj ((e.congrLeft (E := ModuleCat.{u+1} R)).inverse.mapCochainComplexPlus.obj K))) := by
  let T := lim (J := I) (C := ModuleCat.{u+1} R)
  let L := lim (J := J) (C := ModuleCat.{u+1} R)
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  have : V.Additive := ⟨by intros; rfl⟩
  let t : T ⋙ 𝟭 _ ≅ V ⋙ L :=
    Functor.Initial.limIso (E := ModuleCat.{u+1} R) e.functor |>.symm
  refine (Functor.mapDerivedCategoryIdIso _).symm.app (chartLimit K) ≪≫
    deriveDiagram T V L (𝟭 _) t.hom (fun _ _ => inferInstance)
      (fun _ h => V.injective_obj_of_injective h) K ?_ ≪≫ ?_
  · intro W a ha _
    exact quasiIso_map_of_preservesHomology a V (hφ := ha)
  · let W := V.mapCochainComplexPlus.obj K
    exact (diagramRlim R J ⋙ Plus.ι).mapIso (Plus.ι.preimageIso
      ((quotientCompQhIso _).app W.obj ≪≫ ((Plus.QCompιIso _).app W).symm))

/-- The reindexed lifted cochains compute the large chart limit. -/
def sourceChartIso (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
    (T : Plus (J ⥤ ModuleCat.{u+1} R))
    (a : Plus.ι.obj T ≅ largeObject R (cofaceModels (e.functor ⋙ Z))) :
    Plus.ι.obj ((diagramRlim R J).obj T) ≅
      chartLimit (largeDiagram (diagramComplex (Z ⋙ affineCochains R))) := by
  let K := diagramComplex (Z ⋙ affineCochains R)
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  let W := V.mapCochainComplexPlus.obj (largeDiagram K)
  let b : Plus.ι.obj T ≅ Plus.ι.obj (Plus.Q.obj W) :=
    a ≪≫ Q.mapIso (mapHomologicalComplexExtendIso (raiseDiagram R e) K E₊) ≪≫
      ((Plus.QCompιIso _).app W).symm
  exact (diagramRlim R J ⋙ Plus.ι).mapIso (Plus.ι.preimageIso b) ≪≫
    (reindexLimit e (largeDiagram K)).symm

/-- Formula for the source comparison retaining the reindexing of injectives. -/
theorem sourceChartIso_formula (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
    (T : Plus (J ⥤ ModuleCat.{u+1} R))
    (a : Plus.ι.obj T ≅ largeObject R (cofaceModels (e.functor ⋙ Z))) :
    let K := diagramComplex (Z ⋙ affineCochains R)
    let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
    letI : V.Additive := ⟨by intros; rfl⟩
    let W := V.mapCochainComplexPlus.obj (largeDiagram K)
    let b : Plus.ι.obj T ≅ Plus.ι.obj (Plus.Q.obj W) :=
      a ≪≫ Q.mapIso (mapHomologicalComplexExtendIso (raiseDiagram R e) K E₊) ≪≫
        ((Plus.QCompιIso _).app W).symm
    let F := lim (J := I) (C := ModuleCat.{u+1} R)
    let G := lim (J := J) (C := ModuleCat.{u+1} R)
    let t : F ⋙ 𝟭 _ ≅ V ⋙ G := (Functor.Initial.limIso (E := ModuleCat.{u+1} R) e.functor).symm
    sourceChartIso e Z T a = (diagramRlim R J ⋙ Plus.ι).mapIso (Plus.ι.preimageIso b) ≪≫
      ((Functor.mapDerivedCategoryIdIso _).symm.app (chartLimit (largeDiagram K)) ≪≫
        deriveDiagram F V G (𝟭 _) t.hom (fun _ _ => inferInstance)
          (fun _ h => V.injective_obj_of_injective h) (largeDiagram K)
          (fun _ i hi _ => quasiIso_map_of_preservesHomology i V (hφ := hi)) ≪≫
        (diagramRlim R J ⋙ Plus.ι).mapIso (Plus.ι.preimageIso
          ((quotientCompQhIso _).app W.obj ≪≫ ((Plus.QCompιIso _).app W).symm))).symm := by
  rfl

end

section
variable {Z W : I ⥤ CosimplicialObject (CommAlgCat.{u} R)}

local notation:max "pairs" Z:arg => Functor.uncurry.obj Z ⋙ forgetMod R

private def curryCofaces (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    Functor.curry.obj (pairs Z) ⋙ alternatingCofaceMapComplex _ ≅ Z ⋙ affineCochains R :=
  Functor.isoWhiskerRight
    (Functor.currying.unitIso.app
      (Z ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (forgetMod R))).symm _

/-- The cofaces on pairs identify with the complex formed on the charts. -/
def sourceCofaceIso (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    chartLimit (largeDiagram (simplexComplex.obj (pairs Z))) ≅
      chartLimit (largeDiagram (diagramComplex (Z ⋙ affineCochains R))) :=
  let a := (curryCofaces Z).hom
  @asIso _ _ _ _ (chartLimitMap (largeMap (assembleMap a)))
    (chartLimitMap_isIso _ (largeMap_quasiIso _ (assembleMap_quasiIso a (fun _ => inferInstance))))

/-- The source coface arrow uses the inverse currying unit on the
underlying diagram before passage to the chart limit. -/
theorem sourceCofaceIso_formula (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    let a : Functor.curry.obj (pairs Z) ⋙ alternatingCofaceMapComplex _ ≅ Z ⋙ affineCochains R :=
      Functor.isoWhiskerRight
        (Functor.currying.unitIso.app
          (Z ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (forgetMod R))).symm _
    (sourceCofaceIso Z).hom = chartLimitMap (largeMap (assembleMap a.hom)) := by
  rfl

/-- A chartwise quasi-isomorphism of cofaces gives a quasi-isomorphism of
the simplex complexes in the category of diagrams. -/
theorem sourceCofaces_quasiIso (a : Z ⟶ W)
    (h : ∀ i, QuasiIso ((affineCochains R).map (a.app i))) :
    QuasiIso (simplexComplex.map (Functor.whiskerRight (Functor.uncurry.map a) (forgetMod R))) := by
  let b := Functor.whiskerRight (Functor.uncurry.map a) (forgetMod R)
  let c := (curryCofaces W).hom
  let d := Functor.whiskerRight (Functor.curry.map b) (alternatingCofaceMapComplex _)
  have hc := assembleMap_quasiIso c (fun _ => inferInstance)
  apply (quasiIso_iff_comp_right (simplexComplex.map b) (assembleMap c)).mp
  have he : simplexComplex.map b ≫ assembleMap c = assembleMap (d ≫ c) := by
    ext n : 1
    apply NatTrans.ext
    funext i
    rw [comp_f, NatTrans.comp_app, assembleMap_app, assembleMap_app, NatTrans.comp_app, comp_f]
    rfl
  rw [he]
  apply assembleMap_quasiIso
  intro i
  have hd : QuasiIso (d.app i) := by
    have hi : d.app i ≫ c.app i =
        (curryCofaces Z).hom.app i ≫ (affineCochains R).map (a.app i) := by
      ext n : 1
      rw [comp_f, comp_f]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    apply (quasiIso_iff_comp_right (d.app i) (c.app i)).mp
    rw [hi]
    have := h i
    infer_instance
  exact quasiIso_comp (d.app i) (c.app i)

end
/-- Localize a strict map of diagrams of complexes. -/
@[expose] def diagramArrow {K L : J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ} (α : K ⟶ L) :
    largeObject R K ⟶ largeObject R L :=
  let a : transposeLarge R K ⟶ transposeLarge R L :=
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (α.app i).comm n m) }
  Q.map (extendMap a ComplexShape.embeddingUpNat)

/-- Cancel the localized map from cofaces to rooted rows. -/
theorem rootedSourceIso_fac {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
    {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
    {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
    (F : FrameFamily V D) :
    (rootedSourceIso F).hom ≫ diagramArrow F.fromCofaces = diagramArrow F.fromSections := by
  erw [rootedSourceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent
