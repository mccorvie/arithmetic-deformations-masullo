module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexMap
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Cofaces
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartReplacement
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# The unit and naturality of derived chart reindexing

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The compatibility used
to change the chart category is checked on bounded-below injective
replacements. Maps between replacements need only commute up to homotopy.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open StacksDraft.StupidFiltration
attribute [local instance] HasDerivedCategory.standard openLimits chartEnough chartAdd chartConst
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "upZ" => ComplexShape.up ℤ
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F upZ
local notation:max "mp" F:arg => Functor.mapCochainComplexPlus F
local notation:max "rf" F:arg => Functor.rightDerivedFunctorPlus F
local notation "q" => HomotopyCategory.Plus.quotient _

section Computation
variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
  [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ B) [T.Additive] {X P : CochainComplex.Plus D}

private theorem preimage_hom (i : X ⟶ P) (hi : QuasiIso i.hom) :
    (Plus.ι.preimageIso (X := Plus.Qh.obj ((q).obj X)) (Y := Plus.Qh.obj ((q).obj P))
      ((quotientCompQhIso D).app _ ≪≫ asIso (Q.map i.hom) ≪≫
        (quotientCompQhIso D).symm.app _)).hom = Plus.Qh.map ((q).map i) := by
  apply Plus.ι.map_injective
  rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.trans_hom,
    asIso_hom, ← Category.assoc]
  apply (Iso.comp_inv_eq ((quotientCompQhIso D).app P.obj)).mpr
  exact ((quotientCompQhIso D).hom.naturality i.hom).symm

/-- Postcomposition with the unit on the replacement recovers the localized
resolution arrow. This identifies the inverse unit in the computation. -/
private theorem compute_unit (i : X ⟶ P) (hi : QuasiIso i.hom)
    (hp : ∀ n, Injective (P.obj.X n)) :
    (compute T i hi hp).hom ≫ rawUnit T P = (derivedUnbounded T).map ((q).map i) := by
  have hu := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic ((q).obj P)
    (fun n => T.rightAcyclic_of_injective (P.obj.X n))
  have hf : (T.mapHomologicalComplexQhIso P.property).hom =
      (quotientCompQhIso B).hom.app ((mc T).obj P.obj) := by
    simp only [Functor.mapHomologicalComplexQhIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Functor.mapHomotopyCategoryFactors_hom_app]
    erw [Qh.map_id, Category.id_comp]
  dsimp only [compute, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, rawUnit]
  rw [hf, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Category.assoc,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id, preimage_hom i hi]
  rfl

private theorem unit_change (X : CochainComplex.Plus D) :
    rawUnit T X ≫ (T.rightDerivedFunctorPlus ⋙ Plus.ι).map
        ((Plus.quotientCompQhIso D).hom.app X) =
      Plus.ι.map (T.rightDerivedFunctorPlusUnit.app X) := by
  have h : T.quotientCompMapHomotopyCategoryPlusIso.inv.app X = 𝟙 _ := rfl
  have aux : T.rightDerivedFunctorPlusUnit.app X =
      (Plus.quotientCompQhIso B).inv.app ((mp T).obj X) ≫
      Plus.Qh.map (T.quotientCompMapHomotopyCategoryPlusIso.inv.app X) ≫
      T.rightDerivedFunctorPlusUnith.app ((q).obj X) ≫
      (rf T).map ((Plus.quotientCompQhIso D).hom.app X) :=
    T.rightDerivedFunctorPlusUnit_app X
  erw [aux, h, Plus.Qh.map_id, Category.id_comp, Plus.ι.map_comp, Plus.ι.map_comp,
    rawUnit, Category.assoc]
  rfl

private theorem last_hom (X : CochainComplex.Plus D) :
    (Plus.ι.preimageIso (X := Plus.Qh.obj ((q).obj X)) (Y := Plus.Q.obj X)
      ((quotientCompQhIso D).app X.obj ≪≫ ((Plus.QCompιIso _).app X).symm)).hom =
        (Plus.quotientCompQhIso D).hom.app X := by
  apply Plus.ι.map_injective
  rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Iso.app_inv, Plus.QCompιIso_inv_app, Category.comp_id]
  rfl

private theorem id_factors {A : DerivedCategory B} {K : CochainComplex B ℤ}
    (f : A ⟶ Q.obj K) :
    (Functor.mapDerivedCategoryIdIso B).inv.app A ≫
      (𝟭 B).mapDerivedCategory.map f ≫ (𝟭 B).mapDerivedCategoryFactors.hom.app K = f := by
  have h : (Functor.mapHomologicalComplexIdIso B upZ).hom.app K = 𝟙 K := rfl
  have hfac := Functor.mapDerivedCategoryIdIso_hom_app K
  erw [h, Q.map_id, Category.comp_id] at hfac
  rw [← hfac, (Functor.mapDerivedCategoryIdIso B).hom.naturality,
    ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rfl

/-- After changing from `Plus.Qh` to `Plus.Q`, the inverse computation
followed by the resolution arrow gives the unit on complexes. -/
private theorem compute_last (i : X ⟶ P) (hi : QuasiIso i.hom)
    (hp : ∀ n, Injective (P.obj.X n)) :
    (compute T i hi hp).inv ≫
        (rf T ⋙ Plus.ι).map ((Plus.quotientCompQhIso D).hom.app X) ≫
        (rf T ⋙ Plus.ι).map (Plus.Q.map i) =
      Plus.ι.map (T.rightDerivedFunctorPlusUnit.app P) := by
  rw [← Functor.map_comp, ← (Plus.quotientCompQhIso D).hom.naturality i,
    Functor.map_comp, ← unit_change, Iso.inv_comp_eq, ← Category.assoc,
    compute_unit]
  rfl

variable (V : D ⥤ E) [V.Additive] [V.IsEquivalence] (L : E ⥤ B) [L.Additive]
  (t : T ⋙ 𝟭 B ≅ V ⋙ L)

private theorem compareOn_formula (i : X ⟶ P) (hi : QuasiIso i.hom)
    (hp : ∀ n, Injective (P.obj.X n)) :
    (Functor.mapDerivedCategoryIdIso B).inv.app (derivedObj T X.obj X.property) ≫
        (compareOn T V L t i hi hp).hom ≫
        (rf L ⋙ Plus.ι).map ((Plus.quotientCompQhIso E).hom.app ((mp V).obj X)) ≫
        (rf L ⋙ Plus.ι).map (Plus.Q.map ((mp V).map i)) =
      (compute T i hi hp).hom ≫ Q.map ((NatTrans.mapHomologicalComplex t.hom upZ).app P.obj) ≫
        Plus.ι.map (L.rightDerivedFunctorPlusUnit.app ((mp V).obj P)) := by
  dsimp only [compareOn, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Iso.app_hom]
  simp only [Category.assoc, compute_last]
  rw [← Category.assoc, ← Category.assoc,
    Category.assoc _ _ ((𝟭 B).mapDerivedCategoryFactors.hom.app _), id_factors]

private theorem exists_comparison (X : CochainComplex.Plus D) :
    ∃ (P : CochainComplex.Plus D) (i : X ⟶ P) (hi : QuasiIso i.hom)
      (hp : ∀ n, Injective (P.obj.X n)),
      compareDerived T V L t X = compareOn T V L t i hi hp := by
  unfold compareDerived
  exact ⟨_, _, _, _, rfl⟩

end Computation

section Compatibility
variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
  [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ B) [T.Additive] {X Y P S : CochainComplex.Plus D}

private theorem unit_iso (P : CochainComplex.Plus D) (hp : ∀ n, Injective (P.obj.X n)) :
    IsIso (rawUnit T P) := by
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic ((q).obj P)
    (fun n => T.rightAcyclic_of_injective (P.obj.X n))
  unfold rawUnit
  infer_instance

private theorem derived_eq {f g : X ⟶ Y} (h : Homotopy f.hom g.hom) :
    (derivedUnbounded T).map ((q).map f) = (derivedUnbounded T).map ((q).map g) := by
  congr 1
  exact ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy _ _ h)

private theorem compute_natural (f : X ⟶ Y) (i : X ⟶ P) (j : Y ⟶ S)
    (hi : QuasiIso i.hom) (hj : QuasiIso j.hom)
    (hp : ∀ n, Injective (P.obj.X n)) (hs : ∀ n, Injective (S.obj.X n))
    (g : P ⟶ S) (h : Homotopy (i ≫ g).hom (f ≫ j).hom) :
    (compute T i hi hp).hom ≫ Q.map ((mc T).map g.hom) =
      (derivedUnbounded T).map ((q).map f) ≫ (compute T j hj hs).hom := by
  have := unit_iso T S hs
  have hu : Q.map ((mc T).map g.hom) ≫ rawUnit T S =
      rawUnit T P ≫ (derivedUnbounded T).map ((q).map g) := rawUnit_natural T g
  rw [← cancel_mono (rawUnit T S), Category.assoc, hu, ← Category.assoc,
    compute_unit, Category.assoc, compute_unit, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp]
  exact derived_eq T h

variable (V : D ⥤ E) [V.Additive] [V.IsEquivalence] (L : E ⥤ B) [L.Additive]
  (t : T ⋙ 𝟭 B ≅ V ⋙ L)

local notation "G" => mp V ⋙ Plus.Q ⋙ rf L ⋙ Plus.ι

private theorem target_eq {f g : X ⟶ Y} (h : Homotopy f.hom g.hom) :
    (G).map f = (G).map g := by
  have hh : Plus.Q.map ((mp V).map f) = Plus.Q.map ((mp V).map g) := by
    apply Plus.ι.map_injective
    exact Q_map_eq_of_homotopy _ (V.mapHomotopy h)
  exact congrArg (rf L ⋙ Plus.ι).map hh

private theorem target_iso (i : X ⟶ P) (hi : QuasiIso i.hom) : IsIso ((G).map i) := by
  have hq : QuasiIso ((mp V).map i).hom := quasiIso_map_of_preservesHomology i.hom V
  have h : IsIso (Plus.Q.map ((mp V).map i)) := by
    have : IsIso (Plus.ι.map (Plus.Q.map ((mp V).map i))) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr hq
    exact isIso_of_reflects_iso _ Plus.ι
  exact (rf L ⋙ Plus.ι).map_isIso (Plus.Q.map ((mp V).map i))

private def strictUnit (X : CochainComplex.Plus D) :
    Q.obj ((mc T).obj X.obj) ⟶ (G).obj X :=
  Q.map ((NatTrans.mapHomologicalComplex t.hom upZ).app X.obj) ≫
    Plus.ι.map (L.rightDerivedFunctorPlusUnit.app ((mp V).obj X))

private theorem strictUnit_natural (f : X ⟶ Y) :
    Q.map ((mc T).map f.hom) ≫ strictUnit T V L t Y =
      strictUnit T V L t X ≫ (G).map f := by
  have h : (mc T).map f.hom ≫ (NatTrans.mapHomologicalComplex t.hom upZ).app Y.obj =
      (NatTrans.mapHomologicalComplex t.hom upZ).app X.obj ≫
        (mc L).map ((mp V).map f).hom :=
    (NatTrans.mapHomologicalComplex t.hom upZ).naturality f.hom
  have hu := congrArg Plus.ι.map (L.rightDerivedFunctorPlusUnit.naturality ((mp V).map f))
  rw [Functor.map_comp, Functor.map_comp] at hu
  rw [strictUnit, strictUnit, ← Category.assoc, ← Q.map_comp, h, Q.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) hu

private def comparison (X : CochainComplex.Plus D) :
    derivedObj T X.obj X.property ⟶ (G).obj X :=
  let W := (mp V).obj X
  (Functor.mapDerivedCategoryIdIso B).inv.app _ ≫ (compareDerived T V L t X).hom ≫
    (rf L ⋙ Plus.ι).map (Plus.ι.preimageIso
      (X := Plus.Qh.obj ((q).obj W)) (Y := Plus.Q.obj W)
      ((quotientCompQhIso _).app W.obj ≪≫ ((Plus.QCompιIso _).app W).symm)).hom

/-- Clear the inverse of the reindexed resolution map. The resulting formula
only involves a computation on the source and the strict comparison on `P`. -/
private theorem comparison_resolution (X : CochainComplex.Plus D) :
    ∃ (P : CochainComplex.Plus D) (i : X ⟶ P) (hi : QuasiIso i.hom)
      (hp : ∀ n, Injective (P.obj.X n)),
      comparison T V L t X ≫ (G).map i =
        (compute T i hi hp).hom ≫ strictUnit T V L t P := by
  obtain ⟨P, i, hi, hp, he⟩ := exists_comparison T V L t X
  refine ⟨P, i, hi, hp, ?_⟩
  dsimp only [comparison]
  rw [he, last_hom, Category.assoc, Category.assoc]
  exact compareOn_formula T V L t i hi hp

private theorem comparison_unit (X : CochainComplex.Plus D) :
    rawUnit T X ≫ comparison T V L t X = strictUnit T V L t X := by
  obtain ⟨P, i, hi, hp, he⟩ := comparison_resolution T V L t X
  have := target_iso V L i hi
  have := unit_iso T P hp
  have h : rawUnit T X ≫ (compute T i hi hp).hom = Q.map ((mc T).map i.hom) := by
    rw [← cancel_mono (rawUnit T P), Category.assoc, compute_unit]
    exact (rawUnit_natural T i).symm
  rw [← cancel_mono ((G).map i), Category.assoc, he, ← Category.assoc, h]
  exact strictUnit_natural T V L t i

private theorem lift_map (f : X ⟶ Y) (i : X ⟶ P) (j : Y ⟶ S)
    (hi : QuasiIso i.hom) (hs : ∀ n, Injective (S.obj.X n)) :
    ∃ g : P ⟶ S, Nonempty (Homotopy (i ≫ g).hom (f ≫ j).hom) := by
  obtain ⟨n, hn⟩ := S.property
  have := CochainComplex.isKInjective_of_injective S.obj n
  obtain ⟨g, h⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i.hom (f ≫ j).hom).1
  exact ⟨ObjectProperty.homMk g, h⟩

private theorem comparison_natural (f : X ⟶ Y) :
    comparison T V L t X ≫ (G).map f =
      (derivedUnbounded T).map ((q).map f) ≫ comparison T V L t Y := by
  obtain ⟨P, i, hi, hp, hX⟩ := comparison_resolution T V L t X
  obtain ⟨S, j, hj, hs, hY⟩ := comparison_resolution T V L t Y
  obtain ⟨g, ⟨h⟩⟩ := lift_map f i j hi hs
  have := target_iso V L j hj
  rw [← cancel_mono ((G).map j), Category.assoc, ← Functor.map_comp, ← target_eq V L h,
    Functor.map_comp, ← Category.assoc, hX, Category.assoc, ← strictUnit_natural,
    ← Category.assoc, compute_natural T f i j hi hj hp hs g h, Category.assoc,
    Category.assoc _ (comparison T V L t Y), hY]

end Compatibility

universe u
variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (e : J ≌ I)

local notation "rl" => diagramRlim R J ⋙ Plus.ι
local notation "vp" => reindexComplex e R

variable {X Y : CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R)}

/-- On strict limits the comparison is the degreewise limit map along the
initial functor underlying the chart equivalence. -/
@[expose] def strictReindex (X : CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R)) :
    (mc lim).obj X.obj ⟶ (mc lim).obj ((vp).obj X).obj :=
  (NatTrans.mapHomologicalComplex
    (Functor.Initial.limIso (E := ModuleCat.{u+1} R) e.functor).symm.hom upZ).app X.obj

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Changing chart category
intertwines the chart unit with the unit on the large diagram category. -/
theorem reindexLimit_unit (X : CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R)) :
    chartUnit X ≫ (reindexLimit e X).hom =
      Q.map (strictReindex e X) ≫
        Plus.ι.map (lim.rightDerivedFunctorPlusUnit.app ((vp).obj X)) := by
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  have : V.Additive := ⟨by intros; rfl⟩
  exact comparison_unit lim V lim (Functor.Initial.limIso e.functor).symm X

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reindexing is natural for
all chain maps, with the target action given by localization in `D⁺`. -/
theorem reindexLimit_natural (f : X ⟶ Y) :
    (reindexLimit e X).hom ≫ (rl).map (Plus.Q.map ((vp).map f)) =
      chartLimitMap f ≫ (reindexLimit e Y).hom := by
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  have : V.Additive := ⟨by intros; rfl⟩
  exact comparison_natural lim V lim (Functor.Initial.limIso e.functor).symm f

/-- The reindexed map of a quasi-isomorphism becomes invertible in the
derived limit over the large chart category. -/
theorem reindexMap_isIso (i : X ⟶ Y) (hi : QuasiIso i.hom) :
    IsIso ((rl).map (Plus.Q.map ((vp).map i))) := by
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  have : V.Additive := ⟨by intros; rfl⟩
  exact target_iso V lim i hi

/-- Compute reindexing on any bounded-below injective replacement. The only
unit inverted is the unit on the replacement. -/
theorem reindexLimit_formula (i : X ⟶ Y) (hi : QuasiIso i.hom)
    (hy : ∀ n, Injective (Y.obj.X n)) :
    (reindexLimit e X).hom =
      chartLimitMap i ≫ @inv _ _ _ _ (chartUnit Y) (chartUnit_isIso Y hy) ≫
        Q.map (strictReindex e Y) ≫
        Plus.ι.map (lim.rightDerivedFunctorPlusUnit.app ((vp).obj Y)) ≫
        @inv _ _ _ _ ((rl).map (Plus.Q.map ((vp).map i))) (reindexMap_isIso e i hi) := by
  have := chartUnit_isIso Y hy
  have := reindexMap_isIso e i hi
  erw [← cancel_mono ((rl).map (Plus.Q.map ((vp).map i))), reindexLimit_natural,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ← reindexLimit_unit, IsIso.inv_hom_id_assoc]

section Source
variable (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
  (A : Plus (J ⥤ ModuleCat.{u+1} R))
  (a : Plus.ι.obj A ≅ largeObject R (cofaceModels (e.functor ⋙ Z)))

local notation "K" => diagramComplex (Z ⋙ affineCochains R)

open _root_.Masullo.ADIV.PrimeComparison.CechCochains
local notation "W" => largeDiagram (simplexComplex.obj (Functor.uncurry.obj Z ⋙ forgetMod R))

/-- The diagram map, viewed in the unbounded category, includes the
exchange with extension by zero and the last localization isomorphism. -/
theorem sourceDiagramIso_hom :
    Plus.ι.map (sourceDiagramIso e Z A a).hom =
      a.hom ≫ Q.map (mapHomologicalComplexExtendIso (raiseDiagram R e)
        (K) ComplexShape.embeddingUpNat).hom ≫
          (Plus.QCompιIso _).inv.app ((vp).obj (largeDiagram (K))) := by
  unfold sourceDiagramIso
  rw [Functor.preimageIso_hom, Functor.map_preimage]
  rfl

/-- Reindexing cancels the last factor of the comparison to the chart limit. -/
theorem sourceComparison_fac :
    (sourceComparison e Z A a).hom ≫ (reindexLimit e (largeDiagram (K))).hom =
      (rl).map (sourceDiagramIso e Z A a).hom := by
  rw [sourceComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom]

/-- The source chart equation, given the computation of the source isomorphism
in its defining module. -/
theorem sourceChartIso_fac (ha : sourceChartIso e Z A a = sourceComparison e Z A a) :
    (sourceChartIso e Z A a).hom ≫ (reindexLimit e (largeDiagram (K))).hom =
      (rl).map (sourceDiagramIso e Z A a).hom := by
  rw [ha, sourceComparison_fac]

/-- Apply naturality to the edge from chart cochains through inverse currying,
then cancel the forward currying isomorphism. -/
theorem reindexLimit_cofaces (j : (W) ⟶ Y) :
    chartLimitMap (kappa Z).hom ≫ (reindexLimit e (largeDiagram (K))).hom ≫
      (rl).map (Plus.Q.map ((vp).map ((kappa Z).inv ≫ j))) =
    chartLimitMap j ≫ (reindexLimit e Y).hom := by
  rw [reindexLimit_natural, ← Category.assoc, ← chartLimitMap_comp, Iso.hom_inv_id_assoc]

/-- The same cancellation for the source coface isomorphism, given its
forward map in the defining module. -/
theorem sourceCofaceIso_natural (j : (W) ⟶ Y)
    (hκ : (sourceCofaceIso Z).hom = chartLimitMap (kappa Z).hom) :
    (sourceCofaceIso Z).hom ≫ (reindexLimit e (largeDiagram (K))).hom ≫
      (rl).map (Plus.Q.map ((vp).map ((kappa Z).inv ≫ j))) =
    chartLimitMap j ≫ (reindexLimit e Y).hom := by
  rw [hκ, reindexLimit_cofaces]

end Source
end Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex
