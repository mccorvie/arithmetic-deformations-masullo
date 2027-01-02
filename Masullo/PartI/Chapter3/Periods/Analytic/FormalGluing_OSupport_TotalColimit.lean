module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Filtered.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_TotalColimit_Imports

/-!
# Čech descent and filtered colimits

Paper: Complete Theorem I.3.5.3.2, p. 103. An auxiliary fact used for the invariance of
cohomology with support under completion. If every augmentation in a filtered system is a
quasi-isomorphism onto the total complex, then so is the augmentation of any diagram
which computes the colimits of the cohomology groups.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
open Stacks.CechPushforward
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

section Edge
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]
    {C' : Type*} [Category* C'] [Abelian C'] [HasCountableCoproducts C']
    (S : C ⥤ C') [S.Additive] (D : SimplexCategory ⥤ CochainComplex C ℕ)

private def rows :
    doubleComplex (D ⋙ S.mapHomologicalComplex upN) ≅
      TotalMap.mapBicomplex S (doubleComplex D) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (congrArg (S.mapHomologicalComplex upN).map (alternatingCofaceMapComplex_obj_d D i)).trans
      ((map_objD (S.mapHomologicalComplex upN) D i).trans
        (alternatingCofaceMapComplex_obj_d (D ⋙ S.mapHomologicalComplex upN) i).symm))

private theorem finite_diagonal (n : ℕ) : Finite ↥(ComplexShape.π upN upN upN ⁻¹' {n}) := by
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_Iic (n, n)).subset
  rintro ⟨i, j⟩ (he : i + j = n)
  exact show i ≤ n ∧ j ≤ n from by omega

private def diagonal :
    (TotalMap.mapBicomplex S (doubleComplex D)).total upN ≅
      (S.mapHomologicalComplex upN).obj ((totalCochains C).obj D) := by
  have h := finite_diagonal
  exact TotalMap.totalIso (c₁₂ := upN) S (doubleComplex D)

private def compare :
    (totalCochains C').obj (D ⋙ S.mapHomologicalComplex upN) ≅
      (S.mapHomologicalComplex upN).obj ((totalCochains C).obj D) :=
  total.mapIso (rows S D) upN ≪≫ diagonal S D

private theorem compare_ι (i j n : ℕ) (h : i + j = n) :
    (doubleComplex (D ⋙ S.mapHomologicalComplex upN)).ιTotal upN i j n h ≫
      (compare S D).hom.f n = S.map ((doubleComplex D).ιTotal upN i j n h) := by
  change _ ≫ ((total.map (rows S D).hom upN).f n ≫ (diagonal S D).hom.f n) = _
  rw [ιTotal_map_assoc]
  change 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp]
  exact TotalMap.ι_totalMapf (c₁₂ := upN) S (doubleComplex D) n i j h

variable {D} in
private theorem compare_natural {E : SimplexCategory ⥤ CochainComplex C ℕ} (f : D ⟶ E) :
    (totalCochains C').map (Functor.whiskerRight f (S.mapHomologicalComplex upN)) ≫
        (compare S E).hom =
      (compare S D).hom ≫ (S.mapHomologicalComplex upN).map ((totalCochains C).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  refine HomologicalComplex₂.total.hom_ext upN fun i j h ↦ ?_
  let g : doubleComplex D ⟶ doubleComplex E := (AlgebraicTopology.alternatingCofaceMapComplex _).map f
  let g' : doubleComplex (D ⋙ S.mapHomologicalComplex upN) ⟶
      doubleComplex (E ⋙ S.mapHomologicalComplex upN) :=
    (AlgebraicTopology.alternatingCofaceMapComplex _).map
      (Functor.whiskerRight f (S.mapHomologicalComplex upN))
  have hl := ιTotal_map_assoc _ _ g' upN i j n h ((compare S E).hom.f n)
  have hr : S.map (((doubleComplex D).ιTotal upN i j n h) ≫ (total.map g upN).f n) = _ :=
    congrArg S.map (ιTotal_map _ _ g upN i j n h)
  rw [S.map_comp, S.map_comp, ← compare_ι S D i j n h, ← compare_ι S E i j n h] at hr
  exact hl.trans (hr.symm.trans (Category.assoc _ _ _))

variable {K : CochainComplex C ℕ} {D}
    (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (b : (Functor.const SimplexCategory).obj ((S.mapHomologicalComplex upN).obj K) ⟶
      D ⋙ S.mapHomologicalComplex upN)

private theorem edge_eq (h : b.app ⦋0⦌ = (S.mapHomologicalComplex upN).map (a.app ⦋0⦌)) :
    totalAugmentation b ≫ (compare S D).hom =
      (S.mapHomologicalComplex upN).map (totalAugmentation a) := by
  apply HomologicalComplex.hom_ext
  intro i
  erw [comp_f, totalAugmentation_f, h, Category.assoc, compare_ι S D 0 i i (Nat.zero_add i)]
  change S.map ((a.app ⦋0⦌).f i) ≫ _ = S.map ((totalAugmentation a).f i)
  rw [totalAugmentation_f]
  exact (S.map_comp _ _).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An additive functor may be applied before or
after forming the augmentation into the total complex. -/
public theorem total_edge (h : b.app ⦋0⦌ = (S.mapHomologicalComplex upN).map (a.app ⦋0⦌)) :
    QuasiIso (totalAugmentation b) ↔
      QuasiIso ((S.mapHomologicalComplex upN).map (totalAugmentation a)) := by
  rw [← edge_eq S a b h]
  exact (quasiIso_iff_comp_right (totalAugmentation b) (compare S D).hom).symm

private theorem map_total {E : SimplexCategory ⥤ CochainComplex C ℕ} (f : D ⟶ E)
    (h : ∀ n, QuasiIso ((S.mapHomologicalComplex upN).map (f.app n))) :
    QuasiIso ((S.mapHomologicalComplex upN).map ((totalCochains C).map f)) := by
  apply (quasiIso_iff_comp_left (compare S D).hom _).mp
  rw [← compare_natural]
  have := TorsionTotal.total_map (Functor.whiskerRight f (S.mapHomologicalComplex upN)) h
  exact (quasiIso_iff_comp_right _ (compare S E).hom).mpr this

end Edge

section Transpose
variable {I A : Type*} [Category* I] [Category* A] [Abelian A]

private def transpose : (I ⥤ CochainComplex A ℕ) ⥤ CochainComplex (I ⥤ A) ℕ where
  obj F :=
    { X := fun n ↦ F ⋙ eval _ upN n
      d := fun n k ↦
        { app := fun i ↦ (F.obj i).d n k
          naturality := fun _ _ f ↦ (F.map f).comm n k }
      shape := fun n k h ↦ NatTrans.ext (funext fun i ↦ (F.obj i).shape n k h)
      d_comp_d' := fun n k l _ _ ↦ NatTrans.ext (funext fun i ↦ (F.obj i).d_comp_d n k l) }
  map f :=
    { f := fun n ↦ Functor.whiskerRight f (eval _ upN n)
      comm' := fun n k _ ↦ NatTrans.ext (funext fun i ↦ (f.app i).comm n k) }
  map_id _ := rfl
  map_comp _ _ := rfl

private def pointwiseIso (K : CochainComplex (I ⥤ A) ℕ) (n : ℕ) :
    (K.asFunctor ⋙ homologyFunctor A upN n) ≅ K.homology n := by
  let R := K.sc n
  let E := evaluation I A
  refine NatIso.ofComponents (fun X ↦ R.mapHomologyIso (E.obj X)) ?_
  intro X Y g
  change ShortComplex.homologyMap (R.mapNatTrans (E.map g)) ≫
    (R.mapHomologyIso (E.obj Y)).hom = (R.mapHomologyIso (E.obj X)).hom ≫ R.homology.map g
  rw [R.homologyMap_mapNatTrans, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable {B : Type*} [Category* B] [Abelian B]
    (S : (I ⥤ A) ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

private theorem quasi_of_pointwise {K L : CochainComplex (I ⥤ A) ℕ} (f : K ⟶ L)
    (hf : ∀ n, IsIso (S.map (Functor.whiskerRight
      (complexOfFunctorsToFunctorToComplex.map f) (homologyFunctor A upN n)))) :
    QuasiIso ((S.mapHomologicalComplex upN).map f) := by
  rw [quasiIso_iff]
  intro n
  let g := (shortComplexFunctor _ upN n).map f
  let a : Arrow.mk (Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map f)
      (homologyFunctor A upN n)) ≅ Arrow.mk (homologyMap f n) :=
    Arrow.isoMk (pointwiseIso K n) (pointwiseIso L n)
      (NatTrans.ext (funext fun X ↦
        (ShortComplex.mapHomologyIso_hom_naturality g ((evaluation I A).obj X)).symm))
  have hi : IsIso (S.map (homologyMap f n)) :=
    ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff (S.mapArrow.mapIso a)).mp (hf n)
  apply (quasiIsoAt_iff _ n).mpr
  change ShortComplex.QuasiIso (S.mapShortComplex.map g)
  rw [ShortComplex.quasiIso_iff]
  exact ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app
        (Arrow.mk g))).mpr hi

/-- A cocone of complexes, as a map to a constant diagram. -/
private def coconeMap {K : I ⥤ CochainComplex A ℕ} (c : Cocone K) :
    transpose.obj K ⟶ ((Functor.const I).mapHomologicalComplex upN).obj c.pt where
  f n := { app := fun i ↦ (c.ι.app i).f n
           naturality := fun _ _ f ↦ congrArg (fun g ↦ g.f n) (c.ι.naturality f) }
  comm' n k _ := NatTrans.ext (funext fun i ↦ (c.ι.app i).comm n k)

private theorem cocone_quasi [CategoryTheory.IsConnected I] [HasColimitsOfShape I A]
    [PreservesFiniteLimits (colim : (I ⥤ A) ⥤ A)]
    {K : I ⥤ CochainComplex A ℕ} (c : Cocone K)
    (h : ∀ n, Nonempty (IsColimit ((homologyFunctor A upN n).mapCocone c))) :
    QuasiIso (((colim : (I ⥤ A) ⥤ A).mapHomologicalComplex upN).map (coconeMap c)) := by
  refine quasi_of_pointwise _ _ fun n ↦ ?_
  let G := homologyFunctor A upN n
  have e : (G.mapCocone c).ι = Functor.whiskerRight c.ι G ≫ (Functor.constComp I c.pt G).hom :=
    NatTrans.ext (funext fun _ ↦ (Category.comp_id _).symm)
  have hi := (Cocone.isColimit_iff_isIso_colimMap_ι _).mp (h n)
  rw [e] at hi
  change IsIso (colim.map (_ ≫ _)) at hi
  rw [Functor.map_comp, isIso_comp_right_iff] at hi
  exact hi

end Transpose

universe u

section Main
variable {I : Type u} [SmallCategory I] [IsFiltered I]
    {K : I ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    {D : I ⥤ SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

variable (I) in
private abbrev constants : AddCommGrpCat.{u+1} ⥤ (I ⥤ AddCommGrpCat.{u+1}) := Functor.const I

private instance constants_additive : (constants I).Additive := ⟨by intros; rfl⟩

private def sourceAug (a : K ⋙ Functor.const SimplexCategory ⟶ D) :
    (Functor.const SimplexCategory).obj (transpose.obj K) ⟶ D.flip ⋙ transpose where
  app s := transpose.map
    { app := fun i ↦ (a.app i).app s
      naturality := fun _ _ f ↦ congrArg (fun g ↦ g.app s) (a.naturality f) }
  naturality s t f := by
    apply HomologicalComplex.hom_ext
    intro n
    refine NatTrans.ext (funext fun i ↦ ?_)
    exact congrArg (fun g ↦ g.f n) ((a.app i).naturality f)

private def targetAug {k : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {d : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (b : (Functor.const SimplexCategory).obj k ⟶ d) :
    (Functor.const SimplexCategory).obj (((constants I).mapHomologicalComplex upN).obj k) ⟶
      d ⋙ (constants I).mapHomologicalComplex upN where
  app s := ((constants I).mapHomologicalComplex upN).map (b.app s)
  naturality s t f := by
    refine Eq.trans ?_ ((congrArg ((constants I).mapHomologicalComplex upN).map (b.naturality f)).trans
      (((constants I).mapHomologicalComplex upN).map_comp _ _))
    exact (Category.id_comp _).trans
      (congrArg ((constants I).mapHomologicalComplex upN).map (Category.id_comp _).symm)

private def diagramMap (d : Cocone D) :
    D.flip ⋙ transpose ⟶ d.pt ⋙ (constants I).mapHomologicalComplex upN where
  app s := coconeMap (((evaluation _ _).obj s).mapCocone d)
  naturality s t f := by
    apply HomologicalComplex.hom_ext
    intro n
    refine NatTrans.ext (funext fun i ↦ ?_)
    exact congrArg (fun g ↦ g.f n) ((d.ι.app i).naturality f)

private theorem const_reflects {X Y : CochainComplex AddCommGrpCat.{u+1} ℕ} (f : X ⟶ Y)
    (h : QuasiIso (((colim : (I ⥤ AddCommGrpCat.{u+1}) ⥤ _).mapHomologicalComplex upN).map
      (((constants I).mapHomologicalComplex upN).map f))) : QuasiIso f := by
  have hc : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  let F : AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1} := constants I ⋙ colim
  let e : F ≅ 𝟭 _ := asIso (colimConstAdj (J := I) (C := AddCommGrpCat.{u+1})).counit
  have hL : (colim : (I ⥤ AddCommGrpCat.{u+1}) ⥤ AddCommGrpCat.{u+1}).Additive := inferInstance
  have : F.Additive := Functor.instAdditiveComp (constants I) colim
  let e' := NatIso.mapHomologicalComplex e upN
  have hf : QuasiIso ((F.mapHomologicalComplex upN).map f) := h
  have hg : QuasiIso ((((𝟭 AddCommGrpCat.{u+1}).mapHomologicalComplex upN)).map f) := by
    apply (quasiIso_iff_comp_left (e'.hom.app X) _).mp
    rw [← e'.hom.naturality]
    infer_instance
  exact hg

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Suppose that every member of a filtered system
of coaugmented cosimplicial complexes is quasi-isomorphic to its total complex. Then the same
holds for each coaugmented diagram whose cohomology is the colimit of the cohomology of the
system, at the base and in every cosimplicial degree. -/
public theorem total_colimit (a : K ⋙ Functor.const SimplexCategory ⟶ D)
    (ha : ∀ i, QuasiIso (totalAugmentation (K := K.obj i) (D := D.obj i) (a.app i)))
    (k : Cocone K) (d : Cocone D) (b : (Functor.const SimplexCategory).obj k.pt ⟶ d.pt)
    (w : ∀ i s, (a.app i).app s ≫ (d.ι.app i).app s = k.ι.app i ≫ b.app s)
    (hk : ∀ n, Nonempty (IsColimit ((homologyFunctor _ upN n).mapCocone k)))
    (hd : ∀ s n, Nonempty (IsColimit ((homologyFunctor _ upN n).mapCocone
      (((evaluation _ _).obj s).mapCocone d)))) :
    QuasiIso (totalAugmentation b) := by
  have hc : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  let L : (I ⥤ AddCommGrpCat.{u+1}) ⥤ AddCommGrpCat.{u+1} := colim
  have h1 : QuasiIso (totalAugmentation (sourceAug a)) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro i
    exact (total_edge ((evaluation I _).obj i) (sourceAug a) (a.app i) rfl).mp (ha i)
  have h2 : QuasiIso ((L.mapHomologicalComplex upN).map (totalAugmentation (sourceAug a))) :=
    inferInstance
  have h3 := cocone_quasi k hk
  have h4 : QuasiIso ((L.mapHomologicalComplex upN).map ((totalCochains _).map (diagramMap d))) :=
    map_total L (diagramMap d) fun s ↦ cocone_quasi _ (hd s)
  have e : totalAugmentation (sourceAug a) ≫ (totalCochains _).map (diagramMap d) =
      coconeMap k ≫ totalAugmentation (targetAug b) := by
    refine totalAugmentation_naturality _ _ _ _ (NatTrans.ext (funext fun s ↦ ?_))
    apply HomologicalComplex.hom_ext
    intro n
    refine NatTrans.ext (funext fun i ↦ ?_)
    exact congrArg (fun g ↦ g.f n) (w i s)
  have h5 : QuasiIso ((L.mapHomologicalComplex upN).map (totalAugmentation (targetAug (I := I) b))) := by
    apply (quasiIso_iff_comp_left ((L.mapHomologicalComplex upN).map (coconeMap k)) _).mp
    rw [← Functor.map_comp, ← e, Functor.map_comp]
    infer_instance
  apply const_reflects (I := I)
  rw [← edge_eq (constants I) b (targetAug b) rfl, Functor.map_comp]
  infer_instance

end Main

end Masullo.Complete.BettiLattices.FormalGluing.Support
