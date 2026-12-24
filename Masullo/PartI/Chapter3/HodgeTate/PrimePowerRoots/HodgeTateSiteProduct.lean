module

public import Masullo.PartI.Chapter2.Crystals.SiteMultiplication
public import Masullo.PartI.Chapter2.Crystals.RawSitePullback
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateMultiplicative
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateSiteProduct_Imports

/-!
# Cup product on the localized crystalline site

Complete, Theorem I.3.1.4.1 and Propositions I.3.1.5.1–2, pp. 79–83.

The whole-chart comparison is natural after prime-power base change.
The projections of the common bar realization follow from
`SiteMultiplication.chartRealize_resolution`. They identify the derived
scalar extension of `SiteMultiplication.μsite` with the affine cup.

At order p the comparison identifies the cup with wedge on twisted
forms. At arbitrary prime-power stages it compares the products of the
two nerves. The affine line obstructs extending the forms formula to
orders divisible by p² among powers of p.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SiteProduct

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite Masullo.Complete.Globalisation Masullo.Complete.Crystals
open Masullo.Complete.UncompletedCrystalline PairedSite TaylorNatural CosimplicialCup
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
open scoped TensorProduct ChangeOfRings Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "X(" A ")" => smoothSpec.obj (op A)
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "ιD" => DerivedCategory.Plus.ι
local notation "site(" X ")" => DerivedCategory.Plus.ι.obj (cohomology X)
local notation "B[" A "]" => common habiroData A
local notation "D[" R "]" => DerivedCategory ((ModuleCat R : Type 1))
local notation "sq[" R "," Z "]" =>
  Functor.obj (Functor.obj (DerivedTensorProduct.tensor (canonicalDerivedTensorProduct R)) Z) Z
local notation "I[" R "]" => (𝟙_ (CochainComplex ((ModuleCat R : Type 1)) ℤ))
local notation "G[" f "]" => (TotalDerivedExtensionScalars.functor (CosimplicialCup.scalarExtension f))
local notation "H[" R "," i "]" => (DerivedCategory.homologyFunctor ((ModuleCat R : Type 1)) (i : ℤ))

section Products

variable {R : Type} [CommRing R] {U X Y Z : D[R]}
  {μ : sq[R,X] ⟶ X} {ν : sq[R,Y] ⟶ Y} {ξ : sq[R,Z] ⟶ Z}
  {η : U ⟶ X} {θ : U ⟶ Y} {ε : U ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z}

/-- Preserve the specified derived product and unit. Under base change the
common source of the unit maps is the derived extension of the unit. -/
@[expose] def Respects (a : X ⟶ Y) (μ : sq[R,X] ⟶ X) (η : U ⟶ X)
    (ν : sq[R,Y] ⟶ Y) (θ : U ⟶ Y) : Prop :=
  PreservesCup a μ ν ∧ η ≫ a = θ

theorem Respects.trans (ha : Respects a μ η ν θ) (hb : Respects b ν θ ξ ε) :
    Respects (a ≫ b) μ η ξ ε := by
  refine ⟨?_, by rw [← Category.assoc, ha.2, hb.2]⟩
  change μ ≫ a ≫ b = _
  rw [← Category.assoc, show μ ≫ a = _ from ha.1, Category.assoc,
    show ν ≫ b = _ from hb.1, tensorMap_comp_assoc]

theorem Respects.symm (e : X ≅ Y) (h : Respects e.hom μ η ν θ) :
    Respects e.inv ν θ μ η := by
  refine ⟨?_, by rw [← h.2, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    show μ ≫ e.hom = _ from h.1, tensorMap_comp_assoc, Iso.inv_hom_id, tensorMap_id,
    Category.id_comp]

/-- Derived scalar extension of the given multiplication, using the
monoidal comparison of the two derived tensor products. -/
@[expose] def baseCup {S : Type} [CommRing S] (f : R →+* S) (μ : sq[R,X] ⟶ X) :
    sq[S,G[f].obj X] ⟶ G[f].obj X :=
  (scalarTensorIso f X X).hom ≫ G[f].map μ

theorem Respects.baseChange {S : Type} [CommRing S] (f : R →+* S) (h : Respects a μ η ν θ) :
    Respects (G[f].map a) (baseCup f μ) (G[f].map η) (baseCup f ν) (G[f].map θ) := by
  refine ⟨?_, by rw [← Functor.map_comp, h.2]⟩
  unfold PreservesCup baseCup
  rw [Category.assoc, scalarTensorIso_natural_assoc, ← Functor.map_comp, ← Functor.map_comp,
    show μ ≫ a = _ from h.1]

end Products

section Cohomology
-- Use the free one-generator test complexes as in HodgeTateMultiplicative.
-- This gives naturality even for an arbitrary source in the derived category.
open RingTheory.TorProducts

variable {R : Type} [CommRing R]
local notation "C" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "F[" i "]" => DerivedCategory.homologyFunctorFactors (ModuleCat R) i
local notation "T" => canonicalDerivedTensorProduct R

variable {K L P N : CochainComplex (ModuleCat.{0} R) ℤ} {i j : ℤ}

private def cl (K : C) (i : ℤ) (x : K.cycles i) : H[i].obj (Q.obj K) :=
  F[i].inv.app K (K.homologyπ i x)

private theorem cl_map (a : K ⟶ L) (x : K.cycles i) :
    H[i].map (Q.map a) (cl K i x) = cl L i (cyclesMap a i x) := by
  have h := F[i].inv.naturality a
  dsimp only [Functor.comp_map] at h
  exact ConcreteCategory.congr_hom
    (((congrArg (K.homologyπ i ≫ ·) h.symm).trans (homologyπ_naturality_assoc a i _))) x

private theorem cl_eq (a : K ⟶ L) (x : K.cycles i) (y : L.cycles i)
    (h : a.f i (K.iCycles i x) = L.iCycles i y) :
    H[i].map (Q.map a) (cl K i x) = cl L i y := by
  rw [cl_map]
  apply congrArg (cl L i)
  apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cyclesMap_i a i) x).trans h

private theorem pure_map (a : K ⟶ P) (b : L ⟶ N) (x : K.X i) (y : L.X j) :
    (a ⊗ₘ b).f (i+j) (pureTensor K L rfl x y) =
      pureTensor P N rfl (a.f i x) (b.f j y) := by
  have e := ι_mapBifunctorMap a b (curriedTensor (ModuleCat.{0} R)) (.up ℤ) i j (i+j) rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[R] y)

private theorem cycle_source (x : K.cycles i) :
    ∃ (P : C) (_ : P.IsKProjective) (_ : P.KFlat) (a : P ⟶ K) (z : P.cycles i),
      a.f i (P.iCycles i z) = K.iCycles i x := by
  let M := ModuleCat.of R R
  let P := (CochainComplex.singleFunctor (ModuleCat R) i).obj M
  have : Module.Projective R M := inferInstanceAs (Module.Projective R R)
  have : Projective M := ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ n : ℤ, Projective (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Projective.of_iso (singleObjXIsoOfEq (.up ℤ) i M n hn).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) i M n hn).projective
  have : ∀ n : ℤ, Module.Flat R (P.X n) := fun n => by
    by_cases hn : n = i
    · exact Module.Flat.of_linearEquiv (singleObjXIsoOfEq (.up ℤ) i M n hn).toLinearEquiv
    · exact Module.Flat.of_linearEquiv (isZero_single_obj_X (.up ℤ) i M n hn).isoZero.toLinearEquiv
  let z : M ⟶ K.cycles i := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let a : P ⟶ K := mkHomFromSingle (z ≫ K.iCycles i) (fun k _ => by simp)
  let e := singleObjCyclesSelfIso (.up ℤ) i M
  refine ⟨P, CochainComplex.isKProjective_of_projective P i,
    CochainComplex.KFlat.kFlat_of_flat P i, a, e.inv (1 : R), ?_⟩
  have h : e.inv ≫ P.iCycles i ≫ a.f i = z ≫ K.iCycles i := by
    rw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles, mkHomFromSingle_f,
      Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom h (1 : R)).trans (congrArg (K.iCycles i) (one_smul R x))

variable {X Y : DerivedCategory (ModuleCat.{0} R)}

private theorem cl_lift (x : K.cycles i) (f : Q.obj K ⟶ X) (e : Q.obj P ≅ X)
    (a : K ⟶ P) (ha : Q.map a = f ≫ e.inv) :
    H[i].map e.hom (cl P i (cyclesMap a i x)) = H[i].map f (cl K i x) := by
  rw [← cl_map, ← ModuleCat.comp_apply, ← Functor.map_comp, ha, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem cl_pair {x : K.cycles i} {y : L.cycles j}
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y))
    (a : K ⟶ P) (b : L ⟶ N)
    (z : P.cycles i ⊗ N.cycles j ⟶ (P ⊗ N).cycles (i+j))
    (hz : z ≫ (P ⊗ N).iCycles (i+j) =
      (P.iCycles i ⊗ₘ N.iCycles j) ≫ ιTensorObj P N i j (i+j) rfl) :
    H[i+j].map (Q.map (a ⊗ₘ b)) (cl (K ⊗ L) (i+j) w) =
      cl (P ⊗ N) (i+j) (z (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)) := by
  apply cl_eq
  rw [hw, pure_map, ← ModuleCat.comp_apply z, hz, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← ModuleCat.comp_apply (cyclesMap a i), ← ModuleCat.comp_apply (cyclesMap b j),
    cyclesMap_i, cyclesMap_i]
  rfl

-- Compare the representatives of Stacks 068H with two maps from projective
-- complexes. We will use only the free rank-one complexes in single degrees.
private theorem tensor_cl [K.IsKProjective] [L.IsKProjective] (hK : K.KFlat) (hL : L.KFlat)
    (f : Q.obj K ⟶ X) (g : Q.obj L ⟶ Y) (x : K.cycles i) (y : L.cycles j)
    (w : (K ⊗ L).cycles (i+j))
    (hw : (K ⊗ L).iCycles (i+j) w = pureTensor K L rfl (K.iCycles i x) (L.iCycles j y)) :
    (cohomologyTensorProduct X Y i j).map
        (H[i].map f (cl K i x) ⊗ₜ[R] H[j].map g (cl L j y)) =
      H[i+j].map (((T).comparison K L hK hL).inv ≫ tensorMap f g) (cl (K ⊗ L) (i+j) w) := by
  obtain ⟨P, N, hP, hN, e, d, z, hz, hm⟩ := cohomologyTensorProduct_map_cocycles X Y i j
  obtain ⟨a, ha⟩ := TorCrossProduct.exists_lift_of_isKProjective K P (f ≫ e.inv)
  obtain ⟨b, hb⟩ := TorCrossProduct.exists_lift_of_isKProjective L N (g ≫ d.inv)
  let t := tensorMap e.inv d.inv ≫ ((T).comparison P N hP hN).hom
  have ht : (((T).comparison K L hK hL).inv ≫ tensorMap f g) ≫ t = Q.map (a ⊗ₘ b) := by
    dsimp only [t]
    rw [Category.assoc, tensorMap_comp_assoc, ← ha, ← hb, tensorMap, Category.assoc,
      (T).comparison_naturality a b hK hP hL hN, Iso.inv_hom_id_assoc]
    rfl
  apply (ModuleCat.mono_iff_injective (H[i+j].map t)).mp inferInstance
  rw [← ModuleCat.comp_apply (H[i+j].map _) (H[i+j].map t), ← Functor.map_comp, ht, cl_pair w hw a b z hz]
  have he := ConcreteCategory.congr_hom hm (cyclesMap a i x ⊗ₜ[R] cyclesMap b j y)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  rw [← cl_lift x f e a ha, ← cl_lift y g d b hb]
  apply (ModuleCat.mono_iff_injective (F[i+j].hom.app (P ⊗ N))).mp inferInstance
  unfold cl
  rw [← ModuleCat.comp_apply (F[i+j].inv.app _), Iso.inv_hom_id_app]
  dsimp only [t, tensorMap]
  rw [Category.assoc]
  exact he

private theorem single_class (x : H[i].obj X) :
    ∃ (P : C) (_ : P.IsKProjective) (_ : P.KFlat) (a : Q.obj P ⟶ X) (z : P.cycles i),
      H[i].map a (cl P i z) = x := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  let t := K.homologyπ i ≫ F[i].inv.app K ≫ H[i].map e.hom
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective t).mp inferInstance x
  obtain ⟨P, hp, hf, a, z, hz⟩ := cycle_source y
  refine ⟨P, hp, hf, Q.map a ≫ e.hom, z, ?_⟩
  rw [Functor.map_comp, ModuleCat.comp_apply, cl_eq a z y hz]
  exact hy

/-- The product on cohomology of Stacks, Tag 068H, is natural for
a derived morphism preserving the two specified multiplications. -/
theorem cupH_map {f : X ⟶ Y} {μ : sq[R,X] ⟶ X} {ν : sq[R,Y] ⟶ Y}
    (h : PreservesCup f μ ν) (x : H[i].obj X) (y : H[j].obj X) :
    H[i+j].map f (cupH μ i j x y) = cupH ν i j (H[i].map f x) (H[j].map f y) := by
  obtain ⟨P, hp, hP, a, u, rfl⟩ := single_class x
  obtain ⟨N, hn, hN, b, v, rfl⟩ := single_class y
  obtain ⟨m, hm⟩ := exists_tensorCycles P N i j
  let w := m (u ⊗ₜ[R] v)
  have hw : (P ⊗ N).iCycles (i+j) w =
      pureTensor P N rfl (P.iCycles i u) (N.iCycles j v) :=
    ConcreteCategory.congr_hom hm (u ⊗ₜ[R] v)
  change H[i+j].map f (H[i+j].map μ ((cohomologyTensorProduct X X i j).map
      (H[i].map a (cl P i u) ⊗ₜ[R] H[j].map b (cl N j v)))) =
    H[i+j].map ν ((cohomologyTensorProduct Y Y i j).map
      (H[i].map f (H[i].map a (cl P i u)) ⊗ₜ[R] H[j].map f (H[j].map b (cl N j v))))
  rw [← ModuleCat.comp_apply (H[i].map a), ← ModuleCat.comp_apply (H[j].map b),
    ← Functor.map_comp, ← Functor.map_comp, tensor_cl hP hN a b u v w hw,
    tensor_cl hP hN (a ≫ f) (b ≫ f) u v w hw]
  unfold PreservesCup at h
  simp only [← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc, h, tensorMap_comp_assoc]

end Cohomology

section Geometry

open SiteMultiplication Masullo.ADIV.PrimeComparison
local notation "AlgH" => (CommAlgCat Habiro : Type 1)
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)
local notation "Δ" => SimplexCategory
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "RL[" C "]" => (Q₊ ⋙ ChartSite.derivedLimit Habiro C ⋙ ιD)
local notation "pr[" K "," c "]" => DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro K c)

section
variable {C : Type} [SmallCategory C]

private theorem natural {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    ChartSite.derivedLimitAt Habiro K c ≫
      DerivedCategory.Plus.Q.map ((ChartSite.complexAt Habiro c).map f) =
      (ChartSite.derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map f) ≫
        ChartSite.derivedLimitAt Habiro L c := by
  erw [ChartSite.derivedLimitAt_def, ChartSite.derivedLimitAt_def, Category.assoc,
    ← Category.assoc ((ChartSite.derivedLimit Habiro C).map _)]
  refine Eq.trans ?_ (congrArg (· ≫ (ChartSite.derivedEvaluationIso Habiro L c).inv)
    ((NatTrans.rightDerivedFunctorPlus (ChartSite.limProjection Habiro c)).naturality
      (DerivedCategory.Plus.Q.map f))).symm
  erw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (Iso.inv_comp_eq (ChartSite.derivedEvaluationIso Habiro K c)).mpr
  erw [← Category.assoc]
  exact (Iso.eq_comp_inv (ChartSite.derivedEvaluationIso Habiro L c)).mpr
    (((evaluation C ModH).obj c).rightDerivedFunctorPlusUnit.naturality f)

private theorem proj (G : C ⥤ Cx) (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (c : C) :
    limitToDerivedLimit G hb ≫ DerivedCategory.Plus.ι.map
      (ChartSite.derivedLimitAt Habiro (diagramPlus G hb) c) =
        DerivedCategory.Q.map (limit.π G c) := by
  erw [limitToDerivedLimit, Category.assoc, ← Functor.map_comp, ChartSite.derivedLimitAt_unit]
  let u := ((NatTrans.mapCochainComplexPlus (ChartSite.limProjection Habiro c)).app
    (diagramPlus G hb)).hom
  have hu : limitToLim G ≫ u = limit.π G c :=
    HomologicalComplex.hom_ext _ _ fun n => limit.post_π G (HomologicalComplex.eval _ _ n) c
  exact (DerivedCategory.Q.map_comp (limitToLim G) u).symm.trans
    (congrArg DerivedCategory.Q.map hu)

private theorem natural' {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    RL[C].map f ≫ pr[L,c] = pr[K,c] ≫ Q.map ((ChartSite.complexAt Habiro c).map f).hom := by
  have e := congrArg (ιD).map (natural f c).symm
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

private theorem post_proj (F : C ⥤ Δ ⥤ AlgH)
    (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
    {B : Δ ⥤ AlgH} (i : B ≅ limit F) (c : C) :
    let K := diagramPlus (F ⋙ AC) h
    (Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
      (ιD).map ((lim : (C ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app K)) ≫ pr[K,c] =
      Q.map (Amap (i.hom ≫ limit.π F c)) := by
  intro K
  have e := proj (F ⋙ AC) h c
  unfold limitToDerivedLimit at e
  erw [Category.assoc] at e
  erw [Q.map_comp, Q.map_comp, Category.assoc, Category.assoc, Category.assoc,
    e, ← Q.map_comp, limit.post_π, ← Q.map_comp]
  exact congrArg Q.map ((AC).map_comp _ _).symm

end

section
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "Common" => (projection (etaleRings X) ⋙ (etaleRings X) ⋙ Hab.commonFunctor habiroData)
local notation "values" => (forgetGenerators X ⋙ M.val)
local notation "RLₓ" => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label (etaleRings X)) ⋙ ιD)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The common bar is the limit
of an augmented diagram of cosimplicial algebras. The augmentation and
the comparison on sections have the same image in the derived limit. -/
@[expose] def ChartResolution : Prop :=
    ∃ (F : Label (etaleRings X) ⥤ Δ ⥤ AlgH) (a : Common ⟶ F) (i : chartNerve X ≅ limit F)
      (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
      (b : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((Common ⋙ AC).obj k).X n))
      (d : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((values).obj k).X n))
      (t : Q.obj (A (chartNerve X)) ⟶ (RLₓ).obj (diagramPlus (Common ⋙ AC) b)),
      (∀ k, QuasiIso (Amap (a.app k))) ∧
      t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus (F ⋙ AC) h from
        ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight a AC))) =
        Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
          (ιD).map ((lim : (Label (etaleRings X) ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app
            (diagramPlus (F ⋙ AC) h)) ∧
      (chartRealize X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
          limitToDerivedLimit values d =
        t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus values d from
          ObjectProperty.homMk (toDiagramComplex
            (Functor.whiskerLeft (projection (etaleRings X) ⋙ (etaleRings X)) habiroCohomologyComplexUnit ≫
              Functor.whiskerLeft (forgetGenerators X) M.unit)))

/-- The bar and section identities hold for every choice of the chart model. -/
theorem chart_resolution : ChartResolution X M :=
  SiteMultiplication.chartRealize_resolution X M

private theorem chart_projection (c : Label (etaleRings X)) :
    ∃ (T : Δ ⥤ AlgH) (u : chartNerve X ⟶ T) (v : B[(etaleRings X).obj c.chart] ⟶ T)
      (_hv : IsIso (Q.map (Amap v))),
      (chartRealize X M).hom ≫ Q.map (limit.π M.val ((forgetGenerators X).obj c)) =
        (Q.map (Amap u) ≫ inv (Q.map (Amap v))) ≫
          Q.map (habiroCohomologyComplexUnit.app ((etaleRings X).obj c.chart)) ≫
            Q.map (M.unit.app ((forgetGenerators X).obj c)) := by
  obtain ⟨F, a, i, hF, b, d, t, ha, ht, hj⟩ := chart_resolution X M
  have hv := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha c)
  refine ⟨F.obj c, i.hom ≫ limit.π F c, a.app c, hv, ?_⟩
  have he : t ≫ pr[diagramPlus (Common ⋙ AC) b,c] =
      Q.map (Amap (i.hom ≫ limit.π F c)) ≫ inv (Q.map (Amap (a.app c))) := by
    have hh := congrArg (· ≫ pr[diagramPlus (F ⋙ AC) hF,c]) ht
    erw [Category.assoc, natural', post_proj] at hh
    apply (Iso.eq_comp_inv (@asIso _ _ _ _ _ hv)).mpr
    exact (Category.assoc _ _ _).trans hh
  have hh := congrArg (· ≫ pr[diagramPlus values d,c]) hj
  erw [Category.assoc (chartRealize X M).hom, Category.assoc (Q.map (limit.pre _ _)),
    proj, ← Q.map_comp, limit.pre_π, Category.assoc t,
    natural', ← Category.assoc t, he] at hh
  exact hh.trans (congrArg (_ ≫ ·) (Q.map_comp _ _))

end

local notation "R[" X "," U "]" => (Functor.obj (Descent.chartRings X) U)
local notation "N[" A "]" => Q.obj (CosimplicialCup.A B[A])
local notation "W[" A "]" => op (ChartSite.AffineEtale.whole (ObjectProperty.FullSubcategory.obj A))

section

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

private theorem model_unit (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso (Q.map (M.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH (.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private def nerveUnit (A : SmoothZ) : N[A] ≅ Q.obj (habiroCohomologyComplex.obj A) :=
  (@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A ≪≫ strictIso.app A

private theorem nerveUnit_hom (A : SmoothZ) :
    (nerveUnit A).hom = Q.map (habiroCohomologyComplexUnit.app A) :=
  NatTrans.congr_app strictIso_fac A

private def valueIso (U : X.obj.AffineEtaleᵒᵖ) : N[R[X,U]] ≅ Q.obj (M.val.obj U) :=
  nerveUnit R[X,U] ≪≫ @asIso _ _ _ _ _ (model_unit X M U)

/-- Evaluation on a chart followed by the inverse of the two resolution units. -/
def evaluate (U : X.obj.AffineEtaleᵒᵖ) : M.sections ⟶ N[R[X,U]] :=
  Q.map (limit.π M.val U) ≫ (valueIso X M U).inv

/-- The evaluation map recovers the cone projection after the two
resolution units. -/
theorem evaluate_spec (U : X.obj.AffineEtaleᵒᵖ) :
    evaluate X M U ≫ Q.map (habiroCohomologyComplexUnit.app R[X,U]) ≫ Q.map (M.unit.app U) =
      Q.map (limit.π M.val U) := by
  erw [← nerveUnit_hom]
  change (Q.map (limit.π M.val U) ≫ (valueIso X M U).inv) ≫ (valueIso X M U).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem nerve_respects {B C : Δ ⥤ AlgH} (f : B ⟶ C) :
    Respects (Q.map (Amap f)) (cupD B) (unitD B) (cupD C) (unitD C) :=
  ⟨cupD_map f, unitD_map f⟩

private theorem realization {B : Δ ⥤ AlgH} {Z : D[Habiro]} (i : Q.obj (A B) ≅ Z) :
    Respects i.inv (SiteMultiplication.product i) (unitD B ≫ i.hom) (cupD B) (unitD B) := by
  unfold Respects PreservesCup SiteMultiplication.product
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, and_self]

private theorem evaluate_label (c : Label (etaleRings X)) :
    let U := (forgetGenerators X).obj c
    Respects (evaluate X M U) (μcharts X M) (ηcharts X M)
      (cupD B[R[X,U]]) (unitD B[R[X,U]]) := by
  intro U
  obtain ⟨T, u, v, hv, he⟩ := chart_projection X M c
  have eq : evaluate X M U =
      (chartRealize X M).inv ≫ Q.map (Amap u) ≫ inv (Q.map (Amap v)) := by
    apply (cancel_epi (chartRealize X M).hom).mp
    apply (cancel_mono (valueIso X M U).hom).mp
    erw [Iso.hom_inv_id_assoc, Category.assoc]
    change _ ≫ evaluate X M U ≫ (nerveUnit R[X,U]).hom ≫ Q.map (M.unit.app U) =
      _ ≫ (nerveUnit R[X,U]).hom ≫ Q.map (M.unit.app U)
    erw [nerveUnit_hom, evaluate_spec]
    exact he
  rw [eq]
  exact (realization (chartRealize X M)).trans
    ((nerve_respects u).trans (Respects.symm (asIso (Q.map (Amap v))) (nerve_respects v)))

private theorem evaluate_natural {U V : X.obj.AffineEtaleᵒᵖ} (f : U ⟶ V) :
    evaluate X M U ≫ Q.map (Amap ((Hab.commonFunctor habiroData).map ((Descent.chartRings X).map f))) =
      evaluate X M V := by
  let g := (Descent.chartRings X).map f
  have hn : Amap ((Hab.commonFunctor habiroData).map g) ≫ habiroCohomologyComplexUnit.app R[X,V] =
      habiroCohomologyComplexUnit.app R[X,U] ≫ (chartRule X).map f :=
    habiroCohomologyComplexUnit.naturality g
  apply (cancel_mono (valueIso X M V).hom).mp
  change _ ≫ (nerveUnit R[X,V]).hom ≫ Q.map (M.unit.app V) =
    _ ≫ (nerveUnit R[X,V]).hom ≫ Q.map (M.unit.app V)
  erw [nerveUnit_hom, evaluate_spec X M V, Category.assoc, ← Category.assoc (Q.map _),
    ← Q.map_comp, hn, Q.map_comp, Category.assoc _ (Q.map _), ← Q.map_comp,
    M.unit.naturality, Q.map_comp, ← Category.assoc _ (Q.map (M.unit.app U)),
    ← Category.assoc, evaluate_spec, ← Q.map_comp, limit.w]

/-- Paper: Complete I.2.1.2.1, p. 56. The evaluation of the common
chart bar at any affine étale chart is multiplicative and preserves one. -/
theorem evaluate_respects (U : X.obj.AffineEtaleᵒᵖ) :
    Respects (evaluate X M U) (μcharts X M) (ηcharts X M)
      (cupD B[R[X,U]]) (unitD B[R[X,U]]) := by
  obtain ⟨c, ⟨a⟩⟩ := exists_label (X := X) U.unop
  let f : (forgetGenerators X).obj c ⟶ U := a.inv.op
  rw [← evaluate_natural X M f]
  exact (evaluate_label X M c).trans (nerve_respects _)

end

/-- Paper: Complete I.2.1.2.1, p. 56. A simultaneous choice of the
injective models of the presheaves on affine étale charts. -/
def model (X : SmSch) : HyperModel ⊥ (chartRule X) := (exists_threeValues X).some.site

private theorem whole_iso (A : SmoothZ) :
    IsIso (evaluate X(A) (model X(A)) W[A]) := by
  let W : X(A).obj.AffineEtale := ChartSite.AffineEtale.whole A.obj
  have ht : IsTerminal W := IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.CostructuredArrow.homMk (Spec.preimage U.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) (by
        intro U g
        apply MorphismProperty.CostructuredArrow.Hom.ext
        apply Quiver.Hom.unop_inj
        apply Spec.map_injective
        exact (Category.comp_id _).symm.trans ((ChartSite.EtaleChart.affineEtale_w g).trans
          (Spec.map_preimage U.hom).symm))
  have : IsIso (limit.π (model X(A)).val W[A]) :=
    isIso_π_of_isInitial (initialOpOfTerminal ht) _
  exact IsIso.comp_isIso' (Q.map_isIso (limit.π (model X(A)).val W[A]))
    (valueIso X(A) (model X(A)) W[A]).isIso_inv

/-- Paper: Complete I.2.1.2.1, p. 56. The actual geometric comparison
evaluated at the whole affine chart, before cyclotomic completion. -/
def affineIso (A : SmoothZ) : site(X(A)) ≅ derivedTotal habiroData A :=
  e X(A) (model X(A)) ≪≫ @asIso _ _ _ _ _ (whole_iso A)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The independent product
of the site maps to the Alexander–Whitney product on the common nerve. -/
theorem affine_respects (A : SmoothZ) :
    Respects (affineIso A).hom (μsite X(A)) (ηsite X(A)) (cupD B[A]) (unitD B[A]) :=
  Respects.trans ⟨comparison_cup _ _, comparison_unit _ _⟩
    (evaluate_respects X(A) (model X(A)) W[A])

/-- Paper: Complete I.2.1.2.1, pp. 55–56. After arbitrary derived
base change, the geometric comparison still preserves cup and one. -/
theorem comparison_base {S : Type} [CommRing S] (f : Habiro →+* S)
    (X : SmSch) (M : HyperModel ⊥ (chartRule X)) :
    Respects (G[f].map (e X M).hom) (baseCup f (μsite X)) (G[f].map (ηsite X))
      (baseCup f (μcharts X M)) (G[f].map (ηcharts X M)) :=
  Respects.baseChange f ⟨comparison_cup _ _, comparison_unit _ _⟩

section Naturality
local notation "cmp[" X "]" => DerivedCategory.Plus.ι.map
  (Iso.hom (SiteMultiplication.charts.iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))))
variable (X : SmSch) (M : HabiroModel)

private theorem eval_site (B : HyperModel ⊥ (chartRule X)) (c : Label (etaleRings X)) :
    (e X B).hom ≫ Q.map (limit.π B.val ((forgetGenerators X).obj c)) =
      cmp[X] ≫ labelProjection X c ≫ Q.map ((labelToRule (etaleRings X)).app c) ≫
        Q.map (B.unit.app ((forgetGenerators X).obj c)) := by
  obtain ⟨h, he⟩ := comparison_sections X B
  have hh := congrArg (· ≫ pr[diagramPlus (forgetGenerators X ⋙ B.val) h,c]) he
  erw [Category.assoc (e X B).hom, Category.assoc (Q.map (limit.pre _ _)),
    proj, ← Q.map_comp, limit.pre_π,
    Category.assoc cmp[X] _ pr[diagramPlus (forgetGenerators X ⋙ B.val) h,c],
    natural'] at hh
  erw [← Q.map_comp]
  exact hh

private theorem eval_etale (c : Label (etaleRings X)) :
    siteToEtale SiteMultiplication.charts M X ≫
        Q.map (limit.π (M.model X).val ((forgetGenerators X).obj c)) =
      cmp[X] ≫ labelProjection X c ≫ Q.map ((labelToRule (etaleRings X)).app c) ≫
        Q.map ((M.model X).unit.app ((forgetGenerators X).obj c)) := by
  have := M.sectionsToLabels_isIso X
  have he : siteToEtale SiteMultiplication.charts M X ≫ M.sectionsToLabels X =
      cmp[X] ≫ RL[Label (etaleRings X)].map (M.labelMap X) := by
    erw [siteToEtale, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Functor.map_comp]
    rfl
  have hh := congrArg (· ≫ pr[diagramPlus (M.onLabels X) (M.onLabels_bounded X),c]) he
  erw [Category.assoc (siteToEtale _ _ _), HabiroModel.sectionsToLabels,
    Category.assoc (Q.map (limit.pre _ _)), proj, ← Q.map_comp,
    limit.pre_π, Category.assoc cmp[X], natural'] at hh
  erw [← Q.map_comp]
  exact hh

private def siteValue (U : X.obj.AffineEtaleᵒᵖ) :
    site(X) ⟶ Q.obj ((chartRule X).obj U) :=
  (e X (model X)).hom ≫ evaluate X (model X) U ≫ (nerveUnit R[X,U]).hom

private theorem value_natural {U V : X.obj.AffineEtaleᵒᵖ} (u : U ⟶ V) :
    siteValue X U ≫ Q.map ((chartRule X).map u) = siteValue X V := by
  unfold siteValue
  erw [nerveUnit_hom, nerveUnit_hom, Category.assoc (e X (model X)).hom,
    Category.assoc (evaluate X (model X) U), ← Q.map_comp,
    ← habiroCohomologyComplexUnit.naturality ((Descent.chartRings X).map u),
    Q.map_comp, ← Category.assoc (evaluate _ _ _), evaluate_natural]
  rfl

private theorem value_etale (U : X.obj.AffineEtaleᵒᵖ) :
    siteValue X U ≫ Q.map ((M.model X).unit.app U) =
      siteToEtale SiteMultiplication.charts M X ≫ Q.map (limit.π (M.model X).val U) := by
  obtain ⟨c, ⟨a⟩⟩ := exists_label (X := X) U.unop
  let V := (forgetGenerators X).obj c
  let f : V ⟶ U := a.inv.op
  have hv : siteValue X V =
      cmp[X] ≫ labelProjection X c ≫ Q.map ((labelToRule (etaleRings X)).app c) := by
    have := model_unit X (model X) V
    apply (cancel_mono (Q.map ((model X).unit.app V))).mp
    erw [siteValue, Category.assoc (e X (model X)).hom, Category.assoc (evaluate X (model X) V),
      nerveUnit_hom, evaluate_spec,
      eval_site, Category.assoc cmp[X], Category.assoc (labelProjection X c)]
    rfl
  erw [← value_natural X f, Category.assoc, ← Q.map_comp, (M.model X).unit.naturality,
    Q.map_comp, ← Category.assoc, hv, Category.assoc cmp[X] _ (Q.map ((M.model X).unit.app V)),
    Category.assoc (labelProjection X c), ← eval_etale X M c,
    Category.assoc, ← Q.map_comp, limit.w]

private theorem pair_value {Y : SmSch} (g : X ⟶ Y) (c : ChartPairs g) :
    (ιD).map (RawSitePullback.rawPB g) ≫ siteValue X ((pairSource g).obj c) ≫
        Q.map ((M.model X).unit.app ((pairSource g).obj c)) =
      (siteValue Y ((pairTarget g).obj c) ≫
        Q.map (habiroCohomologyComplex.map ((pairRingMap g).app c))) ≫
          Q.map ((M.model X).unit.app ((pairSource g).obj c)) := by
  erw [value_etale, ← Category.assoc, RawSitePullback.rawPB_etale, Category.assoc,
    HabiroModel.pullback, ← Q.map_comp, HabiroModel.pullbackComplex_π, Q.map_comp,
    ← Category.assoc, ← value_etale, Category.assoc, ← Q.map_comp, HabiroModel.unit_pull_app,
    Q.map_comp]
  exact (Category.assoc _ _ _).symm

private theorem pull_value {Y : SmSch} (g : X ⟶ Y)
    (V : X.obj.AffineEtale) (U : Y.obj.AffineEtale) (φ : R[Y,op U] ⟶ R[X,op V])
    (h : Spec.map φ.hom ≫ U.hom = V.hom ≫ g.hom) :
    ((ιD).map (RawSitePullback.rawPB g) ≫ siteValue X (op V)) ≫ Q.map ((M.model X).unit.app (op V)) =
      (siteValue Y (op U) ≫ Q.map (habiroCohomologyComplex.map φ)) ≫
        Q.map ((M.model X).unit.app (op V)) := by
  obtain ⟨c, a, b, he⟩ := exists_chartPair g V U φ h
  have hp := congrArg (· ≫ Q.map ((M.model X).val.map b.hom)) (pair_value X M g c)
  have hb := (M.model X).unit.naturality b.hom
  have ha := congrArg (fun f => Q.map (habiroCohomologyComplex.map f)) he
  simp only [Functor.map_comp] at ha
  simp only [Category.assoc] at hp
  erw [← Q.map_comp ((M.model X).unit.app _), ← hb, Q.map_comp,
    ← Category.assoc (siteValue X _), value_natural, ← Category.assoc (Q.map
      (habiroCohomologyComplex.map _)), ha,
    Category.assoc (Q.map (habiroCohomologyComplex.map ((Descent.chartRings Y).map a.hom))),
    ← Category.assoc (siteValue Y _), value_natural] at hp
  erw [Category.assoc, Category.assoc (siteValue Y _)]
  exact hp

end Naturality

local notation "pb[" φ "]" => DerivedCategory.Plus.ι.map
  (RawSitePullback.rawPB (CategoryTheory.Functor.map smoothSpec (Quiver.Hom.op φ)))

private theorem affine_value (A : SmoothZ) :
    siteValue X(A) W[A] = (affineIso A).hom ≫ (nerveUnit A).hom :=
  (Category.assoc _ _ _).symm

private theorem affine_natural_of_unit {A B : SmoothZ} (φ : A ⟶ B)
    {S : Type} [CommRing S] (f : Habiro →+* S) (M : HabiroModel)
    (hf : IsIso (G[f].map (Q.map ((M.model X(B)).unit.app W[B])))) :
    G[f].map pb[φ] ≫ G[f].map (affineIso B).hom =
      G[f].map (affineIso A).hom ≫ G[f].map ((derivedTotalFunctor habiroData).map φ) := by
  have h := pull_value X(B) M (smoothSpec.map φ.op) (ChartSite.AffineEtale.whole B.obj)
    (ChartSite.AffineEtale.whole A.obj) φ
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hu : (derivedTotalFunctor habiroData).map φ ≫ (nerveUnit B).hom =
      (nerveUnit A).hom ≫ Q.map (habiroCohomologyComplex.map φ) := by
    erw [nerveUnit_hom, nerveUnit_hom, ← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map (habiroCohomologyComplexUnit.naturality φ)
  apply (cancel_mono (G[f].map (nerveUnit B).hom)).mp
  apply (cancel_mono (G[f].map (Q.map ((M.model X(B)).unit.app W[B])))).mp
  erw [← G[f].map_comp, ← G[f].map_comp, ← G[f].map_comp, ← G[f].map_comp,
    ← G[f].map_comp, ← G[f].map_comp]
  apply congrArg G[f].map
  erw [affine_value, affine_value, ← Category.assoc _ (affineIso B).hom,
    Category.assoc (affineIso A).hom, ← hu, ← Category.assoc (affineIso A).hom] at h
  exact h

end Geometry

open SiteMultiplication
local notation "pb₀[" φ "]" => DerivedCategory.Plus.ι.map
  (RawSitePullback.rawPB (CategoryTheory.Functor.map smoothSpec (Quiver.Hom.op φ)))
local notation "O[" p "," n "]" => localCycl p n
local notation "E[" A "]" => derivedTotal habiroData A
local notation "σ[" p "," n "," s "]" => localStagePoint p n s
local notation "λ₀[" p "," n "]" => localPoint p n

section Specializations

variable {p : Nat.Primes} {b n : ℕ} [NeZero n]

/-- Paper: Complete I.2.1.2.1, p. 56, and I.3.1.5.1, p. 81.
Naturality at any point annihilating a product of prime-power divisors.
The whole-chart unit is cancelled only after changing scalars. -/
theorem affine_natural {A B : SmoothZ} (φ : A ⟶ B) {S : Type} [CommRing S]
    (f : Habiro →+* S) {c : Polynomial ℤ} (hc : c ∈ primePowerScalars)
    (hf : f (algebraMap (Polynomial ℤ) Habiro c) = 0) :
    G[f].map pb₀[φ] ≫ G[f].map (affineIso B).hom =
      G[f].map (affineIso A).hom ≫ G[f].map ((derivedTotalFunctor habiroData).map φ) := by
  obtain ⟨M⟩ := nonempty_habiroModel
  apply affine_natural_of_unit φ f M
  exact TaylorBaseChange.isIso_extend_of_reduction f _ (primePowerScalars_regular hc)
    hf _ (affine_unit_reduction hc (M.model X(B)) (op (ChartSite.AffineEtale.whole B.obj)))

private theorem mem_cycl (hn : n = p.val ^ (b+1)) : cycl n ∈ primePowerScalars := by
  rw [hn]
  exact cycl_mem_primePowerScalars p.property (by omega)

/-- Paper: Complete I.3.1.5.1, pp. 81–82. Both products and units
on the enlarged nerves are computed from the indicated arrows of
(I.3.1.5.3) and the two cyclotomic completion units. -/
theorem stage_respects (hn : n = p.val ^ (b+1)) {s : ℕ} (hs : 1 ≤ s)
    (ν : Enlargement) (A : SmoothZ) :
    let G := G[σ[p,n,s]]
    let μ := baseCup σ[p,n,s] (μsite X(A))
    let η := G.map (ηsite X(A))
    let i := G.map (affineIso A).hom
    let j := Q.map ((Original.extended ν).app A)
    let u := G.map (cyclotomicCompletionUnit.app E[A])
    let v := G.map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))
    let m := scalarCup σ[p,n,s] (common (enlargedData ν) A)
    let e := G.map (unitD (common (enlargedData ν) A))
    let h := (stage_derived p b s n hn hs ν A).2.2
    IsIso (i ≫ G.map j) ∧ IsIso ((i ≫ u) ≫ G.map (cyclotomicCompletionFunctor.map j)) ∧
    Respects (i ≫ G.map j) μ η m e ∧
    Respects ((i ≫ u) ≫ G.map (cyclotomicCompletionFunctor.map j)) μ η
      (transportCup v h.2 m) (e ≫ v) := by
  intro G μ η i j u v m e h
  have hi : IsIso i := G.map_isIso (affineIso A).hom
  obtain ⟨hj, hk, hu, hv⟩ := stage_derived p b s n hn hs ν A
  have ha := (affine_respects A).baseChange σ[p,n,s]
  have hm := stage_mul p b s n hn hs ν A
  have he : G.map (unitD B[A]) ≫ G.map j = e := by
    erw [← G.map_comp]
    apply congrArg G.map
    dsimp only [j]
    rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
    exact unitD_map (colimMap (Original.stagesArrow ν A))
  have hc : u ≫ G.map (cyclotomicCompletionFunctor.map j) = G.map j ≫ v :=
    (G.map_comp _ _).symm.trans ((congrArg G.map
      (cyclotomicCompletionUnit.naturality j).symm).trans (G.map_comp _ _))
  refine ⟨IsIso.comp_isIso' hi hj, IsIso.comp_isIso' (IsIso.comp_isIso' hi hu) hk,
    ha.trans ⟨hm.1, he⟩, ?_⟩
  refine (ha.trans (θ := G.map (unitD B[A])) (ε := G.map (unitD B[A]) ≫ u)
    ⟨preservesCup_transport u h.1 _, rfl⟩).trans ⟨hm.2, ?_⟩
  erw [Category.assoc, hc, ← Category.assoc, he]
  rfl

/-- The pullback on any thickened stage is the one induced by substitution. -/
theorem stage_natural (hn : n = p.val ^ (b+1)) (s : ℕ) {A B : SmoothZ} (φ : A ⟶ B) :
    let G := G[σ[p,n,s]]
    G.map pb₀[φ] ≫ G.map (affineIso B).hom =
      G.map (affineIso A).hom ≫ G.map ((derivedTotalFunctor habiroData).map φ) :=
  affine_natural φ σ[p,n,s] (Submonoid.pow_mem _ (mem_cycl hn) s)
    ((localStagePoint_algebraMap p n s _).trans (toLocalStage_cycl_pow p n s))

end Specializations

/-- Paper: Complete I.3.1.5.1, pp. 81–82. The two maps of
`stage_respects` commute with every homomorphism of smooth algebras.
This applies both to each thickened stage and to the cyclotomic point. -/
theorem enlarged_natural {A B : SmoothZ} (φ : A ⟶ B) (ν : Enlargement)
    {R : Type} [CommRing R] (f : Habiro →+* R) {c : Polynomial ℤ} (hc : c ∈ primePowerScalars)
    (hf : f (algebraMap (Polynomial ℤ) Habiro c) = 0) :
    let G := G[f]
    let C := cyclotomicCompletionFunctor
    let i := fun T => G.map (affineIso T).hom
    let j := fun T => Q.map ((Original.extended ν).app T)
    let u := fun T => G.map (cyclotomicCompletionUnit.app E[T])
    let g := (derivedTotalFunctor (enlargedData ν)).map φ
    CommSq (i A ≫ G.map (j A)) (G.map pb₀[φ]) (G.map g) (i B ≫ G.map (j B)) ∧
    CommSq ((i A ≫ u A) ≫ G.map (C.map (j A))) (G.map pb₀[φ]) (G.map (C.map g))
      ((i B ≫ u B) ≫ G.map (C.map (j B))) := by
  intro G C i j u g
  let v := (derivedTotalFunctor habiroData).map φ
  have h : CommSq (i A) (G.map pb₀[φ]) (G.map v) (i B) :=
    ⟨(affine_natural φ f hc hf).symm⟩
  have hj : CommSq (j A) v g (j B) :=
    Q.map_commSq (show CommSq ((Original.extended ν).app A) _ _ ((Original.extended ν).app B)
      from ⟨((Original.extended ν).naturality φ).symm⟩)
  have hu : CommSq (cyclotomicCompletionUnit.app E[A]) v (C.map v)
      (cyclotomicCompletionUnit.app E[B]) := ⟨(cyclotomicCompletionUnit.naturality v).symm⟩
  exact ⟨h.horiz_comp (G.map_commSq hj),
    (h.horiz_comp (G.map_commSq hu)).horiz_comp (G.map_commSq (C.map_commSq hj))⟩

section Unit

open CochainComplex.KFlatHomotopyTensor
open Masullo.ADIV.PrimeComparison.HodgeTateCup

section
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
local notation "E" => extensionOfScalarsCochain f
local notation "Ext" => ModuleCat.extendScalars f
local notation "upZ" => ComplexShape.up ℤ
private theorem extend_pure {K L : CochainComplex (ModuleCat.{0} R) ℤ} (a : K ⟶ L) (i : ℤ) (s : S) (x : K.X i) :
    ((E).map a).f i (s ⊗ₜ[R,f] x) = s ⊗ₜ[R,f] a.f i x := rfl
local notation "IR" => 𝟙_ (CochainComplex (ModuleCat R) ℤ)
local notation "IS" => 𝟙_ (CochainComplex (ModuleCat S) ℤ)
local notation "r₀" => (singleObjXSelf upZ 0 (ModuleCat.of R R))
local notation "s₀" => (singleObjXSelf upZ 0 (ModuleCat.of S S))

private def scalarOne : IS ⟶ (E).obj IR :=
  let v : ((E).obj IR).X 0 := (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R)
  mkHomFromSingle (K := (E).obj IR) (j := 0) (A := ModuleCat.of S S)
    (ModuleCat.ofHom (Y := ((E).obj IR).X 0) (LinearMap.toSpanSingleton S (((E).obj IR).X 0) v)) (by
      intro k _
      have hd : ((E).obj IR).d 0 k = 0 := by
        change (Ext).map ((IR).d 0 k) = _
        erw [single_obj_d, CategoryTheory.Functor.map_zero]
        rfl
      erw [hd, Limits.comp_zero])

private theorem scalarOne_apply :
    (scalarOne f).f 0 ((s₀).inv (1 : S)) = (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R) := by
  unfold scalarOne
  erw [← ModuleCat.comp_apply, mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  exact one_smul S (show ((E).obj IR).X 0 from (1 : S) ⊗ₜ[R,f] (r₀).inv (1 : R))

variable (B : SimplexCategory ⥤ CommAlgCat.{0} R)
local notation "Bₛ" B:arg => (B ⋙ extendAlgebras f)

private theorem scalarOne_comp :
    scalarOne f ≫ (E).map (awUnit B) ≫ (scalarIso f B).hom = awUnit (Bₛ B) := by
  apply from_single_hom_ext (j := (0 : ℤ)) (A := ModuleCat.of S S)
  apply (cancel_epi (s₀).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ((s₀).inv ≫ (scalarOne f ≫ (E).map (awUnit B) ≫ (scalarIso f B).hom).f 0) (1 : S) =
    ((s₀).inv ≫ (awUnit (Bₛ B)).f 0) (1 : S)
  rw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, scalarOne_apply]
  erw [extend_pure f (awUnit B), awUnit_apply B, awUnit_apply (Bₛ B), one_smul, one_smul]
  exact scalarIso_tmul f B 0 1 1

/-- The generator of the derived extension of the unit is represented by
`1 ⊗ 1` on the single free complex in degree zero. -/
def baseOne : Q.obj I[S] ⟶ G[f].obj (Q.obj I[R]) :=
  Q.map (scalarOne f) ≫ @inv _ _ _ _ (scalarComparison f I[R])
    ((CosimplicialCup.scalarExtension f).comparison_isIso_of_kFlat _ kFlat_unit)

/-- On specialized cosimplicial cochains the derived coefficient
generator followed by the scalar extension of the unit is the ordinary unit. -/
theorem baseOne_toScalar :
    baseOne f ≫ G[f].map (unitD B) ≫ toScalar f B = unitD (Bₛ B) := by
  have h : G[f].map (unitD B) ≫ scalarComparison f (A B) =
      scalarComparison f I[R] ≫ Q.map ((E).map (awUnit B)) :=
    (CosimplicialCup.scalarExtension f).comparison.naturality (awUnit B)
  have : IsIso (scalarComparison f I[R]) :=
    (CosimplicialCup.scalarExtension f).comparison_isIso_of_kFlat _ kFlat_unit
  erw [toScalar, ← Category.assoc (G[f].map _), h, baseOne, Category.assoc,
    Category.assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, ← Q.map_comp, scalarOne_comp]
  rfl

end

section
open RingTheory.TorProducts

variable {R : Type} [CommRing R]
local notation "C" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "F[" i "]" => DerivedCategory.homologyFunctorFactors (ModuleCat R) i
local notation "T" => canonicalDerivedTensorProduct R

variable {X : D[R]} {i j : ℤ}
private theorem cupH_cycles (B : SimplexCategory ⥤ CommAlgCat.{0} R)
    (v : Q.obj (A B) ⟶ X) (μ : sq[R,X] ⟶ X) (hv : PreservesCup v (cupD B) μ)
    (x : (A B).cycles i) (y : (A B).cycles j) (z : (A B).cycles (i+j))
    (hz : (awMap B).f (i+j) (pureTensor (A B) (A B) rfl
      ((A B).iCycles i x) ((A B).iCycles j y)) = (A B).iCycles (i+j) z) :
    cupH μ i j (H[i].map v (cl (A B) i x)) (H[j].map v (cl (A B) j y)) =
      H[i+j].map v (cl (A B) (i+j) z) := by
  obtain ⟨P, hP, hPf, a, u, hu⟩ := cycle_source x
  obtain ⟨N, hN, hNf, b, w, hw⟩ := cycle_source y
  obtain ⟨m, hm⟩ := exists_tensorCycles P N i j
  let t := m (u ⊗ₜ[R] w)
  have ht : (P ⊗ N).iCycles (i+j) t =
      pureTensor P N rfl (P.iCycles i u) (N.iCycles j w) :=
    ConcreteCategory.congr_hom hm (u ⊗ₜ[R] w)
  have h : H[i+j].map (Q.map ((a ⊗ₘ b) ≫ awMap B)) (cl (P ⊗ N) (i+j) t) =
      cl (A B) (i+j) z := by
    apply cl_eq
    rw [comp_f, ModuleCat.comp_apply, ht, pure_map, hu, hw, hz]
  change H[i+j].map μ ((cohomologyTensorProduct X X i j).map
    (H[i].map v (cl (A B) i x) ⊗ₜ[R] H[j].map v (cl (A B) j y))) = _
  rw [← cl_eq a u x hu, ← cl_eq b w y hw, ← ModuleCat.comp_apply (H[i].map _),
    ← ModuleCat.comp_apply (H[j].map _), ← Functor.map_comp, ← Functor.map_comp,
    tensor_cl hPf hNf _ _ u w t ht, ← ModuleCat.comp_apply, ← Functor.map_comp]
  unfold PreservesCup at hv
  rw [Category.assoc, ← tensorMap_comp, Category.assoc, ← hv,
    ← Category.assoc (tensorMap _ _), cupD_spec B a b hPf hNf,
    Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, ModuleCat.comp_apply, h]

private def oneCycle (R : Type) [CommRing R] : I[R].cycles 0 :=
  (singleObjCyclesSelfIso (.up ℤ) 0 (ModuleCat.of R R)).inv (1 : R)

/-- The class of one in the coefficient complex. -/
def oneClass (R : Type) [CommRing R] : (DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).obj (Q.obj I[R]) :=
  cl I[R] 0 (oneCycle R)

private theorem zero_right (B : SimplexCategory ⥤ CommAlgCat.{0} R)
    (y : H[0].obj (Q.obj (A B))) :
    cupH (cupD B) 0 0 y (H[0].map (unitD B) (oneClass R)) = y := by
  let z := cyclesMap (awUnit B) 0 (oneCycle R)
  have hz : (A B).iCycles 0 z = cochain B 0 1 := by
    have h : I[R].iCycles 0 (oneCycle R) =
        (singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).inv (1 : R) :=
      ConcreteCategory.congr_hom (singleObjCyclesSelfIso_inv_iCycles (.up ℤ) 0 (ModuleCat.of R R)) (1 : R)
    exact (ConcreteCategory.congr_hom (cyclesMap_i (awUnit B) 0) (oneCycle R)).trans
      ((congrArg ((awUnit B).f 0) h).trans ((awUnit_apply B 1).trans (one_smul _ _)))
  let v := (A B).homologyπ 0 ≫ F[0].inv.app (A B)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective v).mp inferInstance y
  change cl (A B) 0 x = y at hx
  have hi : PreservesCup (𝟙 (Q.obj (A B))) (cupD B) (cupD B) := by
    rw [PreservesCup, tensorMap_id, Category.id_comp, Category.comp_id]
  have e := cupH_cycles B _ _ hi x z x (by
    rw [hz]
    obtain ⟨a, ha⟩ := (cochain B 0).surjective ((A B).iCycles 0 x)
    have hs : SimplexCategory.subinterval 0 0 (by decide : 0+0 ≤ 0) = 𝟙 ⦋0⦌ := by
      ext t
      rfl
    erw [← ha, awMap_pure B (rfl : 0+0 = 0), aw, hs, B.map_id, map_one, mul_one]
    rfl)
  rw [unitD, oneClass, cl_map, ← hx]
  erw [H[0].map_id] at e
  exact e

end

section
variable {p : Nat.Primes} {n : ℕ} [NeZero n]
local notation "L[" A "]" => localFibre p n (Functor.obj habiroCohomology A)
local notation "F" => localFibreFunctor p n
local notation "H₀" => DerivedCategory.homologyFunctor (ModuleCat O[p,n]) 0

/-- The empty wedge with the zeroth power of the dual conormal basis. -/
@[expose] def formOne (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) :
    twistedFormsAt p n A 0 :=
  let T := O[p,n] ⊗[ℤ] A.obj
  exteriorPower.unitDegZero T (KaehlerDifferential O[p,n] T) ⊗ₜ[O[p,n]] twistGenerator p n 0

private theorem formOne_mul (A : SmoothZ) (y : twistedFormsAt p n A 0) :
    wedgeTwist p n A 0 0 (formOne p n A) y = y := by
  obtain ⟨z, rfl⟩ := (untwist p n A 0).symm.surjective y
  erw [untwist_symm p n A 0 z, formOne, wedgeTwist_generator]
  exact congrArg (fun w : (deRhamComplexOver O[p,n] A).X 0 =>
    w ⊗ₜ[O[p,n]] twistGenerator p n 0) (Subtype.ext (by
      erw [exteriorPower.wedgeMul_apply_coe, exteriorPower.coe_unitDegZero, one_mul]))

private theorem local_unit_map (hn : 1 < n) (A : SmoothZ) :
    baseOne λ₀[p,n] ≫ (F).map (unitD B[A]) ≫ (F).map (habiroCohomologyUnit.app A) =
      unitD (B[A] ⋙ extendAlgebras λ₀[p,n]) ≫ (localCupIso (p := p) hn A).hom := by
  let e := localCupIso (p := p) hn A
  have h : toScalar λ₀[p,n] B[A] ≫ e.hom =
      (F).map (habiroCohomologyUnit.app A) := by
    change (scalarComparison λ₀[p,n] (CosimplicialCup.A B[A]) ≫ Q.map (scalarIso λ₀[p,n] B[A]).hom) ≫
      Q.map (scalarIso λ₀[p,n] B[A]).inv ≫ (localNerveIso p n hn).hom.app A = _
    erw [Category.assoc, ← Category.assoc (Q.map (scalarIso λ₀[p,n] B[A]).hom), ← Q.map_comp,
      Iso.hom_inv_id, Q.map_id, Category.id_comp]
    exact localNerveIso_comparison p n hn A
  erw [← h, ← Category.assoc ((F).map _), ← Category.assoc, baseOne_toScalar]
  rfl

private theorem local_right (hn : 1 < n) (A : SmoothZ) (y : (H₀).obj L[A]) :
    localCup p hn A 0 0 y ((H₀).map (baseOne λ₀[p,n] ≫ (F).map (unitD B[A]) ≫
      (F).map (habiroCohomologyUnit.app A)) (oneClass O[p,n])) = y := by
  let e := localCupIso (p := p) hn A
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((H₀).map e.hom)).mp inferInstance y
  have h : PreservesCup e.hom (cupD _) (localCupD p hn A) :=
    preservesCup_transport e.hom e.isIso_hom _
  unfold localCup
  erw [local_unit_map (p := p) hn, (H₀).map_comp (unitD _) _, ModuleCat.comp_apply,
    ← cupH_map h, zero_right]
  rfl

/-- Paper: Complete I.3.1.4.1, p. 80. The image of the empty wedge
is the class of the derived extension of the constant unit. -/
theorem ht_one (hn : n = p.val) (A : SmoothZ) :
    ht hn A 0 (formOne p n A) =
      (H₀).map (baseOne λ₀[p,n] ≫ (F).map (unitD B[A]) ≫
        (F).map (habiroCohomologyUnit.app A)) (oneClass O[p,n]) := by
  let t := (H₀).map (baseOne λ₀[p,n] ≫ (F).map (unitD B[A]) ≫
    (F).map (habiroCohomologyUnit.app A)) (oneClass O[p,n])
  obtain ⟨y, hy⟩ := (ht hn A 0).surjective t
  have h := ht_mul hn A 0 0 (formOne p n A) y
  rw [formOne_mul, hy] at h
  exact (local_right (p := p) (hn ▸ p.property.one_lt) A (ht hn A 0 (formOne p n A))).symm.trans h.symm

end

end Unit

section Forms

variable {p : Nat.Primes} {n : ℕ} [NeZero n]
local notation "F" => localFibreFunctor p n
local notation "S[" A "]" => localFibre p n site(X(A))
local notation "Hₒ[" i "]" => H[O[p,n],i]
local notation "μ[" A "]" => baseCup λ₀[p,n] (μsite X(A))
local notation "η[" A "]" => CategoryTheory.Functor.map (F) (ηsite X(A))

/-- Paper: Complete I.3.1.4.1, pp. 79–80. Restriction to the whole
chart followed by the canonical comparison with the completed nerve. -/
def comparison (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) :
    localFibre p n site(X(A)) ≅ localFibre p n (habiroCohomology.obj A) :=
  (localFibreFunctor p n).mapIso (affineIso A) ≪≫
    (localFibreFunctor p n).mapIso ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A)

/-- The completed comparison uses the scalar extension of the genuine
site product and carries its unit to the completed constant class. -/
theorem comparison_respects (hn : 1 < n) (A : SmoothZ) :
    Respects (comparison p n A).hom μ[A] η[A] (localCupD p hn A)
      ((F).map (unitD B[A]) ≫ (F).map (habiroCohomologyUnit.app A)) :=
  ((affine_respects A).baseChange λ₀[p,n]).trans ⟨localCupD_completion p hn A, rfl⟩

/-- Paper: Complete I.3.1.4.1, p. 79. The localized Hodge–Tate
isomorphism, oriented from the actual site to the twisted forms. -/
def siteHT (hn : n = p.val) (A : SmoothZ) (i : ℕ) :
    Hₒ[i].obj S[A] ≃ₗ[O[p,n]] twistedFormsAt p n A i :=
  (Hₒ[i].mapIso (comparison p n A)).toLinearEquiv.trans (ht hn A i).symm

theorem ht_siteHT (hn : n = p.val) (A : SmoothZ) (i : ℕ) (x : Hₒ[i].obj S[A]) :
    ht hn A i (siteHT hn A i x) = Hₒ[i].map (comparison p n A).hom x :=
  (ht hn A i).apply_symm_apply _

/-- Paper: Complete I.3.1.4.1, pp. 79–80. Multiplicativity for every
pair of degrees, with the exterior product and multiplication of twists. -/
theorem siteHT_mul (hn : n = p.val) (A : SmoothZ) (i j : ℕ)
    (x : Hₒ[i].obj S[A]) (y : Hₒ[j].obj S[A]) :
    siteHT hn A (i+j) (cupH μ[A] i j x y) =
      wedgeTwist p n A i j (siteHT hn A i x) (siteHT hn A j y) := by
  apply (ht hn A (i+j)).injective
  erw [ht_siteHT, ht_mul, ht_siteHT, ht_siteHT]
  exact cupH_map (comparison_respects (p := p) (hn ▸ p.property.one_lt) A).1 x y

/-- Paper: Complete I.3.1.4.1, p. 80. The site unit corresponds to the
empty wedge tensored with the zeroth power of the conormal generator. -/
theorem siteHT_one (hn : n = p.val) (A : SmoothZ) :
    siteHT hn A 0 (Hₒ[0].map (baseOne λ₀[p,n] ≫ η[A]) (oneClass O[p,n])) =
      formOne p n A := by
  apply (ht hn A 0).injective
  erw [ht_siteHT, ht_one]
  erw [← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc,
    (comparison_respects (p := p) (hn ▸ p.property.one_lt) A).2]
  rfl

private theorem point_natural (hn : n = p.val) {A B : SmoothZ} (φ : A ⟶ B) :
    (F).map pb₀[φ] ≫ (F).map (affineIso B).hom =
      (F).map (affineIso A).hom ≫ (F).map ((derivedTotalFunctor habiroData).map φ) :=
  affine_natural φ λ₀[p,n] (mem_cycl (b := 0) (p := p) (n := n) (by simpa only [zero_add, pow_one] using hn))
    ((localPoint_algebraMap p n _).trans (evalLocal_cycl p n))

/-- Naturality with the raw geometric pullback, before taking cohomology. -/
theorem comparison_pull (hn : n = p.val) {A B : SmoothZ} (φ : A ⟶ B) :
    (F).map pb₀[φ] ≫ (comparison p n B).hom =
      (comparison p n A).hom ≫ (F).map (habiroCohomology.map φ) := by
  have hu : (F).map ((derivedTotalFunctor habiroData).map φ) ≫ (F).map (habiroCohomologyUnit.app B) =
      (F).map (habiroCohomologyUnit.app A) ≫ (F).map (habiroCohomology.map φ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, habiroCohomologyUnit.naturality]
  change (F).map _ ≫ (F).map (affineIso B).hom ≫ (F).map (habiroCohomologyUnit.app B) =
    ((F).map (affineIso A).hom ≫ (F).map (habiroCohomologyUnit.app A)) ≫ _
  erw [← Category.assoc, point_natural hn,
    Category.assoc _ ((F).map ((derivedTotalFunctor habiroData).map φ)), hu, Category.assoc]
  rfl

/-- Paper: Complete I.3.1.4.1, p. 79. Naturality with respect to arbitrary
homomorphisms of smooth algebras and relative pullback on the form factor. -/
theorem siteHT_natural (hn : n = p.val) {A B : SmoothZ} (φ : A ⟶ B) (i : ℕ)
    (x : Hₒ[i].obj S[A]) :
    siteHT hn B i (Hₒ[i].map ((F).map ((ιD).map (crisPullbackUncompleted φ))) x) =
      (twistedForms p n i).map φ (siteHT hn A i x) := by
  rw [← RawSitePullback.rawPB_affine]
  apply (ht hn B i).injective
  have e := ConcreteCategory.congr_hom ((htNat hn i).hom.naturality φ) (siteHT hn A i x)
  change ht hn B i ((twistedForms p n i).map φ (siteHT hn A i x)) =
    Hₒ[i].map ((F).map (habiroCohomology.map φ)) (ht hn A i (siteHT hn A i x)) at e
  erw [e, ht_siteHT, ht_siteHT]
  have h := congrArg Hₒ[i].map (comparison_pull hn φ)
  erw [Hₒ[i].map_comp ((F).map pb₀[φ]) _, Hₒ[i].map_comp (comparison p n A).hom _] at h
  exact ConcreteCategory.congr_hom h x

/-- The raw pullback preserves the independent products and units after
any base change annihilating a product of prime-power divisors. -/
theorem pull_respects {A B : SmoothZ} (φ : A ⟶ B)
    {R : Type} [CommRing R] (f : Habiro →+* R) {c : Polynomial ℤ} (hc : c ∈ primePowerScalars)
    (hf : f (algebraMap (Polynomial ℤ) Habiro c) = 0) :
    Respects (G[f].map pb₀[φ]) (baseCup f (μsite X(A))) (G[f].map (ηsite X(A)))
      (baseCup f (μsite X(B))) (G[f].map (ηsite X(B))) := by
  have ha := (affine_respects A).baseChange f
  have hb := (affine_respects B).baseChange f
  let e := G[f].mapIso (affineIso B)
  have hv : Respects ((derivedTotalFunctor habiroData).map φ)
      (cupD B[A]) (unitD B[A]) (cupD B[B]) (unitD B[B]) :=
    nerve_respects ((Hab.commonFunctor habiroData).map φ)
  have he : G[f].map pb₀[φ] =
      (G[f].map (affineIso A).hom ≫ G[f].map ((derivedTotalFunctor habiroData).map φ)) ≫ e.inv :=
    e.eq_comp_inv.mpr (affine_natural φ f hc hf)
  rw [he]
  exact (ha.trans (hv.baseChange f)).trans (Respects.symm e hb)

private theorem point_iso {X Y : D[Habiro]} {a : X ⟶ Y}
    (ha : IsIso (G[σ[p,n,1]].map a)) : IsIso ((F).map a) := by
  obtain ⟨e, he⟩ := stage_one_point p n
  change IsIso (G[λ₀[p,n]].map a)
  rw [← he]
  let α := totalDerivedExtensionScalarsComp.{0,0} σ[p,n,1] e.toRingHom
  exact (NatIso.isIso_map_iff α a).mp (@Functor.map_isIso _ _ _ _ _ _ G[e.toRingHom] _ ha)

/-- Both restrictions from the joint diagram to the localized site of
the source scheme preserve products and units. The first factors through
the raw affine pullback, the second through the source charts. -/
theorem joint_respects (hn : n = p.val) {A B : SmoothZ} (φ : A ⟶ B) :
    let g := smoothSpec.map φ.op
    let R := jointRings g
    let a := restrictSite (targetCharts g) R
    let b := restrictSite (sourceCharts g) R
    let C := SiteMultiplication.completed (chartAlgebras R)
    let m := scalarCup λ₀[p,n] (bar C)
    let u := (F).map (unitD (bar C))
    Respects ((F).map (Q.map (Amap a) ≫ (siteCochains X(A)).hom) ≫
      (F).map ((ιD).map (crisPullbackUncompleted φ))) m u μ[B] η[B] ∧
    Respects ((F).map (Q.map (Amap b) ≫ (siteCochains X(B)).hom)) m u μ[B] η[B] := by
  intro g R a b C m u
  obtain ⟨h, k⟩ := SiteMultiplication.comparison_natural g (model X(B)) (model X(A))
  have ht : Respects (Q.map (Amap a) ≫ (siteCochains X(A)).hom)
      (cupD (bar C)) (unitD (bar C)) (μsite X(A)) (ηsite X(A)) := ⟨h.2.1, h.2.2.2.1⟩
  have hs : Respects (Q.map (Amap b) ≫ (siteCochains X(B)).hom)
      (cupD (bar C)) (unitD (bar C)) (μsite X(B)) (ηsite X(B)) := ⟨k.2.1, k.2.2.2.1⟩
  rw [← RawSitePullback.rawPB_affine]
  exact ⟨(ht.baseChange λ₀[p,n]).trans (pull_respects φ λ₀[p,n]
    (mem_cycl (p := p) (b := 0) (n := n) (by simpa only [zero_add, pow_one] using hn))
    ((localPoint_algebraMap p n _).trans (evalLocal_cycl p n))), hs.baseChange λ₀[p,n]⟩

/-- Paper: Complete I.3.1.4.1 and I.3.1.5.1, pp. 79–82.
A graded comparison on the specified model. Its linear equivalences are
pinned down by the maps from the site. The cup and the unit on the
model are given independently of those equivalences. -/
@[expose] def IdentifiesForms (hn : n = p.val) (A : SmoothZ) {Z : D[O[p,n]]}
    (a : S[A] ⟶ Z) (m : sq[O[p,n],Z] ⟶ Z) (u : (F).obj (Q.obj I[Habiro]) ⟶ Z) : Prop :=
  IsIso a ∧ Respects a μ[A] η[A] m u ∧
    ∃ e : ∀ i : ℕ, Hₒ[i].obj Z ≃ₗ[O[p,n]] twistedFormsAt p n A i,
      (∀ (i : ℕ) (x : Hₒ[i].obj S[A]), e i (Hₒ[i].map a x) = siteHT hn A i x) ∧
      (∀ (i j : ℕ) (x : Hₒ[i].obj Z) (y : Hₒ[j].obj Z),
        e (i+j) (cupH m i j x y) = wedgeTwist p n A i j (e i x) (e j y)) ∧
      e 0 (Hₒ[0].map (baseOne λ₀[p,n] ≫ u) (oneClass O[p,n])) = formOne p n A

private theorem identify (hn : n = p.val) (A : SmoothZ) {Z : D[O[p,n]]}
    {a : S[A] ⟶ Z} {m : sq[O[p,n],Z] ⟶ Z} {u : (F).obj (Q.obj I[Habiro]) ⟶ Z}
    (ha : IsIso a) (h : Respects a μ[A] η[A] m u) : IdentifiesForms hn A a m u := by
  let e (i : ℕ) := (Hₒ[i].mapIso (asIso a)).toLinearEquiv
  let g (i : ℕ) := (e i).symm.trans (siteHT hn A i)
  have hg (i : ℕ) (x : Hₒ[i].obj S[A]) : g i (Hₒ[i].map a x) = siteHT hn A i x :=
    congrArg (siteHT hn A i) ((e i).symm_apply_apply x)
  refine ⟨ha, h, g, hg, ?_, ?_⟩
  · intro i j x y
    have hi := (Respects.symm (asIso a) h).1
    exact (congrArg (siteHT hn A (i+j)) (cupH_map hi x y)).trans
      (siteHT_mul hn A i j _ _)
  · have hi := (Respects.symm (asIso a) h).2
    change siteHT hn A 0 (Hₒ[0].map (asIso a).inv
      (Hₒ[0].map (baseOne λ₀[p,n] ≫ u) (oneClass O[p,n]))) = _
    apply Eq.trans _ (siteHT_one hn A)
    apply congrArg (siteHT hn A 0)
    erw [← ModuleCat.comp_apply, ← Hₒ[0].map_comp, Category.assoc, hi]
    rfl

/-- Paper: Complete I.3.1.4.1, p. 79. Both the uncompleted and completed
affine models give the same unital graded isomorphism from the site. -/
theorem affine_forms (hn : n = p.val) (A : SmoothZ) :
    IdentifiesForms hn A ((F).map (affineIso A).hom) (scalarCup λ₀[p,n] B[A])
      ((F).map (unitD B[A])) ∧
    IdentifiesForms hn A (comparison p n A).hom (localCupD p (hn ▸ p.property.one_lt) A)
      ((F).map (unitD B[A]) ≫ (F).map (habiroCohomologyUnit.app A)) :=
  ⟨identify hn A ((F).map_isIso _) ((affine_respects A).baseChange λ₀[p,n]),
    identify hn A (comparison p n A).isIso_hom (comparison_respects _ A)⟩

private theorem enlarged_respects (ν : Enlargement) (A : SmoothZ) :
    Respects (Q.map ((Original.extended ν).app A)) (cupD B[A]) (unitD B[A])
      (cupD (common (enlargedData ν) A)) (unitD (common (enlargedData ν) A)) := by
  rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
  exact nerve_respects (colimMap (Original.stagesArrow ν A))

/-- Paper: Complete I.3.1.5.1, pp. 81–82. For each enlargement, both
lines of (I.3.1.5.3) at the point of order p identify the site cup
with wedge and the product of twists. Completion uses its own unit. -/
theorem enlarged_forms (hn : n = p.val) (ν : Enlargement) (A : SmoothZ) :
    let i := (F).map (affineIso A).hom
    let j := Q.map ((Original.extended ν).app A)
    let u := (F).map (cyclotomicCompletionUnit.app E[A])
    let v := (F).map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))
    let m := scalarCup λ₀[p,n] (common (enlargedData ν) A)
    let t := (F).map (unitD (common (enlargedData ν) A))
    IdentifiesForms hn A (i ≫ (F).map j) m t ∧
      ∃ hv : IsIso v, IdentifiesForms hn A ((i ≫ u) ≫ (F).map (cyclotomicCompletionFunctor.map j))
        (transportCup v hv m) (t ≫ v) := by
  intro i j u v m t
  have h := stage_derived p 0 1 n (by simpa only [zero_add, pow_one] using hn) le_rfl ν A
  have hi : IsIso i := (F).map_isIso (affineIso A).hom
  have hj : IsIso ((F).map j) := point_iso (p := p) (n := n) (a := j) h.1
  have hv : IsIso v := point_iso (p := p) (n := n)
    (a := cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A)) h.2.2.2
  have he : (i ≫ u) ≫ (F).map (cyclotomicCompletionFunctor.map j) = (i ≫ (F).map j) ≫ v := by
    erw [Category.assoc, Category.assoc]
    exact congrArg (i ≫ ·) (((F).map_comp _ _).symm.trans
      ((congrArg (F).map (cyclotomicCompletionUnit.naturality j).symm).trans ((F).map_comp _ _)))
  have ha := ((affine_respects A).trans (enlarged_respects ν A)).baseChange λ₀[p,n]
  erw [Functor.map_comp] at ha
  refine ⟨identify hn A (IsIso.comp_isIso' hi hj) ha, hv, ?_⟩
  erw [he]
  exact identify hn A (IsIso.comp_isIso' (IsIso.comp_isIso' hi hj) hv)
    (ha.trans ⟨preservesCup_transport v hv m, rfl⟩)

end Forms

section HigherOrders

private theorem unif_nonunit (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 2)) : ¬ IsUnit (localUnif p n) := by
  intro h
  rw [localUnif, localZeta, ← map_one (algebraMap (Om n) O[p,n]), ← map_sub,
    IsLocalization.algebraMap_isUnit_iff (Algebra.algebraMapSubmonoid (Om n) (pComplement p))] at h
  obtain ⟨_, ⟨c, hc, rfl⟩, ⟨x, hx⟩⟩ := h
  have hh : x.val ∈ (Polynomial.aeval (R := ℤ) (zeta n)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact x.property
  obtain ⟨g, hg⟩ := hh
  change Polynomial.aeval (zeta n) g = x.val at hg
  let P : Polynomial ℤ := Polynomial.C c - (Polynomial.X - 1) * g
  have hp : Polynomial.aeval (zeta n) P = 0 := by
    have e := congrArg (Om n).val hx
    change algebraMap ℤ (CyclotomicField n ℚ) c = (zeta n - 1) * x.val at e
    unfold P
    rw [map_sub, map_mul, map_sub, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, hg, e, sub_self]
  have hd : cycl n ∣ P := by
    have hz := zeta_isPrimitiveRoot n
    rw [cycl, Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos n)]
    exact (minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos n)) P).mp hp
  have h1 := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hd
  let : Fact p.val.Prime := ⟨p.property⟩
  apply (mem_pComplement_iff p c).mp hc
  simpa only [Polynomial.coe_evalRingHom, cycl, hn, Polynomial.eval_one_cyclotomic_prime_pow,
    P, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, sub_self, zero_mul, sub_zero] using h1

/-- Paper: Complete I.3.1.5.2, pp. 82–83. At order at least p² on
the affine line the indicated comparison cannot hold even additively
as an isomorphism of coefficient modules in degree one. -/
theorem higher_order_obstruction (p : Nat.Primes) (b n : ℕ) [NeZero n]
    (hn : n = p.val ^ (b + 2)) :
    ¬ Nonempty (H[O[p,n],1].obj (localFibre p n site(X(lineZ))) ≃ₗ[O[p,n]]
      twistedFormsAt p n lineZ 1) := by
  rintro ⟨e⟩
  let a := localUnif p n ^ (p.val - 1)
  let I := Ideal.span {a}
  obtain ⟨f, _, hf, _⟩ := prime_power_torsion p b n hn (habiroCohomology_isCyclotomicCompletion lineZ)
  let g := ((H[O[p,n],1].mapIso (comparison p n lineZ)).toLinearEquiv.symm.trans e).trans
    (untwist p n lineZ 1)
  have hr := (lineZ_oneForms_torsionFree p b n hn).pow (p.val - 1)
  have hz : a • (1 : O[p,n] ⧸ I) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have h : (1 : O[p,n] ⧸ I) = 0 := by
    apply hf
    apply g.injective
    apply hr
    change a • g (f 1) = a • g (f 0)
    rw [← g.map_smul, ← f.map_smul, hz, map_zero, map_zero, smul_zero]
  have hu : IsUnit a := isUnit_of_dvd_one (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I 1 = 0 by rw [map_one, h])))
  exact unif_nonunit p b n hn (isUnit_of_dvd_unit (dvd_pow_self _ (by have := p.property.one_lt; omega)) hu)

end HigherOrders

section ComparisonMaps

/-- The arrow used before completion evaluates the geometric comparison
at the whole affine étale chart. -/
theorem affineIso_hom (A : SmoothZ) :
    (affineIso A).hom = (e X(A) (model X(A))).hom ≫
      evaluate X(A) (model X(A)) (op (ChartSite.AffineEtale.whole A.obj)) := by
  rfl

/-- The two factors of the localized comparison are induced by
whole-chart evaluation and by the canonical completion unit. -/
theorem comparison_hom (p : Nat.Primes) (n : ℕ) [NeZero n] (A : SmoothZ) :
    (comparison p n A).hom = (localFibreFunctor p n).map (affineIso A).hom ≫
      (localFibreFunctor p n).map (habiroCohomologyUnit.app A) := by
  rfl

end ComparisonMaps

end Masullo.ADII.Hab.PrimePower.SiteProduct
