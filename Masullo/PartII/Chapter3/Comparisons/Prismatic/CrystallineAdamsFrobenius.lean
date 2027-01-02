module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineAdamsFrobenius_Site
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Tests
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Frobenius and the Adams comparison

Paper: Complete Theorem II.3.8.2.1, p. 208. Follow the comparison on the
pointed tests, all labelled prism tests and the marked chart cochains.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite SectionModels
open Masullo.ADIV.CompletedSupplements Masullo.PartII.Chapter2
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback
open DerivedCategory HomologicalComplex AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F
local notation:max "fac" F:arg => CategoryTheory.Functor.mapDerivedCategoryFactors F

section Lower
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem act_post {K : CochainComplex B ℕ} {L M : CochainComplex A ℕ}
    (f : K ⟶ (mc F).obj L) (g : L ⟶ M) :
    act F f ≫ (df F).map (Q.map (extendMap g emb)) = act F (f ≫ (mc F).map g) := by
  have h : extendAfter F f ≫ (mz F).map (extendMap g emb) =
      extendAfter F (f ≫ (mc F).map g) := by
    apply SectionModels.ext_nat
    intro n
    erw [← cancel_mono (F.map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f,
      comp_f (extendAfter F f), Category.assoc ((extendAfter F f).f _), Functor.mapHomologicalComplex_map_f, ← F.map_comp,
      extendMap_f g emb (i := n) rfl, Category.assoc _ _ (M.extendXIso emb (i := n) rfl).hom, Category.assoc (g.f _),
      Iso.inv_hom_id, Category.comp_id, F.map_comp, ← Category.assoc, extendAfter_f, Category.assoc]
    rfl
  have hf := (fac F).inv.naturality (extendMap g emb)
  dsimp only [Functor.comp_map] at hf
  rw [act, act, Category.assoc, ← hf, ← Q.map_comp_assoc, h]

private theorem act_change (V : B ⥤ B) [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (W : B ⥤ B) [W.Additive] [PreservesFiniteLimits W]
    [PreservesFiniteColimits W] (t : V ⟶ W) {K : CochainComplex B ℕ}
    {D : DerivedCategory B} (c : Q.obj (K.extend emb) ⟶ D)
    (x : K ⟶ (mc V).obj K) (y : D ⟶ (df V).obj D)
    (h : c ≫ y = act V x ≫ (df V).map c) :
    c ≫ y ≫ (NatTrans.mapDerivedCategory t).app D =
      act W (x ≫ (t.mapHomologicalComplex (.up ℕ)).app K) ≫ (df W).map c := by
  rw [← Category.assoc, h, Category.assoc, (NatTrans.mapDerivedCategory t).naturality,
    ← Category.assoc, act_nat]

end Lower

section Total
variable {R : Type u} [CommRing R] {C : CosimplicialObject (CommAlgCat.{u+1} R)}
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

private theorem total_to_complex (σ : R →+* R)
    (φ : C ⋙ U ⟶ (C ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    {K : CochainComplex (ModuleCat.{u+1} R) ℕ}
    (g : AlternatingCofaceMapComplex.obj (C ⋙ U) ⟶ K)
    (ψ : K ⟶ (mc (ModuleCat.restrictScalars.{u+1} σ)).obj K)
    (h : ∀ n, g.f n ≫ ψ.f n = φ.app ⦋n⦌ ≫ (ModuleCat.restrictScalars σ).map (g.f n)) :
    Q.map (extendMap g emb) ≫ act (ModuleCat.restrictScalars.{u+1} σ) ψ =
      totalSemilinear C σ φ ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (Q.map (extendMap g emb)) := by
  let V := ModuleCat.restrictScalars.{u+1} σ
  have hc (f : AlternatingCofaceMapComplex.obj (C ⋙ U) ⟶
      (mc V).obj (AlternatingCofaceMapComplex.obj (C ⋙ U))) (hf : ∀ n, f.f n = φ.app ⦋n⦌) :
      Q.map (extendMap g emb) ≫ act V ψ =
        (Q.map (extendMap f emb ≫ (mapHomologicalComplexExtendIso V _ emb).hom) ≫
          V.mapDerivedCategoryFactors.inv.app _) ≫
          V.mapDerivedCategory.map (Q.map (extendMap g emb)) := by
    have he : extendMap f emb ≫ (mapHomologicalComplexExtendIso V _ emb).hom =
        extendAfter V f := by
      apply SectionModels.ext_nat
      intro n
      apply (cancel_mono (V.map ((AlternatingCofaceMapComplex.obj (C ⋙ U)).extendXIso
        emb (i := n) rfl).hom)).mp
      erw [extendAfter_f, extendMap_mapHomologicalComplexExtendIso_f V _ f emb (i := n) rfl,
        Category.assoc, Category.assoc, ← V.map_comp, Iso.inv_hom_id, V.map_id, Category.comp_id]
    rw [he, act_pre]
    refine Eq.trans ?_ (act_post V f g).symm
    apply congrArg (act V)
    ext n : 1
    erw [comp_f, comp_f, hf n]
    exact h n
  unfold totalSemilinear
  exact hc _ (fun _ => rfl)
private theorem total_map_semilinear {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
    (g : C ⟶ D) (σ : R →+* R)
    (φ : C ⋙ U ⟶ (C ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (ψ : D ⋙ U ⟶ (D ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (h : ∀ a, (U).map (g.app a) ≫ ψ.app a =
      φ.app a ≫ (ModuleCat.restrictScalars σ).map ((U).map (g.app a))) :
    (total R).map g ≫ totalSemilinear D σ ψ =
      totalSemilinear C σ φ ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map ((total R).map g) := by
  let V := ModuleCat.restrictScalars.{u+1} σ
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  let t := HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  have hn := V.mapDerivedCategoryFactors.inv.naturality t
  simp only [Functor.comp_map] at hn
  change DerivedCategory.Q.map t ≫ _ = _ ≫ V.mapDerivedCategory.map (DerivedCategory.Q.map t)
  unfold totalSemilinear
  dsimp only
  erw [Category.assoc, ← hn, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (· ≫ _)
  apply congrArg DerivedCategory.Q.map
  let e := ComplexShape.embeddingUpNat
  apply (cancel_mono (HomologicalComplex.mapHomologicalComplexExtendIso V _ e).inv).mp
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc, ← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp]
  apply congrArg (HomologicalComplex.extendMap · _)
  ext n : 1
  exact h ⦋n⦌

end Total

section Tests

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)
  [Fact p.val.Prime]

local notation "P₀" => completedBP p N
local notation "Y" => adamsOver p N f
local notation "B" => CompletedBase G p
local notation "σ" => completedFrobenius p N
local notation "E" => PrismTest.rings f N p
local notation "D" => deltaRings P₀ Y

private theorem inverse_frob (t : TestIdentification f N p) (T : (Site P₀ Y)ᵒᵖ)
    (z : (t.equivalence.functor.obj T).ring) :
    let := (t.equivalence.functor.obj T).delta
    DeltaRing.frobenius p.val ((toUnder P₀ Y).obj T).right.obj.carrier
      ((t.ringIso.inv.app T).hom z) =
    (t.ringIso.inv.app T).hom (DeltaRing.frobenius p.val (t.equivalence.functor.obj T).ring z) := by
  let := (t.equivalence.functor.obj T).delta
  let m := t.ringIso.hom.app T
  let i := t.ringIso.inv.app T
  have hi (w : (t.equivalence.functor.obj T).ring) : m.hom (i.hom w) = w :=
    congrArg (fun u => CommAlgCat.Hom.hom u w) (Iso.inv_hom_id_app t.ringIso T)
  have hm (w : (D).obj T) : i.hom (m.hom w) = w :=
    congrArg (fun u => CommAlgCat.Hom.hom u w) (Iso.hom_inv_id_app t.ringIso T)
  dsimp only
  refine (hm _).symm.trans (congrArg i.hom ?_)
  erw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, t.delta, hi]
  rfl

/-- The prism Frobenius as an endomorphism of the completed base ring. -/
@[expose] def prismFrobOnBase (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G) :
    CompletedBase G p →+* CompletedBase G p :=
  DeltaRing.frobenius p.val (completedBP p N).obj.carrier

/-- The coefficient identification has identity underlying maps. -/
@[expose] def adamsTwist (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G) :
    ModuleCat.restrictScalars.{u+1} (prismFrobOnBase p N) ⟶
      ModuleCat.restrictScalars.{u+1} (completedFrobenius p N) :=
  (ModuleCat.restrictScalarsCongr (completedBP_frobenius p N)).hom

/-- The intrinsic semilinear map with its codomain identified using
the equality of the two coefficient Frobenius maps. -/
@[expose] def adamsDeltaFrob : RGammaDelta P₀ Y ⟶
    (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj (RGammaDelta P₀ Y) :=
  deltaFrob P₀ Y ≫ (NatTrans.mapDerivedCategory (adamsTwist p N)).app _

/-- The same identification of the scalar twist on the strict Roos model. -/
@[expose] def adamsSectionFrob : sectionObjC P₀ Y ⟶
    (mc (ModuleCat.restrictScalars.{u+1} σ)).obj (sectionObjC P₀ Y) :=
  sectionFrobC P₀ Y ≫ ((adamsTwist p N).mapHomologicalComplex (.up ℕ)).app _

/-- The map from all labelled tests to the Roos complex on the flat site. -/
@[expose] def readRoos (t : TestIdentification f N p) :
    (total B).obj (replacement E) ⟶ Q.obj ((sectionObjC P₀ Y).extend emb) :=
  (total B).map t.read ≫ (roosToTotalIso f N p).inv

/-- The coefficient Frobenius on the totalization of all labelled tests. -/
@[expose] def allTestsFrob : (total B).obj (replacement E) ⟶
    (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj ((total B).obj (replacement E)) :=
  totalSemilinear (replacement E) σ (frobeniusCochains (𝟭 (PrismTest f N p)))

/-- On every string, evaluation through the test identification and the
inverse Roos isomorphism intertwines the two coefficient actions. -/
theorem readRoos_frobenius (t : TestIdentification f N p) :
    readRoos f N p t ≫ act (ModuleCat.restrictScalars.{u+1} σ) (adamsSectionFrob f N p) =
      allTestsFrob f N p ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
        (readRoos f N p t) := by
  let U := forget₂ (CommAlgCat.{u+1} B) (AlgCat.{u+1} B) ⋙ forget₂ _ (ModuleCat.{u+1} B)
  let g := AlternatingCofaceMapComplex.map (Functor.whiskerRight t.read U) ≫
    (roosToTotalComplexIso f N p).inv
  have hg : readRoos f N p t = Q.map (extendMap g emb) := by
    unfold g
    erw [extendMap_comp, Q.map_comp]
    rfl
  rw [hg]
  refine total_to_complex σ (frobeniusCochains (𝟭 (PrismTest f N p))) g
    (adamsSectionFrob f N p) ?_
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
  exact congrArg ULift.up (inverse_frob f N p t (s.obj (Fin.last n))
    (x ((s ⋙ t.equivalence.functor) ⋙ FixedSpaceTest.toPrismTest f N p)))

private theorem readRoos_comp (t : TestIdentification f N p) :
    readRoos f N p t ≫ (roosToDelta P₀ Y).hom = (formerSectionsToTotal f N p).inv := by
  erw [t.formerSectionsToTotal_inv_eq, readRoos, Category.assoc]
  rfl

/-- The Frobenius square for the explicit composite defining the Roos comparison,
with both actions expressed over the completed Adams operation. -/
theorem adamsSectionFrob_deltaFrob :
    let L := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := B)).symm.toRingHom
    let c := act L (L := Masullo.Roos.complexFunctor.obj (deltaPre P₀ Y)) (𝟙 _) ≫
      (testLowerSections B).map (roosLim (deltaPre P₀ Y)) ≫ (testSheafification P₀).app (op Y)
    c ≫ adamsDeltaFrob f N p =
      act (ModuleCat.restrictScalars.{u+1} σ) (adamsSectionFrob f N p) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map c := by
  intro L c
  exact act_change _ _ (adamsTwist p N) (K := sectionObjC P₀ Y) c (sectionFrobC P₀ Y)
    (deltaFrob P₀ Y) (sectionFrobC_deltaFrob P₀ Y)

end Tests

section Assembly

private theorem comparison_iff {C : Type*} [Category* C] (F : C ⥤ C)
    {R D T K : C} (i : R ≅ D) (e : D ≅ T) (a : D ≅ K)
    (r : T ⟶ R) (m : T ⟶ K)
    (x : R ⟶ F.obj R) (y : D ⟶ F.obj D) (z : T ⟶ F.obj T) (w : K ⟶ F.obj K)
    (hr : r ≫ i.hom = e.inv) (ha : a.hom = e.hom ≫ m)
    (hx : r ≫ x = z ≫ F.map r) (hw : m ≫ w = z ≫ F.map m) :
    (a.hom ≫ w = y ≫ F.map a.hom) ↔ (i.hom ≫ y = x ≫ F.map i.hom) := by
  have hi : IsIso r := (isIso_comp_right_iff r i.hom).mp (hr.symm ▸ e.isIso_inv)
  have hm : e.inv ≫ a.hom = m := by rw [ha, Iso.inv_hom_id_assoc]
  rw [← cancel_epi e.inv, ← Category.assoc, hm, hw, ← cancel_epi r, ← Category.assoc r, hr,
    ← Category.assoc r, hx, Category.assoc z, ← F.map_comp, hr]
  rw [← cancel_mono (F.map a.hom), Category.assoc, Category.assoc,
    ← F.map_comp, hm, eq_comm]

end Assembly

section Adams

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "f₀" => JointCompletion.structureMap J f
local notation "N₀" => JointCompletion.normalization J
local notation "P₀" => completedBP p N₀
local notation "Y" => adamsOver p N₀ f₀
local notation "σ" => completedFrobenius p N₀

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For arbitrary smooth X, Frobenius compatibility
of the specified Adams comparison is equivalent to the intrinsic Roos comparison square.
Both actions in each square are defined independently of the comparison. -/
theorem adamsAlphaB_frobenius_iff_roos [Smooth f] :
    ((adamsAlphaB f N k p J).hom ≫ KpBFrobenius f N k p J =
      adamsDeltaFrob f₀ N₀ p ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
        (adamsAlphaB f N k p J).hom) ↔
    ((roosToDelta P₀ Y).hom ≫ adamsDeltaFrob f₀ N₀ p =
      act (ModuleCat.restrictScalars.{u+1} σ) (adamsSectionFrob f₀ N₀ p) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (roosToDelta P₀ Y).hom) := by
  let t := chosenTestIdentification f₀ N₀ p
  exact comparison_iff (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory
    (roosToDelta P₀ Y) (formerSectionsToTotal f₀ N₀ p) (adamsAlphaB f N k p J)
    (readRoos f₀ N₀ p t) ((total B).map (alphaAlgebra f N k p J))
    _ _ (allTestsFrob f₀ N₀ p) _ (readRoos_comp f₀ N₀ p t)
    (adamsAlphaB_hom f N k p J) (readRoos_frobenius f₀ N₀ p t)
    (total_map_semilinear (alphaAlgebra f N k p J) σ
      (frobeniusCochains (𝟭 (PrismTest f₀ N₀ p)))
      (frobeniusCochains (markedCharts f N k p J).test) (fun _ => rfl))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The intrinsic Frobenius of the Adams
pullback intertwines with Frobenius on marked envelopes under the Adams comparison. -/
theorem adamsAlphaB_frobenius [Smooth f] :
    (adamsAlphaB f N k p J).hom ≫ KpBFrobenius f N k p J =
      adamsDeltaFrob f₀ N₀ p ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map
        (adamsAlphaB f N k p J).hom := by
  apply (adamsAlphaB_frobenius_iff_roos f N k p J).mpr
  rw [roosToDelta_hom P₀ Y]
  exact adamsSectionFrob_deltaFrob f₀ N₀ p

end Adams

end Masullo.ADIV.PrimewiseComparisonUncompleted
