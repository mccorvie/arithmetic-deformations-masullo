module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateSiteProduct
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Edges
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Lattices
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Mixed
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Factors
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Pullback
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Site
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Relative
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Actions
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Periods
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Precision

/-!
# Change of envelope on derived products and Chapter I.3 comparisons

Complete, Theorem I.2.3.5.1, pp. 68–69. Compute cup and one on each of
the two cosimplicial algebras, then use each algebra's own completion unit.
The resulting square concerns binary products and units in the derived
category. It makes no assertion about higher coherences.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite MonoidalCategory
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine Masullo.ADII.Hab.PrimePower
open Masullo.ADII.Hab.PrimePower.SiteProduct Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Complete.CrystallineSite Masullo.Complete.CrystallineSite.SiteMultiplication
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
open PrimePower
open Masullo.Foundations

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "X(" A ")" => TaylorNatural.smoothSpec.obj (op A)
local notation "D[" R "]" => DerivedCategory (ModuleCat R : Type 1)
local notation "sq[" R "," Z "]" =>
  Functor.obj (Functor.obj (DerivedTensorProduct.tensor (canonicalDerivedTensorProduct R)) Z) Z
local notation "G[" f "]" => (TotalDerivedExtensionScalars.functor (CosimplicialCup.scalarExtension f))
local notation "B[" A "]" => Hab.common habiroData A
local notation "F[" A "]" => Hab.common dataF A
local notation "CB[" A "]" => habiroCohomology.obj A
local notation "CF[" A "]" => Functor.obj (envelopeCohomology dataF) A

section Products

variable {R : Type} [CommRing R] {U X Y Z : D[R]}
  {μ : sq[R,X] ⟶ X} {ν : sq[R,Y] ⟶ Y} {ξ : sq[R,Z] ⟶ Z}
  {η : U ⟶ X} {θ : U ⟶ Y} {ε : U ⟶ Z}

private theorem respects_cancel (i : X ≅ Y) {a : Y ⟶ Z} {b : X ⟶ Z}
    (hi : Respects i.hom μ η ν θ) (hb : Respects b μ η ξ ε) (h : i.hom ≫ a = b) :
    Respects a ν θ ξ ε := by
  have e := (Respects.symm i hi).trans hb
  rwa [← h, Iso.inv_hom_id_assoc] at e

end Products

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Multiplication on the
alternating nerves preserves the two Alexander–Whitney cups and units. -/
theorem derivedTotalChange_respects (A : SmoothZ) :
    Respects (derivedTotalChange.app A) (cupD B[A]) (unitD B[A]) (cupD F[A]) (unitD F[A]) :=
  ⟨cupD_map (commonChange.app A), unitD_map (commonChange.app A)⟩

/-- The B cup computed using its cyclotomic completion unit. -/
@[expose] def habiroCup (A : SmoothZ) : sq[Habiro,CB[A]] ⟶ CB[A] :=
  transportCup (habiroCohomologyUnit.app A)
    ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A).isIso_hom (cupD B[A])

/-- The F cup computed using its cyclotomic completion unit. -/
@[expose] def envelopeCupF (A : SmoothZ) : sq[Habiro,CF[A]] ⟶ CF[A] :=
  transportCup (cohomologyUnitF.app A)
    ((@asIso _ _ _ _ _ isIso_cohomologyUnitF).app A).isIso_hom (cupD F[A])

local notation "oneB[" A "]" => (unitD B[A] ≫ habiroCohomologyUnit.app A)
local notation "oneF[" A "]" => (unitD F[A] ≫ cohomologyUnitF.app A)

theorem completionB_respects (A : SmoothZ) :
    Respects (habiroCohomologyUnit.app A) (cupD B[A]) (unitD B[A]) (habiroCup A) oneB[A] :=
  ⟨preservesCup_transport _ _ _, rfl⟩

theorem completionF_respects (A : SmoothZ) :
    Respects (cohomologyUnitF.app A) (cupD F[A]) (unitD F[A]) (envelopeCupF A) oneF[A] :=
  ⟨preservesCup_transport _ _ _, rfl⟩

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69, (I.2.3.5.2).
The actual derived comparison preserves binary cup and one over ℋ. -/
theorem cohomologyChange_respects (A : SmoothZ) :
    Respects (cohomologyChange.app A) (habiroCup A) oneB[A] (envelopeCupF A) oneF[A] :=
  respects_cancel ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A)
    (completionB_respects A) ((derivedTotalChange_respects A).trans (completionF_respects A))
    (cohomologyUnitF_change A).symm

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The actual site cup and
unit agree with the F cup after any scalar extension. The two maps
from the site, via chart sections and via the two affine nerves, use
the same whole-chart evaluation. -/
theorem site_change_respects {T : Type} [CommRing T] (f : Habiro →+* T) (A : SmoothZ) :
    let L := G[f]
    let X := X(A)
    let M := model X
    let j := L.map (evaluate X M (op (ChartSite.AffineEtale.whole A.obj))) ≫
      L.map (derivedTotalChange.app A) ≫ L.map (cohomologyUnitF.app A)
    Respects j (baseCup f (μcharts X M)) (L.map (ηcharts X M))
      (baseCup f (envelopeCupF A)) (L.map oneF[A]) ∧
    Respects (L.map (e X M).hom ≫ j) (baseCup f (μsite X)) (L.map (ηsite X))
      (baseCup f (envelopeCupF A)) (L.map oneF[A]) ∧
    L.map (e X M).hom ≫ j =
      L.map (affineIso A).hom ≫ L.map (habiroCohomologyUnit.app A) ≫ L.map (cohomologyChange.app A) := by
  intro L X M j
  have hj := ((evaluate_respects X M (op (ChartSite.AffineEtale.whole A.obj))).baseChange f).trans
    (((derivedTotalChange_respects A).baseChange f).trans ((completionF_respects A).baseChange f))
  refine ⟨hj, (comparison_base f X M).trans hj, ?_⟩
  dsimp only [j]
  erw [← L.map_comp (derivedTotalChange.app A), cohomologyUnitF_change, L.map_comp,
    ← Category.assoc, ← L.map_comp, affineIso_hom]
  rfl

/-- The affine site evaluation followed by multiplication, before
applying either completion unit. -/
theorem affine_change_respects (A : SmoothZ) :
    Respects ((affineIso A).hom ≫ derivedTotalChange.app A) (μsite X(A)) (ηsite X(A))
      (cupD F[A]) (unitD F[A]) :=
  (affine_respects A).trans (derivedTotalChange_respects A)

section Stages

variable {p : Nat.Primes} {b n : ℕ}

/-- Paper: Complete I.3.1.5.1, pp. 81–82. At every positive precision,
the two arrows from the site through F to either enlargement are the
specified B arrows, both before and after cyclotomic completion. -/
theorem stage_change_paths [NeZero n] (hn : n = p.val ^ (b+1)) {s : ℕ} (hs : 1 ≤ s)
    (ν : Enlargement) (A : SmoothZ) :
    let L := G[localStagePoint p n s]
    let i := L.map (affineIso A).hom
    let j := Q.map ((Original.extended ν).app A)
    let k := Q.map ((enlargedArrowF ν).app A)
    let u := L.map (habiroCohomologyUnit.app A)
    let v := L.map (cohomologyUnitF.app A)
    let t := i ≫ L.map (derivedTotalChange.app A)
    t ≫ L.map k = i ≫ L.map j ∧
    (t ≫ v) ≫ L.map (cyclotomicCompletionFunctor.map k) =
      (i ≫ u) ≫ L.map (cyclotomicCompletionFunctor.map j) := by
  intro L i j k u v t
  obtain ⟨_, ha, _, hb⟩ := change_adams p b s n hn hs ν A
  have h : L.map (derivedTotalChange.app A) ≫ v = u ≫ L.map (cohomologyChange.app A) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (cohomologyUnitF_change A)).trans (L.map_comp _ _))
  dsimp only [t]
  refine ⟨(Category.assoc _ _ _).trans (congrArg (i ≫ ·) ha), ?_⟩
  erw [Category.assoc i _ v, h, ← Category.assoc i u, Category.assoc]
  exact congrArg ((i ≫ u) ≫ ·) hb

/-- Paper: Complete I.2.3.5.1 and I.3.1.5.1, pp. 69, 81–82. The two
localized site comparisons through F are product and unit preserving
isomorphisms to the actual enlarged nerves, with their own products. -/
theorem stage_change_respects [NeZero n] (hn : n = p.val ^ (b+1)) {s : ℕ} (hs : 1 ≤ s)
    (ν : Enlargement) (A : SmoothZ) :
    let f := localStagePoint p n s
    let L := G[f]
    let i := L.map (affineIso A).hom ≫ L.map (derivedTotalChange.app A)
    let k := Q.map ((enlargedArrowF ν).app A)
    let v := L.map (cohomologyUnitF.app A)
    let w := L.map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))
    let μ := baseCup f (μsite X(A))
    let η := L.map (ηsite X(A))
    let m := scalarCup f (Hab.common (enlargedData ν) A)
    let u := L.map (unitD (Hab.common (enlargedData ν) A))
    let hw := (stage_derived p b s n hn hs ν A).2.2.2
    IsIso (i ≫ L.map k) ∧ IsIso ((i ≫ v) ≫ L.map (cyclotomicCompletionFunctor.map k)) ∧
    Respects (i ≫ L.map k) μ η m u ∧
    Respects ((i ≫ v) ≫ L.map (cyclotomicCompletionFunctor.map k)) μ η
      (transportCup w hw m) (u ≫ w) := by
  intro f L i k v w μ η m u hw
  obtain ⟨ha, hb⟩ := stage_change_paths hn hs ν A
  erw [ha, hb, habiroCohomologyUnit_app]
  exact stage_respects hn hs ν A

/-- Paper: Complete I.2.3.5.1, p. 69. The derived F cup after base
change, computed on the ordinary specialized cosimplicial F algebra. -/
@[expose] def fibreCupF [NeZero n] (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) :
    sq[localCycl p n,localFibre p n CF[A]] ⟶ localFibre p n CF[A] :=
  let f := localPoint p n
  let i := Q.mapIso (scalarIso f F[A]).symm ≪≫ (localNerveIsoF p n hn).app A
  transportCup i.hom i.isIso_hom (cupD (F[A] ⋙ extendAlgebras f))

theorem fibreCupF_completion [NeZero n] (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) :
    PreservesCup ((localFibreFunctor p n).map (cohomologyUnitF.app A))
      (scalarCup (localPoint p n) F[A]) (fibreCupF p hn A) := by
  let f := localPoint p n
  let i := Q.mapIso (scalarIso f F[A]).symm ≪≫ (localNerveIsoF p n hn).app A
  have h : toScalar f F[A] ≫ i.hom = (localFibreFunctor p n).map (cohomologyUnitF.app A) := by
    change (scalarComparison f (CosimplicialCup.A F[A]) ≫ Q.map (scalarIso f F[A]).hom) ≫
      Q.map (scalarIso f F[A]).inv ≫ (localNerveIsoF p n hn).hom.app A = _
    erw [Category.assoc, ← Category.assoc (Q.map (scalarIso f F[A]).hom), ← Q.map_comp,
      Iso.hom_inv_id, Q.map_id, Category.id_comp]
    exact localNerveIsoF_comparison p n hn A
  have hi := preservesCup_transport i.hom i.isIso_hom (cupD (F[A] ⋙ extendAlgebras f))
  unfold PreservesCup at hi ⊢
  erw [← h, ← Category.assoc, scalarCup_toScalar f F[A], Category.assoc, hi, tensorMap_comp_assoc]
  rfl

local notation "L" => localFibreFunctor p n
local notation "H[" i "]" => DerivedCategory.homologyFunctor (ModuleCat (localCycl p n)) (i : ℤ)

/-- Paper: Complete I.3.1.4.1, pp. 79–80. The localized comparison
intertwines the cups computed on the two specialized nerves. -/
theorem local_change_respects [NeZero n] (p : Nat.Primes) (hn : 1 < n) (A : SmoothZ) :
    let G := localFibreFunctor p n
    Respects (G.map (cohomologyChange.app A)) (localCupD p hn A)
      (G.map (unitD B[A]) ≫ G.map (habiroCohomologyUnit.app A)) (fibreCupF p hn A)
      (G.map (unitD F[A]) ≫ G.map (cohomologyUnitF.app A)) := by
  intro G
  exact respects_cancel (G.mapIso ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A))
    ⟨localCupD_completion p hn A, rfl⟩
    (((derivedTotalChange_respects A).baseChange (localPoint p n)).trans
      ⟨fibreCupF_completion p hn A, rfl⟩)
    ((G.map_comp _ _).symm.trans ((congrArg G.map (cohomologyUnitF_change A).symm).trans
      (G.map_comp _ _)))

/-- Paper: Complete I.3.1.4.1, p. 79. Multiplication carries the B
symbol to the F symbol in each degree. -/
theorem htF_apply [NeZero n] (hn : n = p.val) (A : SmoothZ) (i : ℕ) (x : twistedFormsAt p n A i) :
    (htNatF hn i).hom.app A x = H[i].map ((L).map (cohomologyChange.app A)) (ht hn A i x) :=
  ConcreteCategory.congr_hom (change_ht hn i A).symm x

/-- Paper: Complete I.3.1.4.1, pp. 79–80. The actual F product on
the symbols is wedge with multiplication of conormal twists. -/
theorem htF_mul [NeZero n] (hn : n = p.val) (A : SmoothZ) (i j : ℕ)
    (x : twistedFormsAt p n A i) (y : twistedFormsAt p n A j) :
    (htNatF hn (i+j)).hom.app A (wedgeTwist p n A i j x y) =
      cupH (fibreCupF p (hn ▸ p.property.one_lt) A) i j
        ((htNatF hn i).hom.app A x) ((htNatF hn j).hom.app A y) := by
  erw [htF_apply, ht_mul, htF_apply, htF_apply]
  exact cupH_map (i := i) (j := j) (local_change_respects p (hn ▸ p.property.one_lt) A).1
    (ht hn A i x) (ht hn A j y)

/-- Paper: Complete I.3.1.4.1, p. 80. The degree-zero generator is one
for the F cup, using the F unit of the alternating nerve. -/
theorem htF_one [NeZero n] (hn : n = p.val) (A : SmoothZ) :
    (htNatF hn 0).hom.app A (formOne p n A) =
      H[0].map (baseOne (localPoint p n) ≫ (L).map (unitD F[A]) ≫
        (L).map (cohomologyUnitF.app A)) (oneClass (localCycl p n)) := by
  erw [htF_apply, ht_one, ← ModuleCat.comp_apply, ← Functor.map_comp, Category.assoc,
    (local_change_respects p (hn ▸ p.property.one_lt) A).2]
  rfl

/-- Paper: Complete I.3.1.4.1, p. 79. Evaluation of a site class on
the F nerve, followed by the F unit, gives precisely the indicated symbol. -/
theorem siteHT_change [NeZero n] (hn : n = p.val) (A : SmoothZ) (i : ℕ)
    (x : H[i].obj (localFibre p n (DerivedCategory.Plus.ι.obj (cohomology X(A))))) :
    (htNatF hn i).hom.app A (siteHT hn A i x) =
      H[i].map ((L).map (affineIso A).hom ≫ (L).map (derivedTotalChange.app A) ≫
        (L).map (cohomologyUnitF.app A)) x := by
  erw [htF_apply, ht_siteHT, SiteProduct.comparison_hom, ← ModuleCat.comp_apply, ← Functor.map_comp,
    ← (L).map_comp (derivedTotalChange.app A), cohomologyUnitF_change, (L).map_comp,
    ← Category.assoc]
  rfl

/-- The same identification after geometric pullback. -/
theorem siteHT_change_pull [NeZero n] (hn : n = p.val) {A B : SmoothZ} (φ : A ⟶ B) (i : ℕ)
    (x : H[i].obj (localFibre p n (DerivedCategory.Plus.ι.obj (cohomology X(A))))) :
    (htNatF hn i).hom.app B ((twistedForms p n i).map φ (siteHT hn A i x)) =
      H[i].map ((L).map (affineIso B).hom ≫ (L).map (derivedTotalChange.app B) ≫
        (L).map (cohomologyUnitF.app B))
          (H[i].map ((L).map (DerivedCategory.Plus.ι.map (crisPullbackUncompleted φ))) x) := by
  rw [← siteHT_natural hn φ]
  exact siteHT_change hn B i _

end Stages

section Natural

open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
variable {p : Nat.Primes} {b n : ℕ}

/-- Paper: Complete I.3.1.5.1, pp. 81–82. Both paths through F to
either enlargement commute with the actual geometric pullback, both
before and after applying the completion unit. -/
theorem stage_change_natural [NeZero n] (hn : n = p.val ^ (b+1)) {s : ℕ} (hs : 1 ≤ s)
    (ν : Enlargement) {A B : SmoothZ} (φ : A ⟶ B) :
    let L := G[localStagePoint p n s]
    let i := fun T => L.map (affineIso T).hom ≫ L.map (derivedTotalChange.app T)
    let k := fun T => Q.map ((enlargedArrowF ν).app T)
    let v := fun T => L.map (cohomologyUnitF.app T)
    let pb := L.map (DerivedCategory.Plus.ι.map (RawSitePullback.rawPB (smoothSpec.map φ.op)))
    let g := (derivedTotalFunctor (enlargedData ν)).map φ
    CommSq (i A ≫ L.map (k A)) pb (L.map g) (i B ≫ L.map (k B)) ∧
    CommSq ((i A ≫ v A) ≫ L.map (cyclotomicCompletionFunctor.map (k A))) pb
      (L.map (cyclotomicCompletionFunctor.map g))
      ((i B ≫ v B) ≫ L.map (cyclotomicCompletionFunctor.map (k B))) := by
  intro L i k v pb g
  obtain ⟨ha, ha'⟩ := stage_change_paths hn hs ν A
  obtain ⟨hb, hb'⟩ := stage_change_paths hn hs ν B
  have hc : cycl n ∈ primePowerScalars := by
    rw [hn]
    exact cycl_mem_primePowerScalars p.property (by omega)
  erw [ha, hb, ha', hb', habiroCohomologyUnit_app, habiroCohomologyUnit_app]
  exact enlarged_natural φ ν (localStagePoint p n s) (Submonoid.pow_mem _ hc s)
    ((localStagePoint_algebraMap p n s _).trans (toLocalStage_cycl_pow p n s))

local notation "H₁[" p "," n "]" => DerivedCategory.homologyFunctor (ModuleCat (localCycl p n)) 1

/-- Paper: Complete I.3.1.5.2, pp. 82–83. Simultaneously split the
same torsion summand in the two localized complexes. Both the injection
and the retraction commute with the given multiplication on cohomology.
The choice on B is the existential splitting of `prime_power_torsion`. -/
theorem torsion_change [NeZero n] (hn : n = p.val ^ (b + 2)) :
    let O := localCycl p n
    let T := O ⧸ Ideal.span {localUnif p n ^ (p.val - 1)}
    let X := H₁[p,n].obj (localFibre p n CB[lineZ])
    let Y := H₁[p,n].obj (localFibre p n CF[lineZ])
    let u := H₁[p,n].map ((localFibreFunctor p n).map (cohomologyChange.app lineZ))
    ∃ (j : T →ₗ[O] X) (r : X →ₗ[O] T) (k : T →ₗ[O] Y) (q : Y →ₗ[O] T),
      Function.Injective j ∧ r ∘ₗ j = LinearMap.id ∧
      Function.Injective k ∧ q ∘ₗ k = LinearMap.id ∧ u.hom ∘ₗ j = k ∧ q ∘ₗ u.hom = r := by
  intro O T X Y u
  obtain ⟨j, r, hj, hr⟩ := prime_power_torsion p b n hn
    (habiroCohomology_isCyclotomicCompletion lineZ)
  let e := (H₁[p,n].mapIso ((localFibreFunctor p n).mapIso
    ((@asIso _ _ _ _ _ isIso_cohomologyChange).app lineZ))).toLinearEquiv
  have hw : (r ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap = r :=
    LinearMap.ext fun x => congrArg r (e.symm_apply_apply x)
  refine ⟨j, r, e.toLinearMap ∘ₗ j, r ∘ₗ e.symm.toLinearMap, hj, hr, e.injective.comp hj,
    ?_, rfl, hw⟩
  exact (congrArg (· ∘ₗ j) hw).trans hr

end Natural

section Decalage

open FunctorialDecalage

private theorem decalage_comp_square {K L M : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (c : Habiro) (rK : ∀ i, IsSMulRegular (K.X i) c)
    (rL : ∀ i, IsSMulRegular (L.X i) c) (rM : ∀ i, IsSMulRegular (M.X i) c)
    {a : K ⟶ L} {b : L ⟶ M} {u : K ⟶ M} (w : a ≫ b = u) :
    NaturalEta.lift c rK rL a ≫ NaturalEta.lift c rL rM b = NaturalEta.lift c rK rM u := by
  subst u
  ext i x
  apply Subtype.ext
  exact (NaturalEta.lift_val c rL rM b i _).trans
    ((congrArg (b.f i).hom (NaturalEta.lift_val c rK rL a i x)).trans
      (NaturalEta.lift_val c rK rM (a ≫ b) i x).symm)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. For arbitrary nonzero
order and either allowed scalar the two inclusions give equal maps
to the enlarged de Rham comparison, after strict completion, décalage
and derived specialization. No invertibility of the inclusion at
mixed orders is required. -/
theorem enlargedDecalage_change (ν : Enlargement) (m : ℕ) [NeZero m]
    {c : Polynomial ℤ} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) :
    let r := algebraMap (Polynomial ℤ) Habiro c
    let i := (@asIso _ _ _ _ _ isIso_cohomologyComplexChange).app A
    let b := habiroCohomologyComplex_regular m hc A
    let f := regular_change i b
    let t := enlargedCohomologyComplex_regular ν m hc A
    let G := Q ⋙ (derivedExtensionScalarsGeneral.{0,0,0} (zetaHom m)).functor
    let u := cyclotomicCompletionComplex.map ((Original.extended ν).app A)
    let v := cyclotomicCompletionComplex.map ((enlargedArrowF ν).app A)
    let d := (enlargedDecalageComparison ν m hc).hom.app A
    G.map (NaturalEta.lift r b f i.hom) ≫ G.map (NaturalEta.lift r f t v) ≫ d =
      G.map (NaturalEta.lift r b t u) ≫ d := by
  intro r i b f t G u v d
  have hw : i.hom ≫ v = u := (cyclotomicCompletionComplex.map_comp
    (nerveChange.hom.app A) ((enlargedArrowF ν).app A)).symm.trans
    (congrArg cyclotomicCompletionComplex.map (change_enlargement ν A))
  erw [← Category.assoc, ← G.map_comp, decalage_comp_square r b f t hw]

end Decalage

section Specialization
open Masullo.Complete.UncompletedCrystalline Masullo.ADII.Hab.TaylorBaseChange

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. Specialize the
F adjoint at one, then apply the comparison with ordinary forms. -/
@[expose] def deRhamF :
    envelopeCohomology dataF ⋙ fibreAtOne ≅ forms ⋙ Q :=
  (@asIso _ _ _ _ _ (baseChangeMapF_iso completedBaseAug completedBaseAug_h_nilpotent)) ≪≫
    cochainFibre ≪≫ classicalIso

/-- Compatibility with the strict B chart comparison under its own
unit. The F path uses its derived unit and its scalar extension. -/
theorem deRhamF_change (A : SmoothZ) :
    fibreAtOne.map (derivedTotalChange.app A) ≫ fibreAtOne.map (cohomologyUnitF.app A) ≫
        deRhamF.hom.app A =
      fibreAtOne.map (Q.map (habiroCohomologyComplexUnit.app A)) ≫ chartComparison.hom.app A := by
  have hu : Q.map (habiroCohomologyComplexUnit.app A) ≫ strictIso.inv.app A =
      habiroCohomologyUnit.app A :=
    (Iso.comp_inv_eq (strictIso.app A)).mpr (NatTrans.congr_app strictIso_fac A).symm
  have hd : fibreAtOne.map (cohomologyChange.app A) ≫ deRhamF.hom.app A =
      fibreAtOne.map (strictIso.hom.app A) ≫ chartComparison.hom.app A := by
    have w := NatTrans.congr_app (baseChangeMapF_change completedBaseAug) A
    rw [← baseChangeIso_hom _ completedBaseAug_h_nilpotent] at w
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (cochainFibre ≪≫ classicalIso).hom.app A) w).trans
        ((Functor.isoWhiskerRight strictIso fibreAtOne).hom_inv_id_app_assoc A _).symm)
  erw [← Category.assoc, ← fibreAtOne.map_comp, cohomologyUnitF_change,
    fibreAtOne.map_comp, Category.assoc, hd, ← hu, fibreAtOne.map_comp, Category.assoc,
    ← Category.assoc (fibreAtOne.map (strictIso.inv.app A)), ← fibreAtOne.map_comp,
    Iso.inv_hom_id_app, fibreAtOne.map_id, Category.id_comp]
  rfl

end Specialization

section StrictCharts
open Masullo.Complete.UncompletedCrystalline Masullo.ADII.Hab.TaylorBaseChange
local notation "tot(" E ")" => (totalComplexFunctor E ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

/-- Use the comparison for the actual completion functors on *all*
complexes. This construction takes the nerve as its only input. -/
@[expose] def completionModel (E : EnvelopeData) :
    envelopeCohomology E ≅ envelopeCohomologyComplex E ⋙ Q :=
  Functor.isoWhiskerLeft tot(E) cyclotomicCompletionComplex_comparison.exists.choose

/-- Each strict model uses its own unit at its own total complex. -/
theorem completionModel_unit (E : EnvelopeData) (A : SmoothZ) :
    cyclotomicCompletionUnit.app (derivedTotal E A) ≫ (completionModel E).hom.app A =
      Q.map (cyclotomicCompletionComplexUnit.app (tot(E).obj A)) :=
  NatTrans.congr_app cyclotomicCompletionComplex_comparison.exists.choose_spec (tot(E).obj A)

theorem completionModel_change (A : SmoothZ) :
    cohomologyChange.app A ≫ (completionModel dataF).hom.app A =
      (completionModel habiroData).hom.app A ≫ Q.map (cohomologyComplexChange.app A) :=
  cyclotomicCompletionComplex_comparison.exists.choose.hom.naturality (nerveChange.hom.app A)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Strict specialization
on the F nerve, using the F comparison over the completed base. -/
@[expose] def strictChartF :
    envelopeCohomologyComplex dataF ⋙ Q ⋙ fibreAtOne ≅ forms ⋙ Q :=
  (Functor.isoWhiskerRight (completionModel dataF) fibreAtOne).symm ≪≫ deRhamF

/-- The B version normalized by the same functorial Milnor unit. -/
@[expose] def strictChartB :
    habiroCohomologyComplex ⋙ Q ⋙ fibreAtOne ≅ forms ⋙ Q :=
  (Functor.isoWhiskerRight (completionModel habiroData) fibreAtOne).symm ≪≫
    baseChangeIso completedBaseAug completedBaseAug_h_nilpotent ≪≫ cochainFibre ≪≫ classicalIso

theorem strictChart_change (A : SmoothZ) :
    fibreAtOne.map (Q.map (cohomologyComplexChange.app A)) ≫ strictChartF.hom.app A =
      strictChartB.hom.app A := by
  let j := Functor.isoWhiskerRight (completionModel habiroData) fibreAtOne
  let k := Functor.isoWhiskerRight (completionModel dataF) fibreAtOne
  have sq : j.hom.app A ≫ fibreAtOne.map (Q.map (cohomologyComplexChange.app A)) =
      fibreAtOne.map (cohomologyChange.app A) ≫ k.hom.app A :=
    (fibreAtOne.map_comp _ _).symm.trans
      ((congrArg fibreAtOne.map (completionModel_change A).symm).trans (fibreAtOne.map_comp _ _))
  apply (cancel_epi (j.hom.app A)).mp
  change _ ≫ _ ≫ k.inv.app A ≫ deRhamF.hom.app A =
    _ ≫ j.inv.app A ≫ (baseChangeIso completedBaseAug completedBaseAug_h_nilpotent).hom.app A ≫
      (cochainFibre ≪≫ classicalIso).hom.app A
  erw [← Category.assoc, sq, Category.assoc, k.hom_inv_id_app_assoc, j.hom_inv_id_app_assoc]
  have w := NatTrans.congr_app (baseChangeMapF_change completedBaseAug) A
  rw [← baseChangeIso_hom _ completedBaseAug_h_nilpotent] at w
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (cochainFibre ≪≫ classicalIso).hom.app A) w)

/-- A test for identifying the specialized strict comparison with the
one using the named affine B unit. Only its image at one is needed. -/
theorem strictChart_normalization (A : SmoothZ)
    (hA : fibreAtOne.map (Q.map (habiroCohomologyComplexUnit.app A)) =
      fibreAtOne.map (Q.map (cyclotomicCompletionComplexUnit.app (tot(habiroData).obj A)))) :
    fibreAtOne.map (Q.map (cohomologyComplexChange.app A)) ≫ strictChartF.hom.app A =
      chartComparison.hom.app A := by
  have h : fibreAtOne.map (strictIso.hom.app A) =
      fibreAtOne.map ((completionModel habiroData).hom.app A) := by
    have := isIso_habiroCohomologyUnit
    apply (cancel_epi (fibreAtOne.map (habiroCohomologyUnit.app A))).mp
    have w : habiroCohomologyUnit.app A ≫ strictIso.hom.app A =
        Q.map (habiroCohomologyComplexUnit.app A) := NatTrans.congr_app strictIso_fac A
    erw [← fibreAtOne.map_comp, w, hA, ← completionModel_unit, habiroCohomologyUnit_app,
      fibreAtOne.map_comp]
    rfl
  rw [strictChart_change]
  let j := Functor.isoWhiskerRight (completionModel habiroData) fibreAtOne
  apply (cancel_epi (j.hom.app A)).mp
  exact (j.hom_inv_id_app_assoc A _).trans
    (((Functor.isoWhiskerRight strictIso fibreAtOne).hom_inv_id_app_assoc A _).symm.trans
      (congrArg (· ≫ chartComparison.hom.app A) h))

end StrictCharts
section BettiPullback

open AlgebraicGeometry Masullo.Complete.BettiLattices
open scoped TensorProduct

local notation "K(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Pow(" N ")" => PowerSeries K(N)
local notation "Laur(" N ")" => LaurentSeries K(N)
local notation "homol[" i "]" => DerivedCategory.Plus.homologyFunctor (ModuleCat Habiro : Type 1) i
variable {N : ℕ+} {X Y : Over (Spec (CommRingCat.of K(N)))}

/-- Pullback on integral F cohomology, evaluated on the actual paired site. -/
@[expose] def integralPullF (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    integralF Y.hom t i →ₗ[Habiro] integralF X.hom s i :=
  (homol[i].map (pairPullF
    (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶ smoothScheme Y.hom t))).hom

theorem integralPullF_change (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (y : cohomologyD Y.hom t i) :
    integralPullF s t i f (dChange Y.hom t i y) = dChange X.hom s i (qPullback s t i f y) := by
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  have w := congrArg homol[i].map (pairPullF_change a)
  rw [Functor.map_comp, Functor.map_comp] at w
  rw [qPullback_apply]
  exact ConcreteCategory.congr_hom w y

/-- The power series action is respected before inverting h. -/
@[expose] def qPullbackF (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    cohomologyDF Y.hom t i →ₗ[Pow(N)] cohomologyDF X.hom s i where
  toFun := integralPullF s t i f
  map_add' := (integralPullF s t i f).map_add
  map_smul' r x := by
    obtain ⟨y, rfl⟩ := (dChange Y.hom t i).surjective x
    change integralPullF s t i f (r • dChange Y.hom t i y : cohomologyDF Y.hom t i) =
      r • (show cohomologyDF X.hom s i from integralPullF s t i f (dChange Y.hom t i y))
    rw [← map_smul, integralPullF_change, integralPullF_change, map_smul, map_smul]

/-- The Laurent extension of the F pullback. -/
@[expose] def fQStarF (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    QYF Y.hom t i →ₗ[Laur(N)] QYF X.hom s i :=
  (qPullbackF s t i f).baseChange Laur(N)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Naturality after inverting h. -/
theorem fQStarF_change (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (y : QY Y.hom t i) :
    fQStarF s t i f (laurentChange Y.hom t i y) = laurentChange X.hom s i (fQStar s t i f y) := by
  have h : qPullbackF s t i f ∘ₗ (dChange Y.hom t i).toLinearMap =
      (dChange X.hom s i).toLinearMap ∘ₗ qPullback s t i f :=
    LinearMap.ext (integralPullF_change s t i f)
  have w := congrArg (fun a => LinearMap.baseChange Laur(N) a) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at w
  exact LinearMap.congr_fun w y

/-- For each pair of Betti comparisons the naturality equation over
the common topological pullback is identical on B and F. -/
theorem comparisonsChange_natural_iff (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ)
    (f : X ⟶ Y) (u : QY X.hom s i ≃ₗ[Laur(N)] VY X.hom i)
    (v : QY Y.hom t i ≃ₗ[Laur(N)] VY Y.hom i) :
    (∀ y, comparisonsChange X.hom s i u (fQStarF s t i f y) =
      fBStar i f (comparisonsChange Y.hom t i v y)) ↔
    ∀ y, u (fQStar s t i f y) = fBStar i f (v y) := by
  rw [(laurentChange Y.hom t i).surjective.forall]
  simp only [fQStarF_change, comparisonsChange, Equiv.coe_fn_mk, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

end BettiPullback
end Masullo.Complete.Globalisation
