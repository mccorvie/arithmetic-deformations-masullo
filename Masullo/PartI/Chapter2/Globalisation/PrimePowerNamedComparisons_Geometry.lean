module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.HodgeTate.SpecialFibreSmallSite
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralNaturality

/-!
# Geometric pullbacks and the prime-order Hodge–Tate filtration

Use the labelled site identified by multiplication, together with one
injective resolution on the étale site. Its F unit is tested on every
pair of charts. For the site pullback the smooth tests are shared, and
their restriction to the F sheaf uses the structure-sheaf isomorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Hab.PrimePower
open Masullo.Complete.CrystallineSite Masullo.Complete.UncompletedCrystalline
open Masullo.Complete.SpecialFibreNaturality PairedSite RawSitePullback RawSiteRestriction
open PrimePower
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "sec(" X ")" => Functor.obj (sectionsOfSheaf X) (structureF X)
local notation "ZM(" X ")" => IntegralModel (zariski X) (zariskiForms X)

section Pullback
variable {X Y : SmSch}

private theorem change_unit_pull {C : Type*} [Category* C] {X Y X' Y' A B : C}
    (x : X ≅ X') (y : Y ≅ Y') {u : X ⟶ A} {v : Y ⟶ B} {u' : X' ⟶ A}
    {v' : Y' ⟶ B} {f : X ⟶ Y} {g : X' ⟶ Y'} {p : A ⟶ B}
    (hu : x.hom ≫ u' = u) (hv : y.hom ≫ v' = v)
    (hf : f ≫ y.hom = x.hom ≫ g) (hp : u ≫ p = f ≫ v) : u' ≫ p = g ≫ v' := by
  rw [← cancel_epi x.hom, ← Category.assoc, hu, hp, ← hv, ← Category.assoc, hf, Category.assoc]

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. The pullback on the
resolution extends the affine F substitution before Taylor completion. -/
theorem pullPairF (M : HabiroModel) (f : X ⟶ Y) (p : ChartPairs f) :
    (changeModel Y (M.model Y)).unit.app ((pairTarget f).obj p) ≫ (M.pull f).app p =
      (envelopeCohomologyComplex dataF).map ((pairRingMap f).app p) ≫
        (changeModel X (M.model X)).unit.app ((pairSource f).obj p) := by
  let t := (pairTarget f).obj p
  let s := (pairSource f).obj p
  let e := @asIso _ _ _ _ _ isIso_cohomologyComplexChange
  let u := (pairRingMap f).app p
  exact change_unit_pull (e.app ((Descent.chartRings Y).obj t))
    (e.app ((Descent.chartRings X).obj s))
    (u := (M.model Y).unit.app t) (v := (M.model X).unit.app s)
    (u' := (changeModel Y (M.model Y)).unit.app t) (v' := (changeModel X (M.model X)).unit.app s)
    (f := habiroCohomologyComplex.map u) (g := (envelopeCohomologyComplex dataF).map u)
    (p := (M.pull f).app p)
    (NatTrans.congr_app (changeModel_unit Y (M.model Y)) t)
    (NatTrans.congr_app (changeModel_unit X (M.model X)) s)
    (cohomologyComplexChange.naturality u) (HabiroModel.unit_pull_app f M p)

/-- Restriction of the common affine tests to sections of the F sheaf. -/
@[expose] def restrictTestsF (X : SmSch) :=
  restrictTests X ≫ (siteCohomologyChange X).hom

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. Pullback via
postcomposition of the tests, using F coefficients on the identified site. -/
@[expose] def testPullF (f : X ⟶ Y) : sec(Y) ⟶ sec(X) :=
  have := tests_iso Y
  inv (restrictTests Y ≫ (siteCohomologyChange Y).hom) ≫ siteRes (postTests f) (postTests_rings f) ≫ restrictTestsF X

theorem testPullF_change (f : X ⟶ Y) :
    rawPB f ≫ (siteCohomologyChange X).hom = (siteCohomologyChange Y).hom ≫ testPullF f := by
  have := tests_iso Y
  apply (cancel_epi (restrictTests Y)).mp
  rw [← Category.assoc, restrictTests_rawPB, Category.assoc, ← Category.assoc (restrictTests Y), testPullF]
  exact (IsIso.hom_inv_id_assoc (restrictTests Y ≫ (siteCohomologyChange Y).hom) _).symm

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74. The three pullback
squares with the F sheaf, the common resolution with F chart units and
the small crystalline site. The middle comparison is specified on affine
opens using the restrictions computed with the F units. -/
theorem smallSquaresF (M : HabiroModel) (N : NaturalComparison) (f : X ⟶ Y)
    (R : ZM(X)) (S : ZM(Y)) :
    let i := fun W : SmSch =>
      fibreAtOne.map (Plus.ι.map (siteCohomologyChange W).inv) ≫ (siteEtaleIso N M W).hom
    CommSq (fibreAtOne.map (Plus.ι.map (testPullF f))) (i Y) (i X)
      (fibreAtOne.map (M.pullback f)) ∧
    CommSq (fibreAtOne.map (M.pullback f)) (etaleZarIso M S).hom
      (etaleZarIso M R).hom (zarPull f R S) ∧
    CommSq (lift.map (zarPull f R S)) (zarSmallIso S).hom (zarSmallIso R).hom (smallPull f) ∧
    ∀ U : AffOpens X, (etaleZarIso M R).hom ≫ R.restrict U =
      restrictToFormsF (M.model X) ((openChart X).obj U) ≫ Q.map (R.unit.app (op U)) := by
  intro i
  obtain ⟨h, h', h''⟩ := small_model_squares M N f R S
  refine ⟨⟨?_⟩, h', h'', fun U => ?_⟩
  · have hw : testPullF f ≫ (siteCohomologyChange X).inv =
        (siteCohomologyChange Y).inv ≫ rawPB f := by
      rw [← cancel_epi (siteCohomologyChange Y).hom, ← Category.assoc,
        ← testPullF_change, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    dsimp only [i]
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hw, Functor.map_comp,
      Functor.map_comp, Category.assoc, h.w, Category.assoc]
  · rw [change_restrictToForms]
    exact etaleZarIso_chart M R U

end Pullback

section Spectral
open SpectralConstruction
open Masullo.ADIV.Interpolation.HodgeTateSpectral
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "Mod" R:arg => (ModuleCat R : Type 1)
local notation "H[" p "," n "," d "]" =>
  DerivedCategory.homologyFunctor (Mod (localCycl p n)) (d : ℤ)

/-- The F sections as a diagram, with pullback on smooth tests. -/
@[expose] def siteDiagramF : SchFTᵒᵖ ⥤ DerivedCategory.Plus (Mod Habiro) where
  obj X := sec(X.unop.obj)
  map f := testPullF f.unop.hom
  map_id X := by
    apply (cancel_epi (siteCohomologyChange X.unop.obj).hom).mp
    erw [← testPullF_change, rawPB_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply (cancel_epi (siteCohomologyChange _).hom).mp
    erw [← testPullF_change, ← Category.assoc _ (testPullF f.unop.hom), ← testPullF_change, Category.assoc (rawPB f.unop.hom),
      ← testPullF_change, rawPB_comp g.unop.hom f.unop.hom, Category.assoc]

/-- The map of diagrams induced by multiplication on the structure sheaves. -/
@[expose] def siteDiagramChange : siteDiagram ≅ siteDiagramF :=
  NatIso.ofComponents (fun X => siteCohomologyChange X.unop.obj)
    (fun f => testPullF_change f.unop.hom)

variable (B : HabiroModel) (T : (X : SchFT) → ThreeValues X.obj)
  (b : (X : SchFT) → (T X).et.sections ≅
    (Descent.etaleSections X.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧)

/-- The étale F diagram uses the resolutions with F chart units.
Its maps are computed on pairs, as in `pullPairF`. -/
@[expose] def etaleDiagramF : SchFTᵒᵖ ⥤ DerivedCategory (Mod Habiro) where
  obj X := B.sections X.unop.obj
  map f := B.pullback f.unop.hom
  map_id _ := B.pullback_id
  map_comp f g := B.pullback_comp g.unop.hom f.unop.hom

/-- The shift and the comparison of resolutions give the same
identification of the étale targets in every cohomological degree. -/
@[expose] def etaleDiagramChange : etaleDiagram B T b ≅ etaleDiagramF B :=
  NatIso.ofComponents (fun X => (b X.unop).symm ≪≫ etaleComparison B (T X.unop))
    (fun {X Y} f => by
      let e (Z : SchFT) := (etaleComparison B (T Z)).symm ≪≫ b Z
      change ((e X.unop).inv ≫ B.pullback f.unop.hom ≫ (e Y.unop).hom) ≫
        (e Y.unop).inv = (e X.unop).inv ≫ B.pullback f.unop.hom
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])

open HomologicalComplex

/-- A filtration on X with the prescribed quotients after identification
with another abutment. This fixes the steps as subobjects of diagrams. -/
@[expose] def FilteredAlong {V : Type*} [Category* V] [Abelian V]
    (E : E₂CohomologicalSpectralSequenceNat V) (d : ℕ)
    {X Y : V} (F : ℕ → Subobject X) (e : X ≅ Y) : Prop :=
  let G := fun i => Subobject.mapIsoToOrderIso e (F i)
  ∃ hG : Antitone G, G 0 = ⊤ ∧ G (d+1) = ⊥ ∧ ∀ i j : ℕ, i + j = d →
    Nonempty ((E.page (d+2)).X (i, j) ≅
      cokernel (Subobject.ofLE _ _ (hG (Nat.le_succ i))))

section Filtration
variable {V : Type*} [Category* V] [Abelian V] {X Y : V}

private theorem transport_graded (e : X ≅ Y) {A B : Subobject X} (h : A ≤ B) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅
      cokernel (Subobject.ofLE _ _ ((Subobject.mapIsoToOrderIso e).monotone h))) := by
  let t := Subobject.mapIsoToOrderIso e
  have eq (P : Subobject X) : Subobject.mk (P.arrow ≫ e.hom) = t P :=
    (congrArg (Subobject.map e.hom).obj (Subobject.mk_arrow P))
  let a (P : Subobject X) : (P : V) ≅ (t P : V) :=
    (Subobject.underlyingIso (P.arrow ≫ e.hom)).symm ≪≫ Subobject.isoOfEq _ _ (eq P)
  have ha (P : Subobject X) : (a P).hom ≫ (t P).arrow = P.arrow ≫ e.hom := by
    dsimp only [a, Iso.trans_hom, Iso.symm_hom, Subobject.isoOfEq_hom]
    erw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  refine ⟨cokernel.mapIso _ _ (a A) (a B) ?_⟩
  apply (cancel_mono (t B).arrow).mp
  rw [Category.assoc, ha, Subobject.ofLE_arrow_assoc, Category.assoc, Subobject.ofLE_arrow, ha]

private theorem filteredAlong_of_graded (E : E₂CohomologicalSpectralSequenceNat V)
    (d : ℕ) (F : ℕ → Subobject X) (hf : Antitone F) (h₀ : F 0 = ⊤) (h₁ : F (d+1) = ⊥)
    (hg : ∀ i j : ℕ, i + j = d → Nonempty ((E.page (d+2)).X (i, j) ≅
      cokernel (Subobject.ofLE _ _ (hf (Nat.le_succ i))))) (e : X ≅ Y) :
    FilteredAlong E d F e := by
  let t := Subobject.mapIsoToOrderIso e
  exact ⟨fun _ _ h => t.monotone (hf h), (congrArg t h₀).trans t.map_top,
    (congrArg t h₁).trans t.map_bot, fun i j hij =>
      ⟨(hg i j hij).some ≪≫ (transport_graded e (hf (Nat.le_succ i))).some⟩⟩

end Filtration

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. One spectral sequence
of diagrams and one filtration per degree for all four targets. The maps
on the site and on the étale target are induced by the changes of sheaf
and resolution. The horizontal comparison is the stated target map,
simultaneously for every scheme and degree. -/
theorem spectral_change_filtered (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    let S := fun d : ℕ => siteDiagram ⋙ Plus.ι ⋙ localFibreFunctor p n ⋙ H[p,n,d]
    let D := fun d : ℕ => etaleDiagram B T b ⋙ localFibreFunctor p n ⋙ H[p,n,d]
    let s := fun d : ℕ => Functor.isoWhiskerRight siteDiagramChange
      (Plus.ι ⋙ localFibreFunctor p n ⋙ H[p,n,d])
    let t := fun d : ℕ => Functor.isoWhiskerRight (etaleDiagramChange B T b)
      (localFibreFunctor p n ⋙ H[p,n,d])
    ∃ (E : E₂CohomologicalSpectralSequenceNat (SchFTᵒᵖ ⥤ Mod (localCycl p n)))
      (a : ∀ X : SchFT, Plus.ι.obj (cohomology X.obj) ≅ (T X).site.sections),
      (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ formsDiagram p n i j)) ∧
      ∀ d, ∃ (e : S d ≅ D d) (F : ℕ → Subobject (S d)),
        (∀ X : SchFT, e.hom.app (op X) = hodgeTateTargetMap (T X) p n (a X) (b X) d) ∧
        Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        FilteredAlong E d F (Iso.refl _) ∧ FilteredAlong E d F (s d) ∧
        FilteredAlong E d F e ∧ FilteredAlong E d F (e ≪≫ t d) := by
  intro S D s t
  obtain ⟨_, ⟨E, h₂, hF⟩, a, he⟩ := htNatural p n B T hn b
  refine ⟨E, a, h₂, fun d => ?_⟩
  obtain ⟨e, hw⟩ := he d
  obtain ⟨F, hf, h₀, h₁, hg⟩ := hF d
  have h {V : SchFTᵒᵖ ⥤ Mod (localCycl p n)} (i : S d ≅ V) : FilteredAlong E d F i :=
    filteredAlong_of_graded E d F hf h₀ h₁ hg i
  exact ⟨e, F, hw, hf, h₀, h₁, h _, h _, h _, h _⟩

end Spectral
end Masullo.Complete.Globalisation
