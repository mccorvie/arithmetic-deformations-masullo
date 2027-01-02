module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Stages

/-!
# Integral sections of the analytic Kummer tower

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS §§5, 9.
The integral subring is defined by inequalities on stalks. Transport those
inequalities to a presentation, then use the normalized coordinate inclusion
at each finite level. The colimit computation precedes sheafification.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Global integral functions on the analytic étale site. -/
@[expose] def analyticPlus (X : AdicSpace.{0}) : (AnalyticEtale X)ᵒᵖ ⥤ CommRingCat.{0} :=
  (AnalyticEtale.toAdic X).op ⋙ adicPlus

/-- On integral sections the underlying analytic function is pulled back
by the same map on global sections. -/
theorem adicPlus_val {X Y : AdicSpace.{0}} (u : Y ⟶ X) (x : X.obj.plusSubring ⊤) :
    (show Y.obj.plusSubring ⊤ from adicPlus.map u.op x).val =
      globalFunctions.map u.op x.val := by
  change _ = u.hom.appTop x.val
  rw [PreAdicSpace.Hom.appTop_def]
  rfl

section Chart

private def presIso (A : TateChart.{0}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) :
    globalFunctions.obj (op (ofPresentation A.pair P h (A.sheaf.isSheaf P h))) ≅
      CommRingCat.of A.R :=
  (forget₂ TopCommRingCat CommRingCat).mapIso (presentationLimitPreAdicSpaceTopIso P
    A.pair.plus A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h)

private theorem presNat (A B : TateChart.{0}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) (Q : PairOfDefinition B.R)
    (k : Q.ringOfDefinition ≤ B.pair.plus) (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPresentation A.pair P h (A.sheaf.isSheaf P h)
      B.pair Q k (B.sheaf.isSheaf Q k) φ).op ≫ (presIso B Q k).hom =
        (presIso A P h).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  apply (cancel_epi (presIso A P h).inv).mp
  rw [Iso.inv_hom_id_assoc]
  have e := congrArg Pair.Hom.toRingHom
    (presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap
      P Q A.pair B.pair h k (B.sheaf.isSheaf Q k) φ)
  rw [presentationLimitHomPairHom_toRingHom, presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp] at e
  apply CommRingCat.hom_ext
  change _ = φ.toRingHom
  simp only [globalFunctions, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    Quiver.Hom.unop_op, comapOfPresentation_hom]
  exact e

/-- The actual sections of a complete Tate chart, identified with the chart ring. -/
private def sectionCoordinates (A : TateChart.{0}) :
    globalFunctions.obj (op A.space) ≅ CommRingCat.of A.R :=
  globalFunctions.mapIso (ofPairIsoOfPresentation A.pair A.sheaf
    A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1).symm.op ≪≫
    presIso A A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1

private theorem sectionCoordinates_naturality {A B : TateChart.{0}} (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPair A.sheaf B.sheaf φ).op ≫ (sectionCoordinates B).hom =
      (sectionCoordinates A).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  let Q := B.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  have k : Q.ringOfDefinition ≤ B.pair.plus := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  change _ ≫ globalFunctions.map (ofPairIsoOfPresentation B.pair B.sheaf Q k).inv.op ≫
      (presIso B Q k).hom =
    (globalFunctions.map (ofPairIsoOfPresentation A.pair A.sheaf P h).inv.op ≫
      (presIso A P h).hom) ≫ _
  rw [Category.assoc, ← presNat A B P h Q k]
  erw [← globalFunctions.map_comp_assoc, ← globalFunctions.map_comp_assoc,
    ← op_comp, ← op_comp, comapOfPresentation_ofPairIsoOfPresentation_inv]

private theorem chart_mem (A : TateChart.{0}) (x : globalFunctions.obj (op A.space)) :
    (sectionCoordinates A).hom x ∈ A.pair.plus ↔ x ∈ A.space.obj.plusSubring ⊤ := by
  let T := A.sheaf.exists_compatible_isSheaf.choose
  have h : T.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  let e := ofPairIsoOfPresentation A.pair A.sheaf T h
  let y := globalFunctions.map e.inv.op x
  let w := A.pair.isRingOfIntegralElements
  have := w.isIntegrallyClosedIn
  change (presIso A T h).hom y ∈ A.pair.plus ↔ _
  constructor
  · intro hx
    have z := presentationLimitAppTop_mem_plus T A.pair.plus w.isPowerBounded_of_mem h
      (𝟙 _) hx
    rw [presentationLimitAppTop_id] at z
    have hy : (presIso A T h).inv ((presIso A T h).hom y) ∈
        (ofPresentation A.pair T h (A.sheaf.isSheaf T h)).obj.plusSubring ⊤ := z
    rw [← ConcreteCategory.comp_apply, ConcreteCategory.congr_hom (presIso A T h).hom_inv_id y, ConcreteCategory.id_apply] at hy
    have ht : globalFunctions.map e.hom.op (globalFunctions.map e.inv.op x) ∈
        A.space.obj.plusSubring ⊤ := e.hom.hom.appTop_mem_plusSubring hy
    have hx' : globalFunctions.map e.hom.op (globalFunctions.map e.inv.op x) = x :=
      ConcreteCategory.congr_hom (globalFunctions.mapIso e.symm.op).hom_inv_id x
    exact hx' ▸ ht
  · intro hx
    exact presentationLimitPreAdicSpaceTopIso_hom_mem T A.pair.plus w.isPowerBounded_of_mem h
      w.isOpen (e.inv.hom.appTop_mem_plusSubring hx)

variable {A : TateChart.{0}} {K L R : Type} [CommRing K] [CommRing L] [CommRing R]
    {i : A.R →+* K} {j : A.R →+* L} (D : FiniteModel A i) (E : FiniteModel A j)
    {Z : Type} [CommRing Z] [Algebra Z R] (T : Subalgebra Z R) (u : K →+* R) (v : L →+* R)

private def embedChart (h : ∀ x : D.chart.R, (u.comp D.coord.toRingHom) x ∈ T ↔ x ∈ D.chart.pair.plus) :
    (analyticPlus A.space).obj (op D.obj) →+* T :=
  let e := (sectionCoordinates D.chart).commRingCatIsoToRingEquiv.trans D.coord
  (u.comp e.toRingHom).restrict (D.chart.space.obj.plusSubring ⊤) T
    fun x hx => (h _).mpr ((chart_mem D.chart x).mpr hx)

private theorem embed_inj (h : ∀ x : D.chart.R, (u.comp D.coord.toRingHom) x ∈ T ↔ x ∈ D.chart.pair.plus)
    (hu : Function.Injective u) : Function.Injective (embedChart D T u h) := by
  intro x y hx
  let e := (sectionCoordinates D.chart).commRingCatIsoToRingEquiv.trans D.coord
  change (show D.chart.space.obj.plusSubring ⊤ from x) = (show D.chart.space.obj.plusSubring ⊤ from y)
  exact Subtype.ext (e.injective (hu (congrArg T.val hx)))

private theorem embed_range (h : ∀ x : D.chart.R, (u.comp D.coord.toRingHom) x ∈ T ↔ x ∈ D.chart.pair.plus)
    (x : T) : x ∈ (embedChart D T u h).range ↔ ∃ y, u y = x.val := by
  let e := (sectionCoordinates D.chart).commRingCatIsoToRingEquiv.trans D.coord
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e (show D.chart.space.obj.plusSubring ⊤ from z).val, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz : u (e z) ∈ T := hy.symm ▸ x.property
    exact ⟨(⟨z, (chart_mem D.chart z).mp ((h _).mp hz)⟩ : D.chart.space.obj.plusSubring ⊤), Subtype.ext hy⟩

private theorem section_arrow (r : K →+* L) (hr : r.comp i = j) :
    (analyticFunctions A.space).map (D.arrow E r hr).op ≫
        ((sectionCoordinates E.chart).hom ≫ E.coord.toCommRingCatIso.hom) =
      ((sectionCoordinates D.chart).hom ≫ D.coord.toCommRingCatIso.hom) ≫ CommRingCat.ofHom r := by
  change globalFunctions.map ((AnalyticEtale.toAdic _).map (D.arrow E r hr)).op ≫
      ((sectionCoordinates E.chart).hom ≫ E.coord.toCommRingCatIso.hom) =
    ((sectionCoordinates D.chart).hom ≫ D.coord.toCommRingCatIso.hom) ≫ _
  erw [FiniteModel.arrow_map, ← Category.assoc,
    sectionCoordinates_naturality (A := D.chart) (B := E.chart), Category.assoc]
  conv_rhs => rw [Category.assoc]
  apply congrArg ((sectionCoordinates D.chart).hom ≫ ·)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact D.pairMap_apply E r hr

private theorem embed_nat
    (h : ∀ x : D.chart.R, (u.comp D.coord.toRingHom) x ∈ T ↔ x ∈ D.chart.pair.plus)
    (k : ∀ x : E.chart.R, (v.comp E.coord.toRingHom) x ∈ T ↔ x ∈ E.chart.pair.plus)
    (r : K →+* L) (hr : r.comp i = j) (e : ∀ x, v (r x) = u x) (x : (analyticPlus A.space).obj (op D.obj)) :
    embedChart E T v k ((analyticPlus _).map (D.arrow E r hr).op x) =
      embedChart D T u h x := by
  let x : D.chart.space.obj.plusSubring ⊤ := x
  have he := ConcreteCategory.congr_hom (section_arrow D E r hr) x.val
  let w : (analyticFunctions A.space).obj (op E.obj) → R :=
    fun z => v (E.coord ((sectionCoordinates E.chart).hom z))
  have eq := congrArg w (adicPlus_val ((AnalyticEtale.toAdic _).map (D.arrow E r hr)) x)
  apply Subtype.ext
  exact eq.trans ((congrArg v he).trans (e (D.coord ((sectionCoordinates D.chart).hom x.val))))

/-- Integral global functions with values in a specified normalized subring. -/
def chartIntegralEquiv (N : Subring K)
    (h : ∀ x, D.coord x ∈ N ↔ x ∈ D.chart.pair.plus) :
    (analyticPlus A.space).obj (op D.obj) ≃+* N := by
  let e := (sectionCoordinates D.chart).commRingCatIsoToRingEquiv.trans D.coord
  let f : (analyticPlus A.space).obj (op D.obj) →+* N := e.toRingHom.restrict (D.chart.space.obj.plusSubring ⊤) N
    fun x hx => (h _).mpr ((chart_mem D.chart x).mpr hx)
  apply RingEquiv.ofBijective f
  constructor
  · intro x y hx
    change (show D.chart.space.obj.plusSubring ⊤ from x) = (show D.chart.space.obj.plusSubring ⊤ from y)
    exact Subtype.ext (e.injective (congrArg Subtype.val hx))
  · intro x
    obtain ⟨z,hz⟩ := e.surjective x.val
    have ht : e z ∈ N := hz.symm ▸ x.property
    exact ⟨(⟨z, (chart_mem D.chart z).mp ((h _).mp ht)⟩ : D.chart.space.obj.plusSubring ⊤), Subtype.ext hz⟩

private theorem sectionCoordinates_eq (A : TateChart.{0}) :
    sectionCoordinates A = chartFunctions A := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  let f := (ofPairIsoOfPresentation A.pair A.sheaf P h).hom.hom
  have heq : presentationLimitAppTop P A.pair.plus
      A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h f =
      (sectionCoordinates A).inv.hom := by
    rw [presentationLimitAppTop_eq_appTop_comp]
    rfl
  apply Iso.ext
  apply (cancel_epi (sectionCoordinates A).inv).mp
  rw [Iso.inv_hom_id]
  exact CommRingCat.hom_ext (RingHom.ext fun x => by
    have he := chartFunctions_presentationLimitAppTop A x
    rw [heq] at he
    exact he.symm)

/-- The underlying analytic function of an integral section uses the same
coordinates as the full ring of functions on the finite chart. -/
theorem chartIntegralEquiv_val (N : Subring K)
    (h : ∀ x, D.coord x ∈ N ↔ x ∈ D.chart.pair.plus)
    (x : (analyticPlus A.space).obj (op D.obj)) :
    (chartIntegralEquiv D N h x).val =
      D.functionsIso.hom (show D.chart.space.obj.plusSubring ⊤ from x).val := by
  change D.coord ((sectionCoordinates D.chart).hom
    (show D.chart.space.obj.plusSubring ⊤ from x).val) = _
  rw [sectionCoordinates_eq]
  rfl

/-- On a finite model the integral coordinates of a base section
are computed by the given finite map of affinoid rings. -/
theorem chartIntegralEquiv_base (N : Subring K)
    (h : ∀ x, D.coord x ∈ N ↔ x ∈ D.chart.pair.plus) (y : A.space.obj.plusSubring ⊤) :
    (chartIntegralEquiv D N h (adicPlus.map D.π.op y)).val =
      i ((chartFunctions A).hom y.val) := by
  change D.coord ((sectionCoordinates D.chart).hom
    (show D.chart.space.obj.plusSubring ⊤ from adicPlus.map D.π.op y).val) = _
  have e := ConcreteCategory.congr_hom (chartFunctions_naturality (A := A) (B := D.chart) D.map) y.val
  rw [sectionCoordinates_eq, adicPlus_val]
  exact (congrArg D.coord e).trans (D.over _)

/-- The integral chart equivalences commute with homomorphisms of models. -/
theorem chartIntegralEquiv_nat (N : Subring K) (M : Subring L)
    (h : ∀ x, D.coord x ∈ N ↔ x ∈ D.chart.pair.plus)
    (k : ∀ x, E.coord x ∈ M ↔ x ∈ E.chart.pair.plus)
    (r : K →+* L) (hr : r.comp i = j) (x : (analyticPlus A.space).obj (op D.obj)) :
    (chartIntegralEquiv E M k ((analyticPlus _).map (D.arrow E r hr).op x)).val =
      r (chartIntegralEquiv D N h x).val := by
  let x : D.chart.space.obj.plusSubring ⊤ := x
  have he := ConcreteCategory.congr_hom (section_arrow D E r hr) x.val
  let w : (analyticFunctions A.space).obj (op E.obj) → L :=
    fun z => E.coord ((sectionCoordinates E.chart).hom z)
  exact (congrArg w (adicPlus_val ((AnalyticEtale.toAdic _).map (D.arrow E r hr)) x)).trans he

end Chart
section

variable {R : Type} [CommRing R] (D : ℕ ⥤ CommRingCat.{0})
    (u : ∀ n, D.obj n →+* R) (L : ℕ → Subring R)

private def isoRange (hi : ∀ n, Function.Injective (u n))
    (hr : ∀ n x, x ∈ (u n).range ↔ x ∈ L n) (n : ℕ) :
    D.obj n ≃+* ↥(L n) := by
  let v := (u n).codRestrict (L n) fun x => (hr n _).mp ⟨x,rfl⟩
  refine RingEquiv.ofBijective v ⟨fun x y h => hi n (congrArg Subtype.val h), ?_⟩
  intro x
  obtain ⟨t,ht⟩ := (hr n x.val).mpr x.property
  exact ⟨t, Subtype.ext ht⟩

private def isoDiagram (h : Monotone L) (hi : ∀ n, Function.Injective (u n))
    (hr : ∀ n x, x ∈ (u n).range ↔ x ∈ L n)
    (hn : ∀ {m n} (f : m ⟶ n) x, u n (D.map f x) = u m x) :
    D ≅ subringSequence L h :=
  NatIso.ofComponents (fun n => (isoRange D u L hi hr n).toCommRingCatIso)
    (fun {_ _} f => CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (hn f x)))

end

section
variable {Z R : Type} [CommRing Z] [CommRing R] [Algebra Z R] (P : Subalgebra Z R)
    {K : ℕ → Type} [∀ n, CommRing (K n)] (u : ∀ n, K n →+* R)
    {T : TateChart.{0}} (i : ∀ n, T.R →+* K n) (D : ∀ n, FiniteModel T (i n))
    (t : ∀ m n, m ≤ n → K m →+* K n)

private def chartSequence
    (h : ∀ {m n} (e : m ≤ n), (t m n e).comp (i m) = i n)
    (hi : ∀ n, t n n le_rfl = RingHom.id _)
    (hc : ∀ {m n l} (e : m ≤ n) (a : n ≤ l), t m l (e.trans a) = (t n l a).comp (t m n e)) :
    ℕᵒᵖ ⥤ AnalyticEtale T.space where
  obj n := (D n.unop).obj
  map {n m} f := (D m.unop).arrow (D n.unop) (t _ _ (leOfHom f.unop)) (h _)
  map_id n := realize_id (D n.unop) _ (h _) (hi _)
  map_comp {n m l} f g := realize_comp (D l.unop) (D m.unop) (D n.unop)
    (t _ _ (leOfHom g.unop)) (t _ _ (leOfHom f.unop)) _
    (h _) (h _) (h _) (hc _ _)

private def plusSequenceIso
    (h : ∀ {m n} (e : m ≤ n), (t m n e).comp (i m) = i n)
    (hi : ∀ n, t n n le_rfl = RingHom.id _)
    (hc : ∀ {m n l} (e : m ≤ n) (a : n ≤ l), t m l (e.trans a) = (t n l a).comp (t m n e))
    (ht : ∀ n (x : (D n).chart.R),
      ((u n).comp (D n).coord.toRingHom) x ∈ P ↔ x ∈ (D n).chart.pair.plus)
    (hu : ∀ n, Function.Injective (u n))
    (hn : ∀ {m n} (e : m ≤ n) x, u n (t m n e x) = u m x)
    (hm : Monotone (fun n => (u n).range.comap P.val.toRingHom)) :
    (chartSequence i D t h hi hc).rightOp ⋙ analyticPlus T.space ≅ subringSequence _ hm :=
  let F := (chartSequence i D t h hi hc).rightOp ⋙ analyticPlus T.space
  let a : ∀ n, F.obj n →+* P := fun n => embedChart (D n) P (u n) (ht n)
  isoDiagram F a _ hm
    (fun n => embed_inj (D n) P (u n) (ht n) (hu n))
    (fun n => embed_range (D n) P (u n) (ht n))
    (fun {m n} f => embed_nat (D m) (D n) P (u m) (u n)
      (ht m) (ht n) (t m n (leOfHom f)) (h _) (hn (leOfHom f)))

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local notation "J" => Functor.rightOp V ⋙ analyticPlus X

/-- The normalized rings of the finite analytic charts, compatibly in the level. -/
def periodIntegralCharts : (J) ≅ normalizedDiagram c b U :=
  plusSequenceIso P («K» := fun n => K n) (intoK c b U) (T := affineChart c E)
    (periodMap c F s) (periodModel c F s) (transitionK c b U)
    (fun {_ _} => periodMap_transition c F s)
    (fun _ => RingHom.ext fun x => (directed c b U).map_self x)
    (fun {_ _ _} e a => RingHom.ext fun x => ((directed c b U).map_map e a x).symm)
    (periodInclusion_mem c F s) (ProEtale.intoK_injective c b U)
    (fun {_ _} => intoK_transition c b U) (normalizedStage_mono c b U)

end Masullo.Foundations.PrismaticSite.AOmega
