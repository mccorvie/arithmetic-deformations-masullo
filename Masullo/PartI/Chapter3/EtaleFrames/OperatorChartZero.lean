module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Terminal
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittCech
import Masullo.PartI.Chapter3.EtaleFrames.OperatorChartNerve

/-!
# Witt complexes on empty marked intersections

Paper: Complete I.3.5.3.1, pp. 102–103. On an empty localized generic fibre
the empty family covers every pro-étale object. Thus the actual Witt sections
vanish in every degree, including degree zero. The comparison uses a marked
functor with these Witt values. Its geometric map formula suffices to identify
all the restriction maps of the ordinary diagram, including those landing
on empty intersections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory CategoryTheory.Limits AnalyticSite ProEtale
open GlobalComparison
open Masullo.Complete.EInfinity.OperatorEmpty.Boundary
open scoped Simplicial Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory}

local notation "Model" E:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

section Empty

private theorem empty_cover {A : TauCeti.AdicSpace.{0}} (ha : A.IsLocallyNoetherianAnalytic)
    (h : IsEmpty A.obj) (U : AnalyticProEtale A ha) :
    (⊥ : Sieve U) ∈ ProEtale.analyticTopology A ha U := by
  let := AnalyticEtale.finiteLimits ha
  let S := ProEtale.analyticData A ha
  let T := (ν_X A ha).obj (AnalyticEtale.base ha)
  let t : IsTerminal T := (AnalyticEtale.baseIsTerminal ha).isTerminalObj (ν_X A ha)
  have hc : (⊥ : Presieve T) ∈ families (arrows S) (proPoints S) T :=
    (mem_families _ _).mpr ⟨fun _ _ hf => False.elim hf, fun x =>
      (h.false ((νPoints S).hom.app (AnalyticEtale.base ha) x)).elim⟩
  have ht : (⊥ : Sieve T) ∈ ProEtale.analyticTopology A ha T := by
    refine GrothendieckTopology.superset_covering _ ?_ (covers _ hc)
    rintro _ _ ⟨_, _, _, hf, _⟩
    exact False.elim hf
  have hu := GrothendieckTopology.pullback_stable _ (t.from U) ht
  rwa [Sieve.pullback_bot] at hu

end Empty

namespace Piece

variable (X : Piece R)

/-- The formal open of a piece with zero completed model is empty. -/
theorem principalFormalOpen_empty (h : Subsingleton (Model X.ring)) :
    (X.principalFormalOpen c).down = ⊥ := by
  rw [X.principalFormalOpen_eq c]
  exact (X.formalOpen_eq_bot_iff c).mpr (not_nontrivial_iff_subsingleton.mpr h)

/-- The Witt sections of each power vanish for every choice of enlarged markings. -/
theorem wittCech_isZero_X (s : Set.Ici (X.frame.completedUnits (.period c)))
    (h : Subsingleton (Model X.ring)) (n : ℕ) :
    IsZero ((PeriodCech.wittCech c (E := X.ring) X.frame s).X n) := by
  let ha := affineGeneric_isLocallyNoetherianAnalytic c X.ring
  let M := analyticPeriodModule c (affineGenericScalars c X.ring) ha
  let U := (TiltedCech.periodDiagram c (E := X.ring) X.frame s).obj ⦋n⦌
  have hu := empty_cover ha (X.analytic_isEmpty c (X.principalFormalOpen_empty c h)) U.unop
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  exact M.property.hom_ext ⟨⊥, hu⟩ _ _ fun a => False.elim a.hf

/-- On a piece with zero completed model the entire underived Witt complex is zero. -/
theorem wittCech_isZero (s : Set.Ici (X.frame.completedUnits (.period c)))
    (h : Subsingleton (Model X.ring)) :
    IsZero (PeriodCech.wittCech c (E := X.ring) X.frame s) := by
  refine (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact (X.wittCech_isZero_X c s h n).eq_of_tgt _ _

/-- The underlying Witt sections on the analytic nerve form a singleton in each degree. -/
theorem wittSections_subsingleton (s : Set.Ici (X.frame.completedUnits (.period c)))
    (h : Subsingleton (Model X.ring)) (n : ℕ) :
    Subsingleton ((analyticWitt (affineGeneric_isLocallyNoetherianAnalytic c X.ring) p.val).obj.obj
      ((TiltedCech.periodDiagram c (E := X.ring) X.frame s).obj ⦋n⦌)) :=
  ModuleCat.isZero_iff_subsingleton.mp (X.wittCech_isZero_X c s h n)

end Piece

/-- Actual change of the local Witt complexes along a restriction of framed pieces,
using only the completed images of the integral units. -/
@[expose] def Piece.Over.wittMap {S : smoothZ.FullSubcategory} {f : R ⟶ S}
    {X : Piece R} {Y : Piece S} (u : Piece.Over f X Y) :
    PeriodCech.wittCech c (E := X.ring) X.frame ⊥ ⟶
      PeriodCech.wittCech c (E := Y.ring) Y.frame ⊥ :=
  wittCechChange c u.map X.frame Y.frame ⊥ ⊥
    (FramedDiagram.carries c u.map X.frame Y.frame u.images)

namespace Tuple.Factor

local notation "WittComplex" => CochainComplex (ModuleCat (ULift (Ainf c) : Type 1) : Type 2) ℕ

/-- The actual local Witt complex of a labelled intersection, with the bottom marking. -/
@[expose] def localWitt (X : Factor) : WittComplex :=
  PeriodCech.wittCech c (E := rings.obj X) (frames X) ⊥

/-- Restriction along the selected map of pieces retains the integral unit images. -/
@[expose] def localWittMap {X Y : Factor} (f : X ⟶ Y) : localWitt c X ⟶ localWitt c Y :=
  (selected f).wittMap c

/-- Even when the intersection is empty, its actual Witt complex is defined and vanishes. -/
theorem localWitt_isZero (X : Factor) (h : ¬Nontrivial (Model (rings.obj X))) :
    IsZero (localWitt c X) :=
  (openPiece X.label).wittCech_isZero c ⊥ (not_nontrivial_iff_subsingleton.mp h)

open FramedDiagram

local notation "Live" X:max => Nontrivial (Model (Functor.obj rings X))
local notation "mark" X:max h:max => live c rings frames X h

variable (D : Marked c ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (Ainf c))) ℕ)

local notation "CW" A:max => PeriodCech.wittCech c (E := Marked.base A)
  (Marked.frame A) (Marked.units A)

/-- Padding takes the zero value on every intersection with empty completion. -/
theorem paddedWitt_isZero (X : Factor) (h : ¬ Live X) :
    IsZero ((padded D).obj ((charts c).obj X)) := by
  rw [eval_empty c X h]
  exact padded_zero D

/-- On live charts the comparison only transports along the object identifications.
On empty charts it is the unique comparison between zero objects. -/
@[expose] def localWittIso (e : ∀ A, CW A = D.obj A) (X : Factor) :
    localWitt c X ≅ (padded D).obj ((charts c).obj X) :=
  if h : Live X then
    eqToIso (e (mark X h)) ≪≫ (padded D).mapIso (eqToIso (eval_live c X h).symm)
  else (localWitt_isZero c X h).iso (paddedWitt_isZero c D X h)

/-- The ordinary diagram on the original local complexes. We transport the maps of
`D` and identify them with the geometric restriction maps in `ordinaryWitt_map`. -/
@[expose] def ordinaryWitt (e : ∀ A, CW A = D.obj A) : Factor ⥤ WittComplex :=
  (charts c ⋙ padded D).copyObj (localWitt c) fun X => (localWittIso c D e X).symm

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Replacing each empty
intersection by the zero complex preserves the diagram up to natural isomorphism. -/
@[expose] def ordinaryWittIso (e : ∀ A, CW A = D.obj A) : ordinaryWitt c D e ≅ charts c ⋙ padded D :=
  ((charts c ⋙ padded D).isoCopyObj (localWitt c) fun X => (localWittIso c D e X).symm).symm

/-- The component at a live factor is the identity after transporting the labels. -/
theorem ordinaryWittIso_live (e : ∀ A, CW A = D.obj A) (X : Factor) (h : Live X) :
    (ordinaryWittIso c D e).hom.app X =
      eqToHom (e (mark X h)) ≫ (padded D).map (eqToHom (eval_live c X h).symm) := by
  change (localWittIso c D e X).hom = _
  rw [localWittIso, dite_eq_left h]
  rfl

/-- The component over the added terminal chart is zero. -/
theorem ordinaryWittIso_empty (e : ∀ A, CW A = D.obj A) (X : Factor) (h : ¬ Live X) :
    (ordinaryWittIso c D e).hom.app X = 0 :=
  (paddedWitt_isZero c D X h).eq_zero_of_tgt _

section Transport

private theorem map_square {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {X Y A B : C} (i : X = A) (j : Y = B) (f : X ⟶ Y) (g : A ⟶ B)
    (hf : f = eqToHom i ≫ g ≫ eqToHom j.symm)
    {V W : E} (a : V ⟶ F.obj A) (b : W ⟶ F.obj B) (u : V ⟶ W)
    (hu : u ≫ b = a ≫ F.map g) :
    (a ≫ F.map (eqToHom i.symm)) ≫ F.map f = u ≫ b ≫ F.map (eqToHom j.symm) := by
  subst A B
  simpa only [hf, eqToHom_refl, Category.id_comp, Category.comp_id, F.map_id] using hu.symm

end Transport

/-- On every arrow the ordinary map is the actual geometric change of Witt sections,
provided the marked diagram uses these maps on live charts. -/
theorem ordinaryWitt_map (e : ∀ A, CW A = D.obj A)
    (maps : ∀ {A B : Marked c} (f : A ⟶ B),
      wittCechChange c f.ring A.frame B.frame A.units B.units f.completed ≫ eqToHom (e B) =
        eqToHom (e A) ≫ D.map f)
    {X Y : Factor} (f : X ⟶ Y) :
    (ordinaryWitt c D e).map f = localWittMap c f := by
  by_cases hy : Live Y
  · have hx := SmallCharts.pull c rings f hy
    refine (cancel_mono ((ordinaryWittIso c D e).hom.app Y)).mp ?_
    erw [(ordinaryWittIso c D e).hom.naturality, ordinaryWittIso_live c D e X hx,
      ordinaryWittIso_live c D e Y hy]
    exact map_square (padded D) (eval_live c X hx) (eval_live c Y hy)
      ((charts c).map f) (WithTerminal.incl.map (FramedDiagram.arrow c rings frames images f hx hy))
      (collapseMap_of c rings frames images f hx hy)
      (eqToHom (e (mark X hx))) (eqToHom (e (mark Y hy))) (localWittMap c f)
      (maps (FramedDiagram.arrow c rings frames images f hx hy))
  · exact (localWitt_isZero c Y hy).eq_of_tgt _ _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Comparison for independently assembled
functors with the prescribed objects and geometric maps. No compatibility data
between the two diagrams is required. -/
@[expose] def wittIsoOfFunctors (e : ∀ A, CW A = D.obj A)
    (maps : ∀ {A B : Marked c} (f : A ⟶ B),
      wittCechChange c f.ring A.frame B.frame A.units B.units f.completed ≫ eqToHom (e B) =
        eqToHom (e A) ≫ D.map f)
    (V : Factor ⥤ WittComplex) (v : ∀ X, V.obj X = localWitt c X)
    (vm : ∀ {X Y : Factor} (f : X ⟶ Y),
      V.map f ≫ eqToHom (v Y) = eqToHom (v X) ≫ localWittMap c f) :
    V ≅ charts c ⋙ padded D :=
  let t : V ≅ ordinaryWitt c D e := NatIso.ofComponents (fun X => eqToIso (v X)) (by
    intro X Y f
    erw [ordinaryWitt_map c D e maps f]
    exact vm f)
  t ≪≫ ordinaryWittIso c D e

end Tuple.Factor

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
