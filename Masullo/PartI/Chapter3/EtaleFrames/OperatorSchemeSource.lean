module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeIncidence
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeKummer
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRestriction

/-!
# The q-crystalline augmentation to the whole system of Kummer rows

Paper: Complete I.3.5.3.2, pp. 103–104. Augment on the category of
ordered tuples over all intersections. A change of the outer index and
a refinement of every principal cover give a single commuting square.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory DerivedCategory PointwiseEta
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {I J : Type} [SmallCategory I] [SmallCategory J]

section

variable {K : Type} [SmallCategory K]
  {V : Type 2} [Category.{1} V] [Abelian V]

local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" t:max u:max => Functor.mapDerivedCategoryCompIso (W t) (W u)

/-- Composing strict arrows with the canonical inverse comparison. -/
theorem strictAlong (k : J ⥤ I) (l : K ⥤ J)
    {A : I ⥤ CochainComplex V ℤ} {B : J ⥤ CochainComplex V ℤ}
    {C : K ⥤ CochainComplex V ℤ} (f : k ⋙ A ⟶ B) (g : l ⋙ B ⟶ C) :
    (cmp k l).inv.app (Q.obj (collectQ.obj A)) ≫
        (D l).map (strictArrow k f) ≫ strictArrow l g =
      strictArrow (l ⋙ k) (T := A) (Functor.whiskerLeft l f ≫ g) := by
  rw [strictArrow_comp, Iso.inv_hom_id_app_assoc]

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "F" => qLowerComplex (QBase.period c)
local notation "Qb" => Atlas.underlying ⋙ qLowerComplex (QBase.period c)
local notation "KF" => AtlasOpens.kummerOnFactors c
local notation "QF" => Factor.rings ⋙ qLowerComplex (QBase.period c)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" t:max u:max => Functor.mapDerivedCategoryCompIso (W t) (W u)
local notation "L" T:max => Q.obj (collectQ.obj T)
local notation "base" s:max => Q.obj (collectQ.obj (s ⋙ Qb))
local notation "rows" s:max => Q.obj (collectQ.obj (incidence s ⋙ KF))

/-- Restrict q-cochains along all the principal localization maps. -/
@[expose] def qToPieces (s : I ⥤ Atlas) :
    (D (outer s)).obj (base s) ⟶ L (incidence s ⋙ QF) :=
  strictArrow (outer s) (T := s ⋙ Qb) (Functor.whiskerRight (tupleBase s) (F))

/-- The augmentation to the strict divided cochains on the incidence category. -/
@[expose] def qToRows (s : I ⥤ Atlas) :
    (D (outer s)).obj (base s) ⟶ rows s :=
  qToPieces c s ≫ (qKummer c (incidence s)).hom

variable {s : I ⥤ Atlas} {t : J ⥤ Atlas} (k : J ⥤ I) (a : k ⋙ s ⟶ t)
local notation "l" => reselect k a
local notation "m" => moveFactors k a

theorem qToPieces_change :
    (cmp k (outer t)).inv.app (base s) ≫
        (D (outer t)).map (DiagramRoof.change k a (Qb)) ≫ qToPieces c t =
      (cmp (outer s) l).inv.app (base s) ≫
        (D l).map (qToPieces c s) ≫ DiagramRoof.change l m (QF) := by
  unfold DiagramRoof.change qToPieces
  erw [strictAlong, strictAlong]
  have h :
      Functor.whiskerLeft (outer t) (Functor.whiskerRight a (Qb)) ≫
          Functor.whiskerRight (tupleBase t) (F) =
        Functor.whiskerLeft (reselect k a) (Functor.whiskerRight (tupleBase s) (F)) ≫
          Functor.whiskerRight (moveFactors k a) (QF) := by
    have e := congrArg (fun g => Functor.whiskerRight g (F)) (move_augment k a)
    erw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at e
    exact e.symm
  exact congrArg (strictArrow (outer t ⋙ k) (T := s ⋙ Qb) (X := incidence t ⋙ QF)) h

/-- Paper: Complete I.3.5.3.2, p. 104. The square for the entire outer
diagram, before taking any derived limits of the incidence diagram. -/
theorem qToRows_change :
    (cmp k (outer t)).inv.app (base s) ≫
        (D (outer t)).map (DiagramRoof.change k a (Qb)) ≫ qToRows c t =
      (cmp (outer s) l).inv.app (base s) ≫
        (D l).map (qToRows c s) ≫ DiagramRoof.change l m (KF) := by
  unfold qToRows
  erw [← Category.assoc ((D (outer t)).map _), ← Category.assoc, qToPieces_change,
    Category.assoc, Category.assoc, qKummer_change,
    Functor.map_comp (D l) (qToPieces c s) (qKummer c (incidence s)).hom, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
