module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower

/-!
# The comparison on Čech vertices and thickenings

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, pp. 118–119.
In homogeneous coordinates the comparison in degree m takes m+1 elements
of Δ and is equivariant for simultaneous left translation. All order maps
act by reindexing the vertices, including the zeroth face.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s t : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "B" => QBase.period c
local notation "b" => coeff c F
local notation "U" x:max => periodUnits c F x
local notation "T" x:max => Completed c b (U x)
local notation "G" x:max => KummerTorus.gamma q (Finset.card (Subtype.val x)) O

section Universal

variable {A : QBase p} (V : LaurentQPresentation A R) (m : SimplexCategory)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints A) (op R))

/-- The lifting problem on Laurent coordinates. Inverse variables are
determined by the unit condition, in each block separately. -/
structure LaurentLifts (Y : Tests) where
  x : Fin (m.len + 1) → Fin V.n → Y.obj.U.right.obj.carrier
  unit : ∀ i j, IsUnit (x i j)
  delta : ∀ i j, DeltaRing.delta p.val (x i j) = 0
  reduce : ∀ i j, Ideal.Quotient.mk Y.obj.J (x i j) =
    qPointHom A (R := R) (E := Y.obj) Y.val (V.unit j).val

/-- Restriction to the polynomial presentation in the refinement. -/
@[expose] def LaurentLifts.forget {Y : Tests} (y : LaurentLifts V m Y) :
    QLifts A R V.ordinary m Y where
  x i j := y.x i (V.index j)
  delta i j := y.delta i (V.index j)
  reduce i j := (y.reduce i (V.index j)).trans
    (congrArg (qPointHom A (R := R) (E := Y.obj) Y.val) (V.refine_coord j))

/-- The representing property for the full Laurent problem. Existence
for arbitrary completed coordinates is separate from the ordinary
small envelopes used below. -/
structure LaurentEnvelope where
  test : Tests
  residue : Function.Bijective (qPointHom A (R := R) (E := test.obj) test.val)
  lift : LaurentLifts V m test
  universal : ∀ (Y : Tests) (y : LaurentLifts V m Y),
    ∃! f : test ⟶ Y, ∀ i j, f.hom.map.right.hom.toRingHom (lift.x i j) = y.x i j

variable {V m} (D : LaurentEnvelope V m) {Y : ((qPoints A).obj (op R)).Elements} (y : LaurentLifts V m Y)

/-- The unique pointed q-PD morphism extending a system of Laurent lifts. -/
def LaurentEnvelope.extend : D.test ⟶ Y := (D.universal Y y).choose

theorem LaurentEnvelope.extend_apply (i j) :
    (D.extend y).hom.map.right.hom.toRingHom (D.lift.x i j) = y.x i j :=
  (D.universal Y y).choose_spec.1 i j

/-- The ordinary comparison factors through every representing Laurent
envelope by a canonical morphism induced by the integral slots. -/
theorem LaurentEnvelope.refinement (D₀ : SmallEnvelope A R V.ordinary m) :
    muZero D₀ (D.lift.forget V m) ≫ D.extend y = muZero D₀ (y.forget V m) :=
  muZero_natural D₀ _ _ _ fun i j => D.extend_apply y i (V.index j)

end Universal

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]

local notation "E" x:max => normalizedPoint c F x
local notation "P" => framePolynomial (QBase.period c) F
local notation "L" x:max => completedPresentation (QBase.period c) F x
local notation "X" x:max => normalizedTeich c (coeff c F) (periodUnits c F x)
local notation "σ" x:max => AOmega.wittAction c (coeff c F) (periodUnits c F x)
local notation "ι" x:max => integralSlot (QBase.period c) F x

variable {m n : SimplexCategory}

theorem translated_reduce (g : G s) (j : Fin s.val.card) :
    WittVector.fontaineTheta (T s) q ((σ s) g ((X s) j)) =
      modelToTower c F s (s.val.equivFin.symm j).val.val := by
  rw [wittAction_period, periodMap_theta, normalizedTeich_theta]
  exact modelToTower_fixed c F s g _

theorem translated_delta (g : G s) (j : Fin s.val.card) :
    DeltaRing.delta q ((σ s) g ((X s) j)) = 0 :=
  ((isDeltaMap_wittVector ((σ s) g)).map_delta _).symm.trans
    ((congrArg ((σ s) g) (normalizedTeich_delta c b (U s) j)).trans (map_zero _))

/-- Teichmüller lifts of all the completed units, translated independently
at each vertex by an element of the Kummer group. -/
@[expose] def laurentLifts (g : Fin (m.len+1) → G s) : LaurentLifts (L s) m (E s) where
  x i j := (σ s) (g i) ((X s) j)
  unit i j := (normalizedTeich_unit c b (U s) j).map ((σ s) (g i))
  delta i j := translated_delta c F s (g i) j
  reduce i j := (normalizedPoint_reduce c F s _ _).mpr (translated_reduce c F s (g i) j)

/-- Paper: BS Theorem 17.2, p. 119. The map from the Laurent envelope,
whenever supplied, to the actual Witt test of the enlarged tower. -/
def laurentMu (D : LaurentEnvelope (L s) m) (g : Fin (m.len+1) → G s) : D.test ⟶ E s :=
  D.extend (laurentLifts c F s (m := m) g)

theorem laurentMu_X (D : LaurentEnvelope (L s) m) (g : Fin (m.len+1) → G s) (i j) :
    (laurentMu c F s D g).hom.map.right.hom.toRingHom (D.lift.x i j) = (σ s) (g i) ((X s) j) :=
  D.extend_apply (laurentLifts c F s (m := m) g) i j

/-- The comparison on the ordinary small envelope can be constructed
directly, with no representability input for Laurent lifts. -/
@[expose] def smallWitt (D : SmallEnvelope B R P m) (g : Fin (m.len+1) → G s) :
    D.test ⟶ E s :=
  muZero D ((laurentLifts c F s (m := m) g).forget (L s) m)

theorem smallWitt_X (D : SmallEnvelope B R P m) (g : Fin (m.len+1) → G s) (i j) :
    (smallWitt c F s D g).hom.map.right.hom.toRingHom (D.lift.x i j) =
      (σ s) (g i) ((X s) ((ι s) j)) :=
  muZero_apply D ((laurentLifts c F s (m := m) g).forget (L s) m) i j

theorem smallWitt_identity (D : SmallEnvelope B R P m) (i j) :
    (smallWitt c F s D (fun _ => 1)).hom.map.right.hom.toRingHom (D.lift.x i j) =
      (X s) ((ι s) j) := by
  rw [smallWitt_X, wittAction_one]
  rfl

/-- Agreement with the full Laurent construction on the common presentation. -/
theorem smallWitt_refinement (D : SmallEnvelope B R P m) (Y : LaurentEnvelope (L s) m)
    (g : Fin (m.len+1) → G s) :
    muZero D (Y.lift.forget (L s) m) ≫ laurentMu c F s Y g = smallWitt c F s D g :=
  Y.refinement (laurentLifts c F s (m := m) g) D

/-- The homogeneous cochain condition on the entire envelope. -/
theorem smallWitt_translate (D : SmallEnvelope B R P m) (g : Fin (m.len+1) → G s) (u : G s) :
    smallWitt c F s D g ≫ normalizedAction c F s u =
      smallWitt c F s D (fun i => u * g i) := by
  apply muZero_natural
  intro i j
  exact (normalizedAction_apply c F s u ((σ s) (g i) ((X s) ((ι s) j)))).trans
    (DFunLike.congr_fun (wittAction_mul c b (U s) u (g i)).symm _)

/-- All faces and degeneracies of the small nerve act by precomposition
on homogeneous Čech vertices. -/
theorem smallWitt_simplex [d : SmallEnvelopes B R P] (f : m ⟶ n) (g : Fin (n.len+1) → G s) :
    SmallEnvelopes.operator B R P f ≫ smallWitt c F s (d.env n) g =
      smallWitt c F s (d.env m) (g ∘ f.toOrderHom) := by
  apply muZero_unique
  intro i j
  let v := (smallWitt c F s (d.env n) g).hom.map.right.hom
  exact (Prism.Hom.comp_apply v (SmallEnvelopes.operator B R P f).hom.map.right.hom _).trans
    ((congrArg v.toRingHom (SmallEnvelopes.operator_apply B R P f i j)).trans
      (smallWitt_X c F s (d.env n) g (f.toOrderHom i) j))

local notation "jₛₜ(" h ")" => slots (s := s.val) (t := t.val) h

/-- Compatibility on every completed coordinate, including those
outside the polynomial presentation. -/
theorem normalizedMap_translate (h : s ≤ t) (g : G t) (i : Fin s.val.card) :
    (normalizedMap c F s t h).hom.map.right.hom.toRingHom
        ((σ s) (project c jₛₜ(h) g) ((X s) i)) = (σ t) g ((X t) ((jₛₜ(h)) i)) := by
  refine (normalizedMap_apply c F s t h _).trans ?_
  rw [wittAction_period, wittAction_period]
  let f := (normalizedChange c F s t h).completed
  have he : f.comp (completedAction c b (U s) (project c jₛₜ(h) g)).toAlgHom.toRingHom =
      (completedAction c b (U t) g).toAlgHom.toRingHom.comp f :=
    RingHom.ext fun x => (completedAction_reindex c b (U s) (U t) _
      (periodUnits_slots c F s t h) g x).symm
  have e := congrArg (periodMap q) he
  rw [periodMap_comp, periodMap_comp] at e
  exact (DFunLike.congr_fun e ((X s) i)).trans
    (congrArg (periodMap q (completedAction c b (U t) g).toAlgHom.toRingHom)
      (normalizedTeich_reindex c b (U s) (U t) _ (periodUnits_slots c F s t h) i))

/-- The enlargement square commutes as a square of pointed q-PD morphisms. -/
theorem smallWitt_enlarge (h : s ≤ t) (D : SmallEnvelope B R P m) (g : Fin (m.len+1) → G t) :
    smallWitt c F s D (fun i => project c jₛₜ(h) (g i)) ≫ normalizedMap c F s t h =
      smallWitt c F t D g := by
  apply muZero_natural
  intro i j
  have e := normalizedMap_translate c F s t h (g i) ((ι s) j)
  exact e.trans (congrArg (fun z => (σ t) (g i) ((X t) z)) (integralSlot_mono B F s t h j))

/-- Reindex full Laurent lifts simultaneously in the simplex and the list. -/
@[expose] def restrictLaurent (h : s ≤ t) (f : m ⟶ n)
    {Y : ((qPoints B).obj (op R)).Elements} (y : LaurentLifts (L t) n Y) :
    LaurentLifts (L s) m Y where
  x i j := y.x (f.toOrderHom i) (jₛₜ(h) j)
  unit i j := y.unit (f.toOrderHom i) (jₛₜ(h) j)
  delta i j := y.delta (f.toOrderHom i) (jₛₜ(h) j)
  reduce i j := (y.reduce (f.toOrderHom i) (jₛₜ(h) j)).trans
    (congrArg (qPointHom B (R := R) («E» := Y.obj) Y.val)
      (congrArg Units.val (slots_val (s := s.val) (t := t.val) h j)))

/-- The operator between full Laurent envelopes for an inclusion of
unit lists and an arbitrary simplex operator, when both are represented. -/
def laurentOperator (h : s ≤ t) (f : m ⟶ n)
    (Y : LaurentEnvelope (L s) m) (Z : LaurentEnvelope (L t) n) : Y.test ⟶ Z.test :=
  Y.extend (restrictLaurent c F s t h f Z.lift)

/-- Naturality of the full Laurent calculation, including all the roots
outside the integral polynomial refinement. -/
theorem laurentMu_natural (h : s ≤ t) (f : m ⟶ n)
    (Y : LaurentEnvelope (L s) m) (Z : LaurentEnvelope (L t) n) (g : Fin (n.len+1) → G t) :
    laurentOperator c F s t h f Y Z ≫ laurentMu c F t Z g =
      laurentMu c F s Y (fun i => project c jₛₜ(h) (g (f.toOrderHom i))) ≫
        normalizedMap c F s t h := by
  let z := restrictLaurent c F s t h f (laurentLifts c F t (m := n) g)
  apply (Y.universal _ z).unique
  · intro i j
    let v := (laurentMu c F t Z g).hom.map.right.hom
    let u := (laurentOperator c F s t h f Y Z).hom.map.right.hom
    refine (Prism.Hom.comp_apply v u _).trans ?_
    exact (congrArg v.toRingHom (Y.extend_apply (restrictLaurent c F s t h f Z.lift) i j)).trans
      (laurentMu_X c F t Z g (f.toOrderHom i) (jₛₜ(h) j))
  · intro i j
    let v := (normalizedMap c F s t h).hom.map.right.hom
    let g' := fun i => project c jₛₜ(h) (g (f.toOrderHom i))
    refine (Prism.Hom.comp_apply v (laurentMu c F s Y g').hom.map.right.hom _).trans ?_
    exact (congrArg v.toRingHom (laurentMu_X c F s Y g' i j)).trans
      (normalizedMap_translate c F s t h (g (f.toOrderHom i)) j)

end Masullo.Foundations.PrismaticSite.AOmega
