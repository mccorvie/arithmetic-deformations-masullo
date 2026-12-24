module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoidProof

/-!
# The enlarged tower as a pointed test

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, pp. 118–119.
We use the integral closure and the proved perfectoidness result. The Witt
vectors in Mathlib use the nonzero special fibre convention.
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
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) R)
local notation "b" => coeff c F
local notation "U" x:max => periodUnits c F x
local notation "T" x:max => Completed c b (U x)
local notation "W" x:max => WittVector q (PreTilt (T x) q)
local notation "G" x:max => KummerTorus.gamma q (Finset.card (Subtype.val x)) O

section Roots

variable {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
  (a : 𝒪[c.C] →+* A) {d e : ℕ} (V : Fin d → Aˣ)

local notation "D" => Completed c a V

/-- The normalized tower's actual coordinates at finite levels. -/
@[expose] def normalizedRoot (j : Fin d) (n : ℕ) : D :=
  toCompleted c a V n (unitRoot c a V n j)

theorem normalizedRoot_pow (j : Fin d) (n : ℕ) :
    normalizedRoot c a V j (n+1) ^ q = normalizedRoot c a V j n := by
  rw [normalizedRoot, ← map_pow, ← advance_root, toCompleted_advance, normalizedRoot]

theorem normalizedRoot_zero (j : Fin d) :
    normalizedRoot c a V j 0 = toCompleted c a V 0 (base c a V 0 (V j).val) := by
  have h := unitRoot_pow c a V 0 j
  rw [pow_zero, pow_one] at h
  rw [normalizedRoot, h]

variable [Fact ¬IsUnit (p.val : Completed c a V)]

/-- Paper: BS Theorem 17.2, p. 119. The Teichmüller coordinate defined
directly on the compatible roots of the normalized tower. -/
@[expose] def normalizedTeich (j : Fin d) : WittVector q (PreTilt D q) :=
  WittVector.teichmuller q (PreTilt.ofRoots (normalizedRoot c a V j) (normalizedRoot_pow c a V j))

theorem normalizedTeich_delta (j : Fin d) :
    DeltaRing.delta q (normalizedTeich c a V j) = 0 := by
  apply (WittVector.isRegular_natCast (p := q) (R := PreTilt D q)).left
  change (q : WittVector q (PreTilt D q)) * DeltaRing.delta q (normalizedTeich c a V j) = _ * 0
  rw [mul_zero, ← DeltaRing.frobenius_sub_pow, sub_eq_zero, frobenius_wittVector,
    normalizedTeich, WittVector.frobenius_teichmuller]

theorem normalizedTeich_unit (j : Fin d) : IsUnit (normalizedTeich c a V j) := by
  apply IsUnit.map (WittVector.teichmuller q)
  apply PreTilt.isUnit_untilt_iff.mp
  rw [PreTilt.untilt_ofRoots, normalizedRoot_zero]
  exact ((V j).isUnit.map (base c a V 0)).map _

theorem normalizedTeich_reindex (V' : Fin e → Aˣ) [Fact ¬IsUnit (p.val : Completed c a V')]
    (j : Fin d → Fin e) (h : ∀ i, V' (j i) = V i) (i : Fin d) :
    periodMap q (reindex c a V V' j h).completed (normalizedTeich c a V i) =
      normalizedTeich c a V' (j i) := by
  rw [normalizedTeich, periodMap_teich, normalizedTeich]
  apply congrArg
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, PreTilt.coeff_ofRoots, PreTilt.coeff_ofRoots, ModP.map_mk,
    normalizedRoot, normalizedRoot, TowerMap.completed_stage, reindex_root]

theorem wittAction_period (g : KummerTorus.gamma q d O) :
    AOmega.wittAction c a V g = periodMap q (completedAction c a V g).toAlgHom.toRingHom := by
  rw [periodMap_eq_map]
  apply RingHom.ext
  intro x
  apply WittVector.ext
  intro i
  apply PreTilt.ext
  intro j
  rw [wittAction_coeff, WittVector.map_coeff, PreTilt.coeff_map]

end Roots

/-- The integral map from the completed model into the normalized tower. -/
@[expose] def modelToTower : Model →+* T s :=
  (toCompleted c b (U s) 0).comp ((base c b (U s) 0).comp (formalEquiv c F).symm.toRingHom)

/-- Coefficients induced by the point of the completed model. -/
@[expose] def modelScalars : O →+* T s :=
  (modelToTower c F s).comp (algebraMap (B).V Model)

theorem modelToTower_fixed (g : G s) (z : Model) :
    completedAction c b (U s) g (modelToTower c F s z) = modelToTower c F s z := by
  simp only [modelToTower, RingHom.comp_apply, completedAction_stage, finiteTwist_base]

theorem modelToTower_map (f : TowerMap c b (U s) (U t)) (z : Model) :
    f.completed (modelToTower c F s z) = modelToTower c F t z := by
  simp only [modelToTower, RingHom.comp_apply, TowerMap.completed_stage, f.over]

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]

theorem normalizedTeich_theta (i : Fin s.val.card) :
    WittVector.fontaineTheta (T s) q (normalizedTeich c b (U s) i) =
      modelToTower c F s (s.val.equivFin.symm i).val.val := by
  rw [normalizedTeich, WittVector.fontaineTheta_teichmuller, PreTilt.untilt_ofRoots,
    normalizedRoot_zero, ← periodUnits_val c F s i]
  exact congrArg (fun x => toCompleted c b (U s) 0 (base c b (U s) 0 x))
    ((formalEquiv c F).symm_apply_apply _).symm

local instance normalizedPerfectoid : IsIntegralPerfectoid q (T s) :=
  bs_17_2_enlargedKummer_perfectoid_proved c F s

/-- Paper: BS Theorem 17.2, p. 119. The pointed Witt thickening of the
normalized integral closure for the whole generating set. -/
@[expose] def normalizedPoint : ((qPoints B).obj (op R)).Elements :=
  wittPoint c (modelScalars c F s) (completedRegular c b (U s))
    (modelToTower c F s) (fun _ => rfl)

local notation "E" x:max => normalizedPoint c F x

theorem normalizedPoint_reduce (x : W s) (z : Model) :
    Ideal.Quotient.mk (E s).obj.J x = qPointHom B (R := R) («E» := (E s).obj) (E s).val z ↔
      WittVector.fontaineTheta (T s) q x = modelToTower c F s z :=
  wittPoint_reduce c (modelScalars c F s) (completedRegular c b (U s))
    (modelToTower c F s) (fun _ => rfl) x z

/-- The geometric action lifts to a morphism of pointed q-PD tests. -/
def normalizedAction (g : G s) : E s ⟶ E s :=
  wittPointMap c (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (completedAction c b (U s) g).toAlgHom.toRingHom
    (modelToTower_fixed c F s g)

theorem normalizedAction_apply (g : G s) (x : W s) :
    (normalizedAction c F s g).hom.map.right.hom.toRingHom x = AOmega.wittAction c b (U s) g x := by
  rw [wittAction_period]
  exact wittPointMap_apply c (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (completedAction c b (U s) g).toAlgHom.toRingHom
    (modelToTower_fixed c F s g) x

/-- Enlargement using the actual reindexing of the finite stages. -/
@[expose] def normalizedChange (h : s ≤ t) : TowerMap c b (U s) (U t) :=
  reindex c b (U s) (U t) _ (periodUnits_slots c F s t h)

/-- The map of thickenings induced by inclusion of the generating sets. -/
def normalizedMap (h : s ≤ t) : E s ⟶ E t :=
  wittPointMap c (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (modelScalars c F t) (completedRegular c b (U t)) (modelToTower c F t)
    (fun _ => rfl) (fun _ => rfl) (normalizedChange c F s t h).completed
    (modelToTower_map c F s t _)

theorem normalizedMap_apply (h : s ≤ t) (x : W s) :
    (normalizedMap c F s t h).hom.map.right.hom.toRingHom x =
      periodMap q (normalizedChange c F s t h).completed x := by
  exact wittPointMap_apply c (modelScalars c F s) (completedRegular c b (U s)) (modelToTower c F s)
    (modelScalars c F t) (completedRegular c b (U t)) (modelToTower c F t)
    (fun _ => rfl) (fun _ => rfl) (normalizedChange c F s t h).completed
    (modelToTower_map c F s t _) x

end Masullo.Foundations.PrismaticSite.AOmega
