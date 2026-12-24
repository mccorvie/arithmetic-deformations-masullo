module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerPerfectoid
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Witt
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart
public import TauCeti.RingTheory.Perfectoid.Untilt

import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer_Imports

/-!
# Integral Kummer periods

Paper: Complete I.3.5.3.1, p. 102, BMS §§5 and 9 and BS Theorem 17.2.
We use the completed integral closure, including for redundant generating
lists. Geometric realizations require both generic and integral chart data.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)

section Regular

section

private theorem regularImage {R : Type} [CommRing R] (a : O) (ha : a ≠ 0)
    (f : O →+* R) (hr : (q : R) ∈ R⁰) : f a ∈ R⁰ := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ¬ (q : O) ^ n ∣ a := by
    by_contra! h
    exact ha (IsHausdorff.eq_zero_of_forall_pow_dvd (q : O) h)
  have h := map_dvd f ((ValuationRing.dvd_total _ _).resolve_right hn)
  rw [map_pow, map_natCast] at h
  obtain ⟨b,hb⟩ := h
  have h' := pow_mem hr n
  rw [hb] at h'
  exact (mul_mem_nonZeroDivisors.mp h').1

end

/-- The image of μ is regular over any p-torsion-free p-complete
integral algebra of the cyclotomic base with nonzero special fibre. -/
theorem regularMu {R : Type} [CommRing R] [Fact ¬IsUnit (p.val : R)]
    [IsAdicComplete (span {(p.val : R)}) R] (f : O →+* R)
    (hr : (q : R) ∈ R⁰) :
    periodMap q f (WittVector.teichmuller q c.ε - 1) ∈ (WittVector q (PreTilt R q))⁰ := by
  rw [map_sub, periodMap_teich, map_one]
  apply regularTeichSubOne
  rw [← map_one (PreTilt.map q f), ← map_sub]
  apply PreTilt.mem_nonZeroDivisors_of_untilt
  rw [PreTilt.untilt_natural]
  apply regularImage c _ _ f hr
  apply PreTilt.untilt_ne_zero_iff.mpr
  intro h
  exact c.roots.2 (by rw [sub_eq_zero.mp h, map_one, map_one])

end Regular

section Tower

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "T" => Completed c b U
local notation "G" => gamma q d O

theorem completedRegular : (q : T) ∈ T⁰ := by
  have hr : (q : ↥(plus c b U)) ∈ (↥(plus c b U))⁰ := by
    apply mem_nonZeroDivisors_of_injective (f := (plus c b U).val) (fun _ _ h => Subtype.ext h)
    rw [map_natCast]
    exact (prime_unit c b U).mem_nonZeroDivisors
  exact completion_regular hr

/-- Coefficients in the completed integral closure. -/
def towerBase : O →+* T :=
  (finish c b U).comp ((algebraMap A (plus c b U)).comp b)

theorem towerBase_eq (n : ℕ) (x : O) :
    towerBase c b U x = toCompleted c b U n (base c b U n (b x)) :=
  (toCompleted_base c b U n (b x)).symm

theorem towerBase_fixed (g : G) (x : O) :
    completedAction c b U g (towerBase c b U x) = towerBase c b U x := by
  rw [towerBase_eq c b U 0, completedAction_stage, finiteTwist_base]

/-- The compatible system of roots of any labelled unit. -/
def towerRoot (i : Fin d) (n : ℕ) : T := toCompleted c b U n (unitRoot c b U n i)

theorem towerRoot_pow (i : Fin d) (n : ℕ) :
    towerRoot c b U i (n+1) ^ q = towerRoot c b U i n := by
  rw [towerRoot, ← map_pow, ← advance_root, toCompleted_advance, towerRoot]

theorem towerRoot_action (g : G) (i : Fin d) (n : ℕ) :
    completedAction c b U g (towerRoot c b U i n) =
      towerBase c b U (g.val n i).val.val * towerRoot c b U i n := by
  rw [towerRoot, completedAction_stage, finiteTwist_root, map_mul, towerBase_eq c b U n]

variable [hn : Fact ¬IsUnit (p.val : Completed c b U)]
local notation "W" => WittVector q (PreTilt T q)

/-- The Witt action induced by the action on the normalized completion. -/
def wittAction (g : G) : W →+* W :=
  periodMap q (completedAction c b U g).toAlgHom.toRingHom

theorem wittAction_mul (g h : G) :
    wittAction c b U (g*h) = (wittAction c b U g).comp (wittAction c b U h) := by
  rw [wittAction, map_mul, wittAction, wittAction, ← periodMap_comp]
  rfl

theorem wittAction_one : wittAction c b U 1 = RingHom.id W := by
  rw [wittAction, map_one]
  exact periodMap_id q T

/-- Structural homomorphism of the tower's Witt vectors. -/
def towerScalars : W₀ →+* W := periodMap q (towerBase c b U)

theorem towerScalars_fixed (g : G) (x : W₀) :
    wittAction c b U g (towerScalars c b U x) = towerScalars c b U x := by
  have e : (completedAction c b U g).toAlgHom.toRingHom.comp (towerBase c b U) =
      towerBase c b U := RingHom.ext (towerBase_fixed c b U g)
  rw [wittAction, towerScalars, ← RingHom.comp_apply, ← periodMap_comp, e]

theorem towerMu_regular :
    towerScalars c b U (WittVector.teichmuller q c.ε - 1) ∈ W⁰ :=
  regularMu c (towerBase c b U) (completedRegular c b U)

/-- Tilted coordinate on the completed integral closure. -/
def towerTilt (i : Fin d) : PreTilt T q :=
  PreTilt.ofRoots (towerRoot c b U i) (towerRoot_pow c b U i)

/-- Teichmüller lift of a compatible root system. -/
def towerTeich (i : Fin d) : W := WittVector.teichmuller q (towerTilt c b U i)

theorem towerTeich_theta (i : Fin d) :
    WittVector.fontaineTheta T q (towerTeich c b U i) = towerRoot c b U i 0 := by
  rw [towerTeich, WittVector.fontaineTheta_teichmuller, towerTilt, PreTilt.untilt_ofRoots]

private theorem towerTilt_action (i j : Fin d) :
    PreTilt.map q (completedAction c b U (direction c d j)).toAlgHom.toRingHom
        (towerTilt c b U i) =
      if i = j then PreTilt.map q (towerBase c b U) c.ε * towerTilt c b U i
      else towerTilt c b U i := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, towerTilt, PreTilt.coeff_ofRoots, ModP.map_mk]
  change Ideal.Quotient.mk _ (completedAction c b U (direction c d j) (towerRoot c b U i n)) = _
  rw [towerRoot_action, direction_apply]
  split
  · rw [map_mul, map_mul, PreTilt.coeff_map, PreTilt.coeff_ofRoots,
      PreTilt.coeff_eq_mk_untilt_iterate, ModP.map_mk, root_val]
  · rw [PreTilt.coeff_ofRoots]
    simp only [Subgroup.coe_one, Units.val_one, map_one, one_mul]

/-- Paper: BMS Theorem 9.4(iii), p. 70. The coordinate action for the
enlarged system, after passage to the normalized completion. -/
theorem towerTeich_action (i j : Fin d) :
    wittAction c b U (direction c d j) (towerTeich c b U i) =
      if i = j then towerScalars c b U (WittVector.teichmuller q c.ε) * towerTeich c b U i
      else towerTeich c b U i := by
  rw [wittAction, towerTeich, periodMap_teich, towerTilt_action, towerScalars, periodMap_teich]
  split
  · rw [map_mul]
  · rfl

/-- The Γ-action as endomorphisms over the period ring. -/
def towerLinear (g : G) :
    letI := (towerScalars c b U).toAlgebra
    W →ₐ[W₀] W :=
  letI := (towerScalars c b U).toAlgebra
  { wittAction c b U g with commutes' := towerScalars_fixed c b U g }

/-- The operators γᵢ − 1 on integral period coefficients. -/
def towerDiff (i : Fin d) :
    letI := (towerScalars c b U).toAlgebra
    Module.End W₀ W :=
  letI := (towerScalars c b U).toAlgebra
  (towerLinear c b U (direction c d i)).toLinearMap - LinearMap.id

theorem towerDiff_apply (i : Fin d) (x : W) :
    towerDiff c b U i x = wittAction c b U (direction c d i) x - x := by rfl

theorem towerDiff_commute (i j : Fin d) :
    Function.Commute (towerDiff c b U i) (towerDiff c b U j) := by
  intro x
  simp only [towerDiff_apply, map_sub, ← RingHom.comp_apply, ← wittAction_mul]
  rw [mul_comm (direction c d i)]
  abel

theorem towerDiff_teich (i j : Fin d) :
    towerDiff c b U j (towerTeich c b U i) =
      if i = j then towerScalars c b U (WittVector.teichmuller q c.ε - 1) * towerTeich c b U i
      else 0 := by
  rw [towerDiff_apply, towerTeich_action]
  split
  · rw [map_sub, map_one, sub_mul, one_mul]
  · rw [sub_self]

/-- Koszul complex of the chosen commuting topological generators. -/
@[expose] def towerKoszul : CochainComplex (ModuleCat W₀) ℕ :=
  letI := (towerScalars c b U).toAlgebra
  PeriodChart.koszul (towerDiff c b U) (towerDiff_commute c b U)

/-- The décalage of the explicit Kummer complex. -/
@[expose] def towerDecalage [PeriodPair c] : CochainComplex (ModuleCat (Ainf c)) ℤ :=
  (PeriodChart.decalage (.period c)).obj (towerKoszul c b U)

/-- Coordinates pull back along any reindexing of the chosen units. -/
theorem reindex_teich {e : ℕ} (V : Fin e → Aˣ) [Fact ¬IsUnit (p.val : Completed c b V)]
    (j : Fin d → Fin e) (h : ∀ i, V (j i) = U i) (i : Fin d) :
    periodMap q (reindex c b U V j h).completed (towerTeich c b U i) =
      towerTeich c b V (j i) := by
  rw [towerTeich, periodMap_teich, towerTeich]
  apply congrArg
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, towerTilt, towerTilt, PreTilt.coeff_ofRoots, PreTilt.coeff_ofRoots,
    ModP.map_mk, towerRoot, towerRoot, TowerMap.completed_stage, reindex_root]

/-- The structural map on Witt vectors is induced from the tower base. -/
theorem towerScalars_eq : towerScalars c b U = periodMap q (towerBase c b U) := by rfl

/-- The coordinate uses the compatible roots at the actual finite levels. -/
theorem towerTeich_ofRoots (i : Fin d) :
    towerTeich c b U i = WittVector.teichmuller q
      (PreTilt.ofRoots (fun n => toCompleted c b U n (unitRoot c b U n i))
        (by
          intro n
          rw [← map_pow, ← advance_root, toCompleted_advance])) := by rfl

end Tower

section Enlargement

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s t v : Set.Ici (F.completedUnits (.period c)))

local notation "b" => coeff c F
local notation "U" x:max => periodUnits c F x
local notation "T" x:max => Completed c b (U x)
local notation "W" x:max => WittVector q (PreTilt (T x) q)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F v))]

/-- Change of generating set on integral period coefficients. -/
def enlargeWitt (h : s ≤ t) : W s →+* W t := periodMap q (enlarge c F s t h).completed

theorem enlargeWitt_id : enlargeWitt c F s s le_rfl = RingHom.id (W s) := by
  have e : (TowerMap.identity c b (U s)).completed = RingHom.id (T s) :=
    RingHom.ext fun x => TowerMap.completed_id x
  rw [enlargeWitt, enlarge_id, e, periodMap_id]

theorem enlargeWitt_comp (h : s ≤ t) (k : t ≤ v) :
    (enlargeWitt c F t v k).comp (enlargeWitt c F s t h) = enlargeWitt c F s v (h.trans k) := by
  have e : (enlarge c F t v k).completed.comp (enlarge c F s t h).completed =
      (enlarge c F s v (h.trans k)).completed := by
    rw [← enlarge_comp c F s t v h k]
    exact RingHom.ext fun x => (TowerMap.completed_comp _ _ x).symm
  rw [enlargeWitt, enlargeWitt, enlargeWitt, ← periodMap_comp, e]

theorem enlargeWitt_action (h : s ≤ t) (g : gamma q t.val.card O) :
    (wittAction c b (U t) g).comp (enlargeWitt c F s t h) =
      (enlargeWitt c F s t h).comp (wittAction c b (U s)
        (project c (slots (s := s.val) (t := t.val) h) g)) := by
  rw [wittAction, enlargeWitt, wittAction, ← periodMap_comp, ← periodMap_comp]
  exact congrArg (periodMap q) (RingHom.ext (enlarge_action c F s t h g))

/-- The map from the frame tower to the larger normalized tower is
independent of the enlargement in the directed system. -/
theorem frameWitt_enlarge
    [Fact ¬IsUnit (p.val : Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F))]
    (h : s ≤ t) :
    (enlargeWitt c F s t h).comp (periodMap q (periodComparison c F s)) =
      periodMap q (periodComparison c F t) := by
  rw [enlargeWitt, ← periodMap_comp]
  exact congrArg (periodMap q) (RingHom.ext (periodComparison_enlarge c F s t h))

/-- Coefficient change is the Witt map on the completed enlargement. -/
theorem enlargeWitt_eq (h : s ≤ t) :
    enlargeWitt c F s t h = periodMap q (enlarge c F s t h).completed := by rfl

end Enlargement

section IntegralStages

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "P" => plus c b U

/-- Integral elements in the image of level n of the generic Kummer tower. -/
def stagePlus (n : ℕ) : Subring P :=
  (intoK c b U n).range.comap (plus c b U).val.toRingHom

theorem stagePlus_mono : Monotone (stagePlus c b U) := by
  intro m n h x hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨transitionK c b U m n h y, (intoK_transition c b U h y).trans hy⟩

/-- Filtered system of integral subrings of the generic colimit. -/
def plusDiagram : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (stagePlus c b U n)
  map f := CommRingCat.ofHom (Subring.inclusion (stagePlus_mono c b U (leOfHom f)))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)

private def plusCocone : Cocone (plusDiagram c b U) where
  pt := CommRingCat.of P
  ι := { app := fun n => CommRingCat.ofHom (stagePlus c b U n).subtype
         naturality := fun _ _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl) }

private def plusColimit : IsColimit (plusCocone c b U) := by
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨n,y,hy⟩ := exists_stage c b U (x : P).val
    exact ⟨n, ⟨x, y, hy⟩, rfl⟩
  · intro i j x y h
    exact ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), Subtype.ext h⟩

/-- Integral elements commute with this directed union inside the generic colimit. -/
def plusColimitIso : colimit (plusDiagram c b U) ≅ CommRingCat.of P :=
  (colimit.isColimit _).coconePointUniqueUpToIso (plusColimit c b U)

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (V : ℕᵒᵖ ⥤ C) (Γ Γplus : Cᵒᵖ ⥤ CommRingCat.{0})

/-- Pro-étale object associated to the geometric Kummer charts. -/
@[expose] def kummerObject (H : KummerCharts c b U S V Γ) :
    ObjectProperty.FullSubcategory (objects S) :=
  ofTower S V (sequence_transitions S V (kummer_transitions c b U S V Γ H))

/-- Given the finite-level integral chart identifications, the *uncompleted*
pro-extension has precisely the integral closure as its value. -/
def integralKummer (H : KummerCharts c b U S V Γ)
    (e : V.rightOp ⋙ Γplus ≅ plusDiagram c b U) :
    (integralPresheaf S Γplus).obj (op (kummerObject c b U S V Γ H)) ≅ CommRingCat.of P :=
  integralOnTower S Γplus V (sequence_transitions S V (kummer_transitions c b U S V Γ H)) ≪≫
    (Functor.Final.colimitIso (opOp ℕ) (V.op ⋙ Γplus)).symm ≪≫
    HasColimit.isoOfNatIso e ≪≫ plusColimitIso c b U

/-- The completed colimit on the Kummer pro-object. -/
def completedKummer (H : KummerCharts c b U S V Γ)
    (e : V.rightOp ⋙ Γplus ≅ plusDiagram c b U) :
    (completedColimit S Γplus q).obj (op (kummerObject c b U S V Γ H)) ≅
      CommRingCat.of (Completed c b U) :=
  (completeRing q).mapIso (integralKummer c b U S V Γ Γplus H e)

/-- An ascending family with its subring inclusions. -/
@[expose] def plusInclusions {R : Type} [CommRing R] (L : ℕ → Subring R)
    (h : Monotone L) : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (L n)
  map f := CommRingCat.ofHom (Subring.inclusion (h (leOfHom f)))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)

/-- Explicit description of the diagram by its subring inclusions. -/
theorem plusDiagram_eq_sequence
    (h : Monotone (fun n => (intoK c b U n).range.comap (plus c b U).val.toRingHom)) :
    plusDiagram c b U = plusInclusions _ h := by rfl

end IntegralStages

section Perfectoid

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (V : ℕᵒᵖ ⥤ C) (Γ Γplus : Cᵒᵖ ⥤ CommRingCat.{0})

local notation "b" => coeff c F
local notation "U" => periodUnits c F s

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, BS Theorem 17.2, p. 118.
For geometric charts with the indicated integral functions, the projection
is a pro-étale cover and the completed colimit is integral perfectoid. -/
theorem perfectoidCover (H : KummerCharts c b U S V Γ)
    (e : V.rightOp ⋙ Γplus ≅ plusDiagram c b U) :
    Sieve.generate (Presieve.singleton
      (sequenceProjection S V (kummer_transitions c b U S V Γ H))) ∈
        ProEtaleSite S ((ν S).obj (V.obj (op 0))) ∧
    Perfectoid.IsIntegralPerfectoid q
      ((completedColimit S Γplus q).obj (op (kummerObject c b U S V Γ H))) := by
  let := period_isIntegralPerfectoid c F s
  exact ⟨kummer_cover c b U S V Γ H, Perfectoid.IsIntegralPerfectoid.of_ringEquiv
    (completedKummer c b U S V Γ Γplus H e).commRingCatIsoToRingEquiv.symm⟩

end Perfectoid

section WittEvaluation

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (V : ℕᵒᵖ ⥤ C) (Γ Γplus : Cᵒᵖ ⥤ CommRingCat.{0})
  (H : KummerCharts c b U S V Γ) (e : V.rightOp ⋙ Γplus ≅ plusDiagram c b U)

local notation "T" => Completed c b U
local notation "X" => op (kummerObject c b U S V Γ H)

/-- The mod p comparison from the normalized completion back to the
uncompleted integral presheaf. -/
def kummerReduction : ModP T q ≃+* ModP ((integralPresheaf S Γplus).obj X) q := by
  let u := ((reduction q).mapIso (integralKummer c b U S V Γ Γplus H e)).commRingCatIsoToRingEquiv
  have t := KummerTorus.truncate q (↥(plus c b U)) 1
  rw [pow_one, pow_one] at t
  exact t.trans u.symm

/-- Paper: BMS §5.2. Map from the Witt coefficients on the Kummer complex
to sections of the Witt sheaf over the geometric tower. -/
def kummerWitt [Fact ¬IsUnit (p.val : T)] : WittVector q (PreTilt T q) →+*
    (wittSheaf q (tiltedSheaf S Γplus q)).obj.obj X :=
  wittEvaluation (p := p) S Γplus X (kummerReduction c b U S V Γ Γplus H e)

end WittEvaluation

section Continuity

open Filter Topology

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "T" => Completed c b U
local notation "G" => gamma q d O

private theorem finite_orbit (x : ModP T q) :
    ∃ n, ∀ g h : G, g.val n = h.val n →
      ModP.map q (completedAction c b U g).toAlgHom.toRingHom x =
      ModP.map q (completedAction c b U h).toAlgHom.toRingHom x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,hy⟩ : ∃ y, (q : T) ^ 1 ∣ a - finish c b U y := by
    rw [finish_def]
    exact approx q 1 a
  rw [pow_one] at hy
  have ha : Ideal.Quotient.mk (span {(q : T)}) a =
      Ideal.Quotient.mk _ (finish c b U y) :=
    Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hy)
  obtain ⟨n,hn⟩ := plusAction_finite c b U y
  refine ⟨n, fun g h e => ?_⟩
  rw [ha, ModP.map_mk, ModP.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (by
    change completedAction c b U g (finish c b U y) = completedAction c b U h (finish c b U y)
    rw [completedAction_finish, completedAction_finish, hn g h e])

variable [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "W" => WittVector q (PreTilt T q)

/-- The weak topology, specified by the discrete mod p coordinates of
each tilt coefficient of a Witt vector. -/
@[expose, instance_reducible] def weakTopology : TopologicalSpace W :=
  letI : TopologicalSpace (ModP T q) := ⊥
  TopologicalSpace.induced (fun x : W => fun i j => PreTilt.coeff j (x.coeff i)) inferInstance

theorem wittAction_coeff (g : G) (x : W) (i j : ℕ) :
    PreTilt.coeff j ((wittAction c b U g x).coeff i) =
      ModP.map q (completedAction c b U g).toAlgHom.toRingHom (PreTilt.coeff j (x.coeff i)) := by
  have e : wittAction c b U g =
      WittVector.map (PreTilt.map q (completedAction c b U g).toAlgHom.toRingHom) := by
    apply WittVector.ringHom_ext_teichmuller
    intro a
    rw [wittAction, periodMap_teich, WittVector.map_teichmuller]
  rw [e, WittVector.map_coeff, PreTilt.coeff_map]

/-- The Kummer action on the Witt ring is jointly continuous. -/
theorem continuousWitt :
    letI := weakTopology c b U
    Continuous (fun z : G × W => wittAction c b U z.1 z.2) := by
  let : TopologicalSpace (ModP T q) := ⊥
  let : DiscreteTopology (ModP T q) := ⟨rfl⟩
  let r := fun x : W => fun i j => PreTilt.coeff j (x.coeff i)
  let : TopologicalSpace W := TopologicalSpace.induced r inferInstance
  have hr : Continuous r := continuous_induced_dom
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,x⟩
  obtain ⟨n,hn⟩ := finite_orbit c b U (r x i j)
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : DiscreteTopology (Fin d → rootsOfUnity (q ^ n) O) := inferInstance
  have hc : Continuous (fun z : G × W => z.1.val n) :=
    (continuous_apply n).comp (continuous_subtypeVal.comp continuous_fst)
  have hd : Continuous (fun z : G × W => r z.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hr.comp continuous_snd))
  have hg : ∀ᶠ z : G × W in 𝓝 (g,x), z.1.val n = g.val n :=
    (hc.tendsto (g,x)) ((isOpen_discrete {g.val n}).mem_nhds (Set.mem_singleton _))
  have hx : ∀ᶠ z : G × W in 𝓝 (g,x), r z.2 i j = r x i j :=
    (hd.tendsto (g,x)) ((isOpen_discrete {r x i j}).mem_nhds (Set.mem_singleton _))
  apply tendsto_const_nhds.congr'
  filter_upwards [hg, hx] with z ht hu
  change r (wittAction c b U g x) i j = r (wittAction c b U z.1 z.2) i j
  unfold r at hu ⊢
  rw [wittAction_coeff, wittAction_coeff, hu, hn z.1 g ht]

end Continuity

end Masullo.Foundations.PrismaticSite.AOmega
