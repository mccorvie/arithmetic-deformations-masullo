module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega

/-!
# Exact polynomial charts and the completed presentation

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119.
The polynomial chart interface asks for one ordinary variable per unit.
We state precisely when the identity on the Witt test supplies that chart.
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
local notation "W" x:max => WittVector q (PreTilt (T x) q)
local notation "G" x:max => KummerTorus.gamma q (Finset.card (Subtype.val x)) O

open scoped TensorProduct

/-- The nonunit field of a chart forces a nonempty special fibre already
on the input ring. This does not follow from smoothness. -/
theorem pointedChart_nonunit (Z : PointedChart c R) : ¬IsUnit (p.val : R.obj) := by
  intro h
  let V := periodUnits c Z.F Z.s ∘ Z.labels
  let f := (toCompleted c (coeff c Z.F) V 0).comp ((base c (coeff c Z.F) V 0).comp
    ((formalEquiv c Z.F).symm.toRingHom.comp (integralInput (.period c) R)))
  apply Z.nonunit
  simpa only [map_natCast] using h.map f

/-- A framed smooth input for which no pointed chart exists, even if
one allows a different choice of frame and generating set. -/
theorem exists_framed_without_pointedChart :
    ∃ A : smoothZ.FullSubcategory, Nonempty (VerySmallFrame A.obj) ∧ IsEmpty (PointedChart c A) := by
  let F₀ : VerySmallFrame ℤ :=
    { d := 0
      x := (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom.toRingHom
      etale := RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).bijective
      units := ∅
      coord_mem := fun i => Fin.elim0 i
      generate := by
        apply top_unique
        intro a _
        exact (Algebra.adjoin ℤ _).algebraMap_mem a }
  let A := Localization.Away (p.val : ℤ)
  have : Algebra.Etale ℤ A := Algebra.Etale.of_isLocalizationAway (p.val : ℤ)
  have hs : @Algebra.Smooth ℤ _ A _ (Ring.toIntAlgebra A) := by
    rw [Subsingleton.elim (Ring.toIntAlgebra A) (inferInstance : Algebra ℤ A)]
    infer_instance
  let S : smoothZ.FullSubcategory := ⟨CommRingCat.of A, hs⟩
  refine ⟨S, ⟨F₀.restrict (p.val : ℤ) A⟩, ⟨fun Z => pointedChart_nonunit c Z ?_⟩⟩
  change IsUnit (p.val : A)
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := A) (p.val : ℤ)

local notation "S" => QBase.V (QBase.period c) ⊗[ℤ] R.obj

/-- Exact integral representatives of the entire list, generating the
ordinary tensor product. Congruence modulo p does not suffice here. -/
structure OrdinaryCoordinates where
  val : Fin s.val.card → S
  onto : Function.Surjective (MvPolynomial.aeval (R := (B).V) val)
  coord : ∀ j, AdicCompletion.of (Ideal.span {(p.val : S)}) S (val j) =
    (s.val.equivFin.symm j).val.val

/-- The ordinary presentation, in the order of the enlarged list. -/
@[expose] def exactPolynomial (a : OrdinaryCoordinates c F s) : QPresentation B R :=
  ⟨s.val.card, MvPolynomial.aeval a.val, a.onto⟩

theorem exactPolynomial_coord (a : OrdinaryCoordinates c F s) (i : Fin s.val.card) :
    (exactPolynomial c F s a).coord B R i = (s.val.equivFin.symm i).val.val := by
  unfold QPresentation.coord exactPolynomial
  rw [MvPolynomial.aeval_X]
  exact a.coord i

/-- If the integral labels are distinct in the completion, only the
additional units require representatives. These can be arbitrary exact
lifts. The old coordinates already ensure surjectivity. -/
def ordinaryOfExtra
    (hi : Function.Injective (integralSlot B F s))
    (extra : ∀ j, j ∉ Set.range (integralSlot B F s) →
      ∃ x : S, AdicCompletion.of (Ideal.span {(p.val : S)}) S x =
        (s.val.equivFin.symm j).val.val) : OrdinaryCoordinates c F s := by
  classical
  let a := fun i => (1 : (B).V) ⊗ₜ[ℤ] (F.units.equivFin.symm i).val.val
  let v := fun j => if h : j ∈ Set.range (integralSlot B F s) then a h.choose
                    else (extra j h).choose
  have hv (i) : v (integralSlot B F s i) = a i := by
    have h : integralSlot B F s i ∈ Set.range (integralSlot B F s) := ⟨i,rfl⟩
    exact (dite_eq_left h).trans (congrArg a (hi h.choose_spec))
  refine ⟨v, ?_, ?_⟩
  · have h : Function.Surjective (MvPolynomial.aeval (R := (B).V) a) := (framePolynomial B F).onto
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range] at h ⊢
    exact top_unique (h.ge.trans (Algebra.adjoin_mono (by
      rintro _ ⟨i,rfl⟩
      exact ⟨_,hv i⟩)))
  · intro j
    by_cases h : j ∈ Set.range (integralSlot B F s)
    · obtain ⟨i,rfl⟩ := h
      rw [hv, integralSlot_val, framePolynomial_coord]
      rfl
    · exact (congrArg (AdicCompletion.of (Ideal.span {(p.val : S)}) S)
        (dite_eq_right h : v j = (extra j h).choose)).trans (extra j h).choose_spec

variable [hs : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]

local notation "E" x:max => normalizedPoint c F x
local notation "P" => framePolynomial (QBase.period c) F
local notation "X" x:max => normalizedTeich c (coeff c F) (periodUnits c F x)
local notation "ι" x:max => integralSlot (QBase.period c) F x

/-- All degree-zero lifts for an exact presentation, with their actual
residue and vanishing delta. -/
@[expose] def exactLifts (a : OrdinaryCoordinates c F s) :
    QLifts B R (exactPolynomial c F s a) ⦋0⦌ (E s) where
  x _ j := (X s) j
  delta _ j := normalizedTeich_delta c b (U s) j
  reduce _ j := (normalizedPoint_reduce c F s _ _).mpr
    ((normalizedTeich_theta c F s j).trans
      (congrArg (modelToTower c F s) (exactPolynomial_coord c F s a j).symm))

/-- The automorphism for each of the independent Kummer directions. -/
@[expose] def exactAction (j : Fin s.val.card) : E s ⟶ E s :=
  normalizedAction c F s (direction c s.val.card j)

/-- The two equations needed from the period sheaf's private implementations
to identify the explicit Witt point with its named coordinates and scalars. -/
structure TowerEquations : Prop where
  scalar : periodMap q (modelScalars c F s) = towerScalars c b (U s)
  teich : ∀ j, (X s) j = towerTeich c b (U s) j

/-- The actual images of the ordinary generators in the enlarged list. -/
theorem smallWitt_towerTeich (e : TowerEquations c F s)
    (D : SmallEnvelope B R P ⦋0⦌) (j : Fin F.units.card) :
    (smallWitt c F s D (fun _ => 1)).hom.map.right.hom.toRingHom (D.lift.x 0 j) =
      towerTeich c b (U s) ((ι s) j) :=
  (smallWitt_identity c F s D 0 j).trans (e.teich _)

/-- The enlargement square on the underlying rings, stated with the
period sheaf's name for the Witt map of the reindexing. -/
theorem smallWitt_enlargeWitt (h : s ≤ t)
    (he : periodMap q (normalizedChange c F s t h).completed = enlargeWitt c F s t h)
    {m : SimplexCategory} (D : SmallEnvelope B R P m) (g : Fin (m.len+1) → G t)
    (x : D.test.obj.U.right.obj.carrier) :
    enlargeWitt c F s t h
      ((smallWitt c F s D (fun i => project c (slots (s := s.val) (t := t.val) h)
        (g i))).hom.map.right.hom.toRingHom x) =
      (smallWitt c F t D g).hom.map.right.hom.toRingHom x := by
  let f := smallWitt c F s D (fun i => project c (slots (s := s.val) (t := t.val) h) (g i))
  let y := f.hom.map.right.hom.toRingHom x
  refine (DFunLike.congr_fun he.symm y).trans ((normalizedMap_apply c F s t h y).symm.trans ?_)
  exact (Prism.Hom.comp_apply (normalizedMap c F s t h).hom.map.right.hom
    f.hom.map.right.hom x).symm.trans
      (congrArg (fun k => k.hom.map.right.hom.toRingHom x) (smallWitt_enlarge c F s t h D g))

/-- Paper: BS Theorem 17.2, p. 119. The Witt identification is the identity
on elements. The coordinate translations are the prescribed Kummer maps. -/
@[expose] def exactWittData (a : OrdinaryCoordinates c F s) (e : TowerEquations c F s) :
    @WittData p _ c _ R _ _ (exactLifts c F s a) (exactAction c F s) _ _ _ b (U s) hs :=
  letI : Algebra (B).ring (W s) := (towerScalars c b (U s)).toAlgebra
  let w : PeriodChart.algebra (E s) ≃ₐ[(B).ring] W s :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x =>
        congrArg (fun z : W s => z * (show W s from x)) (DFunLike.congr_fun e.scalar r) }
  @WittData.mk p _ c _ R _ _ (exactLifts c F s a) (exactAction c F s) _ _ _ b (U s) hs w
    (fun _ j => e.teich j)
    (fun j x => normalizedAction_apply c F s (direction c s.val.card j) x)

/-- A chart with the prescribed frame, enlarged list and degree-zero
envelope. No choice of automorphisms or residue identification remains. -/
@[expose] def exactPointedChart (a : OrdinaryCoordinates c F s) (e : TowerEquations c F s)
    (D : SmallEnvelope B R (exactPolynomial c F s a) ⦋0⦌) : PointedChart c R where
  t := exactPolynomial c F s a
  D := D
  «E» := E s
  y := exactLifts c F s a
  σ := exactAction c F s
  F := F
  s := s
  labels := Equiv.refl _
  nonunit := hs.out
  ident := exactWittData c F s a e

end Masullo.Foundations.PrismaticSite.AOmega
