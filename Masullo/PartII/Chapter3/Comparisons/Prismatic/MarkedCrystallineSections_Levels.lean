module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Quotients
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Derived sections of the marked diagram at finite precision

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204.

For a marked family `M` the diagram `M.fibre` on `DiagonalChart f × SimplexCategory` is regarded
as a diagram `M.fibreModules` of `S`-modules. Its reductions modulo `pⁿ⁺¹` are the diagrams
`M.quotientModules (n+1)`. We take derived limits over all charts and all simplices at once, and
identify the resulting tower with `pdSectionTower`. Every value of `M.fibre` is `p`-adically
complete, so the derived limit of `M.fibreModules` has a Milnor triangle over the same tower.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard products

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "step" h:arg => Ideal.Quotient.factorPow (pI S) h
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

section Complete

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every marked term modulo `IB` is `p`-adically
complete, because it is the completion of an ordinary PD envelope. -/
theorem markedTerm_complete {C : DiagonalChart f} (D : MarkedDiagram N (Finite.chart N C) p)
    (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    IsAdicComplete (pI (markedTerm D a)) (markedTerm D a) := by
  let e := (markedTermEquiv D hD a).toRingEquiv
  refine (IsAdicComplete.congr_ringEquiv (pI (markedTerm D a)) e).mp ?_
  have h : (pI (markedTerm D a)).map e = pI (completedPD p N C a.len) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [h]
  exact completedPD_complete p C a.len

/-- An element of a `p`-complete ring whose classes modulo all `pⁿ⁺¹` vanish is zero. -/
theorem complete_separated {T : Type u} [CommRing T] (hT : IsAdicComplete (pI T) T) (x : T)
    (h : ∀ n : ℕ, Ideal.Quotient.mk (pI T ^ (n+1)) x = 0) : x = 0 := by
  refine hT.toIsHausdorff.haus x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq_zero_iff_mem.mp (h n))

/-- Compatible classes modulo all `pⁿ⁺¹` come from an element of a `p`-complete ring. -/
theorem complete_glue {T : Type u} [CommRing T] (hT : IsAdicComplete (pI T) T)
    (y : ∀ n : ℕ, T ⧸ pI T ^ (n+1))
    (h : ∀ n, Ideal.Quotient.factorPow (pI T) (Nat.le_succ (n+1)) (y (n+1)) = y n) :
    ∃ x : T, ∀ n, Ideal.Quotient.mk (pI T ^ (n+1)) x = y n := by
  choose w hw using fun n => Ideal.Quotient.mk_surjective (y n)
  have hs (n : ℕ) : w n - w (n+1) ∈ pI T ^ (n+1) := by
    refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ((hw n).trans ((h n).symm.trans ?_))
    rw [← hw (n+1)]
    rfl
  have hc {m n : ℕ} (l : m ≤ n) : w m ≡ w n [SMOD (pI T ^ m • ⊤ : Submodule T T)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n, l using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ n l ih =>
      rw [← sub_add_sub_cancel _ (w n) _]
      exact add_mem ih (Ideal.pow_le_pow_right (l.trans (Nat.le_succ n)) (hs n))
  obtain ⟨x, hx⟩ := hT.toIsPrecomplete.prec hc
  refine ⟨x, fun n => ?_⟩
  have hn := hx (n+1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
  have e₁ := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hn
  have e₂ := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hs n)
  exact e₁.symm.trans (e₂.symm.trans (hw n))

end Complete

namespace MarkedFamily

variable [Smooth f] (M : MarkedFamily p N f)

section Diagram

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked terms modulo `IB` on all charts and
simplices, as a diagram of `S`-modules. -/
@[expose] def fibreModules : DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} S :=
  M.fibre ⋙ forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ _ (ModuleCat S)

/-- Reduction modulo `pᵐ` on the diagram of marked terms, linear over `S`. -/
@[expose] def fibreReduction (m : ℕ) :
    M.fibreModules ⟶ M.quotientModules m ⋙ ModuleCat.restrictScalars (red m) where
  app i := ModuleCat.ofHom (X := ↑(M.fibreModules.obj i))
    (Y := ↑((ModuleCat.restrictScalars (red m)).obj ((M.quotientModules m).obj i)))
    { toFun := primePowerClass p m (markedTerm (M.diagram i.1) i.2)
      map_add' := map_add _
      map_smul' := fun r z => by
        let T := markedTerm (M.diagram i.1) i.2
        exact (congrArg (primePowerClass p m T) (Algebra.smul_def (A := T) r z)).trans
          (map_mul (primePowerClass p m T) (algebraMap S T r) z) }
  naturality {i j} g := ModuleCat.hom_ext (LinearMap.ext fun z => by rfl)

/-- On every term the reduction is the class modulo `pᵐ`. -/
theorem fibreReduction_apply (m : ℕ) (i : DiagonalChart f × SimplexCategory)
    (z : markedTerm (M.diagram i.1) i.2) :
    (M.fibreReduction m).app i z = primePowerClass p m (markedTerm (M.diagram i.1) i.2) z := rfl

/-- The reductions are compatible with the changes of precision on the full diagram. -/
theorem fibreReduction_step {m n : ℕ} (h : n ≤ m) :
    M.fibreReduction m ≫ Functor.whiskerRight (M.quotientReduction h)
        (ModuleCat.restrictScalars (red m)) = M.fibreReduction n :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => by
    exact primePowerStep_apply p h (markedTerm (M.diagram i.1) i.2) z))

end Diagram

section Tower

/-- A choice of an injective resolution of the marked terms modulo `pⁿ⁺¹`. All statements
below hold for arbitrary resolutions. -/
def quotientResolution (n : ℕ) : InjectiveResolution (M.quotientModules (n+1)) :=
  letI := CoefficientReduction.diagram_injectives (DiagonalChart f × SimplexCategory) (R (n+1))
  InjectiveResolution.of _

/-- A choice of an injective resolution of the marked diagram modulo `IB`. -/
def fibreResolution : InjectiveResolution M.fibreModules :=
  letI := CoefficientReduction.diagram_injectives (DiagonalChart f × SimplexCategory) S
  InjectiveResolution.of _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The transition on derived sections over all
charts and simplices, induced by reduction from `pⁿ⁺²` to `pⁿ⁺¹` on the marked terms. -/
@[expose] def sectionTransition (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1+1)))
    (H : InjectiveResolution (M.quotientModules (n+1))) :
    (res (red (n+1+1))).obj (largeSections K) ⟶ (res (red (n+1))).obj (largeSections H) :=
  largeTransition (red (n+1+1)) (step (Nat.le_succ (n+1)))
    (M.quotientReduction (Nat.le_succ (n+1))) K H

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The tower over `S` of derived sections
`RΓ(DiagonalChart f × SimplexCategory, M.quotientModules (n+1))`. -/
@[expose] def sectionTower (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1))) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  Functor.ofOpSequence (X := fun n => (res (red (n+1))).obj (largeSections (K n)))
    (fun n => M.sectionTransition n (K (n+1)) (K n))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived sections at precision `pⁿ⁺¹` of the
marked terms and of the ordinary PD quotients, over `S/pⁿ⁺¹`. -/
@[expose] def levelSectionIso (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1))) : largeSections K ≅ pdLevel p f N n H :=
  largeIso (M.quotientModuleIso (n+1)) K H

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identifications over `S/pⁿ⁺¹` commute after
restriction to `S` with reduction of marked terms and with `pdTransition`. -/
theorem levelSectionIso_transition (n : ℕ)
    (K : InjectiveResolution (M.quotientModules (n+1+1)))
    (K' : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1+1))) (H' : InjectiveResolution (PD (n+1))) :
    M.sectionTransition n K K' ≫ (res (red (n+1))).map (M.levelSectionIso n K' H').hom =
      (res (red (n+1+1))).map (M.levelSectionIso (n+1) K H).hom ≫ pdTransition p f N n H H' :=
  largeTransition_natural (red (n+1+1)) (step (Nat.le_succ (n+1)))
    (M.quotientReduction (Nat.le_succ (n+1))) (pdReduction p f N (Nat.le_succ (n+1)))
    (M.quotientModuleIso_reduction (Nat.le_succ (n+1))) _ _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The tower of derived sections of the marked
terms is `pdSectionTower`, for arbitrary resolutions on both sides. -/
@[expose] def sectionTowerIso (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) : M.sectionTower K ≅ pdSectionTower p f N H :=
  let α : M.sectionTower K ⟶ pdSectionTower p f N H :=
    NatTrans.ofOpSequence (fun n => (res (red (n+1))).map (M.levelSectionIso n (K n) (H n)).hom)
      (fun n => by
        unfold sectionTower pdSectionTower
        rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
        exact M.levelSectionIso_transition n (K (n+1)) (K n) (H (n+1)) (H n))
  NatIso.ofComponents (fun n => (res (red (n.unop+1))).mapIso
    (M.levelSectionIso n.unop (K n.unop) (H n.unop))) (fun g => α.naturality g)

/-- The components of the tower isomorphism are restrictions to `S` of `S/pⁿ⁺¹`-linear maps. -/
theorem sectionTowerIso_app (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (n : ℕ) :
    (M.sectionTowerIso K H).hom.app (Opposite.op n) =
      (res (red (n+1))).map (M.levelSectionIso n (K n) (H n)).hom := rfl

end Tower

section Limit

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived sections
`RΓ(DiagonalChart f × SimplexCategory, M.fibre)` of the marked terms modulo `IB`, as an object of
the derived category of `S`-modules. The limit is over all charts and all simplices, and
it is computed by an injective resolution `K` of the whole diagram. -/
@[expose] def sections (K : InjectiveResolution M.fibreModules) :
    DerivedCategory (ModuleCat.{u+1} S) :=
  largeSections K

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The projection from the derived sections of
`M.fibre` to those of its reduction modulo `pⁿ⁺¹`. -/
@[expose] def sectionLeg (n : ℕ) (K : InjectiveResolution M.fibreModules)
    (H : InjectiveResolution (M.quotientModules (n+1))) :
    M.sections K ⟶ (res (red (n+1))).obj (largeSections H) :=
  largeProjection (red (n+1)) (M.fibreReduction (n+1)) K H

/-- The projections are compatible with the transitions. -/
theorem sectionLeg_transition (n : ℕ) (K : InjectiveResolution M.fibreModules)
    (H : InjectiveResolution (M.quotientModules (n+1+1)))
    (H' : InjectiveResolution (M.quotientModules (n+1))) :
    M.sectionLeg (n+1) K H ≫ M.sectionTransition n H H' = M.sectionLeg n K H' := by
  refine (largeProjection_transition (red (n+1+1)) (step (Nat.le_succ (n+1)))
    (M.fibreReduction (n+1+1)) (M.quotientReduction (Nat.le_succ (n+1))) K H H').trans ?_
  exact congrArg (fun a => largeProjection (red (n+1)) a K H')
    (M.fibreReduction_step (Nat.le_succ (n+1)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Milnor triangle for the derived sections of
the marked diagram. Its projections are induced by `M.fibre → M.quotientModules (n+1)` and its
transitions by the changes of precision. -/
theorem sections_milnor (K : InjectiveResolution M.fibreModules)
    (H : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1))) :
    ∃ δ, Triangle.mk (Pi.lift fun n => M.sectionLeg n K (H n))
      (milnorMap (fun n => (res (red (n+1))).obj (largeSections (H n)))
        (fun n => M.sectionTransition n (H (n+1)) (H n))) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u+1} S)) :=
  diagram_milnor (pI S) (Y := fun n => M.quotientModules (n+1))
    (fun n => M.fibreReduction (n+1)) (fun n => M.quotientReduction (Nat.le_succ (n+1)))
    (fun n i x => primePowerStep_apply p (Nat.le_succ (n+1)) (markedTerm (M.diagram i.1) i.2) x)
    (fun n i z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨primePowerClass p (n+1+1) (markedTerm (M.diagram i.1) i.2) x, rfl⟩)
    (fun i x h => complete_separated (markedTerm_complete (M.diagram i.1) (M.adams i.1) i.2) x h)
    (fun i y h => complete_glue (markedTerm_complete (M.diagram i.1) (M.adams i.1) i.2) y h) K H

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived sections of the marked diagram are
the derived inverse limit of the derived sections of its reductions. -/
theorem sections_isDerivedLimit (K : InjectiveResolution M.fibreModules)
    (H : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1))) :
    IsDerivedLimit (M.sectionTower H) (M.sections K) := by
  obtain ⟨δ, hδ⟩ := M.sections_milnor K H
  refine ⟨Pi.lift fun n => M.sectionLeg n K (H n), δ, ?_⟩
  unfold sectionTower
  simp only [Functor.ofOpSequence_map_homOfLE_succ]
  exact hδ

end Limit

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
