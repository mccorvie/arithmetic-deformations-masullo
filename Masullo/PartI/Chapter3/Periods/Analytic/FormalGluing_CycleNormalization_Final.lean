module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Source
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Comparison

/-! Paper: Complete I.3.5.3.2–3, pp. 103–104. The source and target computations
in the original coordinates of the punctured complex. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Abelian HomologicalComplex Limits
universe w v u
variable {A : Type u} [Category.{v} A] [Abelian A] {T : CochainComplex A ℕ}
  [HasExt.{w} A]
/-- The cycle equations for the given extension. -/
theorem shiftClass_spliced (h : OnlyFirst T) : Spliced (shiftClass.{w} h) :=
  shiftClass_equations.{w} h

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Limits Abelian HomologicalComplex Support Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic TorsionTotal
open Stacks.ConstantSheaf
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))
local notation "Zm(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : (AddCommGrpCat : Type 2))
variable (m : ℕ) [NeZero m] (X : Scheme.{0})
local notation "B" => (big m : CochainComplex (Sheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁) ℕ)
local notation "G" => atScheme (op X)
/-- The original projection formula, using only the computation lemmas. -/
theorem small_apply (n : ℕ) (z : (G).obj ((B).cycles (n+1))) :
    bigSmallEquiv.{2} m integers X n (cyclesRepresentative m X n z) =
      sectionClass.{2} (smallUnit m) n X (big_onlyFirst m) z := by
  have hu : IsIso (fromConstant X
      (((part m _).obj integers.{0}.cocomplex).homology 1) Zm(m) (smallUnit m X)) :=
    smallUnitIso m X
  have h := bigSmallEquiv_cycles m integers X n (big_onlyFirst m) (smallUnit m)
    (fun d q l Y ↦ by
      unfold smallUnit
      erw [bigFirst_compute m d q l]
      rfl) z
  unfold cyclesRepresentative
  rw [valueIso_def]
  exact h

/-- The kernel description and the evaluated-cycle description agree. -/
theorem representative_eq (n : ℕ) : representative m X n = cyclesRepresentative m X n := by
  obtain ⟨c, f, hc, hf, he⟩ := cyclesClass_factor G m integers.cocomplex (n+1)
  have h₁ : c = evalCycle G B (n+1) := by
    apply (cancel_mono (((G).mapHomologicalComplex _).obj B |>.iCycles (n+1))).mp
    exact hc.trans (evalCycle_i G B (n+1)).symm
  have h₂ : f = torsionMap G m integers.cocomplex := by
    apply HomologicalComplex.hom_ext
    intro i
    apply (cancel_mono (kernel.ι (m • 𝟙 ((G).obj (integers.cocomplex.X i))))).mp
    exact (hf i).trans (torsionMap_ι G m integers.cocomplex i).symm
  subst c f
  rw [representative_apply, cyclesRepresentative]
  exact congrArg (· ≫ _) he.symm

/-- The small-site expression with the transported first cohomology coefficient. -/
theorem sectionClass_carry (n : ℕ) (z : (G).obj ((B).cycles (n+1))) :
    sectionClass.{2} (smallUnit m) n X (big_onlyFirst m) z =
    carry.{2,2} (restrictSmall X) (shiftClass.{2} (big_onlyFirst m) n)
      (fromConstant X ((B).cycles (n+1)) ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      (inv (fromConstant X ((B).homology 1) Zm(m) (smallUnit m X))) :=
  sectionClass_apply.{2} (smallUnit m) n X (big_onlyFirst m) z

/-- The small-site projection of the original cycle at every prime power. -/
theorem shiftedEquiv_cycles (p : Nat.Primes) [Fact p.val.Prime] (k n : ℕ)
    (z : (G).obj ((big (p.val^k)).cycles (n+1))) :
    ProperAnalytic.shiftedEquiv p k X n (cyclesRepresentative (p.val^k) X n z) =
      sectionClass.{2} (smallUnit (p.val^k)) n X (big_onlyFirst (p.val^k)) z := by
  rw [ProperAnalytic.shiftedEquiv_def]
  exact small_apply (p.val^k) X n z

local notation "BigAb" => Sheaf (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁
variable {D : Type 1} [Category.{0} D] (L : GrothendieckTopology D) {V : D}
  (v : IsTerminal V) (F : BigAb ⥤ Sheaf L Ab₁) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {Q : Sheaf L Ab₁}
  (c : F.obj (coefficients m) ≅ Q) (J : InjectiveResolution Q)
  (t : atScheme (op X) ⟶ F ⋙ (sheafSections L Ab₁).obj (op V))
local notation "E" => Functor.obj (sheafSections L Ab₁) (op V)
local instance cyclesSectionsAdditive : (E).Additive := ⟨by intros; rfl⟩

/-- The cohomology map of the comparison on the original cycle representatives. -/
theorem onSections_cyclesClass (n : ℕ) (z : (G).obj ((B).cycles (n+1))) :
    terminalClasses L J v n (homologyMap (onSections (X := X) F m c J E t) (n+1)
      (cyclesRepresentative m X n z)) =
    carry F (shiftClass.{2} (big_onlyFirst m) n) (sectionMap X L v F t z)
      (coefficientMap m F c) := by
  rw [← representative_eq]
  exact onSections_carry m X L v F c J t (shiftClass_spliced _) (shiftClass_spliced _) n z
end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
