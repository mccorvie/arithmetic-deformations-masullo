module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution_Comparison
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-!
# Comparing spliced cycle sequences

Paper: Complete I.3.5.3.2–3, pp. 103–104. A morphism out of the exact image of a
complex gives a ladder of short exact sequences. Splicing that ladder transports
the class by the map on first cohomology. This uses only the actual differentials,
including the unsigned differentials of the augmented resolution.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution

open CategoryTheory Limits Abelian HomologicalComplex Support

universe v u w a b r
variable {A : Type u} [Category.{v} A] [Abelian A]
  {D : Type b} [Category.{a} D] [Abelian D]
  {T : CochainComplex A ℕ} {U : CochainComplex D ℕ}

/-- The degree-zero and successor equations for splicing the exact cycle sequences.
The last map in degree zero is the projection to first cohomology. -/
@[expose] def Spliced [HasExt.{w} A] (e : ∀ n : ℕ, Ext.{w} (T.cycles (n+1)) (T.homology 1) n) : Prop :=
  e 0 = Ext.mk₀ (T.homologyπ 1) ∧ ∀ n : ℕ,
    ∃ (z : T.iCycles (n+1) ≫ T.toCycles (n+1) (n+2) = 0)
      (h : (ShortComplex.mk _ _ z).ShortExact),
      e (n+1) = h.extClass.comp (e n) (add_comm 1 n)

variable (F : A ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (φ : (F.mapHomologicalComplex _).obj T ⟶ U)

/-- Apply the functor to cycles and then apply the given comparison. -/
@[expose] def mapCycle (i : ℕ) : F.obj (T.cycles i) ⟶ U.cycles i :=
  ((T.sc i).mapCyclesIso F).inv ≫ cyclesMap φ i

theorem mapCycle_i (i : ℕ) :
    mapCycle F φ i ≫ U.iCycles i = F.map (T.iCycles i) ≫ φ.f i := by
  rw [mapCycle, Category.assoc, cyclesMap_i, ← Category.assoc]
  exact congrArg (· ≫ φ.f i) ((T.sc i).mapCyclesIso_inv_comp_iCycles F)

theorem toCycles_mapCycle (i : ℕ) :
    F.map (T.toCycles i (i+1)) ≫ mapCycle F φ (i+1) = φ.f i ≫ U.toCycles i (i+1) := by
  rw [← cancel_mono (U.iCycles (i+1)), Category.assoc, mapCycle_i, ← Category.assoc,
    ← F.map_comp, toCycles_i, Category.assoc, toCycles_i, φ.comm]
  rfl

theorem mapCycle_π (i : ℕ) :
    mapCycle F φ i ≫ U.homologyπ i =
      F.map (T.homologyπ i) ≫ ((T.sc i).mapHomologyIso F).inv ≫ homologyMap φ i := by
  rw [mapCycle, Category.assoc, ← homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ homologyMap φ i) ((T.sc i).π_comp_mapHomologyIso_inv F).symm

variable [HasExt.{w} A] [HasExt.{r} D]

section
private theorem step {S R : ShortComplex D} (hs : S.ShortExact) (hr : R.ShortExact)
    (f : S ⟶ R) {X Y : D} (a : X ⟶ Y) {n : ℕ} (x : Ext.{r} S.X₁ X n)
    (y : Ext.{r} R.X₁ Y n)
    (h : x.comp (Ext.mk₀ a) (add_zero n) = (Ext.mk₀ f.τ₁).comp y (zero_add n)) :
    (hs.extClass.comp x (add_comm 1 n)).comp (Ext.mk₀ a) (add_zero _) =
      (Ext.mk₀ f.τ₃).comp (hr.extClass.comp y (add_comm 1 n)) (zero_add _) := by
  rw [Ext.comp_assoc_of_third_deg_zero, h, ← Ext.comp_assoc_of_second_deg_zero,
    hs.extClass_naturality hr f]
  exact Ext.comp_assoc _ _ _ _ _ (add_comm 1 n)
end

/-- Naturality of the whole extension for an arbitrary exact functor and cochain arrow. -/
theorem spliced_map {e : ∀ n : ℕ, Ext.{w} (T.cycles (n+1)) (T.homology 1) n}
    {d : ∀ n : ℕ, Ext.{r} (U.cycles (n+1)) (U.homology 1) n}
    (he : Spliced e) (hd : Spliced d) (n : ℕ) :
    ((e n).mapExactFunctor F).comp
      (Ext.mk₀ (((T.sc 1).mapHomologyIso F).inv ≫ homologyMap φ 1)) (add_zero n) =
    (Ext.mk₀ (mapCycle F φ (n+1))).comp (d n) (zero_add n) := by
  induction n with
  | zero =>
    rw [he.1, hd.1, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, mapCycle_π]
  | succ n ih =>
    obtain ⟨z, h, hx⟩ := he.2 n
    obtain ⟨v, k, hy⟩ := hd.2 n
    let f : (ShortComplex.mk _ _ z).map F ⟶ ShortComplex.mk _ _ v :=
      { τ₁ := mapCycle F φ (n+1)
        τ₂ := φ.f (n+1)
        τ₃ := mapCycle F φ (n+2)
        comm₁₂ := mapCycle_i F φ (n+1)
        comm₂₃ := (toCycles_mapCycle F φ (n+1)).symm }
    rw [hx, hy, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact step (h.map_of_exact F) k f _ _ _ ih

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
