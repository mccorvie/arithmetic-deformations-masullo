module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Splice
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial

/-!
# Evaluating a shifted injective resolution

Paper: Complete I.3.5.3.2–3, pp. 103–104. Use the spliced cycle sequences of the given
resolution itself to identify the cohomology of its sections with Ext. This fixes the
Yoneda convention in all degrees without choosing another resolution.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Limits Abelian HomologicalComplex Support

universe v u w a
variable {A : Type u} [Category.{v} A] [Abelian A]
  (E : A ⥤ AddCommGrpCat.{a}) [E.Additive] (T : CochainComplex A ℕ)

local notation "V" => Functor.obj (Functor.mapHomologicalComplex E (ComplexShape.up ℕ)) T

/-- Evaluate an actual cycle and include it in the cycles of the evaluated complex. -/
@[expose] def evalCycle (i : ℕ) : E.obj (T.cycles i) ⟶ (V).cycles i :=
  (V).liftCycles (E.map (T.iCycles i)) (i+1) (CochainComplex.next ℕ i)
    ((E.map_comp _ _).symm.trans ((congrArg E.map (T.iCycles_d i (i+1))).trans (E.map_zero _ _)))

theorem evalCycle_i (i : ℕ) : evalCycle E T i ≫ (V).iCycles i = E.map (T.iCycles i) :=
  liftCycles_i _ _ _ _ _

variable [PreservesFiniteLimits E]

section
private theorem evalCycle_iso (i : ℕ) : IsIso (evalCycle E T i) := by
  have h : Mono (evalCycle E T i ≫ (V).iCycles i) := by rw [evalCycle_i]; infer_instance
  have := mono_of_mono (evalCycle E T i) ((V).iCycles i)
  have l := KernelFork.mapIsLimit _ (T.cyclesIsKernel i (i+1) (CochainComplex.next ℕ i)) E
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' l ((V).iCycles i) ((V).iCycles_d i (i+1))
  have : IsSplitEpi (evalCycle E T i) := ⟨⟨g, by
    rw [← cancel_mono ((V).iCycles i), Category.assoc, evalCycle_i, Category.id_comp]
    exact hg⟩⟩
  exact isIso_of_mono_of_epi _
end

/-- Take the cohomology class after evaluation. -/
@[expose] def evalClass (i : ℕ) : E.obj (T.cycles i) ⟶ (V).homology i :=
  evalCycle E T i ≫ (V).homologyπ i

theorem evalClass_surjective (i : ℕ) : Function.Surjective (evalClass E T i) := by
  have := evalCycle_iso E T i
  rw [← AddCommGrpCat.epi_iff_surjective, evalClass]
  infer_instance

section
private theorem evalClass_zero (n : ℕ) (z : E.obj (T.cycles (n+1))) :
    evalClass E T (n+1) z = 0 ↔
      ∃ t : E.obj (T.X n), E.map (T.toCycles n (n+1)) t = z := by
  have h := evalCycle_iso E T (n+1)
  have hx : (ShortComplex.mk _ _ ((V).toCycles_comp_homologyπ n (n+1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((V).homologyIsCokernel n (n+1) (CochainComplex.prev_nat_succ n))
  have e : E.map (T.toCycles n (n+1)) ≫ evalCycle E T (n+1) = (V).toCycles n (n+1) := by
    rw [← cancel_mono ((V).iCycles (n+1)), Category.assoc, evalCycle_i, ← E.map_comp,
      toCycles_i, toCycles_i]
    rfl
  rw [ShortComplex.ab_exact_iff] at hx
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := hx (evalCycle E T (n+1) z) hz
    exact ⟨t, (AddCommGrpCat.mono_iff_injective _).mp
      (inferInstanceAs (Mono (evalCycle E T (n+1)))) ((ConcreteCategory.congr_hom e t).trans ht)⟩
  · rintro ⟨t, rfl⟩
    exact (ConcreteCategory.congr_hom (show E.map (T.toCycles n (n+1)) ≫ evalClass E T (n+1) = 0 by
      rw [evalClass, ← Category.assoc, e, toCycles_comp_homologyπ]) t)

private theorem descendClasses {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    (p : G →+ H) (q : G →+ K) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ z, p z = 0 ↔ q z = 0) :
    ∃ e : H ≃+ K, ∀ z, e (p z) = q z := by
  choose s hs using hp
  have w (x y : G) : p x = p y ↔ q x = q y := by
    simpa only [map_sub, sub_eq_zero] using h (x-y)
  have t (x : G) : q (s (p x)) = q x := (w _ _).mp (hs _)
  let f : H →+ K :=
    { toFun := fun b ↦ q (s b)
      map_zero' := by rw [← p.map_zero, t, q.map_zero]
      map_add' := by intros; rw [← q.map_add, ← w, hs, p.map_add, hs, hs] }
  have hf : Function.Bijective f := by
    constructor
    · intro b c hbc
      exact (hs b).symm.trans (((w _ _).mpr hbc).trans (hs c))
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨p x, t x⟩
  exact ⟨AddEquiv.ofBijective f hf, t⟩
end

/-- An additive representation of evaluation, for instance by the constant integers
at a terminal object. -/
structure Evaluation (P : A) where
  ev : ∀ X : A, (P ⟶ X) ≃+ E.obj X
  natural : ∀ {X Y : A} (f : P ⟶ X) (g : X ⟶ Y), ev Y (f ≫ g) = E.map g (ev X f)

variable [HasExt.{w} A] [EnoughInjectives A] {P Q : A} (R : Evaluation E P)
  (J : InjectiveResolution Q)
local notation "S" => shifted J.cocomplex
local notation "W" => Functor.obj (Functor.mapHomologicalComplex E (ComplexShape.up ℕ)) S

section
private theorem shiftSpec (n : ℕ) :
    Function.Surjective (fun y : P ⟶ (S).cycles (n+1) ↦
      (Ext.mk₀ y).comp (shiftClass.{w} (shifted_onlyFirst J) n) (zero_add n)) ∧
    ∀ y : P ⟶ (S).cycles (n+1),
      (Ext.mk₀ y).comp (shiftClass.{w} (shifted_onlyFirst J) n) (zero_add n) = 0 ↔
        ∃ t : P ⟶ (S).X n, t ≫ (S).toCycles n (n+1) = y := by
  have ht : TermsAcyclic.{w} (𝟭 A) P S := by
    intro i j
    have : Injective ((S).X i) := shifted_injective J.cocomplex i
    exact Ext.subsingleton_of_injective P ((S).X i) j
  have h := shift_spec.{w,w} (shifted_onlyFirst J) ht n
  rw [Stacks.ExtFunctorial.mapExactFunctor_id] at h
  exact h

private theorem resolutionClasses (n : ℕ) :
    ∃ e : (W).homology (n+1) ≃+ Ext.{w} P Q n, ∀ z,
      e (evalClass E S (n+1) z) =
        ((Ext.mk₀ ((R.ev _).symm z)).comp (shiftClass (shifted_onlyFirst J) n)
          (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) := by
  let q : E.obj ((S).cycles (n+1)) →+ Ext.{w} P Q n := AddMonoidHom.mk'
    (fun z ↦ ((Ext.mk₀ ((R.ev _).symm z)).comp (shiftClass (shifted_onlyFirst J) n)
      (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n))
    (by intros; rw [map_add, Ext.mk₀_add, Ext.add_comp, Ext.add_comp])
  obtain ⟨hs, hk⟩ := shiftSpec.{_,_,w} (P := P) J n
  refine descendClasses (evalClass E S (n+1)).hom q (evalClass_surjective _ _ _) ?_ ?_
  · intro y
    obtain ⟨f, hf⟩ := hs (y.comp (Ext.mk₀ (shiftedFirst J).inv) (add_zero n))
    refine ⟨R.ev _ f, ?_⟩
    change ((Ext.mk₀ ((R.ev _).symm (R.ev _ f))).comp (shiftClass (shifted_onlyFirst J) n)
      (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) = y
    dsimp only at hf
    rw [AddEquiv.symm_apply_apply, hf, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id]
  · intro z
    change evalClass E S (n+1) z = 0 ↔ (_ : Ext.{w} P _ n).comp
      (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) = 0
    rw [evalClass_zero]
    constructor
    · rintro ⟨t, rfl⟩
      rw [(hk _).mpr ⟨(R.ev _).symm t, by
        rw [AddEquiv.eq_symm_apply, R.natural, AddEquiv.apply_symm_apply]⟩, Ext.zero_comp]
    · intro h
      have H := congrArg (fun x : Ext.{w} P Q n ↦ x.comp (Ext.mk₀ (shiftedFirst J).inv)
        (add_zero n)) h
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
        Ext.comp_mk₀_id, Ext.zero_comp] at H
      obtain ⟨t, ht⟩ := (hk _).mp H
      exact ⟨R.ev _ t, by rw [← R.natural, ht, AddEquiv.apply_symm_apply]⟩
end

/-- Cohomology of the evaluated shifted resolution, with the splicing convention. -/
def resolutionEquiv (n : ℕ) : (W).homology (n+1) ≃+ Ext.{w} P Q n :=
  (resolutionClasses E R J n).choose

/-- Evaluation on cycles uses exactly the cycles of the given shifted resolution. -/
theorem resolutionEquiv_apply (n : ℕ) (z : E.obj ((S).cycles (n+1))) :
    resolutionEquiv E R J n (evalClass E S (n+1) z) =
      ((Ext.mk₀ ((R.ev _).symm z)).comp (shiftClass.{w} (shifted_onlyFirst J) n)
        (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) :=
  (resolutionClasses E R J n).choose_spec z

section
universe b c
variable {D : Type b} [Category.{c} D] [Abelian D] (G : D ⥤ AddCommGrpCat.{a}) [G.Additive]
  (F : D ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K : CochainComplex D ℕ} (φ : (F.mapHomologicalComplex _).obj K ⟶ T)
  (t : G ⟶ F ⋙ E)

local notation "ψ" => (NatTrans.app (NatTrans.mapHomologicalComplex t (ComplexShape.up ℕ)) K ≫
  CategoryTheory.Functor.map (Functor.mapHomologicalComplex E (ComplexShape.up ℕ)) φ)

omit [PreservesFiniteLimits E] [HasExt.{w} A] [EnoughInjectives A] in
/-- A section of a cycle maps to the section of its image under the comparison. -/
theorem evalClass_natural (i : ℕ) :
    evalClass G K i ≫ homologyMap ψ i =
      t.app (K.cycles i) ≫ E.map (mapCycle F φ i) ≫ evalClass E T i := by
  have h : evalCycle G K i ≫ cyclesMap ψ i =
      t.app (K.cycles i) ≫ E.map (mapCycle F φ i) ≫ evalCycle E T i := by
    rw [← cancel_mono ((V).iCycles i), Category.assoc, cyclesMap_i, ← Category.assoc,
      evalCycle_i, Category.assoc, Category.assoc, evalCycle_i, ← E.map_comp, mapCycle_i,
      E.map_comp, ← Category.assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.map (φ.f i))
      (t.naturality (K.iCycles i)))
  rw [evalClass, Category.assoc, homologyπ_naturality, ← Category.assoc, h,
    Category.assoc, Category.assoc, evalClass]
end

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
