module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportResult
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Comparing the two localization sequences
after totalization. The hypothesis on reduction concerns the total only. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

-- The finite antidiagonal argument of ArcTotalExact, here needed for arbitrary diagrams.
section
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

local notation "N" => ComplexShape.up ℕ
local notation "degree" => ComplexShape.π N N N

private theorem finite_degree (n : ℕ) : Finite ((degree) ⁻¹' {n}) := by
  rw [Set.finite_coe_iff]
  exact (Finset.antidiagonal n).finite_toSet.subset fun _ h ↦ Finset.mem_antidiagonal.mpr h

private theorem sum_exact {I : Type} [Finite I] (s : ShortComplex (Discrete I ⥤ C))
    (hs : ∀ i, (s.map ((evaluation _ _).obj i)).ShortExact) :
    (s.map colim).ShortExact := by
  have h : s.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
      (fun i ↦ (hs i).mono_f)) ((NatTrans.epi_iff_epi_app _).mpr (fun i ↦ (hs i).epi_g))
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun i ↦ ?_
    have hz := (ShortComplex.exact_iff_isZero_homology _).mp (hs i).exact
    exact hz.of_iso (s.mapHomologyIso ((evaluation _ _).obj i)).symm
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesFiniteLimits (colim (J := Discrete I) (C := C)) :=
    preservesFiniteLimits_of_natIso HasBiproductsOfShape.colimIsoLim.symm
  exact h.map_of_exact colim

private local instance total_zero : (totalCochains C).PreservesZeroMorphisms where
  map_zero D E := by
    apply HomologicalComplex.hom_ext
    intro n
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    erw [HomologicalComplex₂.ιTotal_map _ _ ((AlgebraicTopology.alternatingCofaceMapComplex _).map
      (0 : D ⟶ E)) N i.val.1 i.val.2 n i.property]
    exact (zero_comp).trans (comp_zero).symm

private theorem total_exact (s : ShortComplex (SimplexCategory ⥤ CochainComplex C ℕ))
    (hs : ∀ j, (s.map ((evaluation _ _).obj j)).ShortExact) :
    (s.map (totalCochains C)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let I := (degree) ⁻¹' {n}
  have : Finite I := finite_degree n
  let d (D : SimplexCategory ⥤ CochainComplex C ℕ) :=
    Discrete.functor (fun i : I ↦ (D.obj ⦋i.val.1⦌).X i.val.2)
  let S : ShortComplex (Discrete I ⥤ C) :=
    { X₁ := d s.X₁
      X₂ := d s.X₂
      X₃ := d s.X₃
      f := Discrete.natTrans fun i ↦ (s.f.app ⦋i.as.val.1⦌).f i.as.val.2
      g := Discrete.natTrans fun i ↦ (s.g.app ⦋i.as.val.1⦌).f i.as.val.2
      zero := NatTrans.ext (funext fun i ↦ congrArg (fun u ↦ u.f i.as.val.2)
        (NatTrans.congr_app s.zero ⦋i.as.val.1⦌)) }
  exact sum_exact S fun i ↦ (shortExact_iff_degreewise_shortExact _).mp
    (hs ⦋i.as.val.1⦌) i.as.val.2
end

section Comparison
attribute [local instance] total_zero
variable {W : Type*} [Category* W]
  {D E : SimplexCategory ⥤ W} (t : D ⟶ E)

/-- The map of totals obtained by restricting along a map of ring diagrams. -/
@[expose] def totalRestriction (P : W ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ)) :
    (totalCochains AddCommGrpCat.{u+1}).obj (D ⋙ P) ⟶ (totalCochains AddCommGrpCat.{u+1}).obj (E ⋙ P) :=
  (totalCochains AddCommGrpCat.{u+1}).map (Functor.whiskerRight t P)

private theorem square {P Q : W ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ)} (g : P ⟶ Q) :
    totalRestriction t P ≫ (totalCochains AddCommGrpCat.{u+1}).map (Functor.whiskerLeft E g) =
      (totalCochains AddCommGrpCat.{u+1}).map (Functor.whiskerLeft D g) ≫ totalRestriction t Q := by
  unfold totalRestriction
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (NatTrans.ext (funext fun j ↦ g.naturality (t.app j)))

private theorem right (S : ShortComplex (W ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ)))
    (h : ∀ w, (S.map ((evaluation _ _).obj w)).ShortExact)
    (hl : QuasiIso (totalRestriction t S.X₁)) (hm : QuasiIso (totalRestriction t S.X₂)) :
    QuasiIso (totalRestriction t S.X₃) := by
  let T (A : SimplexCategory ⥤ W) :=
    (S.map ((Functor.whiskeringLeft _ _ _).obj A)).map (totalCochains AddCommGrpCat.{u+1})
  have ht (A : SimplexCategory ⥤ W) : (T A).ShortExact :=
    total_exact _ fun j ↦ h (A.obj j)
  let f : T D ⟶ T E :=
    { τ₁ := totalRestriction t S.X₁
      τ₂ := totalRestriction t S.X₂
      τ₃ := totalRestriction t S.X₃
      comm₁₂ := square t S.f
      comm₂₃ := square t S.g }
  exact HomologySequence.quasiIso_τ₃ f (ht D) (ht E) hl hm
end Comparison

section Torsion
attribute [local instance] total_zero
open Support TorsionTotal
variable {C : Type (u+1)} [Category.{u} C] {X : C}
  {D : SimplexCategory ⥤ Cᵒᵖ} (a : (Functor.const SimplexCategory).obj (op X) ⟶ D)

private theorem aug_square {P Q : Cᵒᵖ ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ)} (s : P ⟶ Q) :
    s.app (op X) ≫ totalAugmentation (cechAug a Q) =
      totalAugmentation (cechAug a P) ≫ (totalCochains AddCommGrpCat.{u+1}).map (Functor.whiskerLeft D s) := by
  symm
  apply totalAugmentation_naturality
  exact NatTrans.ext (funext fun i ↦ s.naturality (a.app i))

private theorem torsion_descent (m : ℕ) (P : Cᵒᵖ ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ))
    (hd : ∀ Y, TorsionTotal.Divisible m (P.obj Y)) (hp : QuasiIso (totalAugmentation (cechAug a P))) :
    QuasiIso (totalAugmentation (cechAug a (P ⋙ part m AddCommGrpCat.{u+1}))) := by
  let f := Functor.whiskerLeft P (inclusion m AddCommGrpCat.{u+1})
  let g : P ⟶ P := m • 𝟙 P
  have hz : f ≫ g = 0 := NatTrans.ext (funext fun Y ↦ (TorsionTotal.sequence m (P.obj Y)).zero)
  let S := ShortComplex.mk f g hz
  let T := (S.map ((Functor.whiskeringLeft _ _ _).obj D)).map (totalCochains AddCommGrpCat.{u+1})
  let e : TorsionTotal.sequence m (P.obj (op X)) ⟶ T :=
    { τ₁ := totalAugmentation (cechAug a (P ⋙ part m AddCommGrpCat.{u+1}))
      τ₂ := totalAugmentation (cechAug a P)
      τ₃ := totalAugmentation (cechAug a P)
      comm₁₂ := (aug_square a f).symm
      comm₂₃ := (aug_square a g).symm }
  exact ArcTotalExact.left_quasi e (sequence_exact m _ (hd _))
    (total_exact _ fun n ↦ sequence_exact m _ (hd (D.obj n))) hp hp

/-- Finite cochains on arbitrary schemes, using the same big resolution as on affines. -/
@[expose] def sections (m : ℕ) : Scheme.{u}ᵒᵖ ⥤ (CochainComplex AddCommGrpCat.{u+1} ℕ) :=
  Big.evaluate integers.cocomplex ⋙ part m AddCommGrpCat.{u+1}

/-- The actual restriction to an étale Čech nerve computes the finite cochains. -/
theorem descent (m : ℕ) [NeZero m] {Y : Scheme.{u}} {B : SimplexCategory ⥤ Scheme.{u}ᵒᵖ}
    {b : (Functor.const SimplexCategory).obj (op Y) ⟶ B}
    (hb : IsCech B b)
    (hc : Sieve.generate (Presieve.singleton (b.app ⦋0⦌).unop) ∈ Scheme.etaleTopology Y) :
    QuasiIso (totalAugmentation (cechAug b (sections m))) := by
  unfold sections
  rw [Big.evaluate_asFunctor]
  refine torsion_descent b m (sect integers.cocomplex) ?_ (cech_injective hb hc _)
  intro V i
  exact epi_sections.{_,_,u+1} Scheme.etaleTopology m (NeZero.ne m) (integers.cocomplex.X i) V.unop
end Torsion

section Rings
variable (p m : ℕ) [NeZero m] (D : SimplexCategory ⥤ CommRingCat.{u})

/-- Completion on the supported term, including all simplicial degrees. -/
theorem support :
    QuasiIso (totalRestriction (Functor.whiskerLeft D (unit p)) (supported p (etale m))) :=
  TorsionTotal.total_map _ fun n ↦ Support.support_completion p m (D.obj n)

/-- The middle term uses the comparison with reduction only on totals. -/
theorem middle (h : QuasiIso (totalRestriction (Functor.whiskerLeft D (reduction p)) (etale m))) :
    QuasiIso (totalRestriction (Functor.whiskerLeft D (unit p)) (etale m)) := by
  let i := Functor.whiskerLeft D (Functor.whiskerRight (unit p) (Sharp.modFunctor p))
  let j := Functor.whiskerLeft (D ⋙ completion p) (reduction p)
  have hi : QuasiIso (totalRestriction i (etale m)) := by
    refine TorsionTotal.total_map _ fun n ↦ ?_
    have : IsIso ((Sharp.modFunctor p).map ((unit p).app (D.obj n))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (bijective p (D.obj n))
    change QuasiIso ((etale m).map ((Sharp.modFunctor p).map ((unit p).app (D.obj n))))
    infer_instance
  have hj : QuasiIso (totalRestriction j (etale m)) :=
    TorsionTotal.total_map _ fun n ↦ RigidDescent.rigidity_withoutArc p m (D.obj n)
  apply (quasiIso_iff_comp_right _ (totalRestriction j (etale m))).mp
  have w : totalRestriction (Functor.whiskerLeft D (unit p)) (etale m) ≫ totalRestriction j (etale m) =
      totalRestriction (Functor.whiskerLeft D (reduction p)) (etale m) ≫ totalRestriction i (etale m) := by
    unfold totalRestriction
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (NatTrans.ext (funext fun n ↦ ?_))
    exact ((etale m).map_comp _ _).symm.trans
      ((congrArg (etale m).map ((reduction p).naturality ((unit p).app (D.obj n)))).trans
        ((etale m).map_comp _ _))
  rw [w]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The restriction from the punctured
algebraic diagram to the punctured completed diagram is a quasi-isomorphism provided
reduction of the unpunctured diagram induces one on totals. -/
theorem punctured (h : QuasiIso (totalRestriction (Functor.whiskerLeft D (reduction p)) (etale m))) :
    QuasiIso (totalRestriction (Functor.whiskerLeft D (unit p)) (away p ⋙ etale m)) :=
  right _ (sequence p (etale m))
    (fun R ↦ (supported_exact p _ (etale_epi p m)).map_of_exact ((evaluation _ _).obj R))
    (support p m D) (middle p m D h)

end Rings
end Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
