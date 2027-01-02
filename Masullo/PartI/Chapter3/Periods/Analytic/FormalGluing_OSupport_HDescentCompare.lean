module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescentSite
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescentTwist
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCochains
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.HSitePrecoverage
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.ComparisonSituation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.HTorsionInverseImageComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.HTorsionCohomologyComparison
import StacksFrontier.Homology.CompositeCollapse
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. An injective resolution for the h topology computes
the torsion of the integral étale resolution over a base scheme. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open Stacks.ComparingTopologies
open scoped ZeroObject
universe u

section Shift
universe v w v' w'
variable {A : Type w} [Category.{v} A] [Abelian A] {B : Type w'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.Additive] (K : CochainComplex A ℕ)

private def shiftIso : ((T.mapHomologicalComplex (.up ℕ)).obj (shifted K)) ≅
    shifted ((T.mapHomologicalComplex (.up ℕ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun
    | 0 => (T.map_isZero (isZero_zero A)).iso (isZero_zero B)
    | n + 1 => Iso.refl (T.obj (K.X n))) (by
      rintro (_ | n) _ rfl
      · exact (T.map_isZero (isZero_zero A)).eq_of_src _ _
      · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        change (shifted ((T.mapHomologicalComplex (.up ℕ)).obj K)).d (n + 1) (n + 2) =
          T.map ((shifted K).d (n + 1) (n + 2))
        rw [shifted_d_succ, shifted_d_succ]
        rfl)
end Shift

section Coefficients
variable (m : ℕ)

private abbrev coeff (n : ℕ) : AddCommGrpCat.{u+1} := AddCommGrpCat.of (ULift.{u+1} (ZMod n))

private def red : coeff.{u} 0 ⟶ coeff.{u} m :=
  AddCommGrpCat.ofHom (AddMonoidHom.comp AddEquiv.ulift.symm.toAddMonoidHom
    ((Int.castAddHom (ZMod m)).comp AddEquiv.ulift.toAddMonoidHom))

private def val (x : coeff.{u} 0) : ℤ := (x : ULift.{u+1} (ZMod 0)).down

private theorem val_ext {x y : coeff.{u} 0} (h : val x = val y) : x = y := ULift.ext h

private theorem val_nsmul (x : coeff.{u} 0) : val (m • x) = (m : ℤ) * val x := by
  have h : val (m • x) = m • val x := rfl
  rw [h, nsmul_eq_mul]

private theorem red_apply (x : coeff.{u} 0) : red m x =
    (ULift.up ((val x : ℤ) : ZMod m) : ULift.{u+1} (ZMod m)) := rfl

private theorem red_zero : (m • 𝟙 (coeff.{u} 0)) ≫ red m = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change red m (m • x) = _
  rw [red_apply, val_nsmul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rfl

private theorem red_exact [NeZero m] : (ShortComplex.mk _ _ (red_zero.{u} m)).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    change red m x = _ at hx
    rw [red_apply] at hx
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg ULift.down hx)
    refine ⟨(ULift.up (c : ZMod 0) : ULift.{u+1} (ZMod 0)), val_ext ?_⟩
    exact (val_nsmul _ _).trans hc.symm
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y h
    have h' : val (m • x) = val (m • y) := congrArg val h
    rw [val_nsmul, val_nsmul] at h'
    have hm : ((m : ℤ)) ≠ 0 := by exact_mod_cast NeZero.ne m
    exact val_ext (mul_left_cancel₀ hm h')
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨c, hc⟩ := ZMod.intCast_surjective (y : ULift.{u+1} (ZMod m)).down
    exact ⟨(ULift.up (c : ZMod 0) : ULift.{u+1} (ZMod 0)), ULift.ext hc⟩

end Coefficients

section Compare
variable (B : BigHSite.{u}) (X : B.Schemes) (m : ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The h topology on schemes over `X`. -/
public abbrev fineTop : GrothendieckTopology (Over X) := B.precoverage.toGrothendieck.over X

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale topology on schemes over `X`. -/
public abbrev coarseTop : GrothendieckTopology (Over X) :=
  (hAssociatedBigEtaleSite B).topology.over X

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Forget the finer topology. -/
@[expose] public def coarsen : Sheaf (fineTop B X) AddCommGrpCat.{u+1} ⥤
    Sheaf (coarseTop B X) AddCommGrpCat.{u+1} :=
  abelianComparisonPushforward B.precoverage (hAssociatedBigEtaleSite B).precoverage
    (BigHSite.etalePrecoverage_le_precoverage B) X

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Forgetting the finer topology is additive. -/
public instance coarsen_additive : (coarsen B X).Additive := ⟨by intros; rfl⟩

private instance const_additive : (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}).Additive :=
  (constantSheafAdj (coarseTop B X) AddCommGrpCat.{u+1} Over.mkIdTerminal).left_adjoint_additive

private theorem const_exact [NeZero m] : ((ShortComplex.mk _ _ (red_zero.{u} m)).map
    (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1})).ShortExact := by
  have : PreservesFiniteLimits (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}) := by
    unfold constantSheaf
    infer_instance
  have : PreservesFiniteColimits (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}) := by
    unfold constantSheaf
    infer_instance
  exact (red_exact m).map_of_exact _

private theorem exists_transport {C : Type*} [Category* C] [Abelian C] {Y Z : C} (e : Y ≅ Z)
    (R : InjectiveResolution Y) : ∃ R' : InjectiveResolution Z, R'.cocomplex = R.cocomplex :=
  ⟨{ cocomplex := R.cocomplex
     ι := (CochainComplex.single₀ C).map e.inv ≫ R.ι }, rfl⟩

private theorem exists_resolution [NeZero m] :
    ∃ (J : CochainComplex (Sheaf (fineTop B X) AddCommGrpCat.{u+1}) ℕ) (_ : ∀ n, Injective (J.X n))
      (R : InjectiveResolution ((constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}).obj
        (coeff.{u} m))),
      R.cocomplex = ((coarsen B X).mapHomologicalComplex (.up ℕ)).obj J := by
  let E := hAssociatedBigEtaleSite B
  let F₀ := (constantSheaf (SmallEtale.topology E X.obj X.property) AddCommGrpCat.{u+1}).obj
    (coeff.{u} m)
  have hA : IsAddTorsion (coeff.{u} m) := fun x ↦ by
    have : Finite (coeff.{u} m) := inferInstanceAs (Finite (ULift.{u+1} (ZMod m)))
    exact isOfFinAddOrder_of_finite x
  have hF := Stacks.Torsion.torsionSheafProperty_constantSheaf_of_isAddTorsion
    (SmallEtale.topology E X.obj X.property) (coeff.{u} m) hA
  obtain ⟨h₁, h₂⟩ := hTorsionComparison_smallEtaleInclusion B X F₀ hF
  let F₁ := ((SmallEtale.inclusion E X.obj X.property).sheafPullback
    AddCommGrpCat.{u+1} (SmallEtale.topology E X.obj X.property) (coarseTop B X)).obj F₀
  let c : F₁ ≅ (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}).obj (coeff.{u} m) :=
    (Stacks.ExtAdjunction.constantSheafPullbackIso
      ((SmallEtale.inclusion E X.obj X.property).sheafAdjunctionContinuous
        AddCommGrpCat.{u+1} (SmallEtale.topology E X.obj X.property) (coarseTop B X))
      (SmallEtale.finalIsTerminal E X.obj X.property) Over.mkIdTerminal (Iso.refl _)).app _
  let G := (abelianComparisonPullback B.precoverage E.precoverage X).obj F₁
  let I := injectiveResolution G
  have h₃ : PreservesFiniteLimits (coarsen B X) := by unfold coarsen; infer_instance
  have h₄ : (coarsen B X).PreservesInjectiveObjects := by
    have := abelianComparisonPushforward_preservesInjectiveObjects B.precoverage E.precoverage
      (BigHSite.etalePrecoverage_le_precoverage B) X
    exact this
  let R := Stacks.RightDerivedComp.mapOfAcyclic (coarsen B X) I h₂
  obtain ⟨R', hR'⟩ := exists_transport ((asIso ((abelianComparisonAdjunction B.precoverage
    E.precoverage (BigHSite.etalePrecoverage_le_precoverage B) X).unit.app F₁)).symm ≪≫ c) R
  exact ⟨I.cocomplex, I.injective, R', hR'⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On étale sheaves over `X`, multiplication by `m`
on the restricted integral resolution factors as a homotopy equivalence followed by a termwise
split surjection. The kernel of the latter is a complex of injective sheaves for the h topology. -/
public theorem exists_compare [NeZero m] :
    ∃ (J : CochainComplex (Sheaf (fineTop B X) AddCommGrpCat.{u+1}) ℕ) (_ : ∀ n, Injective (J.X n))
      (F : CochainComplex (Sheaf (coarseTop B X) AddCommGrpCat.{u+1}) ℕ)
      (k : ((coarsen B X).mapHomologicalComplex (.up ℕ)).obj J ⟶ F)
      (r : F ⟶ ((slicedRestriction (hAssociatedBigEtaleSite B) X).mapHomologicalComplex
        (.up ℕ)).obj integers.cocomplex)
      (e : HomotopyEquiv (((slicedRestriction (hAssociatedBigEtaleSite B) X).mapHomologicalComplex
        (.up ℕ)).obj integers.cocomplex) F), e.hom ≫ r = m • 𝟙 _ ∧
      ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting := by
  have h₁ := slicedRestriction_homology (hAssociatedBigEtaleSite B) X
  have h₂ := slicedRestriction_injective (hAssociatedBigEtaleSite B) X
  obtain ⟨J, hJ, R, hR⟩ := exists_resolution B X m
  let I := (slicedRestriction (hAssociatedBigEtaleSite B) X).mapInjectiveResolution integers
  obtain ⟨I', hI⟩ := exists_transport
    (slicedConstant (hAssociatedBigEtaleSite B) X (coeff.{u} 0)).symm I
  let q := (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}).map (red.{u} m)
  have hq := const_exact B X m
  have e : (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}).map (m • 𝟙 (coeff.{u} 0)) =
      m • 𝟙 _ := by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have w : (m • 𝟙 _) ≫ q = 0 := by
    rw [← e, ← Functor.map_comp, red_zero, Functor.map_zero]
  let i : (ShortComplex.mk _ _ (red_zero.{u} m)).map
      (constantSheaf (coarseTop B X) AddCommGrpCat.{u+1}) ≅ ShortComplex.mk _ _ w :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (e.symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hq' : (ShortComplex.mk _ _ w).ShortExact := ShortComplex.shortExact_of_iso i hq
  obtain ⟨F, k, r, e, he, hs⟩ := exists_twist I' R m q w hq'
  have hK : ((coarsen B X).mapHomologicalComplex (.up ℕ)).obj (shifted J) ≅
      shifted R.cocomplex := by rw [hR]; exact shiftIso (coarsen B X) J
  have hI' : I'.cocomplex = ((slicedRestriction (hAssociatedBigEtaleSite B) X).mapHomologicalComplex
        (.up ℕ)).obj integers.cocomplex := hI
  revert e r
  rw [hI']
  intro r e he hs
  refine ⟨shifted J, fun n ↦ shifted_injective J n, F, hK.hom ≫ k, r, e, he, fun n ↦ ?_⟩
  obtain ⟨w, ⟨s⟩⟩ := hs n
  refine ⟨by rw [HomologicalComplex.comp_f, Category.assoc, w, comp_zero], ⟨?_⟩⟩
  exact s.ofIso (ShortComplex.isoMk ((HomologicalComplex.eval _ _ n).mapIso hK.symm) (Iso.refl _)
    (Iso.refl _) (by
      change hK.inv.f n ≫ (hK.hom ≫ k).f n = k.f n ≫ 𝟙 _
      rw [Category.comp_id, HomologicalComplex.comp_f, ← Category.assoc,
        ← HomologicalComplex.comp_f, hK.inv_hom_id, HomologicalComplex.id_f, Category.id_comp])
    ((Category.id_comp _).trans (Category.comp_id _).symm))

end Compare

end Masullo.Complete.BettiLattices.FormalGluing.Support
