module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Lift
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
# Acyclicity after forgetting scalars

Paper: Complete Theorem II.3.8.2.1, p. 208. Adapt the coinduction argument of
CrystallineFiniteComparison.ChartAcyclic to the forgetful functor to abelian groups.
This does not require the coefficient ring to be torsion-free.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
open CategoryTheory CategoryTheory.Limits
open OpenDescent Evaluation
attribute [local instance] HasDerivedCategory.standard largeModules_limits
  abelianDiagrams_injectives abelianLimit_additive
universe u
private theorem abProjectives : EnoughProjectives AddCommGrpCat.{u+1} :=
  (forget₂ (ModuleCat.{u+1} ℤ) AddCommGrpCat.{u+1}).asEquivalence.enoughProjectives_iff.mp
    ModuleCat.enoughProjectives
attribute [local instance] abProjectives

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem discreteProjective {S : Type u} (D : Discrete S ⥤ AddCommGrpCat.{u+1})
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

private theorem coproduct_projective {J : Type u} (P : AddCommGrpCat.{u+1}) [Projective P] :
    Projective (∐ fun _ : J => P) where
  factors f e _ := by
    let g := fun _ : J => P
    refine ⟨Sigma.desc fun j => Projective.factorThru (Sigma.ι g j ≫ f) e, ?_⟩
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type u} {C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C)
    {R : (Discrete S ⥤ AddCommGrpCat.{u+1}) ⥤ (C ⥤ AddCommGrpCat.{u+1})}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (AddCommGrpCat.{u+1}) W ⋙
      (Functor.whiskeringLeft _ _ (AddCommGrpCat.{u+1})).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact coproduct_projective (J := W ⟶ d.obj i) P
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (AddCommGrpCat.{u+1}) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

private theorem chartCoinduced_acyclic {S C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (M : Discrete S ⥤ AddCommGrpCat.{u+1}) :
    let T := lim (J := C) (C := AddCommGrpCat.{u+1})
    letI : (Functor.const C (C := AddCommGrpCat.{u+1})).Additive := ⟨by intros; rfl⟩
    letI : T.Additive := constLimAdj.right_adjoint_additive
    T.rightAcyclic (d.ran.obj M) := by
  intro T
  let : (Functor.const C (C := AddCommGrpCat.{u+1})).Additive := ⟨by intros; rfl⟩
  let : T.Additive := constLimAdj.right_adjoint_additive
  let a := d.ranAdjunction (AddCommGrpCat.{u+1})
  let R : (Discrete S ⥤ AddCommGrpCat.{u+1}) ⥤ _ := d.ran
  have : R.Additive := a.right_adjoint_additive
  have : PreservesFiniteColimits R := exactCoinduced d a
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  let L := Functor.const C (C := AddCommGrpCat.{u+1}) ⋙
    (Functor.whiskeringLeft _ _ (AddCommGrpCat.{u+1})).obj d
  have : L.PreservesProjectiveObjects := by
    constructor
    intro P hP
    exact discreteProjective _ (fun _ => hP)
  have : (R ⋙ T).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      (constLimAdj.comp a)
  have := (R ⋙ T).preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits (R ⋙ T) := (R ⋙ T).preservesFiniteColimits_of_preservesHomology
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (R.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app R T M n
    (fun q hq _ => R.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((R ⋙ T).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge R T n).app M))

/-- An injective module diagram has acyclic underlying diagram of groups. -/
theorem forget_acyclic {C : Type u} [SmallCategory C] {S : Type u} [CommRing S]
    (M : C ⥤ ModuleCat.{u+1} S) [Injective M] :
    lim.rightAcyclic (M ⋙ forget₂ _ AddCommGrpCat.{u+1}) := by
  let T := lim (J := C) (C := AddCommGrpCat.{u+1})
  let U := forget₂ (ModuleCat.{u+1} S) AddCommGrpCat.{u+1}
  let d : Discrete C ⥤ C := Discrete.functor id
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} S)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{u+1} S)
  have : Mono (a.unit.app M) := a.unit_mono_of_L_faithful M
  let V := (Functor.whiskeringRight C _ _).obj U
  let e := (Functor.ranCompIsoOfPreserves U d).app (d ⋙ M)
  have ha : T.rightAcyclic (V.obj (d.ran.obj (d ⋙ M))) :=
    T.rightAcyclic.prop_of_iso e.symm (chartCoinduced_acyclic d ((d ⋙ M) ⋙ U))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro n hn
  let L := V ⋙ T.rightDerived n
  have hm : Mono (L.map (a.unit.app M)) := mono_of_mono_fac
    (show L.map (a.unit.app M) ≫ L.map (Injective.factorThru (𝟙 M) (a.unit.app M)) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map (a.unit.app M))
    ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp ha n hn)

section QuasiIso

variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- Conservativity of forgetting scalars reduces the strict comparison of limits to
a quasi-isomorphism between bounded below complexes of limit-acyclic abelian diagrams. -/
theorem limit_quasiIso {K L : CochainComplex (C ⥤ ModuleCat.{u+1} S) ℤ}
    (a : K ⟶ L) [QuasiIso a] (hk : CochainComplex.plus _ K) (hl : CochainComplex.plus _ L)
    (hK : ∀ i, lim.rightAcyclic (K.X i ⋙ forget₂ _ AddCommGrpCat.{u+1}))
    (hL : ∀ i, Injective (L.X i)) :
    QuasiIso ((mc lim).map a) := by
  let U := forget₂ (ModuleCat.{u+1} S) AddCommGrpCat.{u+1}
  let W := (Functor.whiskeringRight C _ _).obj U
  have ha : QuasiIso ((mc W).map a) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro c
    exact inferInstanceAs (QuasiIso ((mc U).map
      ((mc ((evaluation C _).obj c)).map a)))
  obtain ⟨i, hi⟩ := hk
  obtain ⟨j, hj⟩ := hl
  have h := lim.quasiIso_mapHomologicalComplex_of_rightAcyclic ((mc W).map a)
    ⟨i, inferInstance⟩ ⟨j, inferInstance⟩ hK (fun n => forget_acyclic (L.X n))
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).mp
  let e : lim ⋙ U ≅ W ⋙ lim := preservesLimitNatIso U
  let t := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_comp_right ((mc (lim ⋙ U)).map a) (t.hom.app L)).mp (by
    erw [t.hom.naturality a]
    exact quasiIso_comp (t.hom.app K) ((mc lim).map ((mc W).map a)))

end QuasiIso

end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
