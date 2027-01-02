module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityBase
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_TotalColimit
public import Mathlib.Algebra.Category.Grp.Colimits
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityColimit_Imports

/-!
# The colimit of integral étale cochains along a directed system of algebras

Paper: Complete Theorem I.3.5.3.2, p. 103. For a directed system of algebras over a ring we
form the termwise colimit of integral étale cochains after base change. It satisfies Čech
descent for faithfully flat étale maps, and it maps to the cochains on the base change of the
colimit algebra.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
open scoped Simplicial
universe u

section Pull

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of integral étale cochains along a map
of rings, in one degree. -/
@[expose] public def pull {R S : CommRingCat.{u}} (f : R ⟶ S) (q : ℕ) :
    (RigidValue.integral.obj R).X q →+ (RigidValue.integral.obj S).X q :=
  ((RigidValue.integral.map f).f q).hom

variable {R S T : CommRingCat.{u}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of cochains is functorial. -/
public theorem pull_pull (f : R ⟶ S) (g : S ⟶ T) (q : ℕ) (x : (RigidValue.integral.obj R).X q) :
    pull g q (pull f q x) = pull (f ≫ g) q x := by
  unfold pull
  rw [RigidValue.integral.map_comp]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of cochains along the identity. -/
public theorem pull_id (q : ℕ) (x : (RigidValue.integral.obj R).X q) : pull (𝟙 R) q x = x := by
  unfold pull
  rw [RigidValue.integral.map_id]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of cochains commutes with the
differential. -/
public theorem pull_d (f : R ⟶ S) (q r : ℕ) (x : (RigidValue.integral.obj R).X q) :
    pull f r ((RigidValue.integral.obj R).d q r x) =
      (RigidValue.integral.obj S).d q r (pull f q x) :=
  ArcRelative.map_d (RigidValue.integral.map f) q r x

end Pull

section Colimit
variable {A : CommRingCat.{u}} {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
  (Q : J ⥤ Under A)

private def system : J ⥤ Under A ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  Q ⋙ coprod.functor.flip ⋙
    (Functor.whiskeringRight _ _ _).obj (Under.forget A ⋙ RigidValue.integral)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The colimit of integral étale cochains after
base change along a directed system of algebras. -/
public def colimitCochains : Under A ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  colimit (system Q)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cochains at a finite stage define cochains in the
colimit. -/
public def stageMap (j : J) (X : Under A) (q : ℕ) :
    (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q →+ ((colimitCochains Q).obj X).X q :=
  (((colimit.ι (system Q) j).app X).f q).hom

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Compatibility with the differential. -/
public theorem stageMap_d (j : J) (X : Under A) (q r : ℕ)
    (x : (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q) :
    stageMap Q j X r ((RigidValue.integral.obj (X ⨿ Q.obj j).right).d q r x) =
      ((colimitCochains Q).obj X).d q r (stageMap Q j X q x) :=
  ArcRelative.map_d ((colimit.ι (system Q) j).app X) q r x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Compatibility with the transition maps. -/
public theorem stageMap_step {j k : J} (h : j ⟶ k) (X : Under A) (q : ℕ)
    (x : (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q) :
    stageMap Q k X q (pull (coprod.map (𝟙 X) (Q.map h)).right q x) = stageMap Q j X q x :=
  DFunLike.congr_fun (congrArg (fun t ↦ ((NatTrans.app t X).f q).hom)
    (colimit.w (system Q) h)) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Compatibility with maps of algebras. -/
public theorem stageMap_map (j : J) {X Y : Under A} (a : X ⟶ Y) (q : ℕ)
    (x : (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q) :
    ((colimitCochains Q).map a).f q (stageMap Q j X q x) =
      stageMap Q j Y q (pull (coprod.map a (𝟙 (Q.obj j))).right q x) :=
  (DFunLike.congr_fun (congrArg (fun t : ((system Q).obj j).obj X ⟶ (colimitCochains Q).obj Y ↦
    (t.f q).hom) ((colimit.ι (system Q) j).naturality a)) x).symm

private def valueLimit (X : Under A) (q : ℕ) :
    IsColimit (((evaluation _ _).obj X ⋙ eval _ (.up ℕ) q).mapCocone (colimit.cocone (system Q))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

private theorem forget_filtered : PreservesColimitsOfShape J (forget AddCommGrpCat.{u+1}) := by
  have := preservesFilteredColimitsOfSize_shrink.{u, u+1, u, u+1} (forget AddCommGrpCat.{u+1})
  exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits J

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Each cochain in the colimit comes from a stage. -/
public theorem stageMap_onto (X : Under A) (q : ℕ) (x : ((colimitCochains Q).obj X).X q) :
    ∃ (j : J) (y : _), stageMap Q j X q y = x := by
  have := forget_filtered (J := J)
  exact Concrete.isColimit_exists_rep _ (valueLimit Q X q) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A cochain which vanishes in the colimit vanishes
at a later stage. -/
public theorem stageMap_zero (j : J) (X : Under A) (q : ℕ)
    (x : (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q) (hx : stageMap Q j X q x = 0) :
    ∃ (k : J) (h : j ⟶ k), pull (coprod.map (𝟙 X) (Q.map h)).right q x = 0 := by
  have := forget_filtered (J := J)
  obtain ⟨k, h, h', e⟩ := Concrete.isColimit_exists_of_rep_eq _ (valueLimit Q X q)
    (i := j) (j := j) x 0 (hx.trans (map_zero (stageMap Q j X q)).symm)
  exact ⟨k, h, e.trans (map_zero _)⟩

variable {Q} (k : Cocone Q)

private def comparisonCocone : Cocone (system Q) where
  pt := baseChanged k.pt
  ι := { app := fun j ↦ Functor.whiskerRight (coprod.functor.flip.map (k.ι.app j))
          (Under.forget A ⋙ RigidValue.integral)
         naturality := fun i j h ↦ by
          have e := k.w h
          change Functor.whiskerRight (coprod.functor.flip.map (Q.map h)) _ ≫
            Functor.whiskerRight (coprod.functor.flip.map (k.ι.app j)) _ = _ ≫ 𝟙 _
          rw [Category.comp_id, ← Functor.whiskerRight_comp, ← Functor.map_comp, e] }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison of the colimit of cochains with
the cochains on the colimit algebra. -/
public def colimitCompare : colimitCochains Q ⟶ baseChanged k.pt :=
  colimit.desc (system Q) (comparisonCocone k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison on cochains from one stage. -/
public theorem colimitCompare_stage (j : J) (X : Under A) (q : ℕ)
    (x : (RigidValue.integral.obj (X ⨿ Q.obj j).right).X q) :
    ((colimitCompare k).app X).f q (stageMap Q j X q x) =
      pull (coprod.map (𝟙 X) (k.ι.app j)).right q x :=
  DFunLike.congr_fun (congrArg (fun t ↦ ((NatTrans.app t X).f q).hom)
    (colimit.ι_desc (comparisonCocone k) j)) x

variable (Q)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The colimit of integral étale cochains satisfies
Čech descent for faithfully flat étale maps. -/
public theorem colimitCochains_descends {X Y : Under A} (a : X ⟶ Y) (h₁ : a.right.hom.Etale)
    (h₂ : a.right.hom.FaithfullyFlat) : Descends (colimitCochains Q) (Arrow.mk a) := by
  let P := system Q
  let b : Arrow (Under A) := Arrow.mk a
  let K : J ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ := P ⋙ (evaluation _ _).obj X
  let D : J ⥤ SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
    P ⋙ (Functor.whiskeringLeft _ _ _).obj b.cechConerve
  let α : K ⋙ Functor.const SimplexCategory ⟶ D :=
    { app := fun j ↦ aug (P.obj j) b
      naturality := fun i j h ↦ NatTrans.ext (funext fun s ↦
        ((P.map h).naturality (b.augmentedCechConerve.hom.app s)).symm) }
  have hH (n : ℕ) : PreservesColimitsOfShape J
      (homologyFunctor AddCommGrpCat.{u+1} (.up ℕ) n) :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ n
  exact total_colimit α (fun j ↦ baseChanged_descends (Q.obj j) a h₁ h₂)
    (((evaluation _ _).obj X).mapCocone (colimit.cocone P))
    (((Functor.whiskeringLeft _ _ _).obj b.cechConerve).mapCocone (colimit.cocone P))
    (aug (colimitCochains Q) b)
    (fun j s ↦ (colimit.ι P j).naturality (b.augmentedCechConerve.hom.app s))
    (fun n ↦ ⟨isColimitOfPreserves _ (isColimitOfPreserves _ (colimit.isColimit P))⟩)
    (fun s n ↦ ⟨isColimitOfPreserves (homologyFunctor _ (.up ℕ) n)
      (isColimitOfPreserves ((evaluation _ _).obj (b.cechConerve.obj s)) (colimit.isColimit P))⟩)

end Colimit
end Masullo.Complete.BettiLattices.FormalGluing.Support
