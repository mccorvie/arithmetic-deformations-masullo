module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Sites
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Local

/-!
# Punctured arc sections on affine tests

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

We evaluate the derived arc sections of a complex on formal models over `X` at the affine tests.

* `affineSections_local`: the result satisfies descent for the topology on affine tests.
* `affineUnit_isIso`: the restricted unit becomes an isomorphism after sheafification.
* `testRing_local` and `testRing_isIso`: descent and local isomorphisms for finite punctured arc
  covers of rings pass to the affine tests over `X`.

Together these determine the arc sections from data on rings (`affineSections_existsUnique`): if a
complex on rings has descent for finite punctured arc covers and receives a local isomorphism from
a presheaf which agrees with the given one on affine tests, then it computes the arc sections, by a
unique isomorphism compatible with the units.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard

universe u

section Large

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)

/-- Abelian presheaves on a site with small sets of arrows can be sheafified one universe up. -/
theorem sheafify_large : HasSheafify J AddCommGrpCat.{u+1} := inferInstance

/-- Complexes of abelian sheaves on such a site have K-injective resolutions. -/
theorem resolutions_large :
    TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{u+1}) := by
  have : EssentiallySmall.{u+1} C := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat.{u+1}
  infer_instance

end Large

attribute [local instance] sheafify_large resolutions_large

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Derived punctured arc sections, evaluated on affine tests over `X`. -/
@[expose] def affineSections :
    DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤
      DerivedCategory ((AffineTests X)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  arcSections X ⋙ (restrictPresheaf (testModel X)).mapDerivedCategory

/-- The unit of derived arc sheafification, evaluated on affine tests. -/
@[expose] def affineUnit : (restrictPresheaf (testModel X)).mapDerivedCategory ⟶ affineSections X :=
  Functor.whiskerRight (derivedReflection
    (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})).unit
      (restrictPresheaf (testModel X)).mapDerivedCategory

/-- Arc sections satisfy descent on affine tests. -/
theorem affineSections_local
    (M : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    IsLocalComplex (presheafToSheaf (testTopology X) AddCommGrpCat.{u+1})
      ((affineSections X).obj M) := by
  have := testModel_isDenseSubsite X
  exact local_restrict_dense (testModel X) (testTopology X) (nearbyArc X) _

/-- The unit of arc sections is a local isomorphism on affine tests. -/
theorem affineUnit_isIso
    (M : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})) :
    IsIso ((presheafToSheaf (testTopology X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      ((affineUnit X).app M)) := by
  have := testModel_isDenseSubsite X
  have : (testModel X).IsCocontinuous (testTopology X) (nearbyArc X) := inferInstance
  refine isIso_restrict.{u+1} (testModel X) (testTopology X) (nearbyArc X) _ ?_
  let b := derivedReflection (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})
  have h := derivedReflection_counit
    (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})
      ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.obj M)
  have e := b.left_triangle_components M
  have : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (b.unit.app M) ≫ b.counit.app _) := by
    rw [e]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ (b.counit.app _)

/-- A map of rings between tests, compatible with arrows of tests to a third one, comes from an
arrow of tests. -/
private theorem exists_lift {U V : AffineTests X} {y : StructuredArrow ((testRing X).obj V)
    (testRing X)} (g : V ⟶ U) (a : y.right ⟶ U) (f : (testRing X).obj V ⟶ (testRing X).obj y.right)
    (hf : f = y.hom)
    (h : 𝟙 _ ≫ (testRing X).map g = f ≫ (testRing X).map a) :
    Nonempty (StructuredArrow.mk (𝟙 ((testRing X).obj V)) ⟶ y) := by
  have hx (x : U.alg) : (AffineTests.mapAlg g).hom x =
      f.unop.hom ((AffineTests.mapAlg a).hom x) :=
    DFunLike.congr_fun (congrArg (fun q ↦ q.unop.hom) h) x
  let b : y.right.alg ⟶ V.alg := CommAlgCat.ofHom
    { f.unop.hom with
      commutes' := fun r ↦ by
        change f.unop.hom (algebraMap _ y.right.alg r) = algebraMap _ V.alg r
        rw [← (AffineTests.mapAlg a).hom.commutes, ← hx, (AffineTests.mapAlg g).hom.commutes] }
  have hb : AffineTests.mapAlg a ≫ b = AffineTests.mapAlg g :=
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ (hx x).symm)
  have hv : (testPoints X).map b y.right.unop.val = V.unop.val := by
    refine (congrArg ((testPoints X).map b) a.unop.map_val.symm).trans ?_
    refine ((testPoints X).map_comp_apply _ _ _).symm.trans ?_
    exact (congrArg (fun q ↦ (testPoints X).map q U.unop.val) hb).trans g.unop.map_val
  let k : V ⟶ y.right :=
    Quiver.Hom.op (show y.right.unop ⟶ V.unop from Functor.Elements.homMk b hv)
  refine ⟨StructuredArrow.homMk k ?_⟩
  exact (Category.id_comp _).trans hf

/-- Every component of the comma category of a ring over the affine tests has an initial object:
the ring itself, with the algebra structure and the map to `X` that it inherits. -/
private theorem testRing_initial (Y : CommRingCat.{u}ᵒᵖ) (x : StructuredArrow Y (testRing X)) :
    ∃ W : StructuredArrow Y (testRing X),
      (∀ {y : StructuredArrow Y (testRing X)}, (y ⟶ x) → Nonempty (W ⟶ y)) ∧
        ∀ {y : StructuredArrow Y (testRing X)} (q q' : W ⟶ y), q = q' := by
  obtain ⟨V, rfl, g, hg⟩ := exists_arrow X x.right Y x.hom
  rw [eqToHom_refl, Category.id_comp] at hg
  refine ⟨StructuredArrow.mk (𝟙 ((testRing X).obj V)), fun {y} a ↦ ?_, fun {y} q q' ↦ ?_⟩
  · have h : 𝟙 _ ≫ (testRing X).map g = y.hom ≫ (testRing X).map a.right := by
      rw [Category.id_comp, ← hg]
      exact (StructuredArrow.w a).symm
    exact exists_lift X g a.right y.hom rfl h
  · apply StructuredArrow.hom_ext
    have h : (testRing X).map q.right = (testRing X).map q'.right := by
      have h₁ := StructuredArrow.w q
      have h₂ := StructuredArrow.w q'
      exact (Category.id_comp _).symm.trans ((h₁.trans h₂.symm).trans (Category.id_comp _))
    apply AffineTests.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    exact DFunLike.congr_fun (congrArg (fun q ↦ q.unop.hom) h) z

/-- Descent for finite punctured arc covers of rings gives descent on affine tests. -/
theorem testRing_local {E : DerivedCategory (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})}
    (hE : IsLocalComplex (presheafToSheaf (familyTopology p) AddCommGrpCat.{u+1}) E) :
    IsLocalComplex (presheafToSheaf (testTopology X) AddCommGrpCat.{u+1})
      ((restrictPresheaf (testRing X)).mapDerivedCategory.obj E) := by
  have := testRing_isContinuous X
  exact local_restrict.{u+1} (testRing X) (testTopology X) (familyTopology p)
    (lan_exact.{u+1} (testRing X) (testRing_initial X)) hE

/-- Local isomorphisms for finite punctured arc covers of rings are local isomorphisms on affine
tests. -/
theorem testRing_isIso {E M : DerivedCategory (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})}
    (f : E ⟶ M) (hf : IsIso ((presheafToSheaf (familyTopology p)
      AddCommGrpCat.{u+1}).mapDerivedCategory.map f)) :
    IsIso ((presheafToSheaf (testTopology X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      ((restrictPresheaf (testRing X)).mapDerivedCategory.map f)) := by
  have := testRing_isContinuous X
  have := testRing_isCocontinuous X
  exact isIso_restrict.{u+1} (testRing X) (testTopology X) (familyTopology p) f hf

/-- Recognition of arc sections on affine tests from data on rings. -/
theorem affineSections_existsUnique
    (M : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}))
    {N E : DerivedCategory (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : N ⟶ E)
    (hE : IsLocalComplex (presheafToSheaf (familyTopology p) AddCommGrpCat.{u+1}) E)
    (hf : IsIso ((presheafToSheaf (familyTopology p)
      AddCommGrpCat.{u+1}).mapDerivedCategory.map f))
    (c : (restrictPresheaf (testModel X)).mapDerivedCategory.obj M ≅
      (restrictPresheaf (testRing X)).mapDerivedCategory.obj N) :
    ∃! e : (affineSections X).obj M ≅ (restrictPresheaf (testRing X)).mapDerivedCategory.obj E,
      (affineUnit X).app M ≫ e.hom =
        c.hom ≫ (restrictPresheaf (testRing X)).mapDerivedCategory.map f := by
  refine existsUnique_iso (sheafificationAdjunction (testTopology X) AddCommGrpCat.{u+1}) _ _
    (affineUnit_isIso X M) ?_ (affineSections_local X M) (testRing_local X hE)
  have := testRing_isIso X f hf
  rw [Functor.map_comp]
  infer_instance

end Masullo.Foundations.PrismaticSite.ArcTopology
