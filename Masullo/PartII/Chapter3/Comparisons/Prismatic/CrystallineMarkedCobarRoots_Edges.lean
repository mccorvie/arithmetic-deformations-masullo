module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Diagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Limit

/-!
# The two strict comparisons for the structure presheaf

Paper: Complete Theorem II.3.8.2.1, p. 208. Identify the two arrows on
the actual complexes of chart diagrams. For the first arrow the family
of chart restrictions includes the changes of affine presentation.
For the second use the cochain isomorphisms of the given family.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

namespace Placement

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c) {i j : J}
local notation "Φ" a:arg => Functor.op (siteMap (FrameFamily.u F a))
local notation "x₀" i:arg => Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "χ" a:arg => FrameFamily.change F a
local notation "R" => P.obj.carrier
local notation "mc" => CategoryTheory.Functor.mapHomologicalComplex (low R) (ComplexShape.up ℕ)
local notation "δ" => deltaPre P X
local notation "down" => CategoryTheory.Functor.obj (Functor.whiskeringRight J _ _) (mc)

theorem coefficientChange_delta (a : i ⟶ j) :
    T.coefficientChange (δ) a = HodgeTateChart.restrictCoefficient (F.u a) := by
  refine NatTrans.ext (funext fun Y => ?_)
  exact (T.coefficientChange_app (δ) a Y).trans (T.transport_delta a Y)

/-- On the structure presheaf the action on rooted cochains is the
original action, since the transport is trivial on the underlying modules. -/
theorem rows_delta_map (a : i ⟶ j) :
    ((down).obj (T.rows.obj (δ))).map a = F.rootedDiagram.map a := by
  refine congrArg (mc).map ((T.pull_change (δ) a).trans ?_)
  exact congrArg (fun e => roosPullComplex (reindex F a)
    (rootCoefficients (Φ a) e ((χ a).app ⦋0⦌))) (T.coefficientChange_delta a)

/-- Identity on the individual cochain modules of the rooted diagrams. -/
@[expose] def rowsIso : (down).obj (T.rows.obj (δ)) ≅ F.rootedDiagram :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun a =>
    (Category.comp_id _).trans ((T.rows_delta_map a).trans (Category.id_comp _).symm)

/-- Identify the common targets as complexes of chart diagrams. -/
@[expose] def rootedIso : T.rooted.obj (δ) ≅ transposeLarge R F.rootedDiagram :=
  (transpose R).mapIso T.rowsIso

/-- The strict cone defining the comparison with the sections diagram. -/
@[expose] def family (P : BP.{u} l) {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
    (X : PadicFormalTarget P) (c : (Functor.const J).obj (op X) ⟶ V) :
    (Functor.const J).obj (sectionObjC P X) ⟶ sectionModels V where
  app i := sectionMapC P (c.app i).unop
  naturality i j a := by
    have h : (c.app j).unop = (V.map a).unop ≫ (c.app i).unop :=
      (Category.comp_id _).symm.trans (congrArg Quiver.Hom.unop (c.naturality a))
    exact (Category.id_comp _).trans ((congrArg (sectionMapC P) h).trans (section_comp _ _))

/-- Evaluation of the strict limit map is the component of this cone. -/
theorem family_projection (n : ℕ) (i : J) :
    (familyComplex P V X c).f n ≫ limit.π ((sectionComplex P V).X n) i =
      (((transpose R).map (family P X c)).f n).app i :=
  familyComplex_π P V X c n i

theorem restriction_at (i : J) :
    (mc).map ((T.restrictionRows.app (δ)).app i) =
      sectionMapC P (T.incl i) ≫ withRoots (x₀ i) := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Global restriction is restriction to the family followed by the
specified map from sections. This equality holds before localization. -/
theorem restriction_fromSections :
    T.restriction.app (δ) ≫ T.rootedIso.hom =
      (transpose R).map (family P X c ≫ F.fromSections) := by
  apply HomologicalComplex.hom_ext
  intro n
  refine NatTrans.ext (funext fun i => ?_)
  have h : sectionMapC P (T.incl i) =
      sectionMapC P (c.app i).unop ≫ sectionMapC P (F.cmp i).hom :=
    (congrArg (sectionMapC P) (T.fac i).symm).trans (section_comp _ _)
  have e : (mc).map ((T.restrictionRows.app (δ)).app i) =
      (family P X c).app i ≫ F.fromSections.app i :=
    (T.restriction_at i).trans ((congrArg (· ≫ withRoots (x₀ i)) h).trans (Category.assoc _ _ _))
  exact congrArg (fun g => HomologicalComplex.Hom.f g n) e

theorem simplices_delta_map (a : i ⟶ j) :
    ((down).obj (T.simplices.obj (δ))).map a =
      HodgeTateChart.nerveRestriction (F.u a) (χ a) := by
  refine congrArg (mc).map (congrArg (alternatingCofaceMapComplex _).map
    ((T.substitute_change (δ) a).trans ?_))
  exact congrArg (nerveChange (Φ a) (χ a)) (T.coefficientChange_delta a)

/-- Use the cochains of the presentation, including their restriction law. -/
@[expose] def cofaceRowsIso : (down).obj (T.simplices.obj (δ)) ≅ cofaceModels D :=
  NatIso.ofComponents F.cochains fun {_i j} a =>
    (congrArg (· ≫ (F.cochains j).hom) (T.simplices_delta_map a)).trans (F.equivariant a)

/-- The coface model and the alternating complex on the restricted presheaf. -/
@[expose] def cofaceIso : T.alternating.obj (δ) ≅ transposeLarge R (cofaceModels D) :=
  (transpose R).mapIso T.cofaceRowsIso

/-- After the given inverse cochain identification the nerve evaluation
is precisely the comparison of the coface models. -/
theorem nerve_fromCofaces :
    T.cofaceIso.inv ≫ T.nerve.app (δ) ≫ T.rootedIso.hom =
      (transpose R).map F.fromCofaces := by
  apply HomologicalComplex.hom_ext
  intro n
  refine NatTrans.ext (funext fun i => ?_)
  rfl

end Placement

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
