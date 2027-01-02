module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Families

/-!
# Two comparisons of diagrams of complexes

Paper: Complete Theorem II.3.8.2.1, p. 208. Compare the actual restriction on sections and that on alternating Čech cochains by a common target.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

open TauCeti HomologicalComplex HodgeTateChart Prismatic CechCochains
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}

local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)

/-- Roos complexes before forming the complex of diagrams. -/
@[expose] def sectionModels (V : J ⥤ (PadicFormalTarget P)ᵒᵖ) :
    J ⥤ CochainComplex (ModuleCat.{u + 1} P.obj.carrier) ℕ where
  obj i := sectionObjC P (V.obj i).unop
  map a := sectionMapC P (V.map a).unop
  map_id i := by rw [V.map_id, unop_id, section_id]
  map_comp a b := by rw [V.map_comp, unop_comp, section_comp]

/-- Alternating cochains of the algebras with the same coefficient universe as sections. -/
@[expose] def cofaceModels {R : Type u} [CommRing R]
    (D : J ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ :=
  D ⋙ affineCochains R ⋙ (ModuleCat.uliftFunctor.{u + 1,u} R).mapHomologicalComplex (.up ℕ)

namespace FrameFamily
variable (F : FrameFamily V D)
  {i j k : J}

local notation "e₀" i:arg => CategoryTheory.Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "r₀" a:arg => NatTrans.app (FrameFamily.change F a) ⦋0⦌
local notation "δ" i:arg => deltaRings P (FrameFamily.Y F i)

/-- Restrict sections first to the chosen targets and then to rooted strings. -/
@[expose] def fromSections : sectionModels V ⟶ F.rootedDiagram where
  app i := sectionMapC P (F.cmp i).hom ≫ withRoots (e₀ i)
  naturality i j a := by
    have w := withRoots_pull (F.u a) (F.change a)
    have h : sectionMapC P (V.map a).unop ≫ sectionMapC P (F.cmp j).hom =
        sectionMapC P (F.cmp i).hom ≫ sectionMapC P (F.u a) := by
      rw [← section_comp, ← section_comp, F.natural]
    exact (Category.assoc _ _ (withRoots (e₀ j))).symm.trans <|
      (congrArg (fun x => x ≫ withRoots (e₀ j)) h).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (fun x => sectionMapC P (F.cmp i).hom ≫ x) w.symm).trans <|
      (Category.assoc _ _ _).symm

theorem fromSections_quasiIso (i : J) : QuasiIso (F.fromSections.app i) := by
  have : IsIso (sectionMapC P (F.cmp i).hom) :=
    ⟨sectionMapC P (F.cmp i).inv, by rw [← section_comp, Iso.inv_hom_id, section_id],
      by rw [← section_comp, Iso.hom_inv_id, section_id]⟩
  have := withRoots_quasiIso (F.nerve i)
  change QuasiIso (sectionMapC P (F.cmp i).hom ≫ withRoots (e₀ i))
  infer_instance

/-- Compare the algebra cochains with sections on the same rooted strings. -/
@[expose] def fromCofaces : cofaceModels D ⟶ F.rootedDiagram where
  app i := (F.cochains i).inv ≫ byRoots (F.nerve i)
  naturality i j a := by
    change HodgeTateChart.cechLin (D.map a) ≫ (F.cochains j).inv ≫ byRoots (F.nerve j) =
      ((F.cochains i).inv ≫ byRoots (F.nerve i)) ≫ rootedPull (F.u a) (r₀ a)
    rw [Category.assoc, byRoots_pull (F.u a) (F.change a) (F.nerve i) (F.nerve j),
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_epi (F.cochains i).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← F.equivariant, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

theorem fromCofaces_quasiIso (i : J) : QuasiIso (F.fromCofaces.app i) := by
  have := byRoots_quasiIso (F.nerve i)
  change QuasiIso ((F.cochains i).inv ≫ byRoots (F.nerve i))
  infer_instance

end FrameFamily

end Masullo.ADIV.PrimeComparison.MarkedDescent
