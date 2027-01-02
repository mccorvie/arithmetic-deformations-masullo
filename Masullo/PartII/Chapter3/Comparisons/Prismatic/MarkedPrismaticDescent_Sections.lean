module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Opens

/-!
# Global sections on the diagonal chart diagram

Paper: Complete Theorem II.3.8.2.1, p. 208. The indexing category includes the generators and their refinements.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

universe u

variable (p : Nat.Primes) [Fact p.val.Prime]
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "𝐏" => completedBP p N
local notation "B" => CompletedBase G p
local notation "ρ" => Spec.map (CommRingCat.ofHom (completedResidue G p))
local notation "g" => pullback.snd f ρ
local notation "v" => pullback.fst f ρ
local notation "Z" => adamsOver p N f

/-- The diagram of formal opens in the Adams pullback of X. -/
@[expose] def targets :
    (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ⥤ (PadicFormalTarget (𝐏))ᵒᵖ :=
  (family f v ⋙ completionChart (P := 𝐏) g).op ⋙ (forgetEt (Z)).op

/-- The restriction maps to the members of the cover. -/
@[expose] def augmentation :
    (Functor.const _).obj (op (Z)) ⟶ targets p f N :=
  chartCone (𝐏) (Z) (family f v ⋙ completionChart (P := 𝐏) g)

/-- The derived limit on the same category of opens with generators. -/
@[expose] def onOpens : DerivedCategory (ModuleCat.{u + 1} B) :=
  DerivedCategory.Plus.ι.obj ((diagramRlim (𝐏).obj.carrier _).obj
    (sectionDiagram (𝐏) (targets p f N)))

theorem augmentation_isIso [Smooth f] :
    IsIso (toRlim (𝐏) (targets p f N) (Z) (augmentation p f N)) :=
  have hs : Smooth g := inferInstance
  @isIso_toRlim_completion p.val _ 𝐏 _ g _ _ (family f v) hs (family_directed f N v)

/-- The prismatic sections on the Adams pullback are the limit of this diagram. -/
def sections [Smooth f] : RGammaDelta (𝐏) (Z) ≅ onOpens p f N :=
  @asIso _ _ _ _ (toRlim (𝐏) (targets p f N) (Z) (augmentation p f N)) (augmentation_isIso p f N)

variable (C : DiagonalChart f)

/-- Identify the completed open in the Adams pullback with the Adams pullback of the open. -/
@[expose] def memberIso :
    (schemeCompletion 𝐏).obj ((openOver (P := 𝐏) g).obj (v ⁻¹ᵁ C.U)) ≅
      adamsOver p N (C.U.ι ≫ f) :=
  (schemeCompletion 𝐏).mapIso (openFibreIso (P := 𝐏) f ρ C.U)

local notation "i" => op (op (AsSmall.up.obj C))

/-- Projection to one chart followed by identification with its Adams pullback. -/
@[expose] def project : onOpens p f N ⟶ RGammaDelta (𝐏) (adamsOver p N (C.U.ι ≫ f)) :=
  rlimAt (𝐏) (targets p f N) i ≫ deltaPullback (𝐏) (memberIso p f N C).inv

theorem memberIso_inclusion : (memberIso p f N C).hom ≫ adamsMap C.U.ι p N f =
    ((augmentation p f N).app i).unop := by
  have e := openFibreIso_inclusion (P := 𝐏) f ρ C.U
  exact ((schemeCompletion 𝐏).map_comp (openFibreIso (P := 𝐏) f ρ C.U).hom
    (fibreMap (P := 𝐏) f ρ C.U.ι)).symm.trans (congrArg (schemeCompletion 𝐏).map e)

theorem sections_project [Smooth f] :
    (sections p f N).hom ≫ project p f N C =
      deltaPullback (𝐏) (adamsMap C.U.ι p N f) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (toRlim_at (𝐏) (targets p f N) (Z) (augmentation p f N) i)).trans ?_
  refine (deltaPullback_comp (𝐏) _ _).symm.trans (congrArg (deltaPullback (𝐏)) ?_)
  apply (cancel_epi (memberIso p f N C).hom).mp
  exact (Iso.hom_inv_id_assoc (memberIso p f N C) _).trans (memberIso_inclusion p f N C).symm

section

/-- The global comparison on the entire diagram before any chart projection. -/
theorem sections_hom [Smooth f] :
    (sections p f N).hom = toRlim (𝐏) (targets p f N) (Z) (augmentation p f N) := by rfl

end

end Masullo.ADIV.PrimeComparison.MarkedDescent
