module

public import Masullo.PartI.Chapter2.Crystals.Charts
public import Masullo.PartI.Chapter2.Crystals.DerivedLimits
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
import Masullo.PartI.Chapter2.Crystals.Sections_Imports

/-! The derived sections of a crystal on the chart diagram: the right-hand side
`R lim_{(U,V)} Tot (a ↦ lim_r p₀^* M_{(U,V,r)})` of equation (I.2.2.1.1)
(Complete Proposition I.2.2.1.1, p. 57), and the left-hand side `R lim` over the whole chart
diagram. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits DerivedCategory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels

attribute [local instance] HasDerivedCategory.standard

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-- The index `(U, V, r, a)` as a functor of `(ℓ, a)` and `r`, with the transition maps
of the diagram (the variance of `Index` makes `r` and `a` covariant after `op`). -/
@[expose] def indexFunctor : (Label R × SimplexCategory) × (ℕ+)ᵒᵖ ⥤ (Index R)ᵒᵖ where
  obj p := Opposite.op ⟨⟨p.1.1, p.2.unop⟩, p.1.2⟩
  map {p q} f := Opposite.op ⟨⟨f.1.1, f.2.unop.le⟩, f.1.2⟩
  map_id p := by
    refine congrArg Opposite.op (Index.Hom.ext (Chart.Hom.ext ?_) rfl)
    rfl
  map_comp f g := by
    refine congrArg Opposite.op (Index.Hom.ext (Chart.Hom.ext ?_) rfl)
    rfl

variable {R}

/-- The diagram `((ℓ, a), r) ↦ M(ℓ, r, a)` of abelian groups underlying a presheaf of modules on
the chart diagram. -/
@[expose] def sectionsDiagram (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    (Label R × SimplexCategory) × (ℕ+)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  indexFunctor R ⋙ M.presheaf

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57. The
cosimplicial abelian group `a ↦ lim_r p₀^* M_{(U,V,r)}` (underived limit over the precision),
functorially in the label `(U, V)`. -/
@[expose] def sectionsCosimp (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    Label R ⥤ CosimplicialObject AddCommGrpCat.{0} :=
  Functor.curry.obj (Functor.curry.obj (sectionsDiagram M) ⋙
    lim (J := (ℕ+)ᵒᵖ) (C := AddCommGrpCat.{0}))

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57. The
complex `Tot(a ↦ lim_r p₀^* M_{(U,V,r)})` (alternating coface complex), functorially in
`(U, V)`. -/
@[expose] def sectionsTot (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    Label R ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
  sectionsCosimp M ⋙ AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{0}

/-- Paper: Complete Proposition I.2.2.1.1, equation (I.2.2.1.1), p. 57. The right
hand side `R lim_{(U,V)} Tot(a ↦ lim_r p₀^* M_{(U,V,r)})`. -/
@[expose] def crystalSectionsRHS (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    DerivedCategory AddCommGrpCat.{0} :=
  RlimComplex (sectionsTot M)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The derived sections `R Γ(ℳ)` of the sheaf
attached to a Cartesian module, modelled as the derived limit of the underlying diagram of
abelian groups over the whole chart diagram `(Index R)ᵒᵖ`. -/
@[expose] def crystalSectionsLHS (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    DerivedCategory AddCommGrpCat.{0} :=
  Rlim (J := (Index R)ᵒᵖ) M.presheaf

theorem crystalSectionsRHS_def (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    crystalSectionsRHS M = RlimComplex (sectionsTot M) := rfl

theorem crystalSectionsLHS_def (M : PresheafOfModulesOfCommRing.{0} (chartRings R)) :
    crystalSectionsLHS M = Rlim (J := (Index R)ᵒᵖ) M.presheaf := rfl

end Masullo.Complete.Crystals
