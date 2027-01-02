module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Sections

/-!
# The principal formal opens on the basis diagram

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. We collect the
identification of the principal formal opens `D(f)` of the smooth affine model with the opens
`|f| = 1` of `affineGeneric c E`, for an arbitrary element `f` of `𝒪_C ⊗ E`, and specialize it to the
elements `LocalizedTower.equation c b` used by the localized Kummer towers.

* `principalFormalOpen_identification`: the open above `D(f)`, on points and as an adic space.
* `emptyOpen`, `zeroOpen`, `nilpotentOpen`: empty principal opens are initial objects.
* `chosenProIso`, `chosenSectionsIso`: the whole basis diagram for the elements `equation c b`.
* `chosenAugmentation`: the augmentation to be composed with functors on the principal opens.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TauCeti TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly
open Analytification AnalyticSite AnalyticEtale ProEtale
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory}

local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hD" => rigid_analytic (smoothModel c E)
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "𝓑" => principalOpens ψ

section Identification

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The element `f` of `𝒪_C ⊗ E` is
arbitrary. The comparison isomorphism of generic fibres carries the inverse image of `D(f)` under
specialization onto the image of `openInclusion c f`. The open subspace above `D(f)` is isomorphic to
`openFibre c f` by a unique isomorphism over `affineGeneric c E`. -/
theorem principalFormalOpen_identification (f : O ⊗[ℤ] E.obj) :
    (m).hom.base '' (specialization (smoothModel c E) ⁻¹' (principalOpen ψ f : Set _)) =
        Set.range (openInclusion c f).hom.base ∧
      ∃! i : (toAdic _).obj ((sp (smoothModel c E)).obj (principalFormal c f)) ≅ openFibre c f,
        i.hom ≫ openInclusion c f = ((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m := by
  refine ⟨specialization_image c f, modelOpenIso c f, modelOpenIso_inclusion c f, fun i hi => ?_⟩
  have := openInclusion_open c f
  exact Iso.ext ((cancel_mono (openInclusion c f)).mp (hi.trans (modelOpenIso_inclusion c f).symm))

end Identification

section Empty

/-- If `D(f)` is empty then the open `|f| = 1` is an initial object of the étale site. -/
theorem emptyOpen {f : O ⊗[ℤ] E.obj} (h : principalOpen ψ f = ⊥) :
    Nonempty (IsInitial (openObject c f)) :=
  emptyIsInitial hX _ (openFibre_isEmpty c h)

/-- The open defined by `f = 0` is empty. -/
theorem zeroOpen : Nonempty (IsInitial (openObject c (0 : O ⊗[ℤ] E.obj))) :=
  emptyOpen c (principalOpen_zero c)

/-- If `f` is nilpotent modulo `p` then the open `|f| = 1` is empty. -/
theorem nilpotentOpen (f : O ⊗[ℤ] E.obj) (N : ℕ) (h : (p.val : O ⊗[ℤ] E.obj) ∣ f ^ N) :
    Nonempty (IsInitial (openObject c f)) := emptyOpen c (principalOpen_eq_bot c f N h)

end Empty

section Chosen

variable (E)

/-- The opens `|f| = 1` for the elements `equation c b`, on the pro-étale site. -/
@[expose] def chosenProDiagram : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX :=
  chosenDiagram c E ⋙ ν_X _ hX

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The opens `|f| = 1` for the
elements `equation c b` and the diagram on which `principalSections` is computed. -/
@[expose] def chosenProIso : chosenProDiagram c E ⋙ proChange m hX hD ≅
    basisInclusion 𝓑 ⋙ ν_formal (smoothModel c E) :=
  basisProIso c (equation c) (equation_open c)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The complex
`principalSections` of the smooth affine model is computed on the opens `|f| = 1` of the affine
generic fibre for the elements `equation c b`. -/
@[expose] def chosenSectionsIso :
    diagramSections c (chosenProDiagram c E) ≅ principalSections c (smoothModel c E) :=
  principalSectionsIso c (equation c) (equation_open c)

variable {E}

/-- The augmentation of a functor on the principal opens to the opens `|f| = 1`, for the elements
`equation c b`. -/
@[expose] def chosenAugmentation (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (equation c b))) : T ⟶ chosenProDiagram c E :=
  basisAugmentation c (equation c) (equation_open c) T a

end Chosen

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
