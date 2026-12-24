module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralExact
public import StacksFrontier.AlgebraicGeometry.DeRham.Functoriality

/-! # Resolution-level pullback on the second page of (I.3.1.4.7)

The geometric condition shared by the construction of pullbacks and the
naturality theorem, Complete Proposition I.3.1.4.2, p. 81.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADIV.Interpolation

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "upN" => ComplexShape.embeddingUpNat

section Forms

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The sheaf of relative forms in cochain degree
zero used in `hodgeTateTerm`. -/
@[expose] def hodgeTateFormsInDegreeZero (j : ℕ) :
    CochainComplex (_root_.SheafOfModules.{0} (formBaseRing s)) ℕ :=
  (CochainComplex.single₀ _).obj ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j)

end Forms

local notation "res[" s "," j "]" => Exists.choose (formResolution s (hodgeTateFormsInDegreeZero s j))
local notation "aug[" s "," j "]" =>
  Exists.choose (And.right (Exists.choose_spec (formResolution s (hodgeTateFormsInDegreeZero s j))))
section Forms

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The complex of `O`-linear global sections of
the chosen resolution before passing to the derived category in `hodgeTateTerm`. -/
@[expose] def hodgeTateFormsResolutionSections (j : ℕ) : CochainComplex (ModuleCat.{0} O) ℤ :=
  let F := _root_.SheafOfModules.evaluation (formBaseRing s) (op ⊤) ⋙
    ModuleCat.restrictScalars (HodgeTateSpectral.globalAction s)
  letI : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  (F.mapHomologicalComplex (.up ℤ)).obj (res[s,j].extend upN)

/-- Passing the section complex to the derived category gives the hypercohomology used in the
printed second page. Both use the same injective resolution. -/
theorem hodgeTateFormsResolutionSections_derived (j : ℕ) :
    DerivedCategory.Q.obj (hodgeTateFormsResolutionSections s j) =
      HodgeTateSpectral.resolvedHypercohomology s (hodgeTateFormsInDegreeZero s j) := by
  rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. A map of the cohomology of the chosen injective
resolutions of the sheaves of forms is induced by geometric pullback if it lifts the canonical
map on forms to a chain map into the direct image of the target resolution. The map on forms is
`Scheme.Hom.deRhamFormsPushforwardHom`. The second equation reads the lift on global sections
with its `O`-linear structure. -/
@[expose] def IsFormsResolutionPullback (w : f ≫ s = t ≫ 𝟙 _) (j : ℕ)
    (v : hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j) : Prop :=
  let u := (RingedSpaceModuleAdjunction.opensMap f.toLRSHom.toShHom).op
  let F := (_root_.SheafOfModules.forget.{0} (formBaseRing s) ⋙
    PresheafOfModules.toPresheaf (formBaseRing s).obj).mapHomologicalComplex (.up ℕ)
  let G := (_root_.SheafOfModules.forget.{0} (formBaseRing t) ⋙
    PresheafOfModules.toPresheaf (formBaseRing t).obj ⋙
    (Functor.whiskeringLeft _ _ _).obj u).mapHomologicalComplex (.up ℕ)
  ∃ b : F.obj res[s,j] ⟶ G.obj res[t,j],
    (∀ (U : X.Opensᵒᵖ) (x : ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j).val.obj U),
      let a := HomologicalComplex.singleObjXSelf (.up ℕ) 0
        ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j)
      let a' := HomologicalComplex.singleObjXSelf (.up ℕ) 0
        ((_root_.Masullo.ADIV.relativeDeRhamComplex t).X j)
      let x' := ((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val.app U x
      ((b.f 0).app U) ((aug[s,j].f 0).val.app U (a.inv.val.app U x)) =
        (aug[t,j].f 0).val.app (u.obj U) (a'.inv.val.app (u.obj U) x')) ∧
    ∀ (k : ℕ) (x : (res[s,j].X k).val.obj (op ⊤)),
      let a := res[s,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
      let a' := res[t,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
      ((b.f k).app (op ⊤)) x =
        (res[t,j].X k).val.map (homOfLE (show (u.obj (op ⊤)).unop ≤ ⊤ from le_top)).op
          (a'.hom.val.app (op ⊤) (v.f (k : ℤ) (a.inv.val.app (op ⊤) x)))

end Forms

end Masullo.ADII.Hab.PrimePower
