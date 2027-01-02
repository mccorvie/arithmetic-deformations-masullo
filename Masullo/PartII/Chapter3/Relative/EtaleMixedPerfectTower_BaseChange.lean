module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Criterion
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.Limits.Perfect

/-!
# Base change in derived categories as a universal property

Complete, Part II, Theorem II.3.5.2.2, pp. 188–189. Let `σ : R → S` be a map of rings. A map
`a : X → Y` over `σ` in derived categories is a base change if every map `X → W` over `σ` factors
uniquely through it. This holds if and only if the transpose `X ⊗ᴸ_R S → Y` is an isomorphism.

* `restrictComp`: restriction of scalars along a composite.
* `IsBaseChange`, `isBaseChange_iff`: the universal property and the criterion by the transpose.
* `IsBaseChange.comp_iff`, `IsBaseChange.existsUnique_lift`: composition and lifting.
* `IsBaseChange.isPerfect`: a base change of a perfect object is perfect.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance] HasDerivedCategory.standard

local notation:max "res" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Restriction of scalars along `τ` and then along `σ` is restriction of scalars along `ρ = τ ∘ σ`. -/
@[expose] def restrictComp (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T) (h : τ.comp σ = ρ) :
    (ModuleCat.restrictScalars.{u} τ).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory ≅
        (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategory :=
  StacksDraft.DerivedInverseLimit.derivedRestrictScalarsComp.{u, u} σ τ ρ h.symm

variable {X X' : DerivedCategory (ModuleCat.{u} R)} {Y Y' : DerivedCategory (ModuleCat.{u} S)}
variable {Z : DerivedCategory (ModuleCat.{u} T)}

/-- A map `a : X → Y` over `σ : R → S` is a base change if every map from `X` over `σ` factors uniquely
through it. -/
@[expose] def IsBaseChange (σ : R →+* S) (a : X ⟶ (res σ).obj Y) : Prop :=
  ∀ W : DerivedCategory (ModuleCat.{u} S),
    Function.Bijective fun g : Y ⟶ W => a ≫ (res σ).map g

variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

/-- A map over `σ` is a base change if and only if its transpose `X ⊗ᴸ_R S → Y` is an isomorphism. -/
theorem isBaseChange_iff (a : X ⟶ (res σ).obj Y) :
    IsBaseChange σ a ↔ IsIso (scalarTranspose σ a) := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun W => ?_
  have e : (fun g : Y ⟶ W => scalarTranspose σ a ≫ g) =
      scalarTranspose σ ∘ fun g : Y ⟶ W => a ≫ (res σ).map g :=
    funext fun g => (scalarTranspose_postcomp σ a g).symm
  rw [e]
  exact (Function.Bijective.of_comp_iff' (((totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.homEquiv
    _ _).symm.bijective) _).symm

/-- The unit of derived extension of scalars is a base change. -/
theorem unit_isBaseChange (σ : R →+* S) (X : DerivedCategory (ModuleCat.{u} R)) :
    IsBaseChange σ ((totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.unit.app X) := fun W => by
  have e : (fun g : (totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj X ⟶ W =>
      (totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.unit.app X ≫ (res σ).map g) =
        (totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.homEquiv X W :=
    funext fun g => ((totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.homEquiv_unit _ _ g).symm
  rw [e]
  exact ((totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.homEquiv X W).bijective

/-- A base change determines the maps out of its target. -/
theorem IsBaseChange.hom_ext {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a) {W}
    {g g' : Y ⟶ W} (h : a ≫ (res σ).map g = a ≫ (res σ).map g') : g = g' := (ha W).injective h

private theorem comp_map (h : τ.comp σ = ρ) (a : X ⟶ (res σ).obj Y) (b : Y ⟶ (res τ).obj Z) {W}
    (g : Z ⟶ W) : (a ≫ (res σ).map b ≫ (restrictComp σ τ ρ h).hom.app Z) ≫ (res ρ).map g =
      (a ≫ (res σ).map (b ≫ (res τ).map g)) ≫ (restrictComp σ τ ρ h).hom.app W := by
  have e := (restrictComp σ τ ρ h).hom.naturality g
  rw [(res σ).map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← e,
    Functor.comp_map]

/-- Composition of base changes. If `a` is a base change along `σ`, then `b` is a base change along `τ`
if and only if the composite is a base change along `τ ∘ σ`. -/
theorem IsBaseChange.comp_iff (h : τ.comp σ = ρ) {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a)
    (b : Y ⟶ (res τ).obj Z) : IsBaseChange τ b ↔
      IsBaseChange ρ (a ≫ (res σ).map b ≫ (restrictComp σ τ ρ h).hom.app Z) := by
  refine forall_congr' fun W => ?_
  have hb : Function.Bijective fun q : X ⟶ (res σ).obj ((res τ).obj W) =>
      q ≫ (restrictComp σ τ ρ h).hom.app W :=
    ((Iso.homToEquiv ((restrictComp σ τ ρ h).app W)).bijective)
  have e : (fun g : Z ⟶ W => (a ≫ (res σ).map b ≫ (restrictComp σ τ ρ h).hom.app Z) ≫
      (res ρ).map g) = (fun q : X ⟶ (res σ).obj ((res τ).obj W) =>
        q ≫ (restrictComp σ τ ρ h).hom.app W) ∘ (fun k : Y ⟶ (res τ).obj W =>
          a ≫ (res σ).map k) ∘ fun g : Z ⟶ W => b ≫ (res τ).map g :=
    funext fun g => comp_map h a b g
  rw [e, Function.Bijective.of_comp_iff' hb, Function.Bijective.of_comp_iff' (ha _)]

/-- Every map from `X` over `τ ∘ σ` factors uniquely through a base change along `σ`. -/
theorem IsBaseChange.existsUnique_lift (h : τ.comp σ = ρ) {a : X ⟶ (res σ).obj Y}
    (ha : IsBaseChange σ a) (c : X ⟶ (res ρ).obj Z) :
    ∃! b : Y ⟶ (res τ).obj Z, a ≫ (res σ).map b ≫ (restrictComp σ τ ρ h).hom.app Z = c := by
  let e := (restrictComp σ τ ρ h).app Z
  obtain ⟨b, hb⟩ := (ha _).surjective (c ≫ e.inv)
  refine ⟨b, ?_, fun b' hb' => ha.hom_ext ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hb).trans
      ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) e.inv_hom_id).trans (Category.comp_id c))))
  · refine Eq.trans ?_ hb.symm
    exact (cancel_mono e.hom).mp ((Category.assoc _ _ _).trans (hb'.trans
      ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) e.inv_hom_id).trans
        (Category.comp_id c))).symm))

/-- If `a` and `u ≫ a` are base changes along `σ`, then `u` becomes an isomorphism after base change. -/
theorem IsBaseChange.isIso_extension {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a) (v : X' ⟶ X)
    (hv : IsBaseChange σ (v ≫ a)) : IsIso ((totalDerivedExtensionScalars.{u, u, 0} σ).functor.map v) := by
  have h₁ := (isBaseChange_iff a).mp ha
  have h₂ := (isBaseChange_iff _).mp hv
  rw [scalarTranspose_precomp] at h₂
  exact (isIso_comp_right_iff _ (scalarTranspose σ a)).mp h₂

/-- A map which is an isomorphism after base change along `σ`, followed by a base change, is a base
change. -/
theorem IsBaseChange.precomp {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a) (v : X' ⟶ X)
    (hv : IsIso ((totalDerivedExtensionScalars.{u, u, 0} σ).functor.map v)) :
    IsBaseChange σ (v ≫ a) := by
  have h₁ := (isBaseChange_iff a).mp ha
  rw [isBaseChange_iff, scalarTranspose_precomp]
  infer_instance

/-- A base change of a perfect object is perfect. -/
theorem IsBaseChange.isPerfect {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a)
    (hX : StacksDraft.Perfect.IsPerfect X) : StacksDraft.Perfect.IsPerfect Y :=
  StacksDraft.Perfect.isPerfect_of_iso
    (@asIso _ _ _ _ _ ((isBaseChange_iff a).mp ha)).symm
      (StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, 0} σ X hX)

/-- If `a` is a base change along `σ` and its target is perfect, then the derived extension of scalars of
the source is perfect. -/
theorem IsBaseChange.extension_isPerfect {a : X ⟶ (res σ).obj Y} (ha : IsBaseChange σ a)
    (hY : StacksDraft.Perfect.IsPerfect Y) :
    StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj X) :=
  StacksDraft.Perfect.isPerfect_of_iso (@asIso _ _ _ _ _ ((isBaseChange_iff a).mp ha)) hY

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
