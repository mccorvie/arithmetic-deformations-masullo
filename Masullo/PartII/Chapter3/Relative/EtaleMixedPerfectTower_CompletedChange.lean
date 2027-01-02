module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Coherence
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Lifting
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Semilinear
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars

/-!
# Completed derived extension of scalars

Complete, Part II, Theorem II.3.5.2.2, pp. 188–189. Let `σ : R → S` be a map of rings and let `J` be an
ideal of `S`. A map `a : X → Y` over `σ` is a completed base change if `Y` is derived `J`-complete and every
map over `σ` from `X` to a derived `J`-complete object factors uniquely through `a`.

* `scalarComp`, `scalarComp_assoc`, `scalarId`: composition of maps over maps of rings.
* `extendComp`, `extendId`: the comparisons of derived extensions of scalars, and the laws for
  transposes of composites.
* `IsCompletedBaseChange`, `completedExtension`: the universal property and its construction as the
  derived completion of the derived extension of scalars.
* `IsCompletedBaseChange.isBaseChange_lift`: passage to a quotient on which `J` is zero.
* `isPerfect_of_surjective`: perfectness can be tested on the quotient by `J`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.ADIV.PrimeComparison.SemilinearBaseChange (completionUnit_bijective completion_complete)

universe u

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

local notation:max "res" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

section Comp

variable {R S T W : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing W]
variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} {υ : T →+* W} {π : S →+* W} {ω : R →+* W}
variable {X X' : DerivedCategory (ModuleCat.{u} R)} {Y Y' : DerivedCategory (ModuleCat.{u} S)}
variable {Z Z' : DerivedCategory (ModuleCat.{u} T)} {V : DerivedCategory (ModuleCat.{u} W)}

/-- The composite of a map over `σ` with a map over `τ`, as a map over `ρ = τ ∘ σ`. -/
@[expose] def scalarComp (h : τ.comp σ = ρ) (a : X ⟶ (res σ).obj Y) (b : Y ⟶ (res τ).obj Z) :
    X ⟶ (res ρ).obj Z := a ≫ (res σ).map b ≫ (restrictComp σ τ ρ h).hom.app Z

private theorem assoc_calc {D D' : Type*} [Category* D] [Category* D'] (U : D ⥤ D') {x z z' v : D'}
    {y p q r : D} {a : x ⟶ U.obj y} {b : y ⟶ p} {c : p ⟶ q} {d : q ⟶ r} {m : U.obj p ⟶ z}
    {c' : z ⟶ z'} {m' : U.obj q ⟶ z'} {n : z' ⟶ v} {n' : U.obj r ⟶ v} (h₁ : m ≫ c' = U.map c ≫ m')
    (h₂ : U.map d ≫ n' = m' ≫ n) :
    (a ≫ U.map b ≫ m) ≫ c' ≫ n = a ≫ U.map (b ≫ c ≫ d) ≫ n' := by
  simp only [Category.assoc, U.map_comp]
  rw [← Category.assoc m, h₁, h₂, Category.assoc]

/-- Composition of maps over maps of rings is associative. -/
theorem scalarComp_assoc (h₁ : τ.comp σ = ρ) (h₂ : υ.comp τ = π) (h₃ : π.comp σ = ω) (h₄ : υ.comp ρ = ω)
    (a : X ⟶ (res σ).obj Y) (b : Y ⟶ (res τ).obj Z) (c : Z ⟶ (res υ).obj V) :
    scalarComp h₄ (scalarComp h₁ a b) c = scalarComp h₃ a (scalarComp h₂ b c) :=
  assoc_calc (res σ) ((restrictComp σ τ ρ h₁).hom.naturality c).symm
    (restrictComp_assoc σ τ υ ρ π ω h₁ h₂ h₃ h₄ V)

/-- Composition of maps over maps of rings commutes with maps of the first object. -/
theorem scalarComp_precomp (h : τ.comp σ = ρ) (v : X' ⟶ X) (a : X ⟶ (res σ).obj Y)
    (b : Y ⟶ (res τ).obj Z) : scalarComp h (v ≫ a) b = v ≫ scalarComp h a b := Category.assoc _ _ _

/-- Composition of maps over maps of rings commutes with maps of the middle object. -/
theorem scalarComp_middle (h : τ.comp σ = ρ) (a : X ⟶ (res σ).obj Y) (v : Y ⟶ Y')
    (b : Y' ⟶ (res τ).obj Z) : scalarComp h (a ≫ (res σ).map v) b = scalarComp h a (v ≫ b) := by
  unfold scalarComp
  rw [(res σ).map_comp, Category.assoc, Category.assoc]

/-- Composition of maps over maps of rings commutes with maps of the last object. -/
theorem scalarComp_postcomp (h : τ.comp σ = ρ) (a : X ⟶ (res σ).obj Y) (b : Y ⟶ (res τ).obj Z)
    (v : Z ⟶ Z') : scalarComp h a b ≫ (res ρ).map v = scalarComp h a (b ≫ (res τ).map v) := by
  unfold scalarComp
  rw [(res σ).map_comp, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun z => a ≫ (res σ).map b ≫ z) ((restrictComp σ τ ρ h).hom.naturality v).symm

/-- The identity of an object, as a map over the identity of the ring. -/
@[expose] def scalarId (ε : R →+* R) (h : ε = RingHom.id R) (X : DerivedCategory (ModuleCat.{u} R)) :
    X ⟶ (res ε).obj X := (restrictId ε h).inv.app X

/-- The map `scalarId` is a right unit. -/
theorem scalarComp_id {ε : S →+* S} (h : ε = RingHom.id S) (h' : ε.comp σ = σ) (a : X ⟶ (res σ).obj Y) :
    scalarComp h' a (scalarId ε h Y) = a := by
  unfold scalarComp scalarId
  rw [restrictComp_id_right σ h h', ← (res σ).map_comp, Iso.inv_hom_id_app]
  exact (congrArg (a ≫ ·) ((res σ).map_id Y)).trans (Category.comp_id a)

/-- The map `scalarId` is a left unit. -/
theorem id_scalarComp {ε : R →+* R} (h : ε = RingHom.id R) (h' : σ.comp ε = σ) (a : X ⟶ (res σ).obj Y) :
    scalarComp h' (scalarId ε h X) a = a := by
  unfold scalarComp scalarId
  rw [restrictComp_id_left σ h h']
  refine (congrArg (_ ≫ ·) ((restrictId ε h).hom.naturality a)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) ((restrictId ε h).inv_hom_id_app X)).trans
    (Category.id_comp a))

end Comp

section Extend

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}
variable {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}
variable {Z : DerivedCategory (ModuleCat.{u} T)}

/-- The comparison `X ⊗ᴸ_R T → (X ⊗ᴸ_R S) ⊗ᴸ_S T` for `ρ = τ ∘ σ`. -/
@[expose] def extendComp (h : τ.comp σ = ρ) (X : DerivedCategory (ModuleCat.{u} R)) :
    (totalDerivedExtensionScalars.{u, u, 0} ρ).functor.obj X ⟶
      (totalDerivedExtensionScalars.{u, u, 0} τ).functor.obj
        ((totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj X) :=
  scalarTranspose ρ (scalarComp h ((totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.unit.app X)
    ((totalDerivedExtensionScalars.{u, u, 0} τ).adjunction.unit.app _))

/-- The comparison `X ⊗ᴸ_R T → (X ⊗ᴸ_R S) ⊗ᴸ_S T` is an isomorphism. -/
theorem extendComp_isIso (h : τ.comp σ = ρ) (X : DerivedCategory (ModuleCat.{u} R)) :
    IsIso (extendComp h X) :=
  (isBaseChange_iff _).mp (((unit_isBaseChange σ X).comp_iff h _).mp (unit_isBaseChange τ _))

/-- The transpose of a composite of maps over maps of rings. -/
theorem extendComp_transpose (h : τ.comp σ = ρ) (a : X ⟶ (res σ).obj Y) (b : Y ⟶ (res τ).obj Z) :
    extendComp h X ≫ (totalDerivedExtensionScalars.{u, u, 0} τ).functor.map (scalarTranspose σ a) ≫
      scalarTranspose τ b = scalarTranspose ρ (scalarComp h a b) := by
  have e : (totalDerivedExtensionScalars.{u, u, 0} τ).functor.map (scalarTranspose σ a) ≫
      scalarTranspose τ b = scalarTranspose τ (scalarTranspose σ a ≫ b) :=
    (scalarTranspose_precomp τ _ _).symm
  rw [e, extendComp, ← scalarTranspose_postcomp, scalarComp_postcomp, unit_scalarTranspose,
    ← scalarComp_middle, unit_scalarTranspose]

/-- The comparison `X ⊗ᴸ_R R → X` for the identity of `R`. -/
@[expose] def extendId (ε : R →+* R) (h : ε = RingHom.id R) (X : DerivedCategory (ModuleCat.{u} R)) :
    (totalDerivedExtensionScalars.{u, u, 0} ε).functor.obj X ⟶ X := scalarTranspose ε (scalarId ε h X)

/-- The comparison `X ⊗ᴸ_R R → X` is an isomorphism. -/
theorem extendId_isIso (ε : R →+* R) (h : ε = RingHom.id R) (X : DerivedCategory (ModuleCat.{u} R)) :
    IsIso (extendId ε h X) := by
  refine (isBaseChange_iff _).mp fun W => ?_
  have hb : Function.Bijective fun g : X ⟶ W => g ≫ (restrictId ε h).inv.app W :=
    (Iso.homToEquiv ((restrictId ε h).symm.app W)).bijective
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp hb
  exact (restrictId ε h).inv.naturality g

end Extend

section Complete

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Every object is derived complete for the zero ideal. -/
theorem isDerivedComplete_bot (Z : DerivedCategory (ModuleCat.{u} T)) :
    IsDerivedComplete (⊥ : Ideal T) Z := by
  intro x hx
  obtain rfl := (Ideal.mem_bot).mp hx
  refine isDerivedCompleteAt_of_isNilpotent ⟨1, ?_⟩
  rw [pow_one, zero_smul]

/-- Restriction of scalars along `τ` preserves derived completeness if `τ` maps the ideal `J` into the
ideal `L`. -/
theorem isDerivedComplete_restrict (τ : S →+* T) {J : Ideal S} {L : Ideal T} (h : J.map τ ≤ L)
    {Z : DerivedCategory (ModuleCat.{u} T)} (hZ : IsDerivedComplete L Z) :
    IsDerivedComplete J ((res τ).obj Z) :=
  (isDerivedComplete_restrictScalars_iff S T τ J Z).mpr fun x hx => hZ x (h hx)

variable {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}
variable {Z : DerivedCategory (ModuleCat.{u} T)}

/-- A map `a : X → Y` over `σ : R → S` is a completed base change if `Y` is derived `J`-complete and every
map over `σ` from `X` to a derived `J`-complete object factors uniquely through `a`. -/
structure IsCompletedBaseChange (σ : R →+* S) (J : Ideal S) (a : X ⟶ (res σ).obj Y) : Prop where
  /-- The target is derived complete. -/
  complete : IsDerivedComplete J Y
  /-- Maps to derived complete objects factor uniquely. -/
  bijective : ∀ W : DerivedCategory (ModuleCat.{u} S), IsDerivedComplete J W →
    Function.Bijective fun g : Y ⟶ W => a ≫ (res σ).map g

/-- The derived completion `LΛ_J(X ⊗ᴸ_R S)`. -/
@[expose] def completedExtension (σ : R →+* S) (J : Ideal S) (hJ : J.FG)
    (X : DerivedCategory (ModuleCat.{u} R)) : DerivedCategory (ModuleCat.{u} S) :=
  (ADIV.completionFunctor J hJ).obj ((totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj X)

/-- The map `X → LΛ_J(X ⊗ᴸ_R S)` over `σ`. -/
@[expose] def completedExtensionUnit (σ : R →+* S) (J : Ideal S) (hJ : J.FG)
    (X : DerivedCategory (ModuleCat.{u} R)) : X ⟶ (res σ).obj (completedExtension σ J hJ X) :=
  (totalDerivedExtensionScalars.{u, u, 0} σ).adjunction.unit.app X ≫
    (res σ).map ((ADIV.completionUnit J hJ).app _)

/-- The map `X → LΛ_J(X ⊗ᴸ_R S)` is a completed base change. -/
theorem completedExtensionUnit_isCompletedBaseChange (σ : R →+* S) (J : Ideal S) (hJ : J.FG)
    (X : DerivedCategory (ModuleCat.{u} R)) :
    IsCompletedBaseChange σ J (completedExtensionUnit σ J hJ X) where
  complete := completion_complete J hJ _
  bijective W hW := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((unit_isBaseChange σ X W).comp (completionUnit_bijective J hJ _ hW))
    exact (congrArg (_ ≫ ·) ((res σ).map_comp _ _)).trans (Category.assoc _ _ _).symm

variable {σ : R →+* S} {J : Ideal S} {τ : S →+* T} {ρ : R →+* T} {L : Ideal T}

/-- Every map over `τ ∘ σ` from `X` to a derived complete object factors uniquely through a completed base
change along `σ`. -/
theorem IsCompletedBaseChange.existsUnique_lift {a : X ⟶ (res σ).obj Y} (ha : IsCompletedBaseChange σ J a)
    (h : τ.comp σ = ρ) (hJ : J.map τ ≤ L) (hZ : IsDerivedComplete L Z) (c : X ⟶ (res ρ).obj Z) :
    ∃! b : Y ⟶ (res τ).obj Z, scalarComp h a b = c := by
  let e := (restrictComp σ τ ρ h).app Z
  have hb : Function.Bijective fun b : Y ⟶ (res τ).obj Z => scalarComp h a b := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((Iso.homToEquiv e).bijective.comp (ha.bijective _ (isDerivedComplete_restrict τ hJ hZ)))
    exact Category.assoc _ _ _
  exact hb.existsUnique c

/-- The factorization of a map over `τ ∘ σ` through a completed base change along `σ`. -/
def IsCompletedBaseChange.lift {a : X ⟶ (res σ).obj Y} (ha : IsCompletedBaseChange σ J a)
    (h : τ.comp σ = ρ) (hJ : J.map τ ≤ L) (hZ : IsDerivedComplete L Z) (c : X ⟶ (res ρ).obj Z) :
    Y ⟶ (res τ).obj Z := (ha.existsUnique_lift h hJ hZ c).exists.choose

/-- The defining property of `IsCompletedBaseChange.lift`. -/
theorem IsCompletedBaseChange.comp_lift {a : X ⟶ (res σ).obj Y} (ha : IsCompletedBaseChange σ J a)
    (h : τ.comp σ = ρ) (hJ : J.map τ ≤ L) (hZ : IsDerivedComplete L Z) (c : X ⟶ (res ρ).obj Z) :
    scalarComp h a (ha.lift h hJ hZ c) = c := (ha.existsUnique_lift h hJ hZ c).exists.choose_spec

/-- A completed base change determines the maps to derived complete objects. -/
theorem IsCompletedBaseChange.hom_ext {a : X ⟶ (res σ).obj Y} (ha : IsCompletedBaseChange σ J a)
    (h : τ.comp σ = ρ) (hJ : J.map τ ≤ L) (hZ : IsDerivedComplete L Z) {b b' : Y ⟶ (res τ).obj Z}
    (e : scalarComp h a b = scalarComp h a b') : b = b' :=
  (ha.existsUnique_lift h hJ hZ _).unique rfl e.symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Derived completion does not change the base change to
a ring in which `J` is zero: let `a : X → Y` be a completed base change along `σ`, and let `π` be a map of
rings which sends `J` to zero. If the composite of `a` and `b : Y → Z` is a base change along `π ∘ σ`, then
`b` is a base change along `π`. -/
theorem IsCompletedBaseChange.isBaseChange_lift {a : X ⟶ (res σ).obj Y}
    (ha : IsCompletedBaseChange σ J a) (h : τ.comp σ = ρ) (hJ : J.map τ = ⊥) (b : Y ⟶ (res τ).obj Z)
    (hb : IsBaseChange ρ (scalarComp h a b)) : IsBaseChange τ b := fun W => by
  have h₁ : Function.Bijective fun b : Y ⟶ (res τ).obj W => scalarComp h a b :=
    ⟨fun _ _ e => ha.hom_ext h hJ.le (isDerivedComplete_bot W) e, fun c =>
      (ha.existsUnique_lift h hJ.le (isDerivedComplete_bot W) c).exists⟩
  refine (Function.Bijective.of_comp_iff' h₁ _).mp ((congrArg Function.Bijective
    (funext fun g => ?_)).mp (hb W))
  exact scalarComp_postcomp h a b g

end Complete

section Perfect

variable {S T : Type u} [CommRing S] [CommRing T] {π : S →+* T}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189: "derived Nakayama lifts perfectness along `h`". Let
`S` be `J`-adically complete, where `J` is generated by an element which is zero or regular, and let
`π : S → T` be surjective with kernel `J`. A derived `J`-complete object is perfect if its base change along
`π` is perfect. -/
theorem isPerfect_of_surjective (J : Ideal S) (hS : IsAdicComplete J S) {s : S} (hs : J = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (hπ : Function.Surjective π) (hk : RingHom.ker π = J)
    {K : DerivedCategory (ModuleCat.{u} S)} (hK : IsDerivedComplete J K)
    {Z : DerivedCategory (ModuleCat.{u} T)} (hZ : StacksDraft.Perfect.IsPerfect Z)
    (a : K ⟶ (res π).obj Z) (ha : IsBaseChange π a) : StacksDraft.Perfect.IsPerfect K := by
  subst hk
  let e := RingHom.quotientKerEquivOfSurjective hπ
  have he : e.symm.toRingHom.comp π = Ideal.Quotient.mk (RingHom.ker π) :=
    RingHom.ext fun x => e.symm_apply_eq.mpr rfl
  have h₁ := (ha.comp_iff he _).mp (unit_isBaseChange e.symm.toRingHom Z)
  exact isPerfect_of_reduction (RingHom.ker π) hs hr hK (h₁.extension_isPerfect
    (StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, 0} e.symm.toRingHom Z hZ))

end Perfect

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
