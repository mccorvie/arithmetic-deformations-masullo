module

public import Masullo.PartIII.Chapter4.RamifiedDividedPowers
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.LeftExact
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic_Imports

/-! Complete §§III.4.2.3.2 and III.4.2.3.4, pp. 316–318. Ramified crystalline thickenings, the site, and crystal coefficients. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

/-! ### Universe-lifted module infrastructure for large ringed sites -/

section LargeSiteModules

/-- Lift a ring homomorphism `φ : Λ₁ →+* Λ₂` to `ULift.{1} Λ₁ →+* ULift.{1} Λ₂`. -/
@[expose] def uliftRingHom {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂] (φ : Λ₁ →+* Λ₂) :
    ULift.{1} Λ₁ →+* ULift.{1} Λ₂ where
  toFun x := ULift.up (φ x.down)
  map_one' := by simp only [ULift.one_down, map_one]; rfl
  map_mul' x y := by simp only [ULift.mul_down, map_mul]; rfl
  map_zero' := by simp only [ULift.zero_down, map_zero]; rfl
  map_add' x y := by simp only [ULift.add_down, map_add]; rfl

/-- Exact, fully faithful lift `ModuleCat.{0} Λ ⥤ ModuleCat.{1} (ULift.{1} Λ)` used to take
sheaf cohomology and global-sections limits over `Type 1` sites without artificial cardinality
cutoffs. -/
@[expose] def moduleCatLift (Λ : Type) [CommRing Λ] :
    ModuleCat.{0} Λ ⥤ ModuleCat.{1} (ULift.{1} Λ) :=
  ModuleCat.uliftFunctor.{1, 0} Λ ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Λ)).toRingHom

instance instAdditiveModuleCatLift (Λ : Type) [CommRing Λ] :
    (moduleCatLift Λ).Additive :=
  inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} Λ ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Λ)).toRingHom).Additive)

instance instPreservesFiniteLimitsModuleCatLift (Λ : Type) [CommRing Λ] :
    PreservesFiniteLimits (moduleCatLift Λ) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.uliftFunctor.{1, 0} Λ ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Λ)).toRingHom))

instance instPreservesFiniteColimitsModuleCatLift (Λ : Type) [CommRing Λ] :
    PreservesFiniteColimits (moduleCatLift Λ) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.uliftFunctor.{1, 0} Λ ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Λ)).toRingHom))

instance instHasLimitsOfSize01ULiftModule (Λ : Type) [CommRing Λ] :
    HasLimitsOfSize.{0, 1} (ModuleCat.{1} (ULift.{1} Λ)) :=
  ModuleCat.hasLimitsOfSize.{0, 1, 1, 1}

instance instHasColimitsOfSize01ULiftModule (Λ : Type) [CommRing Λ] :
    HasColimitsOfSize.{0, 1} (ModuleCat.{1} (ULift.{1} Λ)) :=
  hasColimitsOfSizeShrink.{0, 1, 1, 1} _

instance instPreservesLimitsOfSize01ULiftModule (Λ : Type) [CommRing Λ] :
    PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} (ULift.{1} Λ))) :=
  preservesLimitsOfSize_shrink.{1, 1, 0, 1} _

instance instPreservesFilteredColimitsOfSize01ULiftModule (Λ : Type) [CommRing Λ] :
    PreservesFilteredColimitsOfSize.{0, 1} (forget (ModuleCat.{1} (ULift.{1} Λ))) :=
  preservesFilteredColimitsOfSize_shrink.{1, 1, 0, 1} _

end LargeSiteModules

/-! ### §III.4.2.3.2: The ramified crystalline site `Cris_A(X/B)` and Theorem III.4.2.3.1 -/

section RamifiedCrystallineSite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Canonical `B = 𝓞 H`-algebra structure ring homomorphism on sections `Γ(T, V)` of a `B`-scheme
`T : Over (specB H)` over an open `V : T.left.Opens`. -/
@[expose] def overSpecBAlgMap {T : Over (specB H)} (V : T.left.Opens) : 𝓞 H →+* Γ(T.left, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv ≫
    T.hom.appLE ⊤ V (fun _ _ ↦ trivial)).hom

section OverSpecBHelpers

private theorem overSpecBAlgHom_comm {T₁ T₂ : Over (specB H)} (f : T₁ ⟶ T₂)
    (V : T₂.left.Opens) (b : 𝓞 H) :
    (f.left.app V).hom (overSpecBAlgMap V b) = overSpecBAlgMap (f.left ⁻¹ᵁ V) b := by
  have e := Scheme.Hom.appLE_comp_appLE f.left T₂.hom ⊤ V (f.left ⁻¹ᵁ V)
    le_top le_rfl
  rw [Scheme.Hom.appLE_eq_app, Over.w] at e
  exact congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv.hom b)) e

private theorem overSpecBAlgHomTop_comm {T₁ T₂ : Over (specB H)} (f : T₁ ⟶ T₂) (b : 𝓞 H) :
    f.left.appTop.hom (overSpecBAlgMap (T := T₂) ⊤ b) = overSpecBAlgMap (T := T₁) ⊤ b :=
  overSpecBAlgHom_comm f ⊤ b

private theorem overSpecBRestrictAlgHom_comm (T : Over (specB H))
    {V' V : T.left.Opens} (h : V' ≤ V) (b : 𝓞 H) :
    (T.left.presheaf.map (homOfLE h).op).hom (overSpecBAlgMap V b) = overSpecBAlgMap V' b := by
  have e := T.hom.appLE_map (U := ⊤) (V := V) le_top (homOfLE h).op
  exact congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv.hom b)) e

end OverSpecBHelpers

/-- Canonical `B`-algebra homomorphism `Γ(T₂, V) →ₐ[B] Γ(T₁, f⁻¹ V)` induced by a morphism of
`B`-schemes `f : T₁ ⟶ T₂`. -/
def overSpecBAlgHom {T₁ T₂ : Over (specB H)} (f : T₁ ⟶ T₂) (V : T₂.left.Opens) :
    letI : Algebra (𝓞 H) Γ(T₂.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₁.left, f.left ⁻¹ᵁ V) := (overSpecBAlgMap (f.left ⁻¹ᵁ V)).toAlgebra
    Γ(T₂.left, V) →ₐ[𝓞 H] Γ(T₁.left, f.left ⁻¹ᵁ V) :=
  letI : Algebra (𝓞 H) Γ(T₂.left, V) := (overSpecBAlgMap V).toAlgebra
  letI : Algebra (𝓞 H) Γ(T₁.left, f.left ⁻¹ᵁ V) := (overSpecBAlgMap (f.left ⁻¹ᵁ V)).toAlgebra
  { (f.left.app V).hom with commutes' := overSpecBAlgHom_comm f V }

/-- Canonical `B`-algebra homomorphism `Γ(T₂, ⊤) →ₐ[B] Γ(T₁, ⊤)` on global sections. -/
def overSpecBAlgHomTop {T₁ T₂ : Over (specB H)} (f : T₁ ⟶ T₂) :
    letI : Algebra (𝓞 H) Γ(T₂.left, ⊤) := (overSpecBAlgMap (T := T₂) ⊤).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₁.left, ⊤) := (overSpecBAlgMap (T := T₁) ⊤).toAlgebra
    Γ(T₂.left, ⊤) →ₐ[𝓞 H] Γ(T₁.left, ⊤) :=
  letI : Algebra (𝓞 H) Γ(T₂.left, ⊤) := (overSpecBAlgMap (T := T₂) ⊤).toAlgebra
  letI : Algebra (𝓞 H) Γ(T₁.left, ⊤) := (overSpecBAlgMap (T := T₁) ⊤).toAlgebra
  { f.left.appTop.hom with commutes' := overSpecBAlgHomTop_comm f }

/-- Canonical `B`-algebra restriction homomorphism `Γ(T, V) →ₐ[B] Γ(T, V')` for `V' ≤ V`. -/
def overSpecBRestrictAlgHom (T : Over (specB H)) {V' V : T.left.Opens} (h : V' ≤ V) :
    letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T.left, V') := (overSpecBAlgMap V').toAlgebra
    Γ(T.left, V) →ₐ[𝓞 H] Γ(T.left, V') :=
  letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
  letI : Algebra (𝓞 H) Γ(T.left, V') := (overSpecBAlgMap V').toAlgebra
  { (T.left.presheaf.map (homOfLE h).op).hom with commutes' := overSpecBRestrictAlgHom_comm T h }

/-- The ring map underlying the section algebra homomorphism is the map on sections. -/
theorem overSpecBAlgHom_toRingHom {T₁ T₂ : Over (specB H)} (f : T₁ ⟶ T₂)
    (V : T₂.left.Opens) :
    letI : Algebra (𝓞 H) Γ(T₂.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₁.left, f.left ⁻¹ᵁ V) := (overSpecBAlgMap (f.left ⁻¹ᵁ V)).toAlgebra
    (overSpecBAlgHom f V).toRingHom = (f.left.app V).hom := by
  rfl

/-- The ring map underlying the restriction algebra homomorphism is restriction of sections. -/
theorem overSpecBRestrictAlgHom_toRingHom (T : Over (specB H))
    {V' V : T.left.Opens} (h : V' ≤ V) :
    letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T.left, V') := (overSpecBAlgMap V').toAlgebra
    (overSpecBRestrictAlgHom T h).toRingHom = (T.left.presheaf.map (homOfLE h).op).hom := by
  rfl

/-- Paper: Complete III.4.2.3.2, p. 316. An object `(U ↪ T, γ)` of the ramified crystalline site
`Cris_A(X/B)`: a closed immersion `i : U ↪ T` over `B` with `U` étale over `X`, equipped with
compatible `A`-divided powers on the ideal sheaf `ker(𝒪_T → i_* 𝒪_U)` satisfying `c_r I^{⟨r⟩} = 0`
locally for some `r ≥ 1`. -/
structure RamifiedCrisObj (X : Over (specB H)) where
  U : X.left.Etale
  T : Over (specB H)
  i : U.left ⟶ T.left
  isClosed : IsClosedImmersion i
  overBase : i ≫ T.hom = U.hom ≫ X.hom
  dpow : ∀ V : T.left.Opens,
    letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
    RamifiedDividedPowers M (RingHom.ker (i.app V).hom)
  dpow_restrict : ∀ {V' V : T.left.Opens} (h : V' ≤ V),
    letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T.left, V') := (overSpecBAlgMap V').toAlgebra
    (dpow V).IsDPMorphism (dpow V') (overSpecBRestrictAlgHom T h)
  local_bound : ∀ x : T.left, ∃ V : T.left.Opens, x ∈ V ∧ IsAffineOpen V ∧ ∃ r : ℕ+,
    letI : Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra
    (dpow V).factorialFiltration r.val = ⊥

/-- Paper: Complete III.4.2.3.2, p. 316. A morphism in `Cris_A(X/B)`: a commutative square over
`X` on the `U`'s and over `B` on the `T`'s, respecting the `A`-divided power operations. -/
@[ext] structure RamifiedCrisHom {X : Over (specB H)} (T₁ T₂ : RamifiedCrisObj M X) where
  u : T₁.U ⟶ T₂.U
  t : T₁.T ⟶ T₂.T
  comm : T₁.i ≫ t.left = u.left ≫ T₂.i
  dp_compat : ∀ V : T₂.T.left.Opens,
    letI : Algebra (𝓞 H) Γ(T₂.T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₁.T.left, t.left ⁻¹ᵁ V) := (overSpecBAlgMap (t.left ⁻¹ᵁ V)).toAlgebra
    (T₂.dpow V).IsDPMorphism (T₁.dpow (t.left ⁻¹ᵁ V)) (overSpecBAlgHom t V)

/-- Identity morphisms in `Cris_A(X/B)` respect `A`-divided powers. -/
theorem ramifiedCrisHom_id_dp {X : Over (specB H)} (T : RamifiedCrisObj M X)
    (V : T.T.left.Opens) :
    letI : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T.T.left, Over.Hom.left (𝟙 T.T) ⁻¹ᵁ V) :=
      (overSpecBAlgMap (Over.Hom.left (𝟙 T.T) ⁻¹ᵁ V)).toAlgebra
    (T.dpow V).IsDPMorphism (T.dpow (Over.Hom.left (𝟙 T.T) ⁻¹ᵁ V))
      (overSpecBAlgHom (𝟙 T.T) V) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, fun _ _ _ ↦ rfl⟩
  exact fun _ hx ↦ hx

/-- Composition of morphisms in `Cris_A(X/B)` respects `A`-divided powers. -/
theorem ramifiedCrisHom_comp_dp {X : Over (specB H)} {T₁ T₂ T₃ : RamifiedCrisObj M X}
    (f : RamifiedCrisHom M T₁ T₂) (g : RamifiedCrisHom M T₂ T₃) (V : T₃.T.left.Opens) :
    letI : Algebra (𝓞 H) Γ(T₃.T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₁.T.left, (f.t ≫ g.t).left ⁻¹ᵁ V) :=
      (overSpecBAlgMap ((f.t ≫ g.t).left ⁻¹ᵁ V)).toAlgebra
    (T₃.dpow V).IsDPMorphism (T₁.dpow ((f.t ≫ g.t).left ⁻¹ᵁ V))
      (overSpecBAlgHom (f.t ≫ g.t) V) := by
  let W := g.t.left ⁻¹ᵁ V
  have hg := g.dp_compat V
  have hf := f.dp_compat W
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, ?_⟩
  · intro x hx
    exact (Ideal.map_le_iff_le_comap.mp hf.1) ((Ideal.map_le_iff_le_comap.mp hg.1) hx)
  · intro n x hx
    have hx' := (Ideal.map_le_iff_le_comap.mp hg.1) hx
    exact (congrArg (overSpecBAlgHom f.t W) (hg.2 n x hx)).trans
      (hf.2 n (overSpecBAlgHom g.t V x) hx')

instance instCategoryRamifiedCrisObj {X : Over (specB H)} :
    Category.{0} (RamifiedCrisObj M X) where
  Hom := RamifiedCrisHom M
  id T := ⟨𝟙 T.U, 𝟙 T.T, (Category.comp_id T.i).trans (Category.id_comp T.i).symm,
    ramifiedCrisHom_id_dp M T⟩
  comp {T₁ T₂ T₃} f g := ⟨f.u ≫ g.u, f.t ≫ g.t, by
    change T₁.i ≫ (f.t.left ≫ g.t.left) = (f.u.left ≫ g.u.left) ≫ T₃.i
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc],
    ramifiedCrisHom_comp_dp M f g⟩
  id_comp f := RamifiedCrisHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := RamifiedCrisHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := RamifiedCrisHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Paper: Complete III.4.2.3.2, p. 316. A cartesian étale morphism on thickenings in
`Cris_A(X/B)`: étale on `T` with `U' = U ×_T T'` (carrying the unique induced `A`-divided
powers by flatness). -/
@[expose] def IsRamifiedCrisEtaleArrow {X : Over (specB H)} {T₁ T₂ : RamifiedCrisObj M X}
    (f : T₁ ⟶ T₂) : Prop :=
  AlgebraicGeometry.Etale f.t.left ∧ IsPullback T₁.i f.u.left f.t.left T₂.i

/-- Paper: Complete III.4.2.3.2, p. 316. A sieve on `T` contains an étale covering family if its
cartesian étale arrows cover `T` point by point. -/
@[expose] def ContainsRamifiedCrisCover {X : Over (specB H)} (T : RamifiedCrisObj M X)
    (s : Sieve T) : Prop :=
  ∀ x : T.T.left, ∃ (T' : RamifiedCrisObj M X) (f : T' ⟶ T),
    s f ∧ IsRamifiedCrisEtaleArrow M f ∧ x ∈ Set.range f.t.left.base

/-- Paper: Complete III.4.2.3.2, p. 316. The étale Grothendieck topology on `Cris_A(X/B)`. -/
@[expose] def ramifiedCrisTopology (X : Over (specB H)) :
    GrothendieckTopology (RamifiedCrisObj M X) :=
  sInf {J | ∀ (T : RamifiedCrisObj M X) (s : Sieve T), ContainsRamifiedCrisCover M T s → s ∈ J T}

section StructureSheafHelpers

private def ramifiedCrisStructureObj {X : Over (specB H)} (T : (RamifiedCrisObj M X)ᵒᵖ) :
    ModuleCat.{1} (ULift.{1} (𝓞 H)) :=
  letI : Algebra (𝓞 H) Γ(T.unop.T.left, ⊤) := (overSpecBAlgMap (T := T.unop.T) ⊤).toAlgebra
  letI : Module (𝓞 H) Γ(T.unop.T.left, ⊤) := Algebra.toModule
  (moduleCatLift (𝓞 H)).obj (ModuleCat.of (𝓞 H) Γ(T.unop.T.left, ⊤))

private def ramifiedCrisStructureMap {X : Over (specB H)}
    {T₁ T₂ : (RamifiedCrisObj M X)ᵒᵖ} (f : T₁ ⟶ T₂) :
    ramifiedCrisStructureObj M T₁ ⟶ ramifiedCrisStructureObj M T₂ :=
  letI : Algebra (𝓞 H) Γ(T₁.unop.T.left, ⊤) := (overSpecBAlgMap (T := T₁.unop.T) ⊤).toAlgebra
  letI : Algebra (𝓞 H) Γ(T₂.unop.T.left, ⊤) := (overSpecBAlgMap (T := T₂.unop.T) ⊤).toAlgebra
  letI : Module (𝓞 H) Γ(T₁.unop.T.left, ⊤) := Algebra.toModule
  letI : Module (𝓞 H) Γ(T₂.unop.T.left, ⊤) := Algebra.toModule
  (moduleCatLift (𝓞 H)).map
    (ModuleCat.ofHom (R := 𝓞 H) (X := ModuleCat.of (𝓞 H) Γ(T₁.unop.T.left, ⊤))
      (Y := ModuleCat.of (𝓞 H) Γ(T₂.unop.T.left, ⊤))
      ((overSpecBAlgHomTop f.unop.t).toLinearMap))

private theorem ramifiedCrisStructurePresheaf_map_id {X : Over (specB H)}
    (T : (RamifiedCrisObj M X)ᵒᵖ) :
    ramifiedCrisStructureMap M (𝟙 T) = 𝟙 (ramifiedCrisStructureObj M T) := by
  simp only [ramifiedCrisStructureMap, ramifiedCrisStructureObj]
  rw [← (moduleCatLift (𝓞 H)).map_id]
  rfl

private theorem ramifiedCrisStructurePresheaf_map_comp {X : Over (specB H)}
    {T₁ T₂ T₃ : (RamifiedCrisObj M X)ᵒᵖ} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    ramifiedCrisStructureMap M (f ≫ g) =
      ramifiedCrisStructureMap M f ≫ ramifiedCrisStructureMap M g := by
  simp only [ramifiedCrisStructureMap, ramifiedCrisStructureObj]
  rw [← (moduleCatLift (𝓞 H)).map_comp]
  rfl

end StructureSheafHelpers

/-- Paper: Complete III.4.2.3.2, p. 316. The structure presheaf `T ↦ Γ(T, 𝒪_T)` on `Cris_A(X/B)`,
valued in `ModuleCat.{1} (ULift B)` to admit sheafification and global-sections limits over the
large site. -/
def ramifiedCrisStructurePresheaf (X : Over (specB H)) :
    (RamifiedCrisObj M X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (𝓞 H)) where
  obj := ramifiedCrisStructureObj M
  map := ramifiedCrisStructureMap M
  map_id := ramifiedCrisStructurePresheaf_map_id M
  map_comp := ramifiedCrisStructurePresheaf_map_comp M

section EtaleBaseChange

open TopologicalSpace Crystalline.DividedPowerScheme

-- Adapted from StacksFrontier's Crystalline.BasisCriteria and Crystalline.BigSite.FlatBaseChange
-- (Stacks Project, Tag 07IA). Here the coefficients lie in 𝓞 H and the extension must
-- preserve the local factorial bound.
section Rings

variable {M} {R S L : Type} [CommRing R] [CommRing S] [CommRing L]
  [Algebra (𝓞 H) R] [Algebra (𝓞 H) S] [Algebra (𝓞 H) L]
  {I : Ideal R} {J : Ideal S} {K : Ideal L}

/-- The ring-map form lets us use the scheme identities for restricted sections directly. -/
private def mapsD (γ : RamifiedDividedPowers M I) (δ : RamifiedDividedPowers M J)
    (f : R →+* S) : Prop :=
  I.map f ≤ J ∧ ∀ n : ℕ, ∀ x ∈ I, f (γ.dpow n x) = δ.dpow n (f x)

private theorem mapsD.comp {γ : RamifiedDividedPowers M I} {δ : RamifiedDividedPowers M J}
    {η : RamifiedDividedPowers M K} {a : R →+* S} {b : S →+* L}
    (hb : mapsD δ η b) (ha : mapsD γ δ a) : mapsD γ η (b.comp a) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun _ hx ↦
    (Ideal.map_le_iff_le_comap.mp hb.1) ((Ideal.map_le_iff_le_comap.mp ha.1) hx)), ?_⟩
  intro n x hx
  exact (congrArg b (ha.2 n x hx)).trans (hb.2 n _ (ha.1 (Ideal.mem_map_of_mem _ hx)))

/-- If the middle ideal is generated by the image of the first, compatibility can be
tested on that image. The sum identity requires induction for all degrees at once. -/
private theorem mapsD.cancel {γ : RamifiedDividedPowers M I} {δ : RamifiedDividedPowers M J}
    {η : RamifiedDividedPowers M K} {a : R →+* S} {b : S →+* L}
    (hb : ∀ r, b (algebraMap (𝓞 H) S r) = algebraMap (𝓞 H) L r)
    (hJ : I.map a = J) (ha : mapsD γ δ a) (he : mapsD γ η (b.comp a)) :
    mapsD δ η b := by
  subst J
  have hle : (I.map a).map b ≤ K := by rw [Ideal.map_map]; exact he.1
  have hk (x) (hx : x ∈ I.map a) : b x ∈ K := hle (Ideal.mem_map_of_mem _ hx)
  refine ⟨hle, fun n x hx ↦ ?_⟩
  suffices ∀ m, b (δ.dpow m x) = η.dpow m (b x) from this n
  refine Submodule.span_induction (p := fun x _ ↦ ∀ m, b (δ.dpow m x) = η.dpow m (b x))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩ m
    exact (congrArg b (ha.2 m y hy).symm).trans (he.2 m y hy)
  · intro m
    have h := (congrArg b (ha.2 m 0 I.zero_mem).symm).trans (he.2 m 0 I.zero_mem)
    simpa only [RingHom.comp_apply, map_zero] using h
  · intro x y hx hy ix iy m
    simp only [δ.dpow_add hx hy, map_add, η.dpow_add (hk _ hx) (hk _ hy), map_sum, map_mul,
      hb, ix, iy]
  · intro t x hx ix m
    rw [smul_eq_mul, δ.dpow_mul hx, map_mul, map_pow, ix, map_mul, η.dpow_mul (hk _ hx)]

private theorem extendD (γ : RamifiedDividedPowers M I) (a : R →+* S)
    (ha : ∀ r, a (algebraMap (𝓞 H) R r) = algebraMap (𝓞 H) S r)
    (hf : a.Flat) (hJ : I.map a = J) :
    ∃ δ : RamifiedDividedPowers M J, mapsD γ δ a ∧
      ∀ r, γ.factorialFiltration r = ⊥ → δ.factorialFiltration r = ⊥ := by
  subst J
  let : Algebra R S := a.toAlgebra
  let : IsScalarTower (𝓞 H) R S := IsScalarTower.of_algebraMap_eq fun r ↦ (ha r).symm
  exact (RamifiedDividedPowers.existsUnique_extend_flat (T' := S) hf γ).exists

/-- Check the ramified identities after restriction to a family detecting both equality
and ideal membership. -/
private def powersOfRestrictions
    (I : Ideal R)
    {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (𝓞 H) (A i)]
    (J : ∀ i, Ideal (A i)) (γ : ∀ i, RamifiedDividedPowers M (J i))
    (f : ∀ i, R →ₐ[𝓞 H] A i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hI : ∀ x, x ∈ I ↔ ∀ i, f i x ∈ J i)
    (d : ℕ → R → R) (hd : ∀ n x, x ∉ I → d n x = 0)
    (hdmap : ∀ n x, x ∈ I → ∀ i, f i (d n x) = (γ i).dpow n (f i x)) :
    RamifiedDividedPowers M I where
  dpow := d
  dpow_null {n x} := hd n x
  dpow_zero {x} hx := hf _ _ fun i ↦ by
    rw [hdmap _ _ hx, (γ i).dpow_zero ((hI x).mp hx i), map_one]
  dpow_one {x} hx := hf _ _ fun i ↦ by
    rw [hdmap _ _ hx, (γ i).dpow_one ((hI x).mp hx i)]
  dpow_mem {n x} hn hx := (hI _).mpr fun i ↦ by
    rw [hdmap _ _ hx]
    exact (γ i).dpow_mem hn ((hI x).mp hx i)
  dpow_add {n x y} hx hy := hf _ _ fun i ↦ by
    rw [hdmap _ _ (I.add_mem hx hy), map_add,
      (γ i).dpow_add ((hI x).mp hx i) ((hI y).mp hy i), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, (f i).commutes, map_mul, hdmap _ _ hx, hdmap _ _ hy]
  dpow_mul {n a x} hx := hf _ _ fun i ↦ by
    rw [hdmap _ _ (I.mul_mem_left a hx), map_mul,
      (γ i).dpow_mul ((hI x).mp hx i), map_mul, map_pow, hdmap _ _ hx]
  mul_dpow {m n x} hx := hf _ _ fun i ↦ by
    rw [map_mul, hdmap _ _ hx, hdmap _ _ hx,
      (γ i).mul_dpow ((hI x).mp hx i), map_mul, (f i).commutes, hdmap _ _ hx]
  dpow_comp {m n x} hn hx := hf _ _ fun i ↦ by
    have hdx : d n x ∈ I := (hI _).mpr fun j ↦ by
      rw [hdmap _ _ hx]
      exact (γ j).dpow_mem (Nat.ne_of_gt hn) ((hI x).mp hx j)
    rw [hdmap _ _ hdx, hdmap _ _ hx,
      (γ i).dpow_comp hn ((hI x).mp hx i), map_mul, (f i).commutes, hdmap _ _ hx]

private theorem powers_ext {γ δ : RamifiedDividedPowers M I}
    (h : ∀ n x, x ∈ I → γ.dpow n x = δ.dpow n x) : γ = δ := by
  have hd : γ.dpow = δ.dpow := by
    funext n x
    by_cases hx : x ∈ I
    · exact h n x hx
    · rw [γ.dpow_null hx, δ.dpow_null hx]
  cases γ
  cases δ
  congr

end Rings

/-- Restricting twice agrees with restricting along any morphism in the poset of opens. -/
private theorem presheaf_map_map_eq (X : Scheme.{0}) {U V W : X.Opensᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W) (y : X.presheaf.obj U) :
    X.presheaf.map g (X.presheaf.map f y) = X.presheaf.map h y := by
  rw [Subsingleton.elim h (f ≫ g)]
  exact (ConcreteCategory.congr_hom (X.presheaf.map_comp f g) y).symm

private theorem ker_baseChange
    {X₀ X Y₀ Y : Scheme.{0}} (iX : X₀ ⟶ X) (iY : Y₀ ⟶ Y)
    (f : Y ⟶ X) (g : Y₀ ⟶ X₀) [IsClosedImmersion iX] [IsClosedImmersion iY]
    (h : IsPullback iY g f iX)
    (V : X.affineOpens) (W : Y.affineOpens) (hW : W.val ≤ f ⁻¹ᵁ V.val) :
    (RingHom.ker (iX.app V.val).hom).map (f.appLE V.val W.val hW).hom =
      RingHom.ker (iY.app W.val).hom := by
  have hle : iY ⁻¹ᵁ W.val ≤ g ⁻¹ᵁ (iX ⁻¹ᵁ V.val) := by
    intro z hz
    have hz' := hW hz
    have he := congrArg (fun k : Y₀ ⟶ X ↦ k z) h.w
    change f (iY z) = iX (g z) at he
    change iX (g z) ∈ V.val
    rwa [← he]
  have hUY : iY ⁻¹ᵁ W.val = g ⁻¹ᵁ (iX ⁻¹ᵁ V.val) ⊓ iY ⁻¹ᵁ W.val :=
    (inf_eq_right.mpr hle).symm
  have hp := (isIso_pushoutSection_iff h.flip hW le_rfl hUY).mp
    (isIso_pushoutSection_of_isAffineOpen h.flip hW le_rfl hUY
      V.property W.property (V.property.preimage iX))
  have he := CommRingCat.ker_inr_of_isPushout _ _ _ _ hp
    (by simpa [Scheme.Hom.appLE] using iX.app_surjective V.val V.property)
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at he
  exact he.symm

private theorem appLE_comm {T Y : Over (specB H)} (f : T ⟶ Y)
    (V : Y.left.Opens) (W : T.left.Opens) (h : W ≤ f.left ⁻¹ᵁ V) (r : 𝓞 H) :
    (f.left.appLE V W h).hom (overSpecBAlgMap V r) = overSpecBAlgMap W r :=
  (congrArg (T.left.presheaf.map (homOfLE h).op).hom (overSpecBAlgHom_comm f V r)).trans
    (overSpecBRestrictAlgHom_comm T h r)

variable {M} {X : Over (specB H)}

@[instance_reducible]
private def sectionAlgebra (T : Over (specB H)) (V : T.left.Opens) :
    Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra

attribute [local instance] sectionAlgebra

/-- Extend each positive operation as a map of the ideal sheaf on a basis. The zeroth
operation takes values in the ambient ring and is supplied separately. -/
private theorem glueOperations {T : Over (specB H)} {Z : Scheme.{0}} (i : Z ⟶ T.left)
    {ι : Type} (B : ι → T.left.Opens) (hB : Opens.IsBasis (Set.range B))
    (δ : ∀ k, RamifiedDividedPowers M (RingHom.ker (i.app (B k)).hom))
    (hδ : ∀ a b (f : B b ⟶ B a), mapsD (δ a) (δ b) (T.left.presheaf.map f.op).hom) :
    ∃ d : ∀ U : T.left.Opens, ℕ → Γ(T.left, U) → Γ(T.left, U),
      (∀ U n x, x ∉ RingHom.ker (i.app U).hom → d U n x = 0) ∧
      ∀ U n x, x ∈ RingHom.ker (i.app U).hom → ∀ k (hk : B k ≤ U),
        T.left.presheaf.map (homOfLE hk).op (d U n x) =
          (δ k).dpow n (T.left.presheaf.map (homOfLE hk).op x) := by
  classical
  let X := T.left
  let I := Crystalline.definingIdeal i
  let F := idealTypeSheaf X I
  let α (n : ℕ) : (inducedFunctor B).op ⋙ F.obj ⟶
      (inducedFunctor B).op ⋙ F.obj :=
    { app := fun k ↦ TypeCat.ofHom fun x ↦ ⟨(δ k.unop).dpow (n + 1) x.val,
          (δ k.unop).dpow_mem (Nat.succ_ne_zero n) x.property⟩
      naturality := by
        intro a b f
        ext x
        exact Subtype.ext ((hδ a.unop b.unop ((inducedFunctor B).map f.unop)).2
          (n + 1) x.val x.property).symm }
  let β (n : ℕ) : F.obj ⟶ F.obj := TopCat.Sheaf.restrictHomEquivHom F.obj F hB (α n)
  have hβ (n : ℕ) (k : ι) (x : I.obj (op (B k))) :
      (β n).app (op (B k)) x = (α n).app (op k) x :=
    ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app F.obj F hB (α n) k) x
  let d (U : X.Opens) (n : ℕ) (x : Γ(X, U)) : Γ(X, U) :=
    if hx : x ∈ I.obj (op U) then
      match n with
      | 0 => 1
      | n + 1 => ((β n).app (op U) ⟨x, hx⟩).val
    else 0
  have hdnull (U : X.Opens) (n : ℕ) (x : Γ(X, U)) (hx : x ∉ I.obj (op U)) :
      d U n x = 0 := by simp only [d, dite_eq_right hx]
  have hdmap (U : X.Opens) (n : ℕ) (x : Γ(X, U)) (hx : x ∈ I.obj (op U))
      (k : ι) (hk : B k ≤ U) :
      X.presheaf.map (homOfLE hk).op (d U n x) =
        (δ k).dpow n (X.presheaf.map (homOfLE hk).op x) := by
    cases n with
    | zero =>
      simp only [d, dite_eq_left hx, map_one]
      exact ((δ k).dpow_zero (I.map_mem (homOfLE hk).op hx)).symm
    | succ n =>
      have hb := ConcreteCategory.congr_hom ((β n).naturality (homOfLE hk).op) ⟨x, hx⟩
      have hb' := congrArg Subtype.val hb
      change ((β n).app (op (B k)) (F.obj.map (homOfLE hk).op ⟨x, hx⟩)).val =
        X.presheaf.map (homOfLE hk).op ((β n).app (op U) ⟨x, hx⟩).val at hb'
      have he := congrArg Subtype.val
        (hβ n k (F.obj.map (homOfLE hk).op ⟨x, hx⟩))
      change ((β n).app (op (B k)) (F.obj.map (homOfLE hk).op ⟨x, hx⟩)).val =
        (δ k).dpow (n + 1) (X.presheaf.map (homOfLE hk).op x) at he
      simp only [d, dite_eq_left hx]
      exact hb'.symm.trans he
  exact ⟨d, hdnull, hdmap⟩

private theorem gluePowers {T : Over (specB H)} {Z : Scheme.{0}} (i : Z ⟶ T.left)
    {ι : Type} (B : ι → T.left.Opens) (hB : Opens.IsBasis (Set.range B))
    (δ : ∀ k, RamifiedDividedPowers M (RingHom.ker (i.app (B k)).hom))
    (hδ : ∀ a b (f : B b ⟶ B a), mapsD (δ a) (δ b) (T.left.presheaf.map f.op).hom) :
    ∃ γ : ∀ U : T.left.Opens, RamifiedDividedPowers M (RingHom.ker (i.app U).hom),
      (∀ {V U} (h : V ≤ U), mapsD (γ U) (γ V) (T.left.presheaf.map (homOfLE h).op).hom) ∧
      ∀ k, γ (B k) = δ k := by
  obtain ⟨d, hdnull, hdmap⟩ := glueOperations (T := T) i B hB δ hδ
  let X := T.left
  let I := Crystalline.definingIdeal i
  let γU (U : X.Opens) :=
    letI : Algebra (𝓞 H) Γ(X, U) := (overSpecBAlgMap (T := T) U).toAlgebra
    letI : ∀ k : {k : ι // B k ≤ U}, Algebra (𝓞 H) Γ(X, B k.val) :=
      fun k ↦ (overSpecBAlgMap (B k.val)).toAlgebra
    powersOfRestrictions (M := M) (RingHom.ker (i.app U).hom)
      (A := fun k : {k : ι // B k ≤ U} ↦ ↥Γ(X, B k.val))
      (fun k ↦ RingHom.ker (i.app (B k.val)).hom) (fun k ↦ δ k.val)
      (fun k ↦ overSpecBRestrictAlgHom T k.property)
      (fun x y h ↦ section_ext_basis X B hB (fun k hk ↦ h ⟨k, hk⟩))
      (fun x ↦ ⟨fun hx k ↦ I.map_mem (homOfLE k.property).op hx,
        fun hx ↦ (mem_ideal_basis X I B hB x).mpr (fun k hk ↦ hx ⟨k, hk⟩)⟩)
      (d U) (hdnull U) (fun n x hx k ↦ hdmap U n x hx k.val k.property)
  refine ⟨γU, ?_, ?_⟩
  · intro V U h
    let f := (homOfLE h).op
    refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ I.map_mem f hx), ?_⟩
    intro n x hx
    apply section_ext_basis X B hB
    intro k hk
    have hUf : B k ≤ U := hk.trans (leOfHom f.unop)
    have hxV : X.presheaf.map f x ∈ I.obj (op V) := I.map_mem f hx
    symm
    change X.presheaf.map (homOfLE hk).op (d V n (X.presheaf.map f x)) =
      X.presheaf.map (homOfLE hk).op (X.presheaf.map f (d U n x))
    rw [hdmap _ _ _ hxV, presheaf_map_map_eq X f (homOfLE hk).op (homOfLE hUf).op,
      presheaf_map_map_eq X f (homOfLE hk).op (homOfLE hUf).op]
    exact (hdmap U n x hx k hUf).symm
  · intro k
    refine powers_ext ?_
    intro n x hx
    have hm := hdmap (B k) n x hx k le_rfl
    change d (B k) n x = (δ k).dpow n x
    have he' : X.presheaf.map (homOfLE (le_rfl : B k ≤ B k)).op =
        𝟙 Γ(X, B k) := by
      rw [show (homOfLE (le_rfl : B k ≤ B k)).op = 𝟙 (op (B k)) from Subsingleton.elim _ _]
      exact X.presheaf.map_id _
    have he'' (y : Γ(X, B k)) : X.presheaf.map (homOfLE le_rfl).op y = y := by
      rw [he']
      exact CategoryTheory.id_apply y
    exact (he'' (d (B k) n x)).symm.trans (hm.trans (congrArg ((δ k).dpow n) (he'' x)))

/-- Two affine charts may use different opens downstairs. Refine near each point
so that both restrictions come from nested pairs of affine opens. -/
private theorem compatibleCharts (A : RamifiedCrisObj M X) {T : Over (specB H)} (p : T ⟶ A.T)
    {Z : Scheme.{0}} (i : Z ⟶ T.left) [IsClosedImmersion i]
    (u : Z ⟶ A.U.left) (hp : IsPullback i u p.left A.i)
    (δ : ∀ V : A.T.left.affineOpens, ∀ W : T.left.affineOpens, W.val ≤ p.left ⁻¹ᵁ V.val →
      RamifiedDividedPowers M (RingHom.ker (i.app W.val).hom))
    (hδ : ∀ (V : A.T.left.affineOpens) (W : T.left.affineOpens) (h : W.val ≤ p.left ⁻¹ᵁ V.val),
      mapsD (A.dpow V.val) (δ V W h) (p.left.appLE V.val W.val h).hom)
    (V V' : A.T.left.affineOpens) (W W' : T.left.affineOpens)
    (h : W.val ≤ p.left ⁻¹ᵁ V.val) (h' : W'.val ≤ p.left ⁻¹ᵁ V'.val)
    (r : W'.val ⟶ W.val) :
    mapsD (δ V W h) (δ V' W' h') (T.left.presheaf.map r.op).hom := by
  let := A.isClosed
  have hres (a b : A.T.left.affineOpens) (d e : T.left.affineOpens)
      (ha : d.val ≤ p.left ⁻¹ᵁ a.val) (hb : e.val ≤ p.left ⁻¹ᵁ b.val)
      (hV : b.val ≤ a.val) (hW : e.val ≤ d.val) :
      mapsD (δ a d ha) (δ b e hb) (T.left.presheaf.map (homOfLE hW).op).hom := by
    refine mapsD.cancel (γ := A.dpow a.val) (δ := δ a d ha) (η := δ b e hb)
      (a := (p.left.appLE a.val d.val ha).hom) (b := (T.left.presheaf.map (homOfLE hW).op).hom)
      (overSpecBRestrictAlgHom_comm T hW)
      (ker_baseChange A.i i _ _ hp a d ha) (hδ a d ha) ?_
    have ha' : mapsD (A.dpow a.val) (A.dpow b.val)
        (A.T.left.presheaf.map (homOfLE hV).op).hom := A.dpow_restrict hV
    have he := (hδ b e hb).comp ha'
    simp only [← CommRingCat.hom_comp, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE] at he ⊢
    exact he
  let I := Crystalline.definingIdeal i
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ I.map_mem r.op hx), ?_⟩
  intro n x hx
  apply TopCat.Presheaf.IsSheaf.section_ext T.left.sheaf.property
  intro z hz
  have hzV : p.left z ∈ V.val ⊓ V'.val := ⟨h (r.le hz), h' hz⟩
  obtain ⟨U, hU, hzU, hUV⟩ := Opens.isBasis_iff_nbhd.mp A.T.left.isBasis_affineOpens hzV
  obtain ⟨D, hD, hzD, hDW⟩ := Opens.isBasis_iff_nbhd.mp
    T.left.isBasis_affineOpens (U := W'.val ⊓ p.left ⁻¹ᵁ U) ⟨hz, hzU⟩
  have hcb := hDW.trans inf_le_left
  have hca := hcb.trans r.le
  have hac := hres V ⟨U, hU⟩ W ⟨D, hD⟩ h (hDW.trans inf_le_right) (hUV.trans inf_le_left) hca
  have hbc := hres V' ⟨U, hU⟩ W' ⟨D, hD⟩ h' (hDW.trans inf_le_right) (hUV.trans inf_le_right) hcb
  have he := presheaf_map_map_eq T.left r.op (homOfLE hcb).op (homOfLE hca).op
  refine ⟨D, hcb, hzD, ?_⟩
  exact (he ((δ V W h).dpow n x)).trans ((hac.2 n x hx).trans ((congrArg
    ((δ ⟨U, hU⟩ ⟨D, hD⟩ (hDW.trans inf_le_right)).dpow n) (he x).symm).trans
      (hbc.2 n _ (I.map_mem r.op hx)).symm))

/-- Pull the divided powers back along a flat morphism, retaining the bound on
each affine chart above a bounded affine open. -/
private theorem extendPowers (A : RamifiedCrisObj M X) {T : Over (specB H)} (p : T ⟶ A.T)
    [AlgebraicGeometry.Flat p.left] {Z : Scheme.{0}} (i : Z ⟶ T.left) [IsClosedImmersion i]
    (u : Z ⟶ A.U.left) (hp : IsPullback i u p.left A.i) :
    ∃ γ : ∀ U : T.left.Opens, RamifiedDividedPowers M (RingHom.ker (i.app U).hom),
      (∀ {V U} (h : V ≤ U), mapsD (γ U) (γ V) (T.left.presheaf.map (homOfLE h).op).hom) ∧
      (∀ (V : A.T.left.affineOpens) (W : T.left.affineOpens) (h : W.val ≤ p.left ⁻¹ᵁ V.val),
        mapsD (A.dpow V.val) (γ W.val) (p.left.appLE V.val W.val h).hom) ∧
      ∀ x : T.left, ∃ W : T.left.Opens, x ∈ W ∧ IsAffineOpen W ∧ ∃ r : ℕ+,
        (γ W).factorialFiltration r.val = ⊥ := by
  let := A.isClosed
  have hex (V : A.T.left.affineOpens) (W : T.left.affineOpens) (h : W.val ≤ p.left ⁻¹ᵁ V.val) :=
    extendD (A.dpow V.val) (p.left.appLE V.val W.val h).hom (appLE_comm p V.val W.val h)
      (p.left.flat_appLE V.property W.property h) (ker_baseChange A.i i _ _ hp V W h)
  choose δ hδ hb using hex
  let K := {c : A.T.left.affineOpens × T.left.affineOpens // c.2.val ≤ p.left ⁻¹ᵁ c.1.val}
  let B (c : K) : T.left.Opens := c.val.2.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hV, hxV, -⟩ := Opens.isBasis_iff_nbhd.mp
      A.T.left.isBasis_affineOpens (U := ⊤) (x := p.left x) trivial
    obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp
      T.left.isBasis_affineOpens (U := U ⊓ p.left ⁻¹ᵁ V) ⟨hx, hxV⟩
    refine ⟨W, ⟨⟨(⟨V, hV⟩, ⟨W, hW⟩), hWU.trans inf_le_right⟩, rfl⟩,
      hxW, hWU.trans inf_le_left⟩
  obtain ⟨γ, hres, hγ⟩ := gluePowers (T := T) i B hB
    (fun k ↦ δ k.val.1 k.val.2 k.property)
    (fun a b ↦ compatibleCharts A p i u hp δ hδ a.val.1 b.val.1 a.val.2 b.val.2
      a.property b.property)
  have eq (V : A.T.left.affineOpens) (W : T.left.affineOpens) (h : W.val ≤ p.left ⁻¹ᵁ V.val) :
      γ W.val = δ V W h := hγ ⟨(V, W), h⟩
  refine ⟨γ, hres, fun V W h ↦ ?_, fun x ↦ ?_⟩
  · rw [eq V W h]
    exact hδ V W h
  · obtain ⟨V, hxV, hV, r, hr⟩ := A.local_bound (p.left x)
    obtain ⟨W, hW, hxW, hl⟩ := Opens.isBasis_iff_nbhd.mp T.left.isBasis_affineOpens
      (U := p.left ⁻¹ᵁ V) (x := x) hxV
    refine ⟨W, hxW, hW, r, ?_⟩
    have e : γ W = δ ⟨V, hV⟩ ⟨W, hW⟩ hl := eq ⟨V, hV⟩ ⟨W, hW⟩ hl
    rw [e]
    exact hb ⟨V, hV⟩ ⟨W, hW⟩ hl r.val hr

private theorem mapsD_local (D A : RamifiedCrisObj M X) (f : D.T.left ⟶ A.T.left)
    (hloc : ∀ (U : A.T.left.Opens) (z : D.T.left), z ∈ f ⁻¹ᵁ U →
      ∃ (V : A.T.left.Opens) (W : D.T.left.Opens) (_ : V ≤ U)
        (h : W ≤ f ⁻¹ᵁ V), z ∈ W ∧ mapsD (A.dpow V) (D.dpow W) (f.appLE V W h).hom)
    (U : A.T.left.Opens) :
    mapsD (A.dpow U) (D.dpow (f ⁻¹ᵁ U)) (f.app U).hom := by
  have hmap (V : A.T.left.Opens) (W : D.T.left.Opens)
      (hV : V ≤ U) (hW : W ≤ f ⁻¹ᵁ V)
      (hm : mapsD (A.dpow V) (D.dpow W) (f.appLE V W hW).hom) :
      mapsD (A.dpow U) (D.dpow W)
        (f.appLE U W (hW.trans ((Opens.map f.base).map (homOfLE hV)).le)).hom := by
    rw [← f.map_appLE hW (homOfLE hV).op, CommRingCat.hom_comp]
    have ha : mapsD (A.dpow U) (A.dpow V) (A.T.left.presheaf.map (homOfLE hV).op).hom :=
      A.dpow_restrict hV
    exact hm.comp ha
  have hmem (x : Γ(A.T.left, U)) (hx : x ∈ RingHom.ker (A.i.app U).hom) :
      f.app U x ∈ RingHom.ker (D.i.app (f ⁻¹ᵁ U)).hom := by
    apply (Crystalline.definingIdeal D.i).isSheaf (f.app U x)
    intro z hz
    obtain ⟨V, W, hV, hW, hzW, hm⟩ := hloc U z hz
    exact ⟨W, homOfLE (hW.trans ((Opens.map f.base).map (homOfLE hV)).le),
      (hmap V W hV hW hm).1 (Ideal.mem_map_of_mem _ hx), hzW⟩
  refine ⟨Ideal.map_le_iff_le_comap.mpr hmem, ?_⟩
  intro n x hx
  apply TopCat.Presheaf.IsSheaf.section_ext D.T.left.sheaf.property
  intro z hz
  obtain ⟨V, W, hV, hW, hzW, hm⟩ := hloc U z hz
  have hWU := hW.trans ((Opens.map f.base).map (homOfLE hV)).le
  refine ⟨W, hWU, hzW, ?_⟩
  exact ((hmap V W hV hW hm).2 n x hx).trans
    ((D.dpow_restrict hWU).2 n _ (hmem x hx)).symm

private theorem mapsD_appLE {D A : RamifiedCrisObj M X} (f : D ⟶ A)
    (t : D.T.left ⟶ A.T.left) (ht : t = f.t.left) (V : A.T.left.Opens)
    (W : D.T.left.Opens) (h : W ≤ t ⁻¹ᵁ V) :
    mapsD (A.dpow V) (D.dpow W) (t.appLE V W h).hom := by
  subst t
  have hres : mapsD (D.dpow (f.t.left ⁻¹ᵁ V)) (D.dpow W)
      (D.T.left.presheaf.map (homOfLE h).op).hom := D.dpow_restrict h
  have hm : mapsD (A.dpow V) (D.dpow (f.t.left ⁻¹ᵁ V)) (f.t.left.app V).hom := f.dp_compat V
  exact hres.comp hm

private theorem mapsD_cartesian {D B A : RamifiedCrisObj M X} (f : B ⟶ A)
    (hp : IsPullback B.i f.u.left f.t.left A.i)
    (t : D.T ⟶ B.T) (k : D ⟶ A) (hk : t.left ≫ f.t.left = k.t.left)
    (U : B.T.left.Opens) :
    mapsD (B.dpow U) (D.dpow (t.left ⁻¹ᵁ U)) (t.left.app U).hom := by
  let := A.isClosed
  let := B.isClosed
  refine mapsD_local D B t.left ?_ U
  intro U z hz
  obtain ⟨V₀, hV₀, hzV₀, -⟩ := Opens.isBasis_iff_nbhd.mp
    A.T.left.isBasis_affineOpens (U := ⊤) (x := f.t.left (t.left z)) trivial
  obtain ⟨V, hV, hzV, hVU⟩ := Opens.isBasis_iff_nbhd.mp
    B.T.left.isBasis_affineOpens (U := U ⊓ f.t.left ⁻¹ᵁ V₀) ⟨hz, hzV₀⟩
  obtain ⟨W, _, hzW, hWV⟩ := Opens.isBasis_iff_nbhd.mp
    D.T.left.isBasis_affineOpens (U := t.left ⁻¹ᵁ V) (x := z) hzV
  refine ⟨V, W, hVU.trans inf_le_left, hWV, hzW, ?_⟩
  refine mapsD.cancel (γ := A.dpow V₀) (δ := B.dpow V) (η := D.dpow W)
    (a := (f.t.left.appLE V₀ V (hVU.trans inf_le_right)).hom) (b := (t.left.appLE V W hWV).hom)
    (appLE_comm t V W hWV)
    (ker_baseChange A.i B.i _ _ hp ⟨V₀, hV₀⟩ ⟨V, hV⟩ (hVU.trans inf_le_right))
    (mapsD_appLE f _ rfl V₀ V (hVU.trans inf_le_right)) ?_
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact mapsD_appLE k _ hk _ _ _

private theorem liftEtale (A : RamifiedCrisObj M X) {P : Scheme.{0}} (p : P ⟶ A.T.left)
    [AlgebraicGeometry.Etale p] :
    ∃ (D : RamifiedCrisObj M X) (a : D ⟶ A) (e : D.T.left ≅ P),
      IsRamifiedCrisEtaleArrow M a ∧ a.t.left = e.hom ≫ p := by
  let := A.isClosed
  let T : Over (specB H) := Over.mk (p ≫ A.T.hom)
  let t : T ⟶ A.T := Over.homMk p rfl
  let i := pullback.snd A.i p
  let : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.snd A.i p))
  let u := pullback.fst A.i p
  let U : X.left.Etale := MorphismProperty.Over.mk ⊤ (u ≫ A.U.hom) inferInstance
  have hp : IsPullback i u p A.i := (IsPullback.of_hasPullback _ _).flip
  let : AlgebraicGeometry.Flat t.left := inferInstanceAs (AlgebraicGeometry.Flat p)
  obtain ⟨γ, hres, hγ, hb⟩ := extendPowers A t i u hp
  have hw : i ≫ p ≫ A.T.hom = (u ≫ A.U.hom) ≫ X.hom := by
    rw [← Category.assoc, hp.w, Category.assoc, A.overBase, Category.assoc]
  let D : RamifiedCrisObj M X :=
    { U := U
      T := T
      i := i
      isClosed := inferInstanceAs (IsClosedImmersion (pullback.snd A.i p))
      overBase := hw
      dpow := γ
      dpow_restrict := fun h ↦ hres h
      local_bound := hb }
  have hc (V : A.T.left.Opens) : mapsD (A.dpow V) (D.dpow (p ⁻¹ᵁ V)) (p.app V).hom := by
    refine mapsD_local D A p ?_ V
    intro W z hz
    obtain ⟨V, hV, hzV, hVW⟩ := Opens.isBasis_iff_nbhd.mp A.T.left.isBasis_affineOpens
      (U := W) (x := p z) hz
    obtain ⟨W', hW', hzW', hl⟩ := Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
      (U := p ⁻¹ᵁ V) (x := z) hzV
    exact ⟨V, W', hVW, hl, hzW', hγ ⟨V, hV⟩ ⟨W', hW'⟩ hl⟩
  let a : D ⟶ A := ⟨MorphismProperty.Over.homMk u rfl, t, hp.w, hc⟩
  exact ⟨D, a, Iso.refl P, ⟨inferInstanceAs (AlgebraicGeometry.Etale p), hp⟩,
    (Category.id_comp _).symm⟩

end EtaleBaseChange

/-- Paper: Complete III.4.2.3.2, p. 316. An étale map to the ambient scheme of a
thickening lifts to a cartesian étale morphism of ramified crystalline objects. -/
theorem RamifiedCrisObj.exists_etale_lift {M : IntegralModel c} {X : Over (specB H)}
    (A : RamifiedCrisObj M X) {P : Scheme.{0}} (p : P ⟶ A.T.left)
    [AlgebraicGeometry.Etale p] :
    ∃ (D : RamifiedCrisObj M X) (a : D ⟶ A) (e : D.T.left ≅ P),
      IsRamifiedCrisEtaleArrow M a ∧ a.t.left = e.hom ≫ p :=
  liftEtale A p

section Descent

variable {X : Over (specB H)}

/-- Descent only requires a commuting square of thickenings with an ambient pullback.
The universal property in schemes suffices to test matching on every overlap. -/
private def liftsEtaleSquares (X : Over (specB H)) : Prop :=
  ∀ {A B T : RamifiedCrisObj M X} (f : A ⟶ T) (g : B ⟶ T),
    IsRamifiedCrisEtaleArrow M g →
    ∃ (D : RamifiedCrisObj M X) (p : D ⟶ A) (q : D ⟶ B),
      p ≫ f = q ≫ g ∧ IsRamifiedCrisEtaleArrow M p ∧
      IsPullback p.t.left q.t.left f.t.left g.t.left

private theorem liftThroughCartesian {B D T : RamifiedCrisObj M X}
    (g : B ⟶ T) (hg : IsRamifiedCrisEtaleArrow M g) (k : D ⟶ T)
    (q : D.T.left ⟶ B.T.left) (hq : q ≫ g.t.left = k.t.left) :
    ∃ b : D ⟶ B, k = b ≫ g ∧ b.t.left = q := by
  have hw : q ≫ B.T.hom = D.T.hom := by
    rw [← Over.w g.t, ← Category.assoc, hq, Over.w]
  let t : D.T ⟶ B.T := Over.homMk q hw
  obtain ⟨u, hu, hv⟩ := hg.2.exists_lift (D.i ≫ q) k.u.left
    (by rw [Category.assoc, hq, k.comm])
  have huX : u ≫ B.U.hom = D.U.hom := by
    have h : g.u.left ≫ T.U.hom = B.U.hom := g.u.w
    rw [← h, ← Category.assoc, hv]
    exact k.u.w
  let b : D ⟶ B := ⟨MorphismProperty.Over.homMk u huX, t, hu.symm,
    mapsD_cartesian g hg.2 t k hq⟩
  exact ⟨b, RamifiedCrisHom.ext (MorphismProperty.Over.Hom.ext hv.symm)
    (Over.OverMorphism.ext hq.symm), rfl⟩

private theorem etaleSquares (X : Over (specB H)) : liftsEtaleSquares M X := by
  intro A B T f g hg
  let := hg.1
  obtain ⟨D, a, e, ha, he⟩ := liftEtale A (pullback.fst f.t.left g.t.left)
  let q := e.hom ≫ pullback.snd f.t.left g.t.left
  have hw : q ≫ g.t.left = a.t.left ≫ f.t.left := by
    rw [he, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨b, hb, hq⟩ := liftThroughCartesian M g hg (a ≫ f) q hw
  exact ⟨D, a, b, hb, ha, IsPullback.of_iso_pullback
    ⟨hw.symm.trans (congrArg (· ≫ g.t.left) hq.symm)⟩ e he.symm hq.symm⟩

private theorem pullbackCover (L : liftsEtaleSquares M X)
    {T A : RamifiedCrisObj M X} (s : Sieve T) (hs : ContainsRamifiedCrisCover M T s)
    (f : A ⟶ T) : ContainsRamifiedCrisCover M A (s.pullback f) := by
  intro x
  obtain ⟨B, g, hg, he, y, hy⟩ := hs (f.t.left.base x)
  obtain ⟨D, p, q, h, hp, H⟩ := L f g he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨D, p, ?_, hp, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private def ambient (X : Over (specB H)) : RamifiedCrisObj M X ⥤ Scheme.{0} where
  obj T := T.T.left
  map f := f.t.left
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem ambientCover {T : RamifiedCrisObj M X}
    {A : T.T.left → RamifiedCrisObj M X} (f : ∀ i, A i ⟶ T)
    (he : ∀ i, IsRamifiedCrisEtaleArrow M (f i))
    (hc : ∀ i, i ∈ Set.range (f i).t.left.base) :
    Presieve.IsSheafFor (Scheme.Γ ⋙ forget CommRingCat)
      (Presieve.ofArrows (fun i ↦ (A i).T.left) (fun i ↦ (f i).t.left)) := by
  apply Stacks.Sites.isSheaf_fpqcTopology_globalSections.isSheafFor
  apply Scheme.fppfTopology_le_fpqcTopology
  apply Precoverage.generate_mem_toGrothendieck
  apply (Scheme.ofArrows_mem_precoverage_iff
    (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation)).2
  refine ⟨fun i ↦ ⟨i, hc i⟩, fun i ↦ ?_⟩
  have : AlgebraicGeometry.Etale (f i).t.left := (he i).1
  exact ⟨inferInstance, inferInstance⟩

private theorem ambientSep {T : RamifiedCrisObj M X} (s : Sieve T)
    (hs : ContainsRamifiedCrisCover M T s) :
    Presieve.IsSeparatedFor ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  choose A f hf he hc using hs
  intro x a b ha hb
  apply (ambientCover M f he hc).isSeparatedFor.ext (t₁ := a) (t₂ := b)
  rintro _ _ ⟨i⟩
  exact (ha (f i) (hf i)).trans (hb (f i) (hf i)).symm

private theorem restrictFromSquare (P : Scheme.{0}ᵒᵖ ⥤ Type)
    {A B D T Z : Scheme.{0}} {p : D ⟶ A} {q : D ⟶ B} {f : A ⟶ T} {g : B ⟶ T}
    (H : IsPullback p q f g) (a : Z ⟶ A) (b : Z ⟶ B) (hab : a ≫ f = b ≫ g)
    (x : P.obj (op A)) (y : P.obj (op B)) (hm : P.map p.op x = P.map q.op y) :
    P.map a.op x = P.map b.op y := by
  obtain ⟨l, ha, hb⟩ := H.exists_lift a b hab
  rw [← ha, ← hb, op_comp, op_comp, P.map_comp, P.map_comp,
    types_comp_apply, types_comp_apply, hm]

/-- Glue on a point-indexed subfamily by descent of functions on schemes, then use
separatedness on pullback covers to recover the original sieve. -/
private theorem ambientDescent (L : liftsEtaleSquares M X)
    {T : RamifiedCrisObj M X} (s : Sieve T) (hs : ContainsRamifiedCrisCover M T s) :
    Presieve.IsSheafFor ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  let P := Scheme.Γ.{0} ⋙ forget CommRingCat
  let Q := (ambient M X).op ⋙ P
  choose A f hf he hc using hs
  let R := Presieve.ofArrows A f
  have hR : R ≤ s.arrows := by rintro _ _ ⟨i⟩; exact hf i
  have hgen : (Sieve.generate R).arrows ≤ s.arrows := (Sieve.generate_le_iff R s).2 hR
  have hcov : ContainsRamifiedCrisCover M T (Sieve.generate R) :=
    fun i ↦ ⟨A i, f i, Sieve.le_generate R _ _ (.mk i), he i, hc i⟩
  refine Presieve.isSheafFor_subsieve_aux Q hgen ?_
    (fun _ k _ ↦ ambientSep M _ (pullbackCover M L _ hcov k))
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro x hx
  apply (Presieve.isSheafFor_arrows_iff _ _).mp (ambientCover M f he hc) x
  intro i j Z a b hab
  obtain ⟨D, p, q, h, _, H⟩ := L (f i) (f j) (he j)
  exact restrictFromSquare P H a b hab (x i) (x j) (hx i j D p q h)

private theorem sheafOfEtaleSquares (X : Over (specB H)) (L : liftsEtaleSquares M X) :
    Presheaf.IsSheaf (ramifiedCrisTopology M X) (ramifiedCrisStructurePresheaf M X) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  let Q := (ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  have le : ramifiedCrisTopology M X ≤ Sheaf.finestTopologySingle Q := by
    apply sInf_le
    intro T s hs A f
    exact ambientDescent M L _ (pullbackCover M L s hs f)
  intro T s hs
  have h := le T hs T (𝟙 T)
  rw [Sieve.pullback_id] at h
  exact Presieve.isSheafFor_of_nat_equiv (P₁ := Q)
    (P₂ := ramifiedCrisStructurePresheaf M X ⋙ forget _)
    (fun {_} ↦ Equiv.ulift.symm) (fun _ _ _ _ ↦ rfl) h

end Descent

/-- Paper: Complete III.4.2.3.2, p. 316. The structure presheaf `T ↦ Γ(T, 𝒪_T)` is a sheaf on
`Cris_A(X/B)` for the étale topology. -/
theorem ramifiedCrisStructurePresheaf_isSheaf (X : Over (specB H)) :
    Presheaf.IsSheaf (ramifiedCrisTopology M X) (ramifiedCrisStructurePresheaf M X) :=
  sheafOfEtaleSquares M X (etaleSquares M X)

/-- Paper: Complete III.4.2.3.2, p. 316. The structure sheaf `𝒪` on `Cris_A(X/B)`. -/
def ramifiedCrisStructureSheaf (X : Over (specB H)) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  ⟨ramifiedCrisStructurePresheaf M X, ramifiedCrisStructurePresheaf_isSheaf M X⟩

/-- The structure sheaf takes global sections of the ambient thickening. -/
theorem ramifiedCrisStructureSheaf_obj_def (X : Over (specB H))
    (T : (RamifiedCrisObj M X)ᵒᵖ) :
    (ramifiedCrisStructureSheaf M X).obj.obj T =
      letI : Algebra (𝓞 H) Γ(T.unop.T.left, ⊤) :=
        (overSpecBAlgMap (T := T.unop.T) ⊤).toAlgebra
      letI : Module (𝓞 H) Γ(T.unop.T.left, ⊤) := Algebra.toModule
      (moduleCatLift (𝓞 H)).obj (ModuleCat.of (𝓞 H) Γ(T.unop.T.left, ⊤)) := by
  rfl

/-- The structure sheaf acts by pullback along the ambient morphism. -/
theorem ramifiedCrisStructureSheaf_map_def (X : Over (specB H))
    {T₁ T₂ : (RamifiedCrisObj M X)ᵒᵖ} (f : T₁ ⟶ T₂) :
    letI : Algebra (𝓞 H) Γ(T₁.unop.T.left, ⊤) :=
      (overSpecBAlgMap (T := T₁.unop.T) ⊤).toAlgebra
    letI : Algebra (𝓞 H) Γ(T₂.unop.T.left, ⊤) :=
      (overSpecBAlgMap (T := T₂.unop.T) ⊤).toAlgebra
    letI : Module (𝓞 H) Γ(T₁.unop.T.left, ⊤) := Algebra.toModule
    letI : Module (𝓞 H) Γ(T₂.unop.T.left, ⊤) := Algebra.toModule
    HEq ((ramifiedCrisStructureSheaf M X).obj.map f)
      ((moduleCatLift (𝓞 H)).map
        (ModuleCat.ofHom (R := 𝓞 H) (X := ModuleCat.of (𝓞 H) Γ(T₁.unop.T.left, ⊤))
          (Y := ModuleCat.of (𝓞 H) Γ(T₂.unop.T.left, ⊤))
          ((overSpecBAlgHomTop f.unop.t).toLinearMap))) := by
  rfl

section CohomologyDefs

attribute [local instance] HasDerivedCategory.standard

/-- Injective resolutions on the ramified crystalline site. -/
theorem exists_ramifiedCris_injectiveResolution (X : Over (specB H))
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    ∃ (I : CochainComplex (Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℕ)
      (ι : (CochainComplex.single₀ _).obj ℱ ⟶ I), QuasiIso ι ∧ ∀ n, Injective (I.X n) := by
  let J := ramifiedCrisTopology M X
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  have : IsGrothendieckAbelian.{1, 1, 2} (Sheaf J A) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : EnoughInjectives (Sheaf J A) := IsGrothendieckAbelian.enoughInjectives.{1}
  let I := InjectiveResolution.of ℱ
  exact ⟨I.cocomplex, I.ι, I.quasiIso, I.injective⟩

private instance instRamifiedCrisGammaZero (X : Over (specB H)) :
    (sheafToPresheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      lim).PreservesZeroMorphisms where
  map_zero ℱ 𝒢 := by
    apply limit.hom_ext
    intro T
    simp only [Functor.comp_map, lim_map, limMap_π, Limits.zero_comp]
    change limit.π _ T ≫ (0 : ℱ.obj.obj T ⟶ 𝒢.obj.obj T) = 0
    exact Limits.comp_zero

/-- Paper: Complete III.4.2.3.2 & Theorem III.4.2.3.2, pp. 316, 318. Derived global sections
`RΓ(Cris_A(X/B), ℱ)` in `D(B)` of a sheaf of `B`-modules on `Cris_A(X/B)`. -/
def ramifiedCrisSheafCohomology (X : Over (specB H))
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  let Γ := sheafToPresheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙ lim
  let I := (exists_ramifiedCris_injectiveResolution M X ℱ).choose
  DerivedCategory.Q.obj (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
    ComplexShape.embeddingUpNat)

/-- Evaluate derived global sections using the chosen injective resolution. -/
theorem ramifiedCrisSheafCohomology_eq (X : Over (specB H))
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    [(sheafToPresheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      lim).PreservesZeroMorphisms] :
    let Γ := sheafToPresheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙ lim
    let I := (exists_ramifiedCris_injectiveResolution M X ℱ).choose
    ramifiedCrisSheafCohomology M X ℱ =
      DerivedCategory.Q.obj (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
        ComplexShape.embeddingUpNat) := by
  rfl

/-- Paper: Complete III.4.2.3.2, p. 316. Ramified crystalline cohomology over general bases
`RΓ(Cris_A(X/B), 𝒪)` in `D(B)`. -/
def ramifiedCrisCohomology (X : Over (specB H)) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  ramifiedCrisSheafCohomology M X (ramifiedCrisStructureSheaf M X)

/-- Characterizing equation of `ramifiedCrisCohomology`. -/
theorem ramifiedCrisCohomology_eq (X : Over (specB H)) :
    ramifiedCrisCohomology M X =
      ramifiedCrisSheafCohomology M X (ramifiedCrisStructureSheaf M X) := by
  rfl

/-- Paper: Complete Theorem III.4.2.3.1 (Comparison with ramified crystalline cohomology),
(III.4.2.3.3), p. 316. For smooth `X/B`, `C_Ad(X) ⊗ᴸ_S B ≃ RΓ(Cris_A(X/B), 𝒪)` in `D(B)`. -/
theorem ramifiedCris_comparison (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty ((moduleCatLift (𝓞 H)).mapDerivedCategory.obj
        ((derivedBaseChangeFunctor (PowerSeries.constantCoeff :
            PowerSeries (𝓞 H) →+* 𝓞 H)).obj
          (etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M))) ≅
      ramifiedCrisCohomology M X.obj) := by sorry

end CohomologyDefs

end RamifiedCrystallineSite


section CrystallineCoefficients

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.3.4, p. 318. A quasi-coherent crystal of modules on `Cris_A(X/B)`:
a sheaf of `B`-modules `ℳ` carrying compatible `Γ(T, 𝒪_T)`-module structures on all thickenings
`T` such that every morphism `f : T' ⟶ T` of affine thickenings induces a base-change isomorphism
`Γ(T', 𝒪_{T'}) ⊗_{Γ(T, 𝒪_T)} ℳ(T) ≃ ℳ(T')` (which simultaneously captures quasi-coherence on each
thickening and the crystal property). -/
structure RamifiedCrisCrystal (X : Over (specB H)) where
  sheaf : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))
  modStruct : ∀ T : RamifiedCrisObj M X, Module Γ(T.T.left, ⊤) (sheaf.obj.obj (op T))
  scalarTower : ∀ T : RamifiedCrisObj M X,
    letI : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) :=
      ((overSpecBAlgMap (T := T.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
    letI : Module Γ(T.T.left, ⊤) (sheaf.obj.obj (op T)) := modStruct T
    IsScalarTower (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) (sheaf.obj.obj (op T))
  map_smul : ∀ {T₁ T₂ : RamifiedCrisObj M X} (f : T₁ ⟶ T₂) (r : Γ(T₂.T.left, ⊤))
    (m : sheaf.obj.obj (op T₂)),
    letI : Module Γ(T₂.T.left, ⊤) (sheaf.obj.obj (op T₂)) := modStruct T₂
    letI : Module Γ(T₁.T.left, ⊤) (sheaf.obj.obj (op T₁)) := modStruct T₁
    sheaf.obj.map f.op (r • m) = (f.t.left.appTop r) • sheaf.obj.map f.op m
  baseChange_bijective : ∀ {T₁ T₂ : RamifiedCrisObj M X} (f : T₁ ⟶ T₂),
    IsAffine T₁.T.left → IsAffine T₂.T.left →
    letI : Algebra Γ(T₂.T.left, ⊤) Γ(T₁.T.left, ⊤) := f.t.left.appTop.hom.toAlgebra
    letI : Module Γ(T₂.T.left, ⊤) (sheaf.obj.obj (op T₂)) := modStruct T₂
    letI : Module Γ(T₁.T.left, ⊤) (sheaf.obj.obj (op T₁)) := modStruct T₁
    letI : Module Γ(T₂.T.left, ⊤) (sheaf.obj.obj (op T₁)) :=
      Module.compHom (sheaf.obj.obj (op T₁)) f.t.left.appTop.hom
    Function.Bijective
      (TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun m ↦ a • sheaf.obj.map f.op m
              map_add' := fun m₁ m₂ ↦ by rw [map_add, smul_add]
              map_smul' := fun r m ↦ by
                change a • sheaf.obj.map f.op (r • m) =
                  (f.t.left.appTop r) • (a • sheaf.obj.map f.op m)
                rw [map_smul f r m, smul_comm] }
          map_add' := fun a₁ a₂ ↦ by ext m; exact add_smul a₁ a₂ _
          map_smul' := fun r a ↦ by
            ext m
            change (f.t.left.appTop r * a) • sheaf.obj.map f.op m =
              (f.t.left.appTop r) • (a • sheaf.obj.map f.op m)
            rw [mul_smul] } :
        TensorProduct Γ(T₂.T.left, ⊤) Γ(T₁.T.left, ⊤) (sheaf.obj.obj (op T₂)) →ₗ[Γ(T₂.T.left, ⊤)]
          sheaf.obj.obj (op T₁))

section StructureCrystalHelpers

@[instance_reducible]
private def ramifiedCrisStructureMod (X : Over (specB H)) (T : RamifiedCrisObj M X) :
    Module Γ(T.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T)) :=
  inferInstanceAs (Module Γ(T.T.left, ⊤) (ULift.{1} Γ(T.T.left, ⊤)))

private theorem ramifiedCrisStructure_scalarTower (X : Over (specB H)) (T : RamifiedCrisObj M X) :
    letI : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) :=
      ((overSpecBAlgMap (T := T.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
    letI : Module Γ(T.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T)) :=
      ramifiedCrisStructureMod M X T
    IsScalarTower (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤)
      ((ramifiedCrisStructureSheaf M X).obj.obj (op T)) := by
  letI : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) :=
    ((overSpecBAlgMap (T := T.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom).toAlgebra
  letI : Module Γ(T.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T)) :=
    ramifiedCrisStructureMod M X T
  refine ⟨fun b r m ↦ ?_⟩
  let m' : ULift.{1} Γ(T.T.left, ⊤) := m
  exact congrArg ULift.up (mul_assoc (overSpecBAlgMap (T := T.T) ⊤ b.down) r m'.down)

private theorem ramifiedCrisStructure_map_smul (X : Over (specB H))
    {T₁ T₂ : RamifiedCrisObj M X} (f : T₁ ⟶ T₂) (r : Γ(T₂.T.left, ⊤))
    (m : (ramifiedCrisStructureSheaf M X).obj.obj (op T₂)) :
    letI : Module Γ(T₂.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T₂)) :=
      ramifiedCrisStructureMod M X T₂
    letI : Module Γ(T₁.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T₁)) :=
      ramifiedCrisStructureMod M X T₁
    (ramifiedCrisStructureSheaf M X).obj.map f.op (r • m) =
      (f.t.left.appTop r) • (ramifiedCrisStructureSheaf M X).obj.map f.op m := by
  let m' : ULift.{1} Γ(T₂.T.left, ⊤) := m
  exact congrArg ULift.up (map_mul f.t.left.appTop.hom r m'.down)

section TensorUnit

private theorem uliftTensorUnit_bijective {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    letI : Algebra R S := φ.toAlgebra
    ∀ L : S ⊗[R] ULift.{1} R →ₗ[R] ULift.{1} S,
      (∀ a m, L (a ⊗ₜ[R] m) = ULift.up (a * φ m.down)) → Function.Bijective L := by
  let : Algebra R S := φ.toAlgebra
  intro L hL
  let e : S ⊗[R] ULift.{1} R ≃ₗ[R] ULift.{1} S :=
    (TensorProduct.congr (LinearEquiv.refl R S) ULift.moduleEquiv).trans
      ((TensorProduct.rid R S).trans ULift.moduleEquiv.symm)
  have he : L = e.toLinearMap :=
    TensorProduct.ext' (g := L) (h := e.toLinearMap) fun a m ↦
      (hL a m).trans (congrArg ULift.up (mul_comm a (φ m.down)))
  rw [he]
  exact e.bijective

end TensorUnit

private theorem ramifiedCrisStructure_baseChange (X : Over (specB H))
    {T₁ T₂ : RamifiedCrisObj M X} (f : T₁ ⟶ T₂) :
    letI : Algebra Γ(T₂.T.left, ⊤) Γ(T₁.T.left, ⊤) := f.t.left.appTop.hom.toAlgebra
    letI : Module Γ(T₂.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T₂)) :=
      ramifiedCrisStructureMod M X T₂
    letI : Module Γ(T₁.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T₁)) :=
      ramifiedCrisStructureMod M X T₁
    letI : Module Γ(T₂.T.left, ⊤) ((ramifiedCrisStructureSheaf M X).obj.obj (op T₁)) :=
      Module.compHom _ f.t.left.appTop.hom
    Function.Bijective
      (TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun m ↦ a • (ramifiedCrisStructureSheaf M X).obj.map f.op m
              map_add' := fun m₁ m₂ ↦ by rw [map_add, smul_add]
              map_smul' := fun r m ↦ by
                change a • (ramifiedCrisStructureSheaf M X).obj.map f.op (r • m) =
                  (f.t.left.appTop r) • (a • (ramifiedCrisStructureSheaf M X).obj.map f.op m)
                rw [ramifiedCrisStructure_map_smul M X f r m, smul_comm] }
          map_add' := fun a₁ a₂ ↦ by ext m; exact add_smul a₁ a₂ _
          map_smul' := fun r a ↦ by
            ext m
            change (f.t.left.appTop r * a) • (ramifiedCrisStructureSheaf M X).obj.map f.op m =
              (f.t.left.appTop r) • (a • (ramifiedCrisStructureSheaf M X).obj.map f.op m)
            rw [mul_smul] } :
        TensorProduct Γ(T₂.T.left, ⊤) Γ(T₁.T.left, ⊤)
            ((ramifiedCrisStructureSheaf M X).obj.obj (op T₂)) →ₗ[Γ(T₂.T.left, ⊤)]
          (ramifiedCrisStructureSheaf M X).obj.obj (op T₁)) := by
  refine uliftTensorUnit_bijective f.t.left.appTop.hom _ ?_
  intro a m
  rfl

end StructureCrystalHelpers

/-- Paper: Complete III.4.2.3.4, p. 318. The structure crystal `𝒪` on `Cris_A(X/B)`. -/
def ramifiedCrisStructureCrystal (X : Over (specB H)) : RamifiedCrisCrystal M X where
  sheaf := ramifiedCrisStructureSheaf M X
  modStruct := ramifiedCrisStructureMod M X
  scalarTower := ramifiedCrisStructure_scalarTower M X
  map_smul := ramifiedCrisStructure_map_smul M X
  baseChange_bijective f _ _ := ramifiedCrisStructure_baseChange M X f

/-! #### Normalized cosimplicial complexes `N(-)` on modules and sheaves -/

end CrystallineCoefficients

end Masullo.ADIII
