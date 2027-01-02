module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_BaseChange
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Classes
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Coefficient
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_HodgeTate
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

/-!
# Twists by lines and derived change of rings

Complete, §II.3.8.1, p. 206, and Proposition II.3.8.3.2, p. 210. Let `φ : S → T` be a ring map, `L` an
invertible `S`-module and `L'` an invertible `T`-module with `T ⊗_S L ≅ L'`. Restriction of scalars
carries the twist by `L'` to the twist by `L`. It follows that derived extension of scalars along `φ`,
which need not be flat, commutes with the twists:

`T ⊗ᴸ_S (K ⊗_S L) ≅ (T ⊗ᴸ_S K) ⊗_T L'`.

This isomorphism is characterized by the unit maps `K → T ⊗ᴸ_S K`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits TensorProduct
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.StringCobar Masullo.ADIV.CompletedSupplements
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard

universe u

section Universal

variable {C D : Type*} [Category* C] [Category* D] {V : D ⥤ C}

/-- A universal map remains universal after compatible equivalences of the source and the target. -/
theorem universalMap_twist {X : C} {Y : D} {x : X ⟶ V.obj Y} (h : UniversalMap V x) (F : C ⥤ C)
    (F' : D ⥤ D) [F.IsEquivalence] [F'.IsEquivalence] (α : V ⋙ F ≅ F' ⋙ V) :
    UniversalMap (X := F.obj X) (Y := F'.obj Y) V (F.map x ≫ α.hom.app Y) := by
  intro E
  let i := F'.objObjPreimageIso E
  have key (s : Y ⟶ F'.objPreimage E) : (F.map x ≫ α.hom.app Y) ≫ V.map (F'.map s ≫ i.hom) =
      F.map (x ≫ V.map s) ≫ α.hom.app _ ≫ V.map i.hom := by
    have n := α.hom.naturality s
    simp only [Functor.comp_map] at n
    rw [V.map_comp, F.map_comp, Category.assoc, Category.assoc, reassoc_of% n]
  refine ⟨fun t t' e => ?_, fun y => ?_⟩
  · obtain ⟨s, hs⟩ := F'.map_surjective (t ≫ i.inv)
    obtain ⟨s', hs'⟩ := F'.map_surjective (t' ≫ i.inv)
    have ht : t = F'.map s ≫ i.hom := by rw [hs, Category.assoc, i.inv_hom_id, Category.comp_id]
    have ht' : t' = F'.map s' ≫ i.hom := by rw [hs', Category.assoc, i.inv_hom_id, Category.comp_id]
    dsimp only at e
    rw [ht, ht', key, key, cancel_mono] at e
    rw [ht, ht', h.ext (F.map_injective e)]
  · obtain ⟨z, hz⟩ := F.map_surjective (y ≫ V.map i.inv ≫ α.inv.app _)
    obtain ⟨s, hs⟩ := h.exists z
    refine ⟨F'.map s ≫ i.hom, (key s).trans ?_⟩
    rw [hs, hz, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, ← V.map_comp, i.inv_hom_id]
    exact (congrArg (y ≫ ·) (V.map_id _)).trans (Category.comp_id _)

end Universal

section Lines

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The extension of scalars of a module along a ring map. -/
@[expose] def extendAlong (φ : R →+* S) (M : ModuleCat.{u} R) : ModuleCat.{u} S :=
  letI := φ.toAlgebra
  ModuleCat.of S (S ⊗[R] M)

theorem extendAlong_invertible (φ : R →+* S) (M : ModuleCat.{u} R) [Module.Invertible R M] :
    Module.Invertible S (extendAlong φ M) :=
  letI := φ.toAlgebra
  inferInstanceAs (Module.Invertible S (S ⊗[R] M))

/-- Extension of scalars in two steps: `T ⊗_S (S ⊗_R M) ≅ T ⊗_R M`. -/
def extendAlongComp (φ : R →+* S) (ψ : S →+* T) (M : ModuleCat.{u} R) :
    extendAlong ψ (extendAlong φ M) ≃ₗ[T] extendAlong (ψ.comp φ) M :=
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M

theorem extendAlongComp_tmul (φ : R →+* S) (ψ : S →+* T) (M : ModuleCat.{u} R) (t : T) (s : S)
    (m : M) :
    letI := φ.toAlgebra
    letI := ψ.toAlgebra
    letI := (ψ.comp φ).toAlgebra
    extendAlongComp φ ψ M (t ⊗ₜ[S] (s ⊗ₜ[R] m : S ⊗[R] M)) = (ψ s * t) ⊗ₜ[R] m := by rfl

end Lines

section Restrict

variable {S T : Type u} [CommRing S] [CommRing T] (φ : S →+* T) {L : ModuleCat.{u} S}
  {L' : ModuleCat.{u} T} (e : extendAlong φ L ≃ₗ[T] L')

/-- The twist of a restricted module by `L` is the twist by `L'`. -/
private def restrictTensorObj (Y : ModuleCat.{u + 1} T) :
    (tensorFunctor L).obj ((ModuleCat.restrictScalars.{u + 1} φ).obj Y) ≅
      (ModuleCat.restrictScalars.{u + 1} φ).obj ((tensorFunctor L').obj Y) :=
  letI := φ.toAlgebra
  letI : Module S Y := Module.compHom Y φ
  haveI : IsScalarTower S T Y := ⟨fun s t y => mul_smul (φ s) t y⟩
  let g : Y ⊗[S] L ≃ₗ[T] Y ⊗[T] L' :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S T T Y L).symm.trans
      (TensorProduct.congr (.refl T Y) e)
  have hs (s : S) (x : Y ⊗[S] L) : g (s • x) = φ s • g x :=
    (congrArg g (algebraMap_smul T s x).symm).trans (map_smul g (φ s) x)
  LinearEquiv.toModuleIso
    (show ((ModuleCat.restrictScalars.{u + 1} φ).obj Y) ⊗[S] L ≃ₗ[S]
        ((ModuleCat.restrictScalars.{u + 1} φ).obj (ModuleCat.of T (Y ⊗[T] L'))) from
      { toFun := g
        invFun := g.symm
        left_inv := g.left_inv
        right_inv := g.right_inv
        map_add' := g.map_add
        map_smul' := hs })

private theorem restrictTensorObj_tmul (Y : ModuleCat.{u + 1} T) (y : Y) (l : L) :
    letI := φ.toAlgebra
    (restrictTensorObj φ e Y).hom (show (tensorFunctor L).obj
      ((ModuleCat.restrictScalars.{u + 1} φ).obj Y) from
        TensorProduct.tmul S (M := (ModuleCat.restrictScalars.{u + 1} φ).obj Y) y l) =
      (show Y ⊗[T] L' from y ⊗ₜ[T] e ((1 : T) ⊗ₜ[S] l : T ⊗[S] L)) := by rfl

/-- Restriction of scalars carries the twist by `L'` to the twist by `L`. -/
def restrictTensor : ModuleCat.restrictScalars.{u + 1} φ ⋙ tensorFunctor L ≅
    tensorFunctor L' ⋙ ModuleCat.restrictScalars.{u + 1} φ :=
  NatIso.ofComponents (restrictTensorObj φ e)
    fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- On elements the comparison is `y ⊗ l ↦ y ⊗ e (1 ⊗ l)`. -/
theorem restrictTensor_tmul (Y : ModuleCat.{u + 1} T) (y : Y) (l : L) :
    letI := φ.toAlgebra
    (restrictTensor φ e).hom.app Y (show (tensorFunctor L).obj
      ((ModuleCat.restrictScalars.{u + 1} φ).obj Y) from
        TensorProduct.tmul S (M := (ModuleCat.restrictScalars.{u + 1} φ).obj Y) y l) =
      (show Y ⊗[T] L' from y ⊗ₜ[T] e ((1 : T) ⊗ₜ[S] l : T ⊗[S] L)) :=
  restrictTensorObj_tmul φ e Y y l

end Restrict

section Derived

/-- The twist of complexes by an invertible module, in the next universe. Since the module is flat the
tensor product is formed termwise. -/
@[expose] def lineTwist {S : Type u} [CommRing S] (L : ModuleCat.{u} S) [Module.Invertible S L] :
    DerivedCategory (ModuleCat.{u + 1} S) ⥤ DerivedCategory (ModuleCat.{u + 1} S) :=
  have := tensorFunctor_isEquivalence L
  (tensorFunctor L).mapDerivedCategory

theorem lineTwist_isEquivalence {S : Type u} [CommRing S] (L : ModuleCat.{u} S)
    [Module.Invertible S L] : (lineTwist L).IsEquivalence :=
  have := tensorFunctor_isEquivalence L
  Stacks.Injectives.mapDerivedCategory_isEquivalence (tensorFunctor L)

/-- Lifting the universe commutes with the twist by a line. -/
def raiseTensor {S : Type u} [CommRing S] (L : ModuleCat.{u} S) :
    ModuleCat.uliftFunctor.{u + 1, u} S ⋙ tensorFunctor L ≅
      twistBy L ⋙ ModuleCat.uliftFunctor.{u + 1, u} S :=
  NatIso.ofComponents (fun M => ((TensorProduct.congr (ULift.moduleEquiv : ULift.{u + 1} M ≃ₗ[S] M)
    (.refl S L)).trans (ULift.moduleEquiv : ULift.{u + 1} (M ⊗[S] L) ≃ₗ[S] _).symm).toModuleIso)
    fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Lifting the universe of complexes commutes with the twist by a line. -/
def raiseTwist {S : Type u} [CommRing S] (L : ModuleCat.{u} S) [Module.Invertible S L] :
    raise S ⋙ lineTwist L ≅ (twistBy L).mapDerivedCategory ⋙ raise S :=
  have := tensorFunctor_isEquivalence L
  Functor.mapDerivedCategoryCompIsoh (raiseTensor L) ≪≫
    (Functor.mapDerivedCategoryCompIsoh (Iso.refl (twistBy L ⋙
      ModuleCat.uliftFunctor.{u + 1, u} S))).symm

variable {S T : Type u} [CommRing S] [CommRing T] (φ : S →+* T) {L : ModuleCat.{u} S}
  {L' : ModuleCat.{u} T} [Module.Invertible S L] [Module.Invertible T L']
  (e : extendAlong φ L ≃ₗ[T] L')

/-- Derived restriction of scalars carries the twist by `L'` to the twist by `L`. -/
def restrictTwist : (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory ⋙ lineTwist L ≅
    lineTwist L' ⋙ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory :=
  have := tensorFunctor_isEquivalence L
  have := tensorFunctor_isEquivalence L'
  Functor.mapDerivedCategoryCompIsoh (restrictTensor φ e) ≪≫
    (Functor.mapDerivedCategoryCompIsoh (Iso.refl (tensorFunctor L' ⋙
      ModuleCat.restrictScalars.{u + 1} φ))).symm

/-- The twist of the unit `K → T ⊗ᴸ_S K` is universal among maps to complexes of `T`-modules. -/
theorem twistUnit_universal (K : DerivedCategory (ModuleCat.{u + 1} S)) :
    UniversalMap (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory
      (X := (lineTwist L).obj K)
      (Y := (lineTwist L').obj ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj K))
      ((lineTwist L).map ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app K) ≫
        (restrictTwist φ e).hom.app _) :=
  have := lineTwist_isEquivalence L
  have := lineTwist_isEquivalence L'
  universalMap_twist (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction K)
    (lineTwist L) (lineTwist L') (restrictTwist φ e)

private theorem exists_extendTwist (K : DerivedCategory (ModuleCat.{u + 1} S)) :
    ∃ i : (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((lineTwist L).obj K) ≅
        (lineTwist L').obj ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj K),
      (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((lineTwist L).obj K) ≫
          (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map i.hom =
        (lineTwist L).map ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app K) ≫
          (restrictTwist φ e).hom.app _ :=
  (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction _).iso
    (twistUnit_universal φ e K)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Derived extension of scalars commutes with the twist
by a line: `T ⊗ᴸ_S (K ⊗_S L) ≅ (T ⊗ᴸ_S K) ⊗_T L'` for `T ⊗_S L ≅ L'`. -/
def extendTwist (K : DerivedCategory (ModuleCat.{u + 1} S)) :
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((lineTwist L).obj K) ≅
      (lineTwist L').obj ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj K) :=
  (exists_extendTwist φ e K).choose

/-- The comparison of derived extension of scalars with the twist is compatible with the units
`K → T ⊗ᴸ_S K`. -/
theorem extendTwist_unit (K : DerivedCategory (ModuleCat.{u + 1} S)) :
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((lineTwist L).obj K) ≫
        (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map (extendTwist φ e K).hom =
      (lineTwist L).map ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app K) ≫
        (restrictTwist φ e).hom.app _ :=
  (exists_extendTwist φ e K).choose_spec

/-- The compatibility with the units determines the comparison. -/
theorem extendTwist_unique (K : DerivedCategory (ModuleCat.{u + 1} S))
    (i : (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((lineTwist L).obj K) ⟶
      (lineTwist L').obj ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj K))
    (h : (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((lineTwist L).obj K) ≫
        (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map i =
      (lineTwist L).map ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app K) ≫
        (restrictTwist φ e).hom.app _) : i = (extendTwist φ e K).hom :=
  (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction _).ext
    (h.trans (extendTwist_unit φ e K).symm)

/-- The comparison of derived extension of scalars with the twist is natural in the complex. -/
theorem extendTwist_natural {K K' : DerivedCategory (ModuleCat.{u + 1} S)} (g : K ⟶ K') :
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.map ((lineTwist L).map g) ≫
        (extendTwist φ e K').hom =
      (extendTwist φ e K).hom ≫
        (lineTwist L').map ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.map g) := by
  let ad := (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction
  let V := (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory
  refine (UniversalMap.unit ad _).ext ?_
  have h₁ := ad.unit.naturality ((lineTwist L).map g)
  have h₂ := congrArg (lineTwist L).map (ad.unit.naturality g)
  have h₃ := (restrictTwist φ e).hom.naturality
    ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.map g)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at h₁ h₂ h₃
  rw [V.map_comp, V.map_comp, ← reassoc_of% h₁, extendTwist_unit, reassoc_of% (extendTwist_unit φ e K),
    ← h₃, reassoc_of% h₂]

end Derived

end Masullo.ADIV.TateTwist
