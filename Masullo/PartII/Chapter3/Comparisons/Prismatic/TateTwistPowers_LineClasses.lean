module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Tate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Split

/-!
# The module `A{-1}` as second cohomology of the projective line

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, p. 207. The module underlying
`A{-1} = cofib(Â → C_A(ℙ¹))[2]` is `H²(C_A(ℙ¹))`, and this is the module of maps
`Â[-2] ⟶ C_A(ℙ¹)`. Together with the unit, a generator of this module splits `C_A(ℙ¹)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Masullo.PartII.Chapter2
open Masullo.ADIV.PrimeComparison Masullo.ADIV.ProjectiveLineTate
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted

attribute [local instance] HasDerivedCategory.standard

universe u

section Ring

variable {S : Type u} [CommRing S]

/-- Maps `S[-q] ⟶ K` are classes in `H^q(K)`, for modules in the universe of `S`. -/
def ringClassEquiv (K : DerivedCategory (ModuleCat.{u} S)) (q : ℤ) :
    ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K) ≃ₗ[S]
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) q).obj K :=
  have : Projective (ModuleCat.of S S) := ModuleCat.projective_of_categoryTheory_projective _
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of S S) K q S).trans
    { toFun := fun f => f.hom (1 : S)
      invFun := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton S _ y)
      left_inv := fun _ => ModuleCat.hom_ext (LinearMap.ext_ring (one_smul S _))
      right_inv := fun y => one_smul S y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem ringClassEquiv_natural {K K' : DerivedCategory (ModuleCat.{u} S)} (g : K ⟶ K') (q : ℤ)
    (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K) :
    ringClassEquiv K' q (x ≫ g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) q).map g).hom (ringClassEquiv K q x) :=
  congrArg (fun h => h.hom (1 : S)) (DerivedCategory.homologyFromSingle_comp _ _ q x g)

theorem ring_scalars : Function.Bijective fun r : S => r • 𝟙 (ModuleCat.of S S) := by
  refine ⟨fun r r' h => ?_, fun f => ⟨f.hom (1 : S), ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩⟩
  · have := congrArg (fun f => f.hom (1 : S)) h
    change r * 1 = r' * 1 at this
    rwa [mul_one, mul_one] at this
  · exact mul_one (f.hom (1 : S))

/-- A class in `H^q` which is a basis gives an isomorphism when the cohomology vanishes in the other
degrees. -/
theorem isIso_ringClass {K : DerivedCategory (ModuleCat.{u} S)} {q : ℤ}
    (h : ∀ i, i ≠ q → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj K))
    (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K)
    (hx : Function.Bijective fun r : S => r • ringClassEquiv K q x) : IsIso x := by
  rw [DerivedCategory.isIso_iff]
  intro i
  by_cases hi : i = q
  · subst hi
    have h₁ : (DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).inv.app (ModuleCat.of S S) ≫
        (DerivedCategory.homologyFunctor _ i).map x =
          ModuleCat.ofHom (LinearMap.toSpanSingleton S _ (ringClassEquiv K i x)) :=
      ModuleCat.hom_ext (LinearMap.ext_ring (one_smul S _).symm)
    have h₂ : IsIso (ModuleCat.ofHom (LinearMap.toSpanSingleton S _ (ringClassEquiv K i x))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hx
    rw [← h₁] at h₂
    exact (isIso_comp_left_iff ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).inv.app
      (ModuleCat.of S S)) ((DerivedCategory.homologyFunctor _ i).map x)).mp h₂
  · have h₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
        ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S))) := by
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact (DerivedCategory.isGE_iff _ q).mp inferInstance i hi
      · exact (DerivedCategory.isLE_iff _ q).mp inferInstance i hi
    exact h₁.isIso (h i hi) _

end Ring

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

local notation "Â" => AdicCompletion G.I A

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- The cohomology `C_A(ℙ¹)` of the projective line over `A / I`. -/
@[expose] def lineCohomology : DerivedCategory (ModuleCat.{u} Â) :=
  DerivedCategory.Plus.ι.obj (completedSiteCohomology (projectiveLineMap (A ⧸ G.I)) N k)

private theorem base_zero (i : ℤ) (hi : i ≠ 0) : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) i).obj
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of Â Â))) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (DerivedCategory.isGE_iff _ 0).mp inferInstance i hi
  · exact (DerivedCategory.isLE_iff _ 0).mp inferInstance i hi

private theorem cofiber_isIso : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map
    (toUnitCofiber N k)) := by
  have hT := unitCofiber_distinguished N k
  have : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT 2).mpr
      ((base_zero 2 (by norm_num)).eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 2 3).mpr
      ((base_zero 3 (by norm_num)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The module `A{-1}` is `H²(C_A(ℙ¹))`, by the map to
the cofibre of the unit and the shift. -/
def inverseTateSecond : inverseTateLine N k ≃ₗ[Â]
    (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k) :=
  have := cofiber_isIso N k
  (((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).shiftIso 2 0 2 (by norm_num)).app
    (unitCofiber N k) ≪≫ (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map
      (toUnitCofiber N k))).symm).toLinearEquiv

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. Elements of `A{-1}` as maps
`Â[-2] ⟶ C_A(ℙ¹)`. -/
def inverseTateClass : inverseTateLine N k ≃ₗ[Â]
    ((DerivedCategory.singleFunctor _ 2).obj (ModuleCat.of Â Â) ⟶ lineCohomology N k) :=
  (inverseTateSecond N k).trans (ringClassEquiv (lineCohomology N k) 2).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). There is a generator of `A{-1}` which, with
the unit, splits `C_A(ℙ¹)`. -/
theorem exists_split_generator (hc : G.IsICrystalline) : ∃ x : inverseTateLine N k,
    (Function.Bijective fun r : Â => r • x) ∧
      JointlyUniversal (fun _ => True) (completedUnit (projectiveLineMap (A ⧸ G.I)) N k)
        (inverseTateClass N k x) := by
  have hT := unitCofiber_distinguished N k
  obtain ⟨hz, φ, -, ⟨y, hy⟩, hb⟩ := cofiber_generator N k hc hT
  have hb := hb y hy
  let g := (ringClassEquiv (unitCofiber N k) 2).symm y
  have hg : ringClassEquiv (unitCofiber N k) 2 g = y := (ringClassEquiv _ 2).apply_symm_apply y
  have hi : IsIso g := isIso_ringClass hz g (by rwa [hg])
  have : Projective (ModuleCat.of Â Â) := ModuleCat.projective_of_categoryTheory_projective _
  have h₀ : g ≫ unitCofiberBoundary N k = 0 := by
    have : (((DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
        (ModuleCat.of Â Â))⟦(1 : ℤ)⟧).IsLE (-1) :=
      DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by norm_num)
    exact DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective
      (by norm_num : (-1 : ℤ) < 2) _ _
  obtain ⟨b, hb'⟩ := Triangle.coyoneda_exact₃ _ hT g h₀
  have hb₁ : (show _ ⟶ lineCohomology N k from b) ≫ toUnitCofiber N k = g := hb'.symm
  refine ⟨(inverseTateClass N k).symm b, ?_, ?_⟩
  · let e := ((inverseTateClass N k).trans (ringClassEquiv (lineCohomology N k) 2)).trans
      (@asIso _ _ _ _ _ (cofiber_isIso N k)).toLinearEquiv
    have he : e ((inverseTateClass N k).symm b) = y := by
      refine Eq.trans ?_ hg
      refine Eq.trans ?_ (congrArg (ringClassEquiv (unitCofiber N k) 2) hb₁)
      refine Eq.trans ?_ (ringClassEquiv_natural _ 2 _).symm
      exact congrArg (fun z => ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map
        (toUnitCofiber N k)).hom (ringClassEquiv (lineCohomology N k) 2 z))
          ((inverseTateClass N k).apply_symm_apply b)
    refine (Function.Bijective.of_comp_iff' e.bijective _).mp ?_
    refine cast (congrArg Function.Bijective (funext fun r => ?_)) hb
    change r • y = e (r • (inverseTateClass N k).symm b)
    rw [map_smul, he]
  · exact cast (congrArg (JointlyUniversal (fun _ => True) _)
      ((inverseTateClass N k).apply_symm_apply b).symm) (jointlyUniversal_of_triangle hT hb₁)

/-- The map to the cofibre of the unit carries the class of an element of `A{-1}` to this element. -/
theorem inverseTateClass_spec (x : inverseTateLine N k) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)).hom
        (ringClassEquiv (lineCohomology N k) 2 (inverseTateClass N k x)) =
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).shiftIso 2 0 2 (by norm_num)).hom.app
        (unitCofiber N k)).hom x :=
  have := cofiber_isIso N k
  (congrArg _ ((ringClassEquiv (lineCohomology N k) 2).apply_symm_apply (inverseTateSecond N k x))).trans
    ((asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map
      (toUnitCofiber N k))).toLinearEquiv.apply_symm_apply _)

end Masullo.ADIV.TateTwist
