module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-!
# Twisted maps of alternating cochains

Complete, Theorem II.3.8.4.1, p. 211, and §II.3.8.2, p. 208 (conventions for the semilinear
Frobenius on complexes).

Let `F` be an exact functor. A cosimplicial map `M ⟶ M' ⋙ F` induces a map from the alternating
cochains of `M` to the derived value of `F` on those of `M'`. For restriction of scalars along a
ring endomorphism this is a semilinear endomorphism of the cochains, and for the universe lift it
identifies the lift of the cochains with the cochains of the lift. Commutative squares of
cosimplicial maps give commutative squares in the derived category.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v

local notation "ι" => ComplexShape.embeddingUpNat

section Chain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E]

/-- The alternating cochains of a cosimplicial object, extended by zero to the integers. -/
@[expose] def cochains (C : Type*) [Category* C] [Abelian C] :
    CosimplicialObject C ⥤ CochainComplex C ℤ :=
  alternatingCofaceMapComplex C ⋙ (ι).extendFunctor C

/-- The inclusion of the value in simplicial degree `n` in the cochains. -/
@[expose] def place (M : CosimplicialObject C) (n : ℕ) :
    M.obj ⦋n⦌ ≅ ((cochains C).obj M).X ((ι).f n) :=
  (((alternatingCofaceMapComplex C).obj M).extendXIso ι rfl).symm

/-- A map out of the cochains is determined by its components in simplicial degrees. -/
theorem cochains_hom_ext {M : CosimplicialObject C} {K : CochainComplex C ℤ}
    {f g : (cochains C).obj M ⟶ K}
    (h : ∀ n, (place M n).hom ≫ f.f _ = (place M n).hom ≫ g.f _) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, rfl⟩ := hi
    exact (cancel_epi (place M n).hom).mp (h n)
  · exact (((alternatingCofaceMapComplex _).obj M).isZero_extend_X ι i
      (fun n hn => hi ⟨n, hn⟩)).eq_of_src _ _

theorem place_map {M N : CosimplicialObject C} (g : M ⟶ N) (n : ℕ) :
    (place M n).hom ≫ ((cochains C).map g).f _ = g.app ⦋n⦌ ≫ (place N n).hom := by
  have h := extendMap_f ((alternatingCofaceMapComplex C).map g) ι (rfl : (ι).f n = (ι).f n)
  refine (congrArg ((place M n).hom ≫ ·) h).trans ?_
  exact Iso.inv_hom_id_assoc _ _

variable (F : C ⥤ D) [F.Additive]

/-- The map of cochains induced by a cosimplicial map into the image of a functor. -/
@[expose] def twisted {M : CosimplicialObject D} {M' : CosimplicialObject C} (t : M ⟶ M' ⋙ F) :
    (cochains D).obj M ⟶ (F.mapHomologicalComplex (.up ℤ)).obj ((cochains C).obj M') :=
  extendMap ((alternatingCofaceMapComplex D).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        F).inv.app M') ι ≫
    (mapHomologicalComplexExtendIso F ((alternatingCofaceMapComplex C).obj M') ι).hom

theorem place_twisted {M : CosimplicialObject D} {M' : CosimplicialObject C} (t : M ⟶ M' ⋙ F)
    (n : ℕ) :
    (place M n).hom ≫ (twisted F t).f _ = t.app ⦋n⦌ ≫ F.map (place M' n).hom := by
  have h := extendMap_mapHomologicalComplexExtendIso_f F
    ((alternatingCofaceMapComplex C).obj M') ((alternatingCofaceMapComplex D).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        F).inv.app M') ι (rfl : (ι).f n = (ι).f n)
  refine (congrArg ((place M n).hom ≫ ·) h).trans ((Iso.inv_hom_id_assoc _ _).trans ?_)
  exact congrArg (· ≫ F.map (place M' n).hom) (Category.comp_id (t.app ⦋n⦌))

theorem twisted_natural {M N : CosimplicialObject D} {M' N' : CosimplicialObject C}
    {t : M ⟶ M' ⋙ F} {s : N ⟶ N' ⋙ F} {g : M ⟶ N} {h : M' ⟶ N'}
    (e : g ≫ s = t ≫ Functor.whiskerRight h F) :
    (cochains D).map g ≫ twisted F s =
      twisted F t ≫ (F.mapHomologicalComplex _).map ((cochains C).map h) := by
  apply cochains_hom_ext
  intro n
  have e' : g.app ⦋n⦌ ≫ s.app ⦋n⦌ = t.app ⦋n⦌ ≫ F.map (h.app ⦋n⦌) :=
    congrArg (fun k => k.app ⦋n⦌) e
  have h₁ := place_map g n
  have h₂ := place_twisted F s n
  have h₃ := place_twisted F t n
  have h₄ := congrArg F.map (place_map h n)
  rw [F.map_comp, F.map_comp] at h₄
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% h₁, h₂,
    reassoc_of% e', reassoc_of% h₃]
  exact congrArg (t.app ⦋n⦌ ≫ ·) h₄.symm

/-- An isomorphism into the image of a functor gives an isomorphism of cochains. -/
theorem twisted_isIso {M : CosimplicialObject D} {M' : CosimplicialObject C} (t : M ⟶ M' ⋙ F)
    [IsIso t] : IsIso (twisted F t) := by
  have h₁ : IsIso ((alternatingCofaceMapComplex D).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        F).inv.app M') := inferInstance
  have h₂ : IsIso (extendMap ((alternatingCofaceMapComplex D).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        F).inv.app M') ι) := @Functor.map_isIso _ _ _ _ _ _ ((ι).extendFunctor D) _ h₁
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (Iso.isIso_hom _)

end Chain

section Derived

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]

section One

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The map to the derived value of an exact functor induced by a twisted cosimplicial map. -/
@[expose] def derivedTwist {M : CosimplicialObject C₂} {M' : CosimplicialObject C₁}
    (t : M ⟶ M' ⋙ F) :
    DerivedCategory.Q.obj ((cochains C₂).obj M) ⟶
      F.mapDerivedCategory.obj (DerivedCategory.Q.obj ((cochains C₁).obj M')) :=
  DerivedCategory.Q.map (twisted F t) ≫ F.mapDerivedCategoryFactors.inv.app _

theorem derivedTwist_natural {M N : CosimplicialObject C₂} {M' N' : CosimplicialObject C₁}
    {t : M ⟶ M' ⋙ F} {s : N ⟶ N' ⋙ F} {g : M ⟶ N} {h : M' ⟶ N'}
    (e : g ≫ s = t ≫ Functor.whiskerRight h F) :
    DerivedCategory.Q.map ((cochains C₂).map g) ≫ derivedTwist F s =
      derivedTwist F t ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map ((cochains C₁).map h)) := by
  have hn := F.mapDerivedCategoryFactors.inv.naturality ((cochains C₁).map h)
  simp only [Functor.comp_map] at hn
  unfold derivedTwist
  rw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, twisted_natural F e,
    Functor.map_comp, Category.assoc]

theorem derivedTwist_isIso {M : CosimplicialObject C₂} {M' : CosimplicialObject C₁}
    (t : M ⟶ M' ⋙ F) [IsIso t] : IsIso (derivedTwist F t) := by
  have := twisted_isIso F t
  unfold derivedTwist
  infer_instance

end One

variable {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {K : C₃ ⥤ C₄}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]

/-- A commutative square of twisted cosimplicial maps over a square of exact functors gives a
commutative square in the derived category. -/
theorem derivedTwist_square (e : T ⋙ R ≅ L ⋙ K) {M₁ : CosimplicialObject C₁}
    {M₂ : CosimplicialObject C₂} {M₃ : CosimplicialObject C₃} {M₄ : CosimplicialObject C₄}
    (t : M₂ ⟶ M₁ ⋙ T) (r : M₄ ⟶ M₂ ⋙ R) (l : M₃ ⟶ M₁ ⋙ L) (k : M₄ ⟶ M₃ ⋙ K)
    (h : ∀ a, r.app a ≫ R.map (t.app a) ≫ e.hom.app (M₁.obj a) = k.app a ≫ K.map (l.app a)) :
    derivedTwist R r ≫ R.mapDerivedCategory.map (derivedTwist T t) ≫
        (Functor.mapDerivedCategorySquareIso e).hom.app _ =
      derivedTwist K k ≫ K.mapDerivedCategory.map (derivedTwist L l) := by
  let X := (cochains C₁).obj M₁
  have hc : twisted R r ≫ (R.mapHomologicalComplex _).map (twisted T t) ≫
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app X =
        twisted K k ≫ (K.mapHomologicalComplex _).map (twisted L l) := by
    apply cochains_hom_ext
    intro n
    have h₁ := place_twisted R r n
    have h₂ := congrArg R.map (place_twisted T t n)
    have h₃ := place_twisted K k n
    have h₄ := congrArg K.map (place_twisted L l n)
    have h₅ := e.hom.naturality (place M₁ n).hom
    rw [Functor.map_comp, Functor.map_comp] at h₂ h₄
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      reassoc_of% h₁, reassoc_of% h₃]
    refine (congrArg (r.app ⦋n⦌ ≫ ·) ?_).trans ((reassoc_of% (h ⦋n⦌)) _ |>.trans
      (congrArg (k.app ⦋n⦌ ≫ ·) h₄.symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (R.map (t.app ⦋n⦌) ≫ ·) h₅)
  have hs := Functor.mapDerivedCategorySquareIso_hom_app_Q e X
  have h₁ := R.mapDerivedCategoryFactors.inv.naturality (twisted T t)
  have h₂ := K.mapDerivedCategoryFactors.inv.naturality (twisted L l)
  have h₃ := congrArg DerivedCategory.Q.map hc
  have h₄ : R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app X) ≫
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app X) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃
  dsimp only [derivedTwist]
  rw [hs, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    ← reassoc_of% h₁, reassoc_of% h₄, Iso.inv_hom_id_app_assoc, reassoc_of% h₃,
    ← reassoc_of% h₂]

end Derived

section Modules

variable {R : Type u} [CommRing R]

/-- The underlying modules of a cosimplicial commutative algebra. -/
@[expose] def underlying (D : CosimplicialObject (CommAlgCat.{v} R)) :
    CosimplicialObject (ModuleCat.{v} R) :=
  D ⋙ forget₂ (CommAlgCat.{v} R) (AlgCat.{v} R) ⋙ forget₂ (AlgCat.{v} R) (ModuleCat.{v} R)

/-- The semilinear endomorphism of a totalization is the twisted map of its cochains. -/
theorem totalSemilinear_eq (D : CosimplicialObject (CommAlgCat.{u+1} R)) (σ : R →+* R)
    (φ : underlying D ⟶ underlying D ⋙ ModuleCat.restrictScalars σ) :
    totalSemilinear D σ φ = derivedTwist (ModuleCat.restrictScalars.{u+1} σ) φ := by
  refine congrArg (fun k => DerivedCategory.Q.map (extendMap k ι ≫ _) ≫ _) ?_
  ext n : 1
  exact (Category.comp_id (φ.app ⦋n⦌)).symm

/-- Restriction of scalars commutes with the universe lift, by the identity on elements. -/
@[expose] def liftSwap (σ : R →+* R) :
    ModuleCat.restrictScalars.{u} σ ⋙ ModuleCat.uliftFunctor.{u+1,u} R ≅
      ModuleCat.uliftFunctor.{u+1,u} R ⋙ ModuleCat.restrictScalars.{u+1} σ :=
  NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    (show (ModuleCat.uliftFunctor.{u+1,u} R).obj ((ModuleCat.restrictScalars.{u} σ).obj M) ≃ₗ[R]
        (ModuleCat.restrictScalars.{u+1} σ).obj ((ModuleCat.uliftFunctor.{u+1,u} R).obj M) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })) (fun _ => rfl)

theorem restrictRaise_eq (σ : R →+* R) :
    restrictRaise σ = Functor.mapDerivedCategorySquareIso (liftSwap σ) := rfl

variable (M : CosimplicialObject (ModuleCat.{u} R))

/-- Lift a cosimplicial module to the next universe. -/
@[expose] def lifted : CosimplicialObject (ModuleCat.{u+1} R) :=
  M ⋙ ModuleCat.uliftFunctor.{u+1,u} R

/-- The cochains of the lifted cosimplicial module are the lift of the cochains. -/
@[expose] def liftCochains :
    DerivedCategory.Q.obj ((cochains _).obj (lifted M)) ≅
      (raise R).obj (DerivedCategory.Q.obj ((cochains _).obj M)) :=
  @asIso _ _ _ _ (derivedTwist (ModuleCat.uliftFunctor.{u+1,u} R) (𝟙 (lifted M)))
    (@derivedTwist_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IsIso.id (lifted M)))

variable {M}

/-- A semilinear endomorphism of a cosimplicial module, on the lifted modules. -/
@[expose] def liftTwist {σ : R →+* R} (t : M ⟶ M ⋙ ModuleCat.restrictScalars.{u} σ) :
    lifted M ⟶ lifted M ⋙ ModuleCat.restrictScalars.{u+1} σ :=
  Functor.whiskerRight t (ModuleCat.uliftFunctor.{u+1,u} R) ≫
    Functor.whiskerLeft M (liftSwap σ).hom

/-- The universe lift of cochains commutes with semilinear endomorphisms. -/
theorem liftCochains_twist {σ : R →+* R} (t : M ⟶ M ⋙ ModuleCat.restrictScalars.{u} σ) :
    (liftCochains M).hom ≫ (raise R).map (derivedTwist (ModuleCat.restrictScalars.{u} σ) t) ≫
        (restrictRaise σ).hom.app _ =
      derivedTwist (ModuleCat.restrictScalars.{u+1} σ) (liftTwist t) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (liftCochains M).hom := by
  rw [restrictRaise_eq]
  exact derivedTwist_square (liftSwap σ) t (𝟙 (lifted M)) (𝟙 (lifted M)) (liftTwist t)
    fun _ => rfl

end Modules

end Masullo.ADIV.PrimeComparison.KpBMarked
