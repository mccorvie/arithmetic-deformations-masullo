module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Strings
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams

/-!
# String cochains of algebras in one universe

The cosimplicial replacement of a diagram of algebras uses strings in a category one universe
above its values. Lift the values and the scalars to compare the replacement with the Roos
cochains, and evaluation on strings with restriction of cochains along a functor.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory CategoryTheory.Limits Masullo.Roos AlgebraicTopology HomologicalComplex
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open scoped Simplicial

universe u

section

variable (R : Type u) [CommRing R]

private def scalarLift : ModuleCat.{u+1} R ≌ ModuleCat.{u+1} (ULift.{u+1} R) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv

private theorem scalarLift_additive : (scalarLift R).functor.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).toRingHom).Additive

private theorem scalarLift_symm_additive : (scalarLift R).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom).Additive

/-- Lift a module and its scalars by one universe. -/
@[expose] def raiseModules : ModuleCat.{u} R ⥤ ModuleCat.{u+1} (ULift.{u+1} R) :=
  ModuleCat.uliftFunctor.{u+1,u} R ⋙
    ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv : ULift.{u+1} R ≃+* R).toRingHom

theorem raiseModules_additive : (raiseModules R).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem raiseModules_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact) :
    haveI := raiseModules_additive R
    (S.map (raiseModules R)).Exact := by
  have := raiseModules_additive R
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro x hx
  obtain ⟨y, hy⟩ := hS x.down (congrArg ULift.down hx)
  exact ⟨ULift.up y, congrArg ULift.up hy⟩

end

section

variable {R : Type u} [CommRing R]

private theorem alternating_comm {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : X ⟶ Y ⋙ F) (n : ℕ) :
    φ.app ⦋n⦌ ≫ F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj X).d n (n+1) ≫ φ.app ⦋n+1⦌ := by
  symm
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (φ.naturality (SimplexCategory.δ i))

/-- A cosimplicial map into a mapped cosimplicial object, on alternating complexes. -/
private def intoMapped {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : X ⟶ Y ⋙ F) :
    (alternatingCofaceMapComplex E).obj X ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex C).obj Y) where
  f n := φ.app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact alternating_comm F φ n

private theorem intoMapped_isIso {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : X ⟶ Y ⋙ F)
    (h : ∀ a, IsIso (φ.app a)) : IsIso (intoMapped F φ) := by
  have (n : ℕ) : IsIso ((intoMapped F φ).f n) := h ⦋n⦌
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Lifting the universe preserves quasi-isomorphisms of alternating coface complexes. -/
theorem raiseModules_quasiIso {S S' : CosimplicialObject (ModuleCat.{u} R)} (α : S ⟶ S')
    (hα : QuasiIso ((alternatingCofaceMapComplex _).map α)) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight α (raiseModules R))) := by
  have := raiseModules_additive R
  have : (raiseModules R).PreservesHomology := by
    have h := ((raiseModules R).exact_tfae.out 2 3).mp (raiseModules_exact R)
    exact h
  have h : QuasiIso (((raiseModules R).mapHomologicalComplex (.up ℕ)).map
      ((alternatingCofaceMapComplex _).map α)) := quasiIso_map_of_preservesHomology _ _
  have h₁ (Z : CosimplicialObject (ModuleCat.{u} R)) :
      IsIso (intoMapped (raiseModules R) (𝟙 (Z ⋙ raiseModules R))) :=
    intoMapped_isIso _ _ fun a => inferInstanceAs (IsIso (𝟙 _))
  have hc : (alternatingCofaceMapComplex _).map (Functor.whiskerRight α (raiseModules R)) ≫
      intoMapped (raiseModules R) (𝟙 (S' ⋙ raiseModules R)) =
      intoMapped (raiseModules R) (𝟙 (S ⋙ raiseModules R)) ≫
        ((raiseModules R).mapHomologicalComplex (.up ℕ)).map
          ((alternatingCofaceMapComplex _).map α) := by
    ext n : 1
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ := h₁ S
  have h₃ := h₁ S'
  refine quasiIso_of_comp_right _ (intoMapped (raiseModules R) (𝟙 (S' ⋙ raiseModules R)))
    (hφφ' := ?_)
  rw [hc]
  infer_instance

local notation "𝓤" => Equivalence.inverse (scalarLift R)
local notation "𝓥" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

/-- Lift the values of a replacement coordinatewise, after restriction along a functor. -/
private def liftStrings {L : Type (u+1)} [Category.{u} L] {L' : Type (u+1)} [SmallCategory L']
    (E : L ⥤ CommAlgCat.{u} R) (Φ : L' ⥤ L) :
    replacement E ⋙ 𝓥 ⟶ cosimp (Φ ⋙ E ⋙ modules R ⋙ raiseModules R) ⋙ 𝓤 where
  app a := ModuleCat.ofHom (Y := (cosimp (Φ ⋙ E ⋙ modules R ⋙ raiseModules R) ⋙ 𝓤).obj a)
    { toFun := fun x σ => ULift.up (x (σ ⋙ Φ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem liftStrings_isIso {L : Type (u+1)} [Category.{u} L] {L' : Type (u+1)}
    [SmallCategory L'] (E : L ⥤ CommAlgCat.{u} R) (Φ : L' ⥤ L)
    (hΦ : ∀ n : ℕ, Function.Bijective fun σ : Fin (n+1) ⥤ L' => σ ⋙ Φ) (a : SimplexCategory) :
    IsIso ((liftStrings E Φ).app a) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let e := Equiv.ofBijective _ (hΦ a.len)
  constructor
  · intro x y h
    funext τ
    obtain ⟨σ, rfl⟩ := (hΦ a.len).2 τ
    exact congrArg ULift.down (congrFun h σ)
  · intro y
    refine ⟨Equiv.piCongrLeft (fun τ : Fin (a.len+1) ⥤ L => E.obj (τ.obj (Fin.last a.len))) e
      (fun σ => (y σ).down), funext fun σ => ?_⟩
    exact congrArg ULift.up (Equiv.piCongrLeft_apply_apply
      (fun τ : Fin (a.len+1) ⥤ L => E.obj (τ.obj (Fin.last a.len))) e _ σ)

/-- Lift the values of the replacement of a diagram on the tests coordinatewise. -/
private def liftTests {T : Type (u+1)} [SmallCategory T] (E : T ⥤ CommAlgCat.{u} R) :
    replacement E ⋙ 𝓥 ⟶ cosimp (E ⋙ modules R ⋙ raiseModules R) ⋙ 𝓤 where
  app a := ModuleCat.ofHom (Y := (cosimp (E ⋙ modules R ⋙ raiseModules R) ⋙ 𝓤).obj a)
    { toFun := fun x σ => ULift.up (x σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem liftTests_isIso {T : Type (u+1)} [SmallCategory T] (E : T ⥤ CommAlgCat.{u} R)
    (a : SimplexCategory) : IsIso ((liftTests E).app a) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun x y h => funext fun σ => congrArg ULift.down (congrFun h σ),
    fun y => ⟨fun σ => (y σ).down, rfl⟩⟩

/-- Evaluation of a diagram of algebras on strings is a quasi-isomorphism if restriction of the
lifted string cochains is. The index category may be replaced by one with the same strings. -/
theorem evaluateStrings_quasiIso {T : Type (u+1)} [SmallCategory T]
    {L : Type (u+1)} [Category.{u} L] {L' : Type (u+1)} [SmallCategory L']
    (E : T ⥤ CommAlgCat.{u} R) (v : L ⥤ T) (Φ : L' ⥤ L)
    (hΦ : ∀ n : ℕ, Function.Bijective fun σ : Fin (n+1) ⥤ L' => σ ⋙ Φ)
    (h : QuasiIso (pullComplex (G := E ⋙ modules R ⋙ raiseModules R) (Φ ⋙ v)
      (𝟙 ((Φ ⋙ v) ⋙ E ⋙ modules R ⋙ raiseModules R)))) :
    QuasiIso ((testCochains R).map (evaluateStrings E v)) := by
  have := scalarLift_symm_additive R
  let α := (alternatingCofaceMapComplex (ModuleCat.{u+1} R)).map
    (Functor.whiskerRight (evaluateStrings E v) (𝓥))
  let i := intoMapped (𝓤) (liftTests E)
  let j := intoMapped (𝓤) (liftStrings (v ⋙ E) Φ)
  have hi : IsIso i := intoMapped_isIso _ _ (liftTests_isIso E)
  have hj : IsIso j := intoMapped_isIso _ _ (liftStrings_isIso (v ⋙ E) Φ hΦ)
  have hq : QuasiIso (((𝓤).mapHomologicalComplex (.up ℕ)).map
      (pullComplex (G := E ⋙ modules R ⋙ raiseModules R) (Φ ⋙ v)
        (𝟙 ((Φ ⋙ v) ⋙ E ⋙ modules R ⋙ raiseModules R)))) :=
    quasiIso_map_of_preservesHomology _ _
  have hc : α ≫ j = i ≫ ((𝓤).mapHomologicalComplex (.up ℕ)).map
      (pullComplex (G := E ⋙ modules R ⋙ raiseModules R) (Φ ⋙ v)
        (𝟙 ((Φ ⋙ v) ⋙ E ⋙ modules R ⋙ raiseModules R))) := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hα : QuasiIso α := by
    have : QuasiIso (α ≫ j) := by
      rw [hc]
      exact @quasiIso_comp _ _ _ _ _ _ _ _ i _ _ _ _ inferInstance hq
    exact quasiIso_of_comp_right α j
  exact (quasiIso_extendMap_iff α ComplexShape.embeddingUpNat).mpr hα

end

end Masullo.ADIV.FibreEval
