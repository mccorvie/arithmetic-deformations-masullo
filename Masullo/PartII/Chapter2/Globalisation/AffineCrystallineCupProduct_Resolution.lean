module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Chains

/-! # The local chains resolve the coefficients

Complete, Theorem II.2.3.2.1, pp. 166–167. Inserting an object at the start of a chain contracts the
complex `F(W) → ∏_{W → σ₀} F(σ₀) → ∏_{W → σ₀ → σ₁} F(σ₁) → ⋯`. Hence these complexes form a
resolution of the diagram of modules underlying `F`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

variable {B : Type u} [CommRing B] {D : Type (u + 1)} [Category.{u} D]
variable (F : D ⥤ CommAlgCat.{u} B)

section Exact

/-- The identity of `W` is the universal arrow from `W`. -/
private def under (W : D) : Stages (coyoneda.obj (Opposite.op W)) 1 where
  ok _ _ := True
  mono _ _ := trivial
  covers _ := ⟨0, trivial⟩
  obj _ := W
  bounded _ := trivial
  labels _ _ := 𝟙 W
  lift _ _ _ t := t 0
  recovers _ _ _ t j := by
    rw [Subsingleton.elim j 0]
    exact Category.id_comp _
  natural _ _ _ _ _ _ _ := rfl

/-- Positive degree cocycles on chains under `W` are coboundaries. -/
theorem localChains_exact (W : D) (q : ℕ) (x : (algebraCochains.obj (localChains F W)).X (q + 1))
    (hx : ((algebraCochains.obj (localChains F W)).d (q + 1) (q + 2)).hom x = 0) :
    ∃ y, ((algebraCochains.obj (localChains F W)).d q (q + 1)).hom y = x := by
  obtain ⟨y, hy⟩ := (under W).primitive (F := F) 0 x (fun σ _ => congrFun hx σ)
  exact ⟨y, funext fun σ => hy σ fun _ => trivial⟩

/-- A cocycle of degree zero is the scalar given by its value at the identity of `W`. -/
theorem localChains_zero (W : D) (x : (algebraCochains.obj (localChains F W)).X 0)
    (hx : ((algebraCochains.obj (localChains F W)).d 0 1).hom x = 0) :
    x = scalar F W ⦋0⦌ (x (ComposableArrows.mk₀ W) (fun _ => 𝟙 W)) := by
  refine funext fun σ => funext fun t => ?_
  obtain ⟨T, rfl⟩ := ComposableArrows.mk₀_surjective σ
  refine ((under W).eval_zero (F := F) 0 x (fun σ _ => congrFun hx σ) trivial t).trans ?_
  have h : t 0 ≫ (ComposableArrows.mk₀ T).map (homOfLE (Fin.zero_le (Fin.last 0))) = t 0 :=
    (congrArg (t 0 ≫ ·) ((ComposableArrows.mk₀ T).map_id 0)).trans (Category.comp_id _)
  exact congrArg (fun f => (F.map f).hom (x (ComposableArrows.mk₀ W) fun _ => 𝟙 W)) h.symm

/-- Scalars are cocycles. -/
theorem d_scalar (W : D) (r : F.obj W) :
    ((algebraCochains.obj (localChains F W)).d 0 1).hom (scalar F W ⦋0⦌ r) = 0 := by
  refine funext fun σ => funext fun t => ?_
  refine (d_apply F (coyoneda.obj (Opposite.op W)) 1 0 (scalar F W ⦋0⦌ r) σ t).trans ?_
  have h (i : Fin 2) : (F.map (finish (SimplexCategory.δ i) σ)).hom
      (scalar F W ⦋0⦌ r (cut (SimplexCategory.δ i) σ)
        (fun j => (coyoneda.obj (Opposite.op W)).map (start (SimplexCategory.δ i) σ) (t j))) =
      scalar F W ⦋1⦌ r σ t :=
    congrFun (congrFun (map_scalar F W (SimplexCategory.δ i) r) σ) t
  refine (Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ i.val • ·) (h i)).trans ?_
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    add_neg_cancel]
  rfl

theorem scalar_injective (W : D) : Function.Injective (scalar F W ⦋0⦌) := by
  intro r s h
  have e := congrFun (congrFun h (ComposableArrows.mk₀ W)) (fun _ => 𝟙 W)
  have hi : 𝟙 W ≫ (ComposableArrows.mk₀ W).map (homOfLE (Fin.zero_le (Fin.last 0))) = 𝟙 W :=
    (Category.id_comp _).trans ((ComposableArrows.mk₀ W).map_id 0)
  have v (r : F.obj W) :
      scalar F W ⦋0⦌ r (ComposableArrows.mk₀ W) (fun _ => 𝟙 W) = r := by
    refine (congrArg (fun f => (F.map f).hom r) hi).trans ?_
    exact congrArg (fun t => CommAlgCat.Hom.hom t r) (F.map_id W)
  exact (v r).symm.trans (e.trans (v s))

end Exact

/-- The diagram of modules underlying a diagram of algebras, in the universe of its cochains. -/
@[expose] def coefficients : D ⥤ ModuleCat.{u + 1} B :=
  F ⋙ algebraModule B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B

/-- The complex of diagrams `W ↦ ∏_{W → σ₀ → ⋯ → σₙ} F(σₙ)`. -/
@[expose] def resolution : CochainComplex (D ⥤ ModuleCat.{u + 1} B) ℕ where
  X n := localDiagram F ⋙ algebraCochains ⋙ HomologicalComplex.eval _ _ n
  d i j :=
    { app := fun W => (algebraCochains.obj (localChains F W)).d i j
      naturality := fun _ _ f => (algebraCochains.map (localMap F f)).comm i j }
  shape i j h := NatTrans.ext (funext fun W =>
    (algebraCochains.obj (localChains F W)).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun W =>
    (algebraCochains.obj (localChains F W)).d_comp_d i j k)

/-- The augmentation of the resolution. -/
@[expose] def augmentation : coefficients F ⟶ (resolution F).X 0 where
  app W := ModuleCat.ofHom ((scalar F W ⦋0⦌).toLinearMap.comp
    (ULift.moduleEquiv (R := B) (M := F.obj W)).toLinearMap)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun r =>
    (localMap_scalar F f ⦋0⦌ r.down).symm)

theorem augmentation_apply (W : D) (r : F.obj W) :
    ((augmentation F).app W).hom (ULift.up r) = scalar F W ⦋0⦌ r := by rfl

theorem augmentation_d : augmentation F ≫ (resolution F).d 0 1 = 0 :=
  NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun r => d_scalar F W r.down))

/-- A short complex of diagrams is exact if it is exact at every object. -/
theorem exact_of_app {S : ShortComplex (D ⥤ ModuleCat.{u + 1} B)}
    (h : ∀ W (x : S.X₂.obj W), (S.g.app W).hom x = 0 → ∃ y, (S.f.app W).hom y = x) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro W
  refine IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj W)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact (ShortComplex.moduleCat_exact_iff _).2 (h W)

theorem augmentation_mono : Mono (augmentation F) := by
  have (W : D) : Mono ((augmentation F).app W) := by
    rw [ModuleCat.mono_iff_injective]
    exact fun r s h => congrArg ULift.up (scalar_injective F W h)
  exact NatTrans.mono_of_mono_app _

theorem resolution_exact_zero :
    (ShortComplex.mk (augmentation F) ((resolution F).d 0 1) (augmentation_d F)).Exact :=
  exact_of_app fun W x hx => ⟨ULift.up (x (ComposableArrows.mk₀ W) fun _ => 𝟙 W),
    (localChains_zero F W x hx).symm⟩

theorem resolution_exact_succ (n : ℕ) :
    (ShortComplex.mk ((resolution F).d n (n + 1)) ((resolution F).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact :=
  exact_of_app fun W x hx => localChains_exact F W n x hx

end Masullo.PartII.Chapter2.AffineCup
