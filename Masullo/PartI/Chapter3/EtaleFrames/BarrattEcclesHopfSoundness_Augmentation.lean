module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Action

/-! # The Barratt–Eccles augmentation in homogeneous tensor coordinates -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory MonoidalCategory HomologicalComplex BarrattEccles Equiv
open scoped TensorProduct

variable (R : CommRingCat.{0}) {r m : ℕ}
local notation "D" => ChainComplex (ModuleCat R : Type 1) ℕ
local notation "U" => (𝟙_ (D))
local notation "Op" i:max => Homogeneous (DGOperad.obj (BE R) i)

/-- The operadic augmentation in scalar coordinates. -/
@[expose] def BE_counit (r : ℕ) : (BE R).obj r ⟶ U :=
  (BE_augmentation R).app r ≫ (comIso R).inv

theorem BE_counit_action (g : Perm (Fin r)) :
    (BE R).action g ≫ BE_counit R r = BE_counit R r := by
  change dgAct R g ≫ ε R r ≫ _ = _
  rw [← Category.assoc, ε_act]
  rfl

theorem BE_counit_vertex (g : Perm (Fin r)) :
    includeVertex R g ≫ BE_counit R r = 𝟙 _ := by
  change includeVertex R g ≫ ε R r ≫ _ = _
  erw [← Category.assoc, ε_vertex, ← comIso_hom, Iso.hom_inv_id]

section

variable {k : Fin r → ℕ}

private theorem point_factors :
    manyMap (fun i ↦ BE_counit R (k i)) ≫ manyMap (fun _ : Fin r ↦ includeVertex R ()) =
      manyMap (fun i ↦ ε R (k i)) := by
  rw [manyMap_comp]
  apply congrArg (manyMap (F := fun i ↦ (BE R).obj (k i)) (G := fun _ ↦ Com R))
  funext i
  erw [BE_counit, ← comIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem scalar_reduce {V : Type*} [Category* V] [MonoidalCategory V]
    {X Y Z W : V} (f : X ⟶ Z) (g : Y ⟶ W) {T : V}
    (l : W ⟶ T) (u : Z ⊗ T ⟶ Z) (c : W ⟶ 𝟙_ V) (v : Z ⟶ 𝟙_ V)
    (h : (𝟙 Z ⊗ₘ l) ≫ u = (𝟙 _ ⊗ₘ c) ≫ (ρ_ Z).hom) :
    (f ⊗ₘ (g ≫ l)) ≫ u ≫ v = ((f ≫ v) ⊗ₘ (g ≫ c)) ≫ (ρ_ _).hom := by
  rw [← tensorHom_comp_whiskerLeft_assoc, ← id_tensorHom,
    ← Category.assoc _ u, h, Category.assoc, ← rightUnitor_naturality,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_whiskerRight_assoc]

/-- The scalar coordinates intertwine arbitrary substitution with multiplication. -/
theorem BE_counit_sub (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (BE R).sub b ≫ BE_counit R m =
      (BE_counit R r ⊗ₘ (manyMap (fun i ↦ BE_counit R (k i)) ≫ (collapse (D) r).hom)) ≫
        (ρ_ U).hom := by
  change dgGamma (canonicalLaxSymmetricShuffle R) b ≫ ε R m ≫ (comIso R).inv = _
  rw [← Category.assoc, ε_sub, Category.assoc, ← point_factors R (k := k)]
  exact scalar_reduce (ε R r) (manyMap (fun i ↦ BE_counit R (k i)))
    (manyMap (fun _ : Fin r ↦ includeVertex R ())) (comGamma (canonicalLaxSymmetricShuffle R) b)
    (collapse (D) r).hom (comIso R).inv (comGamma_units _ b)

end

namespace StrictBE
open Homogeneous

variable {R}
local notation "S" => Homogeneous U

/-- Multiplication of homogeneous elements of the tensor unit. -/
@[expose] def times (a b : S) : S := (a.pair b).map (ρ_ U).hom

/-- The image in the tensor unit, with the homological degree retained. -/
@[expose] def coeff (a : Op r) : S := a.map (BE_counit R r)

@[expose] def scalar (R : CommRingCat.{0}) : Homogeneous (𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) :=
  ⟨0, (1 : R)⟩

@[expose] def scalarProd : {r : ℕ} → (Fin r → S) → S
  | 0, _ => scalar R
  | _+1, f => times (f 0) (scalarProd (fun i ↦ f i.succ))

theorem coeff_vertex (R : CommRingCat.{0}) (r : ℕ) :
    coeff (BEOperations.identityVertex R r) = scalar R := by
  have h : map (includeVertex R (1 : Perm (Fin r))) (scalar R) =
      BEOperations.identityVertex R r := by
    unfold Homogeneous.map scalar includeVertex
    simp only [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    rfl
  rw [← h]
  change map (includeVertex R _ ≫ BE_counit R r) _ = _
  erw [BE_counit_vertex R (1 : Perm (Fin r))]
  rfl

theorem coeff_action (a : Op r) (g : Perm (Fin r)) :
    coeff (a.map ((BE R).action g)) = coeff a := by
  change a.map ((BE R).action g ≫ BE_counit R r) = _
  rw [BE_counit_action]
  rfl

section

private theorem map_pair {X Y Z W : D} (f : X ⟶ Z) (g : Y ⟶ W)
    (x : Homogeneous X) (y : Homogeneous Y) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y) :=
  congrArg (Homogeneous.mk (x.deg+y.deg))
    (ConcreteCategory.congr_hom (ι_tensorHom f g x.deg y.deg _ rfl) (x.val ⊗ₜ[R] y.val))

private theorem map_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Homogeneous X) :
    map (f ≫ g) x = map g (map f x) := rfl

private theorem pack_prod {F : Fin r → D} (f : ∀ i, F i ⟶ U) (x : ∀ i, Homogeneous (F i)) :
    map (manyMap f ≫ (collapse (D) r).hom) (pack x) =
      scalarProd (fun i ↦ map (f i) (x i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let Y := many (fun _ : Fin r ↦ U)
    let t := fun i : Fin r ↦ f i.succ
    change map ((f 0 ⊗ₘ manyMap t) ≫ (λ_ Y).hom ≫ (collapse (D) r).hom)
      ((x 0).pair (pack (fun i : Fin r ↦ x i.succ))) = _
    rw [← leftUnitor_naturality, tensorHom_comp_whiskerLeft_assoc,
      unitors_equal, map_comp, map_pair, ih]
    rfl

theorem coeff_sub {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : Op r) (d : ∀ i, Op (k i)) :
    coeff ((a.pair (pack d)).map ((BE R).sub b)) =
      times (coeff a) (scalarProd (fun i ↦ coeff (d i))) := by
  change map ((BE R).sub b ≫ BE_counit R m) _ = _
  rw [BE_counit_sub, map_comp, map_pair, pack_prod]
  rfl

end

end StrictBE
end Masullo.Complete.EInfinity
