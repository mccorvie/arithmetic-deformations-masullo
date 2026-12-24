module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Rows
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Parameters

/-! # Shuffling the permutation parameter with a finite family of inputs -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Masullo.ADII.Higher
  BarrattEccles Opposite Functor.LaxMonoidal
open scoped Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section Powers
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {X Y : SimplicialObject C}

/-- Pointwise right-associated tensor powers with the empty tensor at the end. -/
@[expose] def power (X : SimplicialObject C) (r : ℕ) : SimplicialObject C where
  obj s := many fun _ : Fin r ↦ X.obj s
  map f := manyMap fun _ : Fin r ↦ X.map f
  map_id s := by simp only [X.map_id, manyMap_id]
  map_comp f g := by simp only [X.map_comp, manyMap_comp]

@[expose] def powerMap (f : X ⟶ Y) (r : ℕ) : power X r ⟶ power Y r where
  app s := manyMap fun _ : Fin r ↦ f.app s
  naturality s t g := by simp only [power, manyMap_comp, f.naturality]

variable (T : SimplicialObject C ⥤ D) [T.LaxMonoidal]

/-- The finite shuffle includes the unit in arity zero. -/
@[expose] def shufflePower (X : SimplicialObject C) :
    (r : ℕ) → many (fun _ : Fin r ↦ T.obj X) ⟶ T.obj (power X r)
  | 0 => ε T
  | r+1 => (𝟙 _ ⊗ₘ shufflePower X r) ≫ μ T X (power X r)

theorem shufflePower_natural (f : X ⟶ Y) (r : ℕ) :
    manyMap (fun _ : Fin r ↦ T.map f) ≫ shufflePower T Y r =
      shufflePower T X r ≫ T.map (powerMap f r) := by
  induction r with
  | zero =>
    have h : powerMap f 0 = 𝟙 (𝟙_ (SimplicialObject C)) := rfl
    erw [h, T.map_id, Category.comp_id, Category.id_comp]
    rfl
  | succ r ih =>
    change (T.map f ⊗ₘ manyMap (fun _ : Fin r ↦ T.map f)) ≫
      (𝟙 _ ⊗ₘ shufflePower T Y r) ≫ μ T Y (power Y r) =
      ((𝟙 _ ⊗ₘ shufflePower T X r) ≫ μ T X (power X r)) ≫ T.map (f ⊗ₘ powerMap f r)
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, ih, Category.assoc,
      ← μ_natural, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Realize a family of operations parametrized by a simplicial object. -/
@[expose] def realizeOperation {S : SimplicialObject C} {P : D}
    (j : P ⟶ T.obj S) {r : ℕ} (u : S ⊗ power X r ⟶ X) :
    P ⊗ many (fun _ : Fin r ↦ T.obj X) ⟶ T.obj X :=
  (j ⊗ₘ shufflePower T X r) ≫ μ T _ _ ≫ T.map u

theorem realizeOperation_natural {S : SimplicialObject C} {P : D}
    (j : P ⟶ T.obj S) {r : ℕ} (u : S ⊗ power X r ⟶ X) (v : S ⊗ power Y r ⟶ Y)
    (f : X ⟶ Y) (h : u ≫ f = (𝟙 _ ⊗ₘ powerMap f r) ≫ v) :
    realizeOperation T j u ≫ T.map f =
      (𝟙 P ⊗ₘ manyMap (fun _ : Fin r ↦ T.map f)) ≫ realizeOperation T j v := by
  rw [realizeOperation, realizeOperation, Category.assoc, Category.assoc, ← Functor.map_comp,
    h, Functor.map_comp, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, T.map_id,
    Category.comp_id, Category.id_comp, shufflePower_natural]

end Powers

variable {R : CommRingCat.{0}} (A : ChainAlgebra R) {B : ChainAlgebra R} (s : SimplexCategory) (r : ℕ)

/-- Linear extension of the action in the permutation simplex. -/
def parameterRow :
    (parameters R («EΣ» r)).obj (op s) ⊗ many (fun _ : Fin r ↦ row A s) ⟶ row A s :=
  Cofan.IsColimit.desc (Distribution.right _
    (fun a : («EΣ» r).obj (op s) ↦ parameter R («EΣ» r) a) (coproductIsCoproduct _))
    fun a ↦ (λ_ _).hom ≫ rowAction A a

@[reassoc]
theorem parameterRow_ι (a : («EΣ» r).obj (op s)) :
    parameter R («EΣ» r) a ▷ _ ≫ parameterRow A s r = (λ_ _).hom ≫ rowAction A a :=
  Cofan.IsColimit.fac (Distribution.right _
    (fun a : («EΣ» r).obj (op s) ↦ parameter R («EΣ» r) a) (coproductIsCoproduct _))
    (fun a ↦ (λ_ _).hom ≫ rowAction A a) a

theorem parameterRow_restrict {t : SimplexCategory} (g : t ⟶ s) :
    ((parameters R («EΣ» r)).map g.op ⊗ₘ manyMap (fun _ : Fin r ↦ restrict A g)) ≫
      parameterRow A t r = parameterRow A s r ≫ restrict A g := by
  refine Cofan.IsColimit.hom_ext (Distribution.right _
    (fun a : («EΣ» r).obj (op s) ↦ parameter R («EΣ» r) a) (coproductIsCoproduct _)) _ _ fun a ↦ ?_
  change parameter R («EΣ» r) a ▷ _ ≫ _ = parameter R («EΣ» r) a ▷ _ ≫ _
  rw [whiskerRight_comp_tensorHom_assoc, parameter_map, tensorHom_def', Category.assoc,
    parameterRow_ι, leftUnitor_naturality_assoc, parameterRow_ι_assoc, rowAction_restrict]

/-- The all-arity action before taking normalized chains. -/
@[expose] def simplicialAction :
    parameters R («EΣ» r) ⊗ power (replacement A) r ⟶ replacement A where
  app s := parameterRow A s.unop r
  naturality _ _ g := parameterRow_restrict A _ r g.unop

theorem simplicialAction_natural {A : ChainAlgebra R} (f : A ⟶ B) :
    simplicialAction A r ≫ (simplicial R).map f =
      (𝟙 _ ⊗ₘ powerMap ((simplicial R).map f) r) ≫ simplicialAction B r := by
  ext s : 1
  change parameterRow A s.unop r ≫ rowMap f s.unop =
    (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r ↦ rowMap f s.unop)) ≫ parameterRow B s.unop r
  refine Cofan.IsColimit.hom_ext (Distribution.right _
    (fun a : («EΣ» r).obj s ↦ parameter R («EΣ» r) a) (coproductIsCoproduct _)) _ _ fun a ↦ ?_
  change parameter R («EΣ» r) a ▷ _ ≫ _ = parameter R («EΣ» r) a ▷ _ ≫ _
  rw [whiskerRight_comp_tensorHom_assoc, Category.comp_id, tensorHom_def', Category.assoc,
    parameterRow_ι, leftUnitor_naturality_assoc, parameterRow_ι_assoc, rowAction_natural]

/-- The concrete augmented operad, with homological degree p placed in
cohomological degree -p. -/
@[expose] def beCochains (R : CommRingCat.{0}) (r : ℕ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  ((EInfinity.BE R).obj r).extend ComplexShape.embeddingDownNat

local notation "T" => simplicialTotal R
local notation "X" => Functor.obj (realization R) A
local notation "Y" => (many (fun _ : Fin r ↦ X))
local notation "P" => beCochains R r

/-- Shuffle all inputs and the normalized permutation chain, then apply
the linearized simplicial operation. -/
@[expose] def dgAction : P ⊗ Y ⟶ X :=
  realizeOperation T (parameterChain R («EΣ» r)) (simplicialAction A r)

theorem dgAction_natural {A : ChainAlgebra R} (f : A ⟶ B) :
    dgAction A r ≫ (realization R).map f =
      (𝟙 P ⊗ₘ manyMap (fun _ : Fin r ↦ (realization R).map f)) ≫ dgAction B r := by
  exact realizeOperation_natural T (parameterChain R («EΣ» r)) _ _ _ (simplicialAction_natural r f)

/-- All differentials, with no restriction on arity or on total degree. -/
theorem dgAction_comm (i j : ℤ) :
    (dgAction A r).f i ≫ (X).d i j = (P ⊗ Y).d i j ≫ (dgAction A r).f j :=
  (dgAction A r).comm i j

/-- The two terms of the Leibniz rule on a homogeneous summand. The
second differential is the signed tensor differential of all r inputs. -/
theorem dgAction_leibniz (p q n : ℤ) (e : p+q = n) :
    ιTensorObj P Y p q n e ≫ (dgAction A r).f n ≫ (X).d n (n+1) =
      ((P).d p (p+1) ▷ (Y).X q) ≫ ιTensorObj P Y (p+1) q (n+1) (by omega) ≫
        (dgAction A r).f (n+1) +
      p.negOnePow • (((P).X p ◁ (Y).d q (q+1)) ≫ ιTensorObj P Y p (q+1) (n+1) (by omega) ≫
        (dgAction A r).f (n+1)) := by
  rw [dgAction_comm, ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.InjectionBar
