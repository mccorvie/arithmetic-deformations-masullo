module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Realization

/-! # The unary vertex acts as the identity on the signed total -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology AlgebraicTopology.DoldKan Opposite SimplicialShuffle
  Masullo.ADII.Higher BarrattEccles Equiv
open scoped Mixed DoldKan Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section Unit

variable {D : Type*} [Category* D] [MonoidalCategory D]

private lemma units {X : D} (m : X ⊗ X ⟶ X) (u v : 𝟙_ D ⟶ X)
    (l : (λ_ X).hom = (u ▷ X) ≫ m) (r : (ρ_ X).hom = (X ◁ v) ≫ m) : u = v := by
  apply (cancel_epi (λ_ (𝟙_ D)).hom).mp
  rw [← leftUnitor_naturality v, l, ← tensorHom_def'_assoc, unitors_equal,
    ← rightUnitor_naturality, r, ← tensorHom_def_assoc]

variable (C : Type*) [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C]

local notation "I" => 𝟙_ (SimplicialObject C)
local notation "πₙ" => PInftyToNormalizedMooreComplex

private def rawUnit : 𝟙_ (ChainComplex C ℕ) ⟶ K[I] :=
  mkHomFromSingle (𝟙 (𝟙_ C)) (fun i h ↦ by simp at h)

private lemma rawUnit_zero :
    (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ C)).inv ≫ (rawUnit C).f 0 = 𝟙 _ := by
  rw [rawUnit, mkHomFromSingle_f, Category.comp_id, Iso.inv_hom_id]

private lemma raw_left :
    (λ_ K[I]).hom = (rawUnit C ▷ K[I]) ≫ modShuffle I I ≫
      AlternatingFaceMapComplex.map (λ_ I).hom := by
  apply (cancel_epi (λ_ K[I]).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  simp only [id_f, comp_f, leftUnitor_inv_f, Category.assoc]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, rawUnit_zero, id_whiskerRight,
    Category.id_comp, ι_modShuffle_assoc, Fintype.sum_eq_single (Path.col n),
    Path.col_sign, one_smul, Path.col_snd, Monoidal.tensorUnit_map,
    tensorHom_id, id_whiskerRight, Category.id_comp, AlternatingFaceMapComplex.map_f,
    Monoidal.leftUnitor_hom_app, Iso.inv_hom_id]
  exact fun s hs ↦ (hs (Path.eq_col s rfl)).elim

private lemma raw_norm : rawUnit C ≫ πₙ I = normUnit C := by
  refine units (normShuffle I I ≫ NormalizedMooreComplex.map (λ_ I).hom) _ _ ?_ ?_
  · have h : Epi (𝟙_ (ChainComplex C ℕ) ◁ πₙ I) :=
      ⟨fun _ _ e ↦ by
        have t := congrArg (fun z ↦ (𝟙_ _ ◁ inclusionOfMooreComplexMap I) ≫ z) e
        simp only [← Category.assoc, ← whiskerLeft_comp, inclusion_projection] at t
        erw [whiskerLeft_id,
          Category.id_comp, Category.id_comp] at t
        exact t⟩
    apply (cancel_epi (𝟙_ (ChainComplex C ℕ) ◁ πₙ I)).mp
    rw [leftUnitor_naturality, raw_left, Category.assoc, Category.assoc,
      PInftyToNormalizedMooreComplex_naturality, comp_whiskerRight,
      Category.assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc (πₙ _) (πₙ I), normShuffle_desc_assoc]
  · rw [unitors_equal]
    exact normShuffle_right_unit I

/-- At degree zero the Moore unit is the projection of the unique
constant zero-simplex. -/
theorem normUnit_zero :
    (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ C)).inv ≫ (normUnit C).f 0 =
      (πₙ I).f 0 := by
  rw [← raw_norm, comp_f, ← Category.assoc, rawUnit_zero, Category.id_comp]

end Unit

section

open Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (T : SimplicialObject C ⥤ D) [T.LaxMonoidal] {S X : SimplicialObject C} {P : D}

theorem realizeOperation_unit
    (j : P ⟶ T.obj S) (u : S ⊗ power X 1 ⟶ X)
    (v : 𝟙_ D ⟶ P) (e : 𝟙_ (SimplicialObject C) ⟶ S)
    (hv : v ≫ j = Functor.LaxMonoidal.ε T ≫ T.map e)
    (hu : e ▷ power X 1 ≫ u = (λ_ (X ⊗ 𝟙_ _)).hom ≫ (ρ_ X).hom) :
    v ▷ many (fun _ : Fin 1 ↦ T.obj X) ≫ realizeOperation T j u =
      (λ_ (T.obj X ⊗ 𝟙_ _)).hom ≫ (ρ_ (T.obj X)).hom := by
  erw [realizeOperation, whiskerRight_comp_tensorHom_assoc, hv,
    ← whiskerRight_comp_tensorHom_assoc, tensorHom_def', Category.assoc,
    μ_natural_left_assoc, ← T.map_comp, hu, T.map_comp]
  erw [← whisker_exchange_assoc, ← left_unitality_assoc, leftUnitor_naturality_assoc]
  change _ ≫ ((𝟙 _ ⊗ₘ Functor.LaxMonoidal.ε T) ≫ μ T X (𝟙_ _)) ≫ T.map (ρ_ X).hom = _
  erw [Category.assoc, id_tensorHom, ← right_unitality]
  rfl

end

section

variable (R : CommRingCat.{0})
local notation "C" => CochainComplex (ModuleCat R) ℤ
local notation "U" => 𝟙_ C
local notation "I" => 𝟙_ (SimplicialObject C)
local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "M" => ModuleCat.of R R
local notation "πₙ" => PInftyToNormalizedMooreComplex
local notation "T" => simplicialTotal R
local notation "S" => «EΣ» 1

/-- The degree-zero operad unit, after reversing chain degrees. -/
@[expose] def beUnit : U ⟶ beCochains R 1 :=
  mkHomFromSingle (K := ((EInfinity.BE R).obj 1).extend dn)
    (j := 0) (A := 𝟙_ (ModuleCat.{0} R))
    ((EInfinity.BE R).unit.f 0 ≫
      (((EInfinity.BE R).obj 1).extendXIso dn (ComplexShape.embeddingDownNat_f 0)).inv)
    (by
      rintro _ rfl
      erw [extend_d_from_eq_zero _ dn _ _ 0 (ComplexShape.embeddingDownNat_f 0) (by simp), comp_zero])

/-- The identity permutation at every vertex. -/
@[expose] def simplicialUnit : I ⟶ parameters R S where
  app s := parameter R S ((word _ s).symm (fun _ ↦ 1))
  naturality s t f := by
    erw [parameter_map, Monoidal.tensorUnit_map, Category.id_comp]
    rfl

private lemma total_unit :
    (singleObjXSelf c 0 (𝟙_ (ModuleCat.{0} R))).inv ≫
        (Functor.LaxMonoidal.ε T).f 0 =
      ((πₙ I).f 0).f 0 ≫ summand I 0 0 0 rfl := by
  change _ ≫ (Mixed.unit (ModuleCat.{0} R) ≫
    total.map (extendMap (normUnit C) dn) c).f 0 = _
  have h := congrArg (fun z : (𝟙_ C) ⟶ N[I].X 0 ↦ z.f 0) (normUnit_zero C)
  have hu : ((normUnit C).f 0).f 0 = ((πₙ I).f 0).f 0 := by
    erw [comp_f, id_f, Category.id_comp] at h
    exact h
  erw [comp_f, ← Category.assoc, Mixed.unit_zero, Mixed.incl_map, hu]
  rfl

theorem beUnit_parameter :
    beUnit R ≫ parameterChain R S = Functor.LaxMonoidal.ε T ≫ (T).map (simplicialUnit R) := by
  apply from_single_hom_ext (j := 0) (A := 𝟙_ (ModuleCat.{0} R))
  apply (cancel_epi (singleObjXSelf c 0 (𝟙_ (ModuleCat.{0} R))).inv).mp
  erw [comp_f, comp_f, ← Category.assoc, beUnit, mkHomFromSingle_f,
    Iso.inv_hom_id_assoc, Category.assoc, parameterChain_component R S 0, ← Category.assoc
      (singleObjXSelf c 0 (𝟙_ (ModuleCat.{0} R))).inv, total_unit, Category.assoc (((πₙ I).f 0).f 0),
    summand_natural]
  have hv : (EInfinity.BE R).unit.f 0 =
      (S).ιNormalizedChainComplex (R := M) ((word _ _).symm (fun _ ↦ 1)) := by
    exact ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _
  erw [hv, SSet.ιNormalizedChainComplex_fromNormalizedChainComplex_f_assoc, PInfty_f_0,
    Category.id_comp, ι_atZero_assoc, ← Category.assoc (((πₙ I).f 0).f 0), ← comp_f, ← comp_f,
    ← PInftyToNormalizedMooreComplex_naturality, comp_f, Category.assoc]
  rfl

end

section

variable {R : CommRingCat.{0}} (A : ChainAlgebra R)

theorem simplicialAction_unit :
    simplicialUnit R ▷ power (replacement A) 1 ≫ simplicialAction A 1 =
      (λ_ (replacement A ⊗ 𝟙_ _)).hom ≫ (ρ_ (replacement A)).hom := by
  ext s : 1
  exact (parameterRow_ι A s.unop 1 ((word _ _).symm (fun _ ↦ 1))).trans
    (congrArg ((λ_ _).hom ≫ ·) (rowAction_unit A))

/-- The degree-zero unit of the concrete Barratt–Eccles operad acts
by the identity after removing the two tensor units. -/
theorem dgAction_unit :
    beUnit R ▷ many (fun _ : Fin 1 ↦ (realization R).obj A) ≫ dgAction A 1 =
      (λ_ ((realization R).obj A ⊗ 𝟙_ _)).hom ≫ (ρ_ ((realization R).obj A)).hom :=
  realizeOperation_unit (simplicialTotal R) _ _ _ _ (beUnit_parameter R) (simplicialAction_unit A)

end

end Masullo.Complete.EInfinity.InjectionBar
