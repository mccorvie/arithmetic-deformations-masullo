module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Shuffle
public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapter

/-!
# Simplicial parameters and their normalized chains

Place a copy of the cochain tensor unit at each simplex. A simplex of
dimension p then has total degree -p. We compare the nondegenerate
quotient with the Moore model via their common alternating face complex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped Mixed DoldKan Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section

variable (R : CommRingCat.{0}) (S : SSet.{0})
local notation "C" => CochainComplex (ModuleCat R) ℤ
local notation "U" => 𝟙_ C
local notation "M" => ModuleCat.of R R
local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "K₀" => SSet.chainComplex S M
local notation "K₁" => SSet.chainComplex S U
local notation "T" => HomologicalComplex₂.total (HomologicalComplex.extend K₁ dn) c

/-- The copower of the tensor unit in each simplicial degree. -/
@[expose] def parameters : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) :=
  S ⋙ sigmaConst.obj (𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ))

/-- Each simplex determines a cochain summand. -/
@[expose] def parameter {s : SimplexCategoryᵒᵖ} (a : S.obj s) :
    U ⟶ (parameters R S).obj s :=
  Sigma.ι (fun _ : S.obj s ↦ U) a

@[reassoc]
theorem parameter_map {s t : SimplexCategoryᵒᵖ} (f : s ⟶ t) (a : S.obj s) :
    parameter R S a ≫ (parameters R S).map f = parameter R S (S.map f a) := by
  simp [parameter, parameters, Sigma.map']

def atZero (n : ℕ) : (K₀).X n ⟶ ((K₁).X n).X 0 :=
  Cofan.IsColimit.desc (S.isColimitChainComplexXCofan M n)
    (fun a ↦ (S.ιChainComplex (R := U) a).f 0)

@[reassoc]
theorem ι_atZero {n : ℕ} (a : S _⦋n⦌) :
    S.ιChainComplex a ≫ atZero R S n = (S.ιChainComplex (R := U) a).f 0 :=
  Cofan.IsColimit.fac (S.isColimitChainComplexXCofan M n)
    (fun a ↦ (S.ιChainComplex (R := U) a).f 0) a

@[reassoc]
private theorem atZero_closed (n : ℕ) :
    atZero R S n ≫ ((K₁).X n).d 0 1 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro a
  rw [ι_atZero_assoc, Hom.comm, comp_zero]
  exact zero_comp

@[reassoc]
private theorem atZero_comm (n : ℕ) :
    atZero R S (n+1) ≫ ((K₁).d (n+1) n).f 0 = (K₀).d (n+1) n ≫ atZero R S n := by
  apply SSet.chainComplex_hom_ext
  intro a
  rw [ι_atZero_assoc, ← comp_f, SSet.ιChainComplex_d, SSet.ιChainComplex_d_assoc,
    Preadditive.sum_comp]
  have hs {Y Z : C} {D : Type} (f : D → (Y ⟶ Z)) (l : Finset D) :
      (∑ i ∈ l, f i).f 0 = ∑ i ∈ l, (f i).f 0 := by
    classical
    induction l using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_f_apply]
    | insert i l hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_f_apply, ih]
  rw [hs]
  simp only [zsmul_f_apply, Preadditive.zsmul_comp, ι_atZero]

private def intoX (i : ℤ) : ((K₀).extend dn).X i ⟶ (T).X i :=
  if h : i ≤ 0 then
    let e : (dn).f (-i).toNat = i := by rw [ComplexShape.embeddingDownNat_f]; omega
    ((K₀).extendXIso dn e).hom ≫ atZero R S _ ≫
      ((K₁).extendXIso dn e).inv.f 0 ≫ ιTotal ((K₁).extend dn) c i 0 i (add_zero i)
  else 0

@[reassoc]
private theorem intoX_eq (p : ℕ) (i : ℤ) (e : (dn).f p = i) :
    ((K₀).extendXIso dn e).inv ≫ intoX R S i =
      atZero R S p ≫ ((K₁).extendXIso dn e).inv.f 0 ≫ ιTotal ((K₁).extend dn) c i 0 i (add_zero i) := by
  have h : i ≤ 0 := by rw [ComplexShape.embeddingDownNat_f] at e; omega
  have hp : p = (-i).toNat := by rw [ComplexShape.embeddingDownNat_f] at e; omega
  subst p
  rw [intoX, dite_eq_left h, Iso.inv_hom_id_assoc]

private theorem horizontal (p : ℕ) (i : ℤ) (e : (dn).f p = i) :
    ((K₀).extendXIso dn e).inv ≫ intoX R S i ≫ (T).d i (i+1) =
      atZero R S p ≫ ((K₁).extendXIso dn e).inv.f 0 ≫
        (((K₁).extend dn).d i (i+1)).f 0 ≫
        ιTotal ((K₁).extend dn) c (i+1) 0 (i+1) (add_zero _) := by
  rw [intoX_eq_assoc, HomologicalComplex₂.total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq _ c (show (c).Rel i (i+1) by rfl) _ _ (add_zero _),
    d₂_eq _ c _ (show (c).Rel 0 1 by rfl) (i+1) (show i+1 = i+1 by rfl),
    show ComplexShape.ε₁ c c c (i,0) = 1 from rfl, one_smul,
    Preadditive.comp_add, Preadditive.comp_add, Units.smul_def, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, Hom.comm_assoc, atZero_closed_assoc, zero_comp, smul_zero, add_zero]

private theorem intoX_comm (i : ℤ) :
    intoX R S i ≫ (T).d i (i+1) = ((K₀).extend dn).d i (i+1) ≫ intoX R S (i+1) := by
  by_cases h : i ≤ 0
  · let p := (-i).toNat
    have e : (dn).f p = i := by rw [ComplexShape.embeddingDownNat_f]; dsimp [p]; omega
    apply (cancel_epi ((K₀).extendXIso dn e).inv).mp
    rw [horizontal]
    generalize p = n at e ⊢
    cases n with
    | zero =>
      rw [extend_d_from_eq_zero _ dn i _ 0 e (by simp),
        extend_d_from_eq_zero _ dn i _ 0 e (by simp), zero_f_apply, zero_comp, comp_zero,
        comp_zero, zero_comp, comp_zero]
    | succ n =>
      have e' : (dn).f n = i+1 := by
        rw [ComplexShape.embeddingDownNat_f] at e ⊢
        omega
      rw [extend_d_eq _ dn e e', extend_d_eq _ dn e e', Category.assoc,
        Iso.inv_hom_id_assoc, Category.assoc, intoX_eq, ← Category.assoc
          (((K₁).extendXIso dn e).inv.f 0), ← comp_f, Iso.inv_hom_id_assoc,
        comp_f, Category.assoc, atZero_comm_assoc]
  · exact ((K₀).isZero_extend_X dn i (by intro n; rw [ComplexShape.embeddingDownNat_f]; omega)).eq_of_src _ _

private def intoAlternating : (K₀).extend dn ⟶ T where
  f := intoX R S
  comm' := by rintro i _ rfl; exact intoX_comm R S i

/-- Normalize the free parameter in the total complex. The first map
takes the canonical splitting of the nondegenerate quotient. -/
def parameterChain :
    (S.normalizedChainComplex M).extend dn ⟶ (simplicialTotal R).obj (parameters R S) :=
  extendMap (S.fromNormalizedChainComplex M) dn ≫ intoAlternating R S ≫
    total.map (extendMap (PInftyToNormalizedMooreComplex (parameters R S)) dn) c

/-- The degree -p component lands in bidegree (p,0). -/
@[reassoc]
theorem parameterChain_component (p : ℕ) :
    ((S.normalizedChainComplex M).extendXIso dn (ComplexShape.embeddingDownNat_f p)).inv ≫
      (parameterChain R S).f (-↑p) =
      (S.fromNormalizedChainComplex M).f p ≫ atZero R S p ≫
        ((PInftyToNormalizedMooreComplex (parameters R S)).f p).f 0 ≫
        summand (parameters R S) p 0 (-↑p) (by omega) := by
  erw [parameterChain, comp_f, comp_f, extendMap_f _ dn (ComplexShape.embeddingDownNat_f p),
    Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  change _ ≫ _ ≫ intoX R S _ ≫ _ = _
  erw [intoX_eq_assoc, Category.assoc, Category.assoc]
  exact congrArg (fun m ↦ (S.fromNormalizedChainComplex M).f p ≫ atZero R S p ≫ m)
    (Mixed.incl_map (PInftyToNormalizedMooreComplex (parameters R S)) p 0 _ (by omega))

variable {S} {S' : SSet.{0}} (f : S ⟶ S')

@[expose] def parameterMap : parameters R S ⟶ parameters R S' :=
  Functor.whiskerRight f (sigmaConst.obj U)

@[reassoc]
theorem parameter_parameterMap {s : SimplexCategoryᵒᵖ} (a : S.obj s) :
    parameter R S a ≫ (parameterMap R f).app s = parameter R S' (f.app s a) := by
  simp [parameter, parameterMap, Sigma.map']
  exact Sigma.ι_comp_desc _ _

@[reassoc]
private lemma atZero_natural (p : ℕ) :
    (SSet.chainComplexMap f M).f p ≫ atZero R S' p =
      atZero R S p ≫ ((SSet.chainComplexMap f U).f p).f 0 := by
  apply SSet.chainComplex_hom_ext
  intro a
  rw [SSet.ι_chainComplexMap_f_assoc, ι_atZero, ι_atZero_assoc, ← comp_f, SSet.ι_chainComplexMap_f]

private lemma from_natural :
    SSet.normalizedChainComplexMap f M ≫ S'.fromNormalizedChainComplex M =
      S.fromNormalizedChainComplex M ≫ SSet.chainComplexMap f M := by
  apply (cancel_epi (S.toNormalizedChainComplex M)).mp
  rw [SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc,
    SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
    SSet.toNormalizedChainComplex_fromNormalizedChainComplex_assoc, SSet.chainComplexMap_PInfty]

theorem parameterChain_natural :
    extendMap (SSet.normalizedChainComplexMap f M) dn ≫ parameterChain R S' =
      parameterChain R S ≫ (simplicialTotal R).map (parameterMap R f) := by
  ext i : 1
  by_cases e : ∃ p, (dn).f p = i
  · obtain ⟨p,rfl⟩ := e
    rw [ComplexShape.embeddingDownNat_f]
    apply (cancel_epi ((S.normalizedChainComplex M).extendXIso dn
      (ComplexShape.embeddingDownNat_f p)).inv).mp
    erw [comp_f, comp_f, extendMap_f _ dn (ComplexShape.embeddingDownNat_f p),
      Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, parameterChain_component,
      parameterChain_component_assoc, ← Category.assoc, ← comp_f, from_natural, comp_f,
      Category.assoc, atZero_natural_assoc, Category.assoc (((PInftyToNormalizedMooreComplex (parameters R S)).f p).f 0), summand_natural]
    have h := congrArg (fun z : K[parameters R S] ⟶ N[parameters R S'] ↦ (z.f p).f 0)
      (PInftyToNormalizedMooreComplex_naturality (parameterMap R f))
    simp only [comp_f] at h
    erw [← Category.assoc (((SSet.chainComplexMap f U).f p).f 0), h, Category.assoc]
  · exact ((S.normalizedChainComplex M).isZero_extend_X dn i (not_exists.mp e)).eq_of_src _ _

end

end Masullo.Complete.EInfinity.InjectionBar
