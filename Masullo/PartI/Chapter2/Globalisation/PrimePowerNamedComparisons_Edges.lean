module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerComparisons
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols
import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Edges_Imports

/-! # The torsion symbol before and after specialization

The division defining the edge is performed before passing to the fibre.
Regularity at the prime divisor singles out the edge on each nerve.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation
open CategoryTheory HomologicalComplex AlgebraicTopology PrimePower
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Hab.PrimePower
open Masullo.ADII.Hab.PrimePower.Symbols
open scoped TensorProduct ChangeOfRings Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "E[" D "," A "]" => (HomologicalComplex.extend (totalComplex D A) ComplexShape.embeddingUpNat)
local notation "J[" D "," A "," m "]" => HomologicalComplex.extendXIso (totalComplex D A)
  ComplexShape.embeddingUpNat (i := m) (i' := (Int.ofNat m)) rfl
local notation "t[" p "]" => algebraMap S Habiro (qInt (Subtype.val p))
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

section
variable (p : Nat.Primes) (A : smoothRings.FullSubcategory) (x : A.obj)

private theorem first_diff (X : CosimplicialObject (ModuleCat.{0} Habiro)) (y : X.obj ⦋0⦌) :
    (((alternatingCofaceMapComplex _).obj X).d 0 1).hom y =
      (X.δ 0).hom y - (X.δ 1).hom y := by
  have hd : ((alternatingCofaceMapComplex _).obj X).d 0 1 =
      AlternatingCofaceMapComplex.objD X 0 :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) 0
  rw [hd]
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • X.δ k).hom y = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_zsmul, neg_one_zsmul, ModuleCat.hom_add, ModuleCat.hom_neg,
    LinearMap.add_apply, LinearMap.neg_apply, sub_eq_add_neg]

/-- The zero-cochain used in (I.3.1.5.5). -/
@[expose] def rootPowerB : E[habiroData,A].X 0 :=
  (J[habiroData,A,0]).inv (coord A (m := 0) 0 x ^ p.val)

/-- Its counterpart in the cosimplicial F algebra, powered in that ring. -/
@[expose] def rootPowerF : E[dataF,A].X 0 :=
  (J[dataF,A,0]).inv (((commonChange.app A).app ⦋0⦌).hom (coord A (m := 0) 0 x) ^ p.val)

theorem rootPower_change :
    (nerveChange.hom.app A).f 0 (rootPowerB p A x) = rootPowerF p A x := by
  let w : totalComplex habiroData A ⟶ totalComplex dataF A := totalChange.app A
  have h : (J[habiroData,A,0]).inv ≫ (extendMap w ComplexShape.embeddingUpNat).f 0 =
      w.f 0 ≫ (J[dataF,A,0]).inv := by
    erw [extendMap_f w _ (i := 0) (i' := (0 : ℤ)) rfl, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom h _).trans
    (congrArg (J[dataF,A,0]).inv (map_pow ((commonChange.app A).app ⦋0⦌).hom _ _))

private theorem prime_regular :
    ∀ i, IsSMulRegular (E[habiroData,A].X i) t[p] := by
  rw [← cycl_eq_qInt_of_prime p]
  exact habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl _)

/-- Paper: Complete (I.3.1.5.5), p. 82. On the B nerve this is exactly
the divided difference of the two labelled p-th powers. -/
theorem existsUnique_rootEdgeB :
    ∃! z : E[habiroData,A].X 1, t[p] • z = E[habiroData,A].d 0 1 (rootPowerB p A x) := by
  obtain ⟨z, hz⟩ := coord_difference p A (m := 1) 0 1 x
  refine existsUnique_of_exists_of_unique ⟨(J[habiroData,A,1]).inv z, ?_⟩ ?_
  · dsimp only
    erw [← map_smul, ← cycl_eq_qInt_of_prime, hz, rootPowerB, ← ModuleCat.comp_apply,
      extend_d_eq _ _ (i := 0) (j := 1) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl,
      Iso.inv_hom_id_assoc, ModuleCat.comp_apply]
    apply congrArg (J[habiroData,A,1]).inv
    refine Eq.trans ?_ (first_diff (Hab.common habiroData A ⋙ Taylor.underlying) _).symm
    change _ = ((Hab.common habiroData A).map (SimplexCategory.δ (n := 0) 0)).hom _ -
      ((Hab.common habiroData A).map (SimplexCategory.δ (n := 0) 1)).hom _
    rw [map_pow, map_pow, coord_map, coord_map]
    rfl
  · intro y y' hy hy'
    exact prime_regular p A 1 (hy.trans hy'.symm)
/-- The divided edge in the B nerve. -/
def rootEdgeB := (existsUnique_rootEdgeB p A x).exists.choose

theorem rootEdgeB_spec :
    t[p] • rootEdgeB p A x = E[habiroData,A].d 0 1 (rootPowerB p A x) :=
  (existsUnique_rootEdgeB p A x).exists.choose_spec

private theorem edge_image :
    t[p] • (nerveChange.hom.app A).f 1 (rootEdgeB p A x) =
      E[dataF,A].d 0 1 (rootPowerF p A x) := by
  erw [← map_smul, rootEdgeB_spec, ← rootPower_change, ← ModuleCat.comp_apply,
    ← (nerveChange.hom.app A).comm]
  rfl

/-- The edge in F is uniquely determined by its own differential. -/
theorem existsUnique_rootEdgeF :
    ∃! z : E[dataF,A].X 1, t[p] • z = E[dataF,A].d 0 1 (rootPowerF p A x) := by
  refine ⟨_, edge_image p A x, fun y hy => ?_⟩
  exact regular_change (nerveChange.app A) (prime_regular p A) 1 (hy.trans (edge_image p A x).symm)

/-- The divided edge in the F nerve. -/
def rootEdgeF := (existsUnique_rootEdgeF p A x).exists.choose

theorem rootEdgeF_spec :
    t[p] • rootEdgeF p A x = E[dataF,A].d 0 1 (rootPowerF p A x) :=
  (existsUnique_rootEdgeF p A x).exists.choose_spec

theorem rootEdge_change :
    (nerveChange.hom.app A).f 1 (rootEdgeB p A x) = rootEdgeF p A x :=
  (existsUnique_rootEdgeF p A x).unique (edge_image p A x) (existsUnique_rootEdgeF p A x).exists.choose_spec

theorem rootEdge_closed :
    E[habiroData,A].d 1 2 (rootEdgeB p A x) = 0 ∧ E[dataF,A].d 1 2 (rootEdgeF p A x) = 0 := by
  have h : E[habiroData,A].d 1 2 (rootEdgeB p A x) = 0 := by
    apply prime_regular p A 2
    dsimp only
    erw [← map_smul, smul_zero, rootEdgeB_spec, ← ModuleCat.comp_apply, d_comp_d]
    rfl
  refine ⟨h, ?_⟩
  erw [← rootEdge_change, ← ModuleCat.comp_apply, (nerveChange.hom.app A).comm, ModuleCat.comp_apply,
    h, map_zero]
end

section Specialize
variable (p : Nat.Primes) (n : ℕ)
local notation "O" => localCycl p n
local notation "I" => Ideal.span {localUnif p n ^ (p.val - 1)}
local notation "L" => localPoint p n
local notation "K" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

private theorem quotient_ideal [NeZero n] {b : ℕ} (hn : n = p.val ^ (b + 2)) :
    I = Ideal.span {(L) t[p]} := by
  have hζ : IsPrimitiveRoot (localZeta p n) (p.val ^ (b + 2)) := by
    rw [← hn]
    exact localZeta_isPrimitiveRoot p n
  rw [localPoint_algebraMap, ← cycl_eq_qInt_of_prime p]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (Torsion.valuation p b _ hζ (evalLocal p n) (evalLocal_X p n)).symm

/-- The cycle given by the indicated representative in the ordinary
base change of the uncompleted complex. -/
def rootCycle [NeZero n] {P : K} (y : P.X 1) (hy : P.d 1 2 y = 0) :
    (G[L].obj P).cycles 1 := by
  refine (G[L].obj P).cyclesMk (i := 1) ((1 : O) ⊗ₜ[Habiro,L] y) 2 (by simp) ?_
  refine (ModuleCat.ExtendScalars.map_tmul (L) (P.d 1 2) 1 y).trans ?_
  rw [hy, TensorProduct.tmul_zero]
  rfl

theorem rootCycle_val [NeZero n] {P : K} (y : P.X 1) (hy : P.d 1 2 y = 0) :
    (G[L].obj P).iCycles 1 (rootCycle p n y hy) = (1 : O) ⊗ₜ[Habiro,L] y :=
  (G[L].obj P).i_cyclesMk _ _ _ _

/-- Paper: Complete (I.3.1.5.4), p. 82. The map from the indicated
quotient associated to a divided edge, before applying the comparison
of ordinary with derived base change. -/
def edgeQuotient [NeZero n] {b : ℕ} (hn : n = p.val ^ (b + 2)) {P : K}
    (x : P.X 0) (y : P.X 1) (hy : P.d 1 2 y = 0) (hx : t[p] • y = P.d 0 1 x) :
    O ⧸ I →ₗ[O] (G[L].obj P).homology 1 := by
  let Y := G[L].obj P
  let c := rootCycle p n y hy
  refine (I).liftQ (LinearMap.toSpanSingleton (O) _ (Y.homologyπ 1 c)) ?_
  rw [quotient_ideal p n hn]
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change (L) t[p] • Y.homologyπ 1 c = 0
  rw [← map_smul, CochainComplex.KFlat.homologyπ_eq_zero_iff]
  refine ⟨(1 : O) ⊗ₜ[Habiro,L] x, ?_⟩
  have hc : Y.iCycles 1 c = (1 : O) ⊗ₜ[Habiro,L] y := rootCycle_val p n y hy
  rw [map_smul, hc]
  refine (ModuleCat.ExtendScalars.map_tmul (L) (P.d 0 1) 1 x).trans ?_
  rw [← hx]
  exact map_smul ((ModuleCat.extendRestrictScalarsAdj (L)).unit.app (P.X 1)).hom t[p] y

theorem edgeQuotient_apply [NeZero n] {b : ℕ} (hn : n = p.val ^ (b + 2)) {P : K}
    (x : P.X 0) (y : P.X 1) (hy : P.d 1 2 y = 0) (hx : t[p] • y = P.d 0 1 x) (a : O) :
    edgeQuotient p n hn x y hy hx (Ideal.Quotient.mk (I) a) =
      a • (G[L].obj P).homologyπ 1 (rootCycle p n y hy) := by rfl

variable (A : smoothRings.FullSubcategory) (x : A.obj)

theorem rootCycle_change [NeZero n] :
    cyclesMap (G[L].map (nerveChange.hom.app A)) 1
        (rootCycle p n (rootEdgeB p A x) (rootEdge_closed p A x).1) =
      rootCycle p n (rootEdgeF p A x) (rootEdge_closed p A x).2 := by
  apply (ModuleCat.mono_iff_injective ((G[L].obj E[dataF,A]).iCycles 1)).mp inferInstance
  erw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, rootCycle_val, rootCycle_val]
  exact (ModuleCat.ExtendScalars.map_tmul (L) ((nerveChange.hom.app A).f 1) 1 _).trans
    (congrArg (fun z => (1 : O) ⊗ₜ[Habiro,L] z) (rootEdge_change p A x))

local notation "H₁" => DerivedCategory.homologyFunctor (ModuleCat (O)) 1

/-- Paper: Complete Proposition I.3.1.5.2, p. 82. For a label x,
the two maps sending one to the class of its divided edge agree in
the derived fibres. This includes the polynomial generator on the
affine line. This equation does not assert injectivity. -/
theorem rootTorsion_change [NeZero n] {b : ℕ} (hn : n = p.val ^ (b + 2)) (h : 1 < n) (a : O ⧸ I) :
    let u := (H₁).map ((localFibreFunctor p n).map (cohomologyChange.app A))
    let j := edgeQuotient p n hn (rootPowerB p A x) (rootEdgeB p A x)
      (rootEdge_closed p A x).1 (rootEdgeB_spec p A x)
    let k := edgeQuotient p n hn (rootPowerF p A x) (rootEdgeF p A x)
      (rootEdge_closed p A x).2 (rootEdgeF_spec p A x)
    u ((localNerveHomologyIso p n h 1).hom.app A (j a)) =
      (localHomologyF p n h 1).hom.app A (k a) := by
  intro u j k
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  dsimp only [j, k]
  erw [edgeQuotient_apply, edgeQuotient_apply, map_smul, map_smul, map_smul]
  apply congrArg (r • ·)
  let c := rootCycle p n (rootEdgeB p A x) (rootEdge_closed p A x).1
  refine (ConcreteCategory.congr_hom (change_localHomology p n h 1 A).symm _).trans ?_
  refine congrArg ((localHomologyF p n h 1).hom.app A) ?_
  exact (ConcreteCategory.congr_hom (homologyπ_naturality (G[L].map (nerveChange.hom.app A)) 1) c).trans
    (congrArg ((G[L].obj E[dataF,A]).homologyπ 1) (rootCycle_change p n A x))

end Specialize
end Masullo.Complete.Globalisation
