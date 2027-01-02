module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Limits
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarAlgebra

/-!
# Base change of crystalline strings as coherent commutative algebras

Paper: Complete II.3.8.2.1, pp. 208–209, (II.3.8.2.3).
Each generator goes to its class at the last vertex of the string.
Regularity is checked on every reindexing of the simplex category,
including the empty-product case. Only then do we pass to the limits.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {I : Type} [SmallCategory I] {B : Type} [CommRing B] (H : Ideal B)
  (D : I ⥤ CommAlgCat.{0} B)
local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "E" => (ModuleCat.extendScalars q : (ModuleCat B : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "F" => cartierFibre H
local notation "Z" => strings D
local notation "W" => strings (D ⋙ F)
local notation "U" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "A" T:max => TotalLoc.derivedAlgebras (CommRingCat.of T)
local notation "K" => nerve (ULift SimplexCategory : Type 1)
local notation "P" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "AC" => affineCochains B ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "reg" => Fibre.Regular H (D ⋙ forgetMod B)

section Quotient

/-- The actual class of a representative, as a tensor with one. -/
@[expose] def fibreLinear : F ⋙ U S ≅ U B ⋙ E :=
  NatIso.ofComponents
    (fun T => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T H).toLinearEquiv.toModuleIso)
    (by
      intro T V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

/-- Termwise ordinary tensor, for the products indexed by strings. -/
@[expose] def linear (h : reg) : Z ⋙ U B ⋙ E ≅ W ⋙ U S :=
  Functor.isoWhiskerLeft (Z) (fibreLinear H).symm ≪≫
    Functor.isoWhiskerRight (strictIso H D h) (U S)

theorem linear_unit (h : reg) (n : SimplexCategory) (x : (Z).obj n) :
    letI := (q).toAlgebra
    (linear H D h).hom.app n ((1 : S) ⊗ₜ[B] x) = ((classMap H D).app n).hom x := by
  let z := (fibreLinear H).app ((Z).obj n)
  have hz := ConcreteCategory.congr_hom z.hom_inv_id ((quotientMap H _).hom x)
  exact (congrArg ((strictIso H D h).hom.app n).hom hz).trans (strictIso_mk H D h n x)

/-- The level comparison used to extend the full algebra-valued diagram. -/
@[expose] def ordinaryDiagram (h : reg) :
    Ordinary (R := CommRingCat.of B) («S» := CommRingCat.of S) (q)
      (deltaIndex ⋙ Z) (deltaIndex ⋙ W) where
  project j := ((classMap H D).app j.down).hom.toRingHom
  linear := Functor.isoWhiskerLeft deltaIndex (linear H D h)
  unit j := linear_unit H D h j.down

theorem ordinary_project (h : reg) (n : SimplexCategory) (x : (Z).obj n)
    (s : Fin (n.len + 1) ⥤ I) :
    (ordinaryDiagram H D h).project ⟨n⟩ x s =
      Ideal.Quotient.mk (H.map (algebraMap B (D.obj (s.obj (Fin.last n.len))))) (x s) :=
  classMap_apply H D n x s

/-- The prescribed transformation on the strings determines the map out
of the reduced diagram, including when the indexing category is empty. -/
theorem ordinary_unique (h : reg) (Y : CosimplicialObject (CommAlgCat.{0} S))
    (a b : (W) ⟶ Y)
    (e : classMap H D ≫ Functor.whiskerRight a (CrystallineScalarAlgebra.restrict H) =
      classMap H D ≫ Functor.whiskerRight b (CrystallineScalarAlgebra.restrict H)) : a = b :=
  (classMap_universal H D h Y _).unique e rfl

end Quotient

section Regularity
private theorem regular_term {d : B} (hr : ∀ i, IsSMulRegular ((D ⋙ forgetMod B).obj i) d)
    (n : SimplexCategory) : IsSMulRegular ((Z).obj n) d :=
  fun _ _ e => funext fun s => hr (s.obj (Fin.last n.len)) (congrFun e s)

private theorem regular_zero {d : B} (M : ModuleCat.{0} B) (h : IsSMulRegular M d) (i : ℤ) :
    IsSMulRegular (((degreeZero (CommRingCat.of B)).obj M).X i) d := by
  by_cases hi : i = 0
  · subst i
    exact h
  · have : Subsingleton (((degreeZero (CommRingCat.of B)).obj M).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

/-- No higher Tor for each product of terms, as an object in degree zero. -/
theorem level_regular (h : reg) (j : ULift.{1} SimplexCategory) :
    IsIso ((derived q).comparison.app
      ((degreeZero (CommRingCat.of B)).obj ((U B).obj ((Z).obj j.down)))) := by
  apply Fibre.comparison_regular.{0,0} H
  refine h.imp_right ?_
  rintro ⟨d, hd, he, hr⟩
  exact ⟨d, hd, he, regular_zero ((U B).obj ((Z).obj j.down)) (regular_term D hr j.down)⟩

/-- No higher Tor for the unbounded alternating complex of any reindexing. -/
theorem total_regular (h : reg) (i : P) :
    IsIso ((derived q).comparison.app ((AC).obj ((reindex Z).obj i))) := by
  apply Fibre.comparison_regular.{0,0} H
  refine h.imp_right ?_
  rintro ⟨d, hd, he, hr⟩
  refine ⟨d, hd, he, fun j => ?_⟩
  let C := (affineCochains B).obj ((reindex Z).obj i)
  let e := ComplexShape.embeddingUpNat
  change IsSMulRegular ((C.extend e).X j) d
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    apply ((C.extendXIso e hn).toLinearEquiv.isSMulRegular_congr d).mpr
    exact regular_term D hr (i.down.obj ⦋n⦌)
  · have : Subsingleton ((C.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X e j (fun n hn => hj ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

end Regularity

local notation "dB" => cosimplicialDiagram (CommRingCat.of B) (Z)
local notation "dS" => cosimplicialDiagram (CommRingCat.of S) (W)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "ops(" f ")" => Arity.run (derivedArity (S)) (f)
local notation "ex" => extend (q)

/-- A comparison retains the level transformation, its full operator
formula and the factorization through the projections of the two actual
limit cones. No map in this structure is obtained from an additive isomorphism. -/
structure StringComparison (h : reg) where
  left : join Δ[0] K ⟶ (A B).obj
  right : join Δ[0] K ⟶ (A S).obj
  overLeft : join.inr _ _ ≫ left = dB
  overRight : join.inr _ _ ≫ right = dS
  limitLeft : IsLimitCone left
  limitRight : IsLimitCone right
  extendedLimit : IsLimitCone (left ≫ ex)
  atLeft : left.app _ (joinApex K) = derivedAlgebra (Z)
  atRight : right.app _ (joinApex K) = derivedAlgebra (W)
  levels : Edge pt(dB ≫ ex) pt(dS)
  levelsEquiv : levels.IsEquivalence
  operators : Edge pt(ops(dB ≫ ex)) pt(ops(dS))
  formula : homMk operators = ((ordinaryDiagram H D h).comparison (level_regular H D h)).hom
  path : (ihomEdgeEquiv _ _ levels).h ≫ Arity.includeSections (derivedArity (S)) =
    restrictedPath (𝟙 _) operators
  edge : Edge ((ex).app _ (left.app _ (joinApex K))) (right.app _ (joinApex K))
  equiv : edge.IsEquivalence
  squares : ∃ v : Edge pt(join.inr _ _ ≫ left ≫ ex) pt(join.inr _ _ ≫ right),
    v.edge = levels.edge ∧ Induced (left ≫ ex) right v edge ∧ ∀ k : (K) _⦋0⦌,
      homMk edge ≫ homMk ((joinLeg k).map right) =
        homMk ((joinLeg k).map (left ≫ ex)) ≫ componentsOf (homMk v) k

/-- Paper: Complete II.3.8.2.1, p. 208. Interchange on the actual string diagrams. -/
theorem preserves_strings (h : reg) (c : join Δ[0] K ⟶ (A B).obj)
    (hc : join.inr _ _ ≫ c = dB) (hl : IsLimitCone c) : IsLimitCone (c ≫ ex) :=
  preserves_totalization (q) (Z) (W) (linear H D h) (total_regular H D h) c hc hl

/-- Paper: Complete II.3.8.2.1, p. 208. Realize the quotient on all levels
by the augmentations, then compare the two limits in the algebra category. -/
theorem stringComparison_exists (h : reg) : Nonempty (StringComparison H D h) := by
  obtain ⟨c, hc, hl, hx⟩ := derivedAlgebra_isLimit (Z)
  obtain ⟨d, hd, hm, hy⟩ := derivedAlgebra_isLimit (W)
  obtain ⟨b, hb, e, he, hp⟩ :=
    (ordinaryDiagram H D h).discrete_extension (level_regular H D h)
  obtain ⟨a, ha, hv⟩ := compare_totalizations (q) (Z) (W) (linear H D h) (total_regular H D h)
    c d hc hd hl hm b hb
  exact ⟨c, d, hc, hd, hl, hm, preserves_strings H D h c hc hl,
    (SSet.yonedaEquiv_comp _ c).symm.trans hx, (SSet.yonedaEquiv_comp _ d).symm.trans hy,
    b, hb, e, he, hp, a, ha, hv⟩

/-- The comparison with the two prescribed endpoints. -/
@[expose] def quotientEdge (h : reg) :
    Edge ((ex).app _ (derivedAlgebra (Z))) (derivedAlgebra (W)) :=
  let c := (stringComparison_exists H D h).some
  c.edge.ofEq (congrArg ((ex).app _) c.atLeft) c.atRight

theorem quotientEdge_equiv (h : reg) : (quotientEdge H D h).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (e := quotientEdge H D h)
    (e' := (stringComparison_exists H D h).some.edge) rfl).mpr (stringComparison_exists H D h).some.equiv

end Masullo.ADIV.PrimeComparison.CrystallineExtended
