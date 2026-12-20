module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Normal
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalTangent
public import Masullo.PartI.Chapter1.TaylorModel.TangentNerve.Homotopy
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Tangent_Imports

/-! # Integral normal charts and removal of ambient directions

Complete Theorem I.2.3.3.1, pp. 65–66, and Theorem I.1.6.3.1, p. 44.
These comparisons use the unnormalized coordinate algebras throughout,
so the simplicial homotopy works over any coefficient ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve
open CategoryTheory AlgebraicTopology Limits
open scoped Simplicial
variable {K : Type} [CommRing K]
variable {T E : Type} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable (i : T →ₗ[K] E)
local notation "Q[" i "," n "]" => ((Fin ((n)+1) → _) ⧸ diagonal (i) (n))
local notation "O[" i "," n "]" => SymmetricAlgebra K (Module.Dual K Q[i,n])
local notation "ModK" => (ModuleCat K : Type 1)
local notation "Alt" => alternatingCofaceMapComplex ModK

@[expose] def pullback {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) : SymmetricAlgebra K (Module.Dual K N) →ₐ[K]
      SymmetricAlgebra K (Module.Dual K M) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp f.dualMap)

private theorem pullback_comp {M N P : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (f : M →ₗ[K] N) (g : N →ₗ[K] P) :
    (pullback f).comp (pullback g) = pullback (g.comp f) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change pullback f (pullback g (SymmetricAlgebra.ι K _ x)) =
    pullback (g.comp f) (SymmetricAlgebra.ι K _ x)
  simp only [pullback, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  rfl

private theorem pullback_id {M : Type} [AddCommGroup M] [Module K M] :
    pullback (LinearMap.id : M →ₗ[K] M) = AlgHom.id K _ := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change pullback LinearMap.id (SymmetricAlgebra.ι K _ x) = SymmetricAlgebra.ι K _ x
  rw [pullback, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.dualMap_id,
    LinearMap.id_apply]

@[expose] def integralModules : CosimplicialObject ModK where
  obj n := ModuleCat.of K O[i,n.len]
  map f := ModuleCat.ofHom (reindex i f.toOrderHom).toLinearMap
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change pullback (select i (id : Fin (n.len+1) → _)) x = x
    rw [select_id, pullback_id, AlgHom.id_apply]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change pullback (select i (g.toOrderHom ∘ f.toOrderHom)) x =
      pullback (select i g.toOrderHom) (pullback (select i f.toOrderHom) x)
    rw [← select_comp (i := i) f.toOrderHom g.toOrderHom, ← pullback_comp,
      AlgHom.comp_apply]

variable {i}
variable {S D : Type} [AddCommGroup S] [Module K S] [AddCommGroup D] [Module K D]
variable {j : S →ₗ[K] D} {u : E →ₗ[K] D}

@[expose] def integralMap (hu : Compatible i j u) : integralModules j ⟶ integralModules i where
  app n := ModuleCat.ofHom (pullback (onPoints hu n.len)).toLinearMap
  naturality n m f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change SymmetricAlgebra K (Module.Dual K Q[j,n.len]) at x
    change pullback (onPoints hu m.len) (pullback (select j f.toOrderHom) x) =
      pullback (select i f.toOrderHom) (pullback (onPoints hu n.len) x)
    have h : (select j f.toOrderHom).comp (onPoints hu m.len) =
        (onPoints hu n.len).comp (select i f.toOrderHom) := by
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := (diagonal i m.len).mkQ_surjective z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, onPoints_mk, select_mk,
        select_mk, onPoints_mk, Function.comp_assoc]
    rw [← AlgHom.comp_apply, pullback_comp, h, ← pullback_comp, AlgHom.comp_apply]

variable (i)
local notation "idT" => (LinearMap.id : T →ₗ[K] T)
variable (p : E →ₗ[K] T)

private def mixed (hp : p.comp i = LinearMap.id) (n : SimplexCategory) (a : n ⟶ ⦋1⦌) : Q[i,n.len] →ₗ[K] Q[i,n.len] :=
  (diagonal i n.len).mapQ _ (LinearMap.pi fun v =>
    (if a.toOrderHom v = 0 then i.comp p else LinearMap.id).comp (LinearMap.proj v)) (by
    rintro _ ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    funext v
    change i t = (if a.toOrderHom v = 0 then i.comp p else LinearMap.id) (i t)
    split_ifs with h
    · rw [LinearMap.comp_apply, show p (i t) = t from LinearMap.congr_fun hp t]
    · rfl)

private theorem mixed_mk (hp : p.comp i = LinearMap.id) (n : SimplexCategory) (a : n ⟶ ⦋1⦌) (y : Fin (n.len+1) → E) :
    mixed i p hp n a ((diagonal i n.len).mkQ y) =
      (diagonal i n.len).mkQ (fun v => if a.toOrderHom v = 0 then i (p (y v)) else y v) := by
  apply congrArg (diagonal i n.len).mkQ
  funext v
  change (if a.toOrderHom v = 0 then i.comp p else LinearMap.id) (y v) = _
  split_ifs <;> rfl

private theorem mixed_natural (hp : p.comp i = LinearMap.id) {n m : SimplexCategory} (f : n ⟶ m) (a : m ⟶ ⦋1⦌) :
    (select i f.toOrderHom).comp (mixed i p hp m a) =
      (mixed i p hp n (f ≫ a)).comp (select i f.toOrderHom) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (diagonal i m.len).mkQ_surjective x
  simp only [LinearMap.comp_apply, mixed_mk, select_mk]
  rfl

private theorem mixed_zero (hp : p.comp i = LinearMap.id) (n : SimplexCategory) :
    mixed i p hp n (SimplexCategory.const n ⦋1⦌ 0) =
      (onPoints (tangentCompatible i) n.len).comp (onPoints (projectionCompatible i p) n.len) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (diagonal i n.len).mkQ_surjective x
  rw [mixed_mk, LinearMap.comp_apply, onPoints_mk, onPoints_mk]
  rfl

private theorem mixed_one (hp : p.comp i = LinearMap.id) (n : SimplexCategory) :
    mixed i p hp n (SimplexCategory.const n ⦋1⦌ 1) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (diagonal i n.len).mkQ_surjective x
  rw [mixed_mk, LinearMap.id_apply]
  rfl

private theorem integral_homotopy (hp : p.comp i = LinearMap.id) :
    Nonempty (Homotopy ((Alt).map (integralMap (tangentCompatible i) ≫
      integralMap (projectionCompatible i p))) (𝟙 _)) := by
  rw [← (Alt).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun n t => ModuleCat.ofHom
    (pullback (mixed i p hp n (SSet.stdSimplex.objEquiv t))).toLinearMap, ?_, ?_, ?_⟩
  · intro n m f a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change O[i,n.len] at x
    change pullback (mixed i p hp m (SSet.stdSimplex.objEquiv a))
      (pullback (select i f.toOrderHom) x) =
      pullback (select i f.toOrderHom)
        (pullback (mixed i p hp n (f ≫ SSet.stdSimplex.objEquiv a)) x)
    rw [← AlgHom.comp_apply, pullback_comp, mixed_natural, ← pullback_comp,
      AlgHom.comp_apply]
  · intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change pullback (mixed i p hp n (SimplexCategory.const n ⦋1⦌ 0)) x =
      pullback (onPoints (projectionCompatible i p) n.len)
        (pullback (onPoints (tangentCompatible i) n.len) x)
    rw [mixed_zero, ← pullback_comp, AlgHom.comp_apply]
  · intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change pullback (mixed i p hp n (SimplexCategory.const n ⦋1⦌ 1)) x = x
    rw [mixed_one, pullback_id, AlgHom.id_apply]

/-- Paper: Complete Theorem I.2.3.3.1 (proof), p. 65. Restriction from the
quotient of ambient vertex tuples to the quotient of tangent vertex tuples
is a quasi-isomorphism. The homotopy takes place in the coordinate algebras. -/
theorem integral_restriction_quasiIso (hp : p.comp i = LinearMap.id) :
    QuasiIso ((Alt).map (integralMap (tangentCompatible i))) := by
  have hr : integralMap (projectionCompatible i p) ≫ integralMap (tangentCompatible i) =
    𝟙 _ := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change O[idT,n.len] at x
    change pullback (onPoints (tangentCompatible i) n.len)
      (pullback (onPoints (projectionCompatible i p) n.len) x) = x
    have h : (onPoints (projectionCompatible i p) n.len).comp
        (onPoints (tangentCompatible i) n.len) = LinearMap.id := by
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := (diagonal idT n.len).mkQ_surjective z
      rw [LinearMap.comp_apply, onPoints_mk, onPoints_mk, LinearMap.id_apply,
        ← Function.comp_assoc, show p ∘ i = id from funext fun a => LinearMap.congr_fun hp a,
        Function.id_comp]
    rw [← AlgHom.comp_apply, pullback_comp, h, pullback_id, AlgHom.id_apply]
  let e : HomotopyEquiv ((Alt).obj (integralModules i)) ((Alt).obj (integralModules idT)) :=
    { hom := (Alt).map (integralMap (tangentCompatible i))
      inv := (Alt).map (integralMap (projectionCompatible i p))
      homotopyHomInvId := by
        rw [← (Alt).map_comp]
        exact (integral_homotopy i p hp).some
      homotopyInvHomId := Homotopy.ofEq (by rw [← (Alt).map_comp, hr, (Alt).map_id]) }
  exact e.quasiIso_hom

end Masullo.ADII.Hab.TangentNerve

namespace Masullo.ADII.Hab.PowerDescent.NormalCone.IntegralNerve
open CategoryTheory HomologicalComplex AlgebraicTopology MvPolynomial
open Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open TangentNerve (labelTangent diagonal reindex label)
open Masullo.Complete.Globalisation.Normal
open scoped TensorProduct Simplicial ChangeOfRings

section TensorTerm
variable {R B Q : Type} [CommRing R] [CommRing B] [CommRing Q] [Algebra R B]

private theorem tensorTerm (I : Ideal R) [Algebra (R ⧸ I) Q] (J : Ideal B)
    (hJ : J = I.map (algebraMap R B)) (e : (B ⧸ J) ≃+* Q)
    (he : ∀ r : R, e (Ideal.Quotient.mk J (algebraMap R B r)) =
      algebraMap (R ⧸ I) Q (Ideal.Quotient.mk I r)) :
    ∃ E : ((R ⧸ I) ⊗[R] B) ≃ₗ[R ⧸ I] Q,
      ∀ x : B, E ((1 : R ⧸ I) ⊗ₜ[R] x) = e (Ideal.Quotient.mk J x) := by
  let E := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm.toRingEquiv.trans
    ((Ideal.quotEquivOfEq hJ.symm).trans e)
  have hE (x : B) : E ((1 : R ⧸ I) ⊗ₜ[R] x) = e (Ideal.Quotient.mk J x) := by
    change e ((Ideal.quotEquivOfEq hJ.symm)
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm (1 ⊗ₜ[R] x))) = _
    rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, AlgEquiv.symm_apply_apply]
    rfl
  have hc (z : R ⧸ I) : E (algebraMap (R ⧸ I) ((R ⧸ I) ⊗[R] B) z) = algebraMap (R ⧸ I) Q z := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change E ((algebraMap R (R ⧸ I) r) ⊗ₜ[R] 1) = _
    rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, hE, he]
  exact ⟨(AlgEquiv.ofCommutes E hc).toLinearEquiv, hE⟩
end TensorTerm
section Charts
attribute [local instance high] Ring.toIntAlgebra
variable (p m : ℕ) [Fact p.Prime] [NeZero m]
local notation "S" => Polynomial ℤ
local notation "U" => (completeBase p m)
local notation "t" => (algebraMap S U (cycl m))
local notation "s" => (algebraMap S (FractionRing S) (cycl m))

@[expose] def Residue : Type := U ⧸ Ideal.span {t}
instance instResidue : CommRing (Residue p m) :=
  inferInstanceAs (CommRing (U ⧸ Ideal.span {t}))

local notation "L" => (Residue p m)
@[expose] def projection : U →+* L := Ideal.Quotient.mk (Ideal.span {t})

local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "I[" j "]" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W j))
local notation "B[" j "]" => (MvPolynomial (Fin ((j+1)*W.val.card)) L ⧸ I[j])
local notation "N[" j "]" => SymmetricAlgebra B[j] (Ideal.Cotangent I[j])
local notation "D" => (chart U A W s)
local notation "J[" j "]" => (Ideal.span {algebraMap U (PolynomialNerve.ring D j) t})
local notation "Q[" j "]" => (PolynomialNerve.ring D j ⧸ J[j])
local notation "red[" j "]" => Ideal.Quotient.mk J[j]
local notation "T" => (labelTangent L A W)
local notation "Vel[" j "]" => ((Fin ((j)+1) → (Fin W.val.card → K)) ⧸ diagonal T j)
local notation "O[" j "]" => SymmetricAlgebra K (Module.Dual K Vel[j])
local notation "L₀" => (U ⧸ Ideal.span {t})
local notation "ModL" => (ModuleCat L₀ : Type 1)
local notation "ModK" => (ModuleCat K : Type 1)
local notation "idx(" v "," x ")" => finProdFinEquiv (v,x)

private def equiv (j : ℕ) : Q[j] ≃+* N[j] := (integralEquiv_exists p m A W j).choose

private def tangent (j : ℕ) : Q[j] ≃+* O[j] := (equiv p m A W j).trans (tangentEquiv A W L j)

def toFunctions (j : ℕ) : PolynomialNerve.ring D j →+* O[j] :=
  (tangent p m A W j).toRingHom.comp red[j]

theorem toFunctions_scalar (j : ℕ) (v : U) :
    toFunctions p m A W j (algebraMap U _ v) =
      algebraMap K O[j] (algebraMap L K (projection p m v)) := by
  have h := (integralEquiv_exists p m A W j).choose_spec.1 v
  change tangentEquiv A W L j (equiv p m A W j (red[j] (algebraMap U _ v))) = _
  rw [show equiv p m A W j (red[j] (algebraMap U _ v)) =
    onBase A W L j (C (projection p m v)) from h,
    onBase, RingHom.comp_apply, tangentEquiv_base]
  exact congrArg (algebraMap K O[j]) ((coefficients A W L j).commutes _)

theorem toFunctions_label {j : ℕ} (v : Fin (j+1)) (i : Fin W.val.card) :
    toFunctions p m A W j ⟨X idx(v,i), (D).hasX j _⟩ =
      algebraMap K O[j] (label L A W i) := by
  have h := (integralEquiv_exists p m A W j).choose_spec.2.1 (idx(v,i))
  change tangentEquiv A W L j (equiv p m A W j (red[j] ⟨X idx(v,i), (D).hasX j _⟩)) = _
  rw [show equiv p m A W j (red[j] ⟨X idx(v,i), (D).hasX j _⟩) =
    onBase A W L j (X idx(v,i)) from h,
    onBase, RingHom.comp_apply, tangentEquiv_base, coefficients_X]
  rfl

theorem toFunctions_divided {j : ℕ} (f : relations A W j) :
    toFunctions p m A W j ⟨divided s f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
      SymmetricAlgebra.ι K _ (conormalEquiv A W L j (I[j].toCotangent
        ⟨MvPolynomial.map (algebraMap ℤ L) f.val, Ideal.mem_map_of_mem _ f.property⟩)) := by
  have h := (integralEquiv_exists p m A W j).choose_spec.2.2 f
  change tangentEquiv A W L j (equiv p m A W j (red[j] ⟨divided s f.val, _⟩)) = _
  rw [show equiv p m A W j (red[j] ⟨divided s f.val, _⟩) = equation A W L f from h,
    equation, tangentEquiv_ι]

theorem toFunctions_natural {j l : ℕ} (α : Fin (j+1) → Fin (l+1)) :
    (toFunctions p m A W l).comp ((D).subst α).toRingHom =
      (reindex T α).toRingHom.comp (toFunctions p m A W j) := by
  apply chart_ext
  · intro v
    change toFunctions p m A W l ((D).subst α (algebraMap U _ v)) =
      reindex T α (toFunctions p m A W j (algebraMap U _ v))
    rw [AlgHom.commutes, toFunctions_scalar, toFunctions_scalar, AlgHom.commutes]
  · intro i
    obtain ⟨⟨v,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    have h : (D).subst α ⟨X idx(v,k), (D).hasX j _⟩ = ⟨X idx(α v,k), (D).hasX l _⟩ := by
      apply Subtype.ext
      rw [PolynomialNerve.subst_val, rename_X]
      simp only [blockIndex, Equiv.symm_apply_apply]
    change toFunctions p m A W l ((D).subst α ⟨X idx(v,k), (D).hasX j _⟩) =
      reindex T α (toFunctions p m A W j ⟨X idx(v,k), (D).hasX j _⟩)
    rw [h, toFunctions_label, toFunctions_label, AlgHom.commutes]
  · intro f
    let f' : relations A W l := ⟨rename (blockIndex α) f.val, relations_map A W α f.property⟩
    have h : (D).subst α ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
      ⟨divided s f'.val, Algebra.subset_adjoin (Or.inr ⟨_, f'.property, rfl⟩)⟩ := by
      apply Subtype.ext
      rw [PolynomialNerve.subst_val]
      change rename _ (divided s f.val) = divided s (rename _ f.val)
      rw [divided, divided, map_mul, rename_C, map_rename]
    change toFunctions p m A W l ((D).subst α ⟨divided s f.val, _⟩) =
      reindex T α (toFunctions p m A W j ⟨divided s f.val, _⟩)
    rw [h, toFunctions_divided, toFunctions_divided, reindex,
      SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← conormalEquiv_reindex]
    apply congrArg (SymmetricAlgebra.ι K _)
    apply congrArg (conormalEquiv A W L l)
    rw [Ideal.mapCotangent_toCotangent]
    apply congrArg I[l].toCotangent
    apply Subtype.ext
    exact map_rename _ _ _

local notation "G" => ModuleCat.restrictScalars (algebraMap L K : L₀ →+* K)
@[expose] def ambientComplex : CochainComplex ModL ℕ := ((G).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  ((alternatingCofaceMapComplex ModK).obj (TangentNerve.integralModules T))

private theorem termIso_exists (j : ℕ) :
    ∃ E : (model p m none A W).X j ≅ (ambientComplex p m A W).X j,
      ∀ x : PolynomialNerve.ring D j, E.hom (pureTensor p m none A W j 1 x) = toFunctions p m A W j x := by
  let : Algebra L₀ O[j] := ((algebraMap K O[j]).comp (algebraMap L K)).toAlgebra
  obtain ⟨e, he⟩ := tensorTerm (R := U) (B := PolynomialNerve.ring D j)
    (Ideal.span {t}) J[j] (by rw [Ideal.map_span, Set.image_singleton])
    (tangent p m A W j) (toFunctions_scalar p m A W j)
  exact ⟨e.toModuleIso, he⟩

private def termIso (j : ℕ) : (model p m none A W).X j ≅ (ambientComplex p m A W).X j :=
  (termIso_exists p m A W j).choose

private theorem termIso_pure (j : ℕ) (x : PolynomialNerve.ring D j) :
    (termIso p m A W j).hom (pureTensor p m none A W j 1 x) = toFunctions p m A W j x :=
  (termIso_exists p m A W j).choose_spec x

private theorem ambient_d (j : ℕ) (x : O[j]) :
    (ambientComplex p m A W).d j (j+1) x =
      ∑ a : Fin (j+2), (-1 : ℤ) ^ a.val • reindex T (SimplexCategory.δ a).toOrderHom x := by
  change ((alternatingCofaceMapComplex ModK).obj
      (TangentNerve.integralModules T)).d j (j+1) x = _
  rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d,
    AlternatingCofaceMapComplex.objD]
  change (∑ a : Fin (j+2), (-1 : ℤ) ^ a.val •
    ((TangentNerve.integralModules T).map (SimplexCategory.δ a))) x = _
  change (TangentNerve.integralModules T).obj ⦋j⦌ at x
  change (∑ a : Fin (j+2), (-1 : ℤ) ^ a.val •
    ((TangentNerve.integralModules T).map (SimplexCategory.δ a))).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  erw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

/-- Paper: Complete Theorem I.2.3.3.1 (proof), p. 65. The reduced ordinary
chart is identified degreewise with the coordinate algebra of the normal
bundle quotient, compatibly with the alternating cofaces. -/
def chartIso : model p m none A W ≅ ambientComplex p m A W :=
  HomologicalComplex.Hom.isoOfComponents (termIso p m A W) (by
    rintro j _ (rfl : j + 1 = _)
    apply ConcreteCategory.hom_ext
    intro z
    have hz : ∃ x : PolynomialNerve.ring D j, z = pureTensor p m none A W j 1 x := by
      obtain ⟨x, hx⟩ := (tangent p m A W j).surjective ((termIso p m A W j).hom z)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨y, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso (termIso p m A W j).hom).injective
      exact hx.symm.trans (termIso_pure p m A W j y).symm
    obtain ⟨x,rfl⟩ := hz
    change (ambientComplex p m A W).d j (j+1) ((termIso p m A W j).hom
      (pureTensor p m none A W j 1 x)) =
      (termIso p m A W (j+1)).hom ((model p m none A W).d j (j+1)
        (pureTensor p m none A W j 1 x))
    rw [termIso_pure, ambient_d]
    erw [Masullo.Complete.Globalisation.Normal.differential p m none A W j 1 x, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    erw [map_zsmul, termIso_pure]
    exact congrArg ((-1 : ℤ) ^ a.val • ·)
      (DFunLike.congr_fun (toFunctions_natural p m A W (SimplexCategory.δ a).toOrderHom) x).symm)

/-- On a pure tensor with coefficient one, the chart isomorphism is the
normal cone comparison on the original divided chart. -/
theorem chartIso_pure (j : ℕ) (x : PolynomialNerve.ring D j) :
    (chartIso p m A W).hom.f j (pureTensor p m none A W j 1 x) =
      toFunctions p m A W j x :=
  termIso_pure p m A W j x

/-- The coefficient quotient is a cyclic module over the unreduced ring,
so each tensor in the reduced chart has a representative of coefficient one. -/
theorem pureTensor_surj (j : ℕ) :
    Function.Surjective (fun x : PolynomialNerve.ring D j =>
      pureTensor p m none A W j 1 x) := by
  intro z
  obtain ⟨q, hq⟩ := (tangent p m A W j).surjective ((termIso p m A W j).hom z)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨x, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (termIso p m A W j).hom).injective
  exact (termIso_pure p m A W j x).trans hq

end Charts

end Masullo.ADII.Hab.PowerDescent.NormalCone.IntegralNerve
