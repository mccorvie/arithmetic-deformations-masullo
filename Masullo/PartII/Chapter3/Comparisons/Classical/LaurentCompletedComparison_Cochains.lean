module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Semilinear
import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization

/-!
# Semilinear maps on alternating cochains

Complete, Theorem II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`, lines 17454–17524).

A cosimplicial map semilinear for a ring map induces a map of the alternating cochain complexes,
extended by zero to the integers. We compute it on elements. A cosimplicial map out of the ordinary
tensor product induces a map out of the derived extension of scalars, whose transpose is the
semilinear map of cochains obtained by restriction to the elements `1 ⊗ x`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.SemilinearBaseChange

open CategoryTheory CochainComplex.DerivedExtensionScalars HomologicalComplex AlgebraicTopology
open scoped Simplicial ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Cpx" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "swap(" hq ")" =>
  Functor.mapHomologicalComplexCompIso (restrictSwap hq) (ComplexShape.up ℤ)

section Cochains

variable {S S' : Type u} [CommRing S] [CommRing S']

/-- The alternating cochains of a cosimplicial module, extended by zero to the integers. -/
@[expose] def alternatingCochains (M : CosimplicialObject (ModuleCat.{u} S)) :
    CochainComplex (ModuleCat.{u} S) ℤ :=
  ((alternatingCofaceMapComplex _).obj M).extend ι

/-- An element of the cosimplicial module in degree `n`, as a cochain. -/
@[expose] def cochain (M : CosimplicialObject (ModuleCat.{u} S)) (n : ℕ) (x : M.obj ⦋n⦌) :
    (alternatingCochains M).X ((ι).f n) :=
  (((alternatingCofaceMapComplex _).obj M).extendXIso ι rfl).inv x

variable {M : CosimplicialObject (ModuleCat.{u} S)}

/-- Maps out of the alternating cochains are determined by their values on the elements of the
cosimplicial module. -/
theorem alternatingCochains_hom_ext {W : CochainComplex (ModuleCat.{u} S) ℤ}
    {f g : alternatingCochains M ⟶ W}
    (h : ∀ (n : ℕ) (x : M.obj ⦋n⦌), f.f _ (cochain M n x) = g.f _ (cochain M n x)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let e := ((alternatingCofaceMapComplex _).obj M).extendXIso ι (rfl : (ι).f n = (ι).f n)
    apply (cancel_epi e.inv).mp
    exact ModuleCat.hom_ext (LinearMap.ext (h n))
  · exact (((alternatingCofaceMapComplex _).obj M).isZero_extend_X ι i
      (fun n hn => hi ⟨n, hn⟩)).eq_of_src _ _

variable (φ : S →+* S') {M' : CosimplicialObject (ModuleCat.{u} S')}

/-- The map of alternating cochains induced by a semilinear cosimplicial map. -/
@[expose] def semilinearCochains (t : M ⟶ M' ⋙ U φ) :
    alternatingCochains M ⟶ (Cpx φ).obj (alternatingCochains M') :=
  extendMap ((alternatingCofaceMapComplex _).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        (U φ)).inv.app M') ι ≫
    (mapHomologicalComplexExtendIso (U φ) ((alternatingCofaceMapComplex _).obj M') ι).hom

/-- The map of cochains is given by the cosimplicial map in each degree. -/
theorem semilinearCochains_cochain (t : M ⟶ M' ⋙ U φ) (n : ℕ) (x : M.obj ⦋n⦌) :
    (semilinearCochains φ t).f _ (cochain M n x) = cochain M' n (t.app ⦋n⦌ x) := by
  let K := (alternatingCofaceMapComplex _).obj M
  have h := extendMap_mapHomologicalComplexExtendIso_f (U φ)
    ((alternatingCofaceMapComplex _).obj M') ((alternatingCofaceMapComplex _).map t ≫
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        (U φ)).inv.app M') ι (rfl : (ι).f n = (ι).f n)
  have h' := (cancel_epi (K.extendXIso ι (rfl : (ι).f n = (ι).f n)).inv).mpr h
  rw [Iso.inv_hom_id_assoc] at h'
  exact congrArg (fun k => k.hom x) h'

end Cochains

section Square

variable {S S' : Type u} [CommRing S] [CommRing S'] {q : S →+* S'} {φ : S →+* S} {φ' : S' →+* S'}
  {M : CosimplicialObject (ModuleCat.{u} S)}
  {M' : CosimplicialObject (ModuleCat.{u} S')}

/-- A commutative square of semilinear cosimplicial maps gives a commutative square of cochains. -/
theorem semilinearCochains_square (hq : φ'.comp q = q.comp φ)
    (f : M ⟶ M ⋙ U φ) (g : M ⟶ M' ⋙ U q) (f' : M' ⟶ M' ⋙ U φ')
    (h : ∀ (a : SimplexCategory) (x : M.obj a), g.app a (f.app a x) = f'.app a (g.app a x)) :
    semilinearCochains φ f ≫ (Cpx φ).map (semilinearCochains q g) =
      semilinearCochains q g ≫ (Cpx q).map (semilinearCochains φ' f') ≫
        (swap(hq)).hom.app _ := by
  apply alternatingCochains_hom_ext
  intro n x
  change (semilinearCochains q g).f _ ((semilinearCochains φ f).f _ (cochain M n x)) =
    (semilinearCochains φ' f').f _ ((semilinearCochains q g).f _ (cochain M n x))
  refine (congrArg ((semilinearCochains q g).f _) (semilinearCochains_cochain φ f n x)).trans ?_
  refine (semilinearCochains_cochain q g n (f.app ⦋n⦌ x)).trans ?_
  refine (congrArg (cochain M' n) (h ⦋n⦌ x)).trans ?_
  refine (semilinearCochains_cochain φ' f' n (g.app ⦋n⦌ x)).symm.trans ?_
  exact congrArg ((semilinearCochains φ' f').f _) (semilinearCochains_cochain q g n x).symm

end Square

section Tensor

/-- Ordinary extension of scalars is additive. -/
theorem extendScalars_additive {S S' : Type u} [CommRing S] [CommRing S'] (q : S →+* S') :
    (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive

attribute [local instance] extendScalars_additive

variable {S S' : Type u} [CommRing S] [CommRing S'] (q : S →+* S')
  {M : CosimplicialObject (ModuleCat.{u} S)} {M' : CosimplicialObject (ModuleCat.{u} S')}

local notation "E" => ModuleCat.extendScalars q

/-- The map from the ordinary scalar extension of the cochains induced by a cosimplicial map out of
the tensor product. -/
@[expose] def tensorCochains (s : M ⋙ E ⟶ M') :
    ((E).mapHomologicalComplex (.up ℤ)).obj (alternatingCochains M) ⟶ alternatingCochains M' :=
  (mapHomologicalComplexExtendIso E ((alternatingCofaceMapComplex _).obj M) ι).inv ≫
    extendMap ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      E).hom.app M ≫ (alternatingCofaceMapComplex _).map s) ι

/-- The map from the ordinary scalar extension on a simple tensor. -/
theorem tensorCochains_tmul (s : M ⋙ E ⟶ M') (n : ℕ) (b : S') (x : M.obj ⦋n⦌) :
    (tensorCochains q s).f _ (b ⊗ₜ[S,q] cochain M n x) =
      cochain M' n (s.app ⦋n⦌ (b ⊗ₜ[S,q] x)) := by
  let K := (alternatingCofaceMapComplex _).obj M
  let k := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      E).hom.app M ≫ (alternatingCofaceMapComplex _).map s
  let i := mapHomologicalComplexExtendIso E K ι
  have h : i.hom ≫ tensorCochains q s = extendMap k ι := i.hom_inv_id_assoc _
  let r := (((E).mapHomologicalComplex (.up ℕ)).obj K).extendXIso ι (rfl : (ι).f n = (ι).f n)
  let r' := ((alternatingCofaceMapComplex _).obj M').extendXIso ι (rfl : (ι).f n = (ι).f n)
  let c := (E).map (K.extendXIso ι (rfl : (ι).f n = (ι).f n)).inv
  have h₁ : (r.hom ≫ c) ≫ (tensorCochains q s).f ((ι).f n) = r.hom ≫ k.f n ≫ r'.inv :=
    (congrArg (· ≫ _) (mapHomologicalComplexExtendIso_hom_f E K ι rfl)).symm.trans
      ((congrArg (fun f => f.f ((ι).f n)) h).trans (extendMap_f k ι rfl))
  have h₂ := (cancel_epi r.hom).mp ((Category.assoc _ _ _).symm.trans h₁)
  have h₄ : k.f n = s.app ⦋n⦌ := Category.id_comp _
  have h₃ := congrArg (fun f => f.hom (b ⊗ₜ[S,q] x)) (h₂.trans (congrArg (· ≫ r'.inv) h₄))
  exact h₃

/-- The transpose of the map from the derived scalar extension is the map of cochains given by
restriction to the elements `1 ⊗ x`. -/
theorem homEquiv_comparison_tensorCochains (s : M ⋙ E ⟶ M') (t : M ⟶ M' ⋙ U q)
    (h : ∀ (a : SimplexCategory) (x : M.obj a), s.app a ((1 : S') ⊗ₜ[S,q] x) = t.app a x) :
    (scalarAdjunction q).homEquiv _ _
      ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app (alternatingCochains M) ≫
        DerivedCategory.Q.map (tensorCochains q s)) =
      derivedMap q (semilinearCochains q t) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  refine (@derivedExtensionScalarsAdjunction_homEquiv_Q_map.{u,u,0} _ _ _ _ q _ _ D.functor
    D.comparison D.isLeftDerived (alternatingCochains M) (alternatingCochains M')
    (tensorCochains q s)).trans ?_
  refine congrArg (fun k => DerivedCategory.Q.map k ≫ _) ?_
  apply alternatingCochains_hom_ext
  intro n x
  rw [semilinearCochains_cochain, ← h]
  exact tensorCochains_tmul q s n 1 x

/-- The semilinear cosimplicial map `x ↦ s (1 ⊗ x)` attached to a map `s` out of the tensor
product. -/
@[expose] def tensorRestriction (s : M ⋙ E ⟶ M') : M ⟶ M' ⋙ U q where
  app a := (ModuleCat.extendRestrictScalarsAdj q).homEquiv _ _ (s.app a)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun k => k.hom ((1 : S') ⊗ₜ[S,q] x)) (s.naturality θ))

/-- The value of the restricted map. -/
theorem tensorRestriction_apply (s : M ⋙ E ⟶ M') (a : SimplexCategory) (x : M.obj a) :
    (tensorRestriction q s).app a x = s.app a ((1 : S') ⊗ₜ[S,q] x) := rfl

end Tensor

section TensorFrobenius

variable {S S' : Type u} [CommRing S] [CommRing S'] {q : S →+* S'} {φ : S →+* S} {φ' : S' →+* S'}
  {M : CosimplicialObject (ModuleCat.{u} S)}
  {M' : CosimplicialObject (ModuleCat.{u} S')}

local notation "E" => ModuleCat.extendScalars q
local notation "ad" => ModuleCat.extendRestrictScalarsAdj q

/-- The `φ'`-semilinear extension of a `φ`-semilinear cosimplicial map to the ordinary tensor
products. It sends `b ⊗ x` to `φ'(b) ⊗ t(x)`. -/
@[expose] def tensorFrobenius (hq : φ'.comp q = q.comp φ)
    (t : M ⟶ M ⋙ U φ) : M ⋙ E ⟶ (M ⋙ E) ⋙ U φ' where
  app a := ((ad).homEquiv _ _).symm
    (t.app a ≫ (U φ).map ((ad).unit.app (M.obj a)) ≫ (restrictSwap hq).inv.app _)
  naturality _ _ θ := by
    apply (ad).homEquiv_naturality_right_square
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      congrArg (fun y => (1 : S') ⊗ₜ[S,q] y)
        (congrArg (fun k => k.hom x) (t.naturality θ)))

/-- The semilinear extension on the elements `1 ⊗ x`. -/
theorem tensorFrobenius_one (hq : φ'.comp q = q.comp φ)
    (t : M ⟶ M ⋙ U φ) (a : SimplexCategory) (x : M.obj a) :
    @Eq ((E).obj (M.obj a)) ((tensorFrobenius hq t).app a ((1 : S') ⊗ₜ[S,q] x))
      ((1 : S') ⊗ₜ[S,q] t.app a x) :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (((ad).homEquiv _ _).apply_symm_apply
    (t.app a ≫ (U φ).map ((ad).unit.app (M.obj a)) ≫ (restrictSwap hq).inv.app _))) x

/-- The semilinear extension on simple tensors. -/
theorem tensorFrobenius_tmul (hq : φ'.comp q = q.comp φ)
    (t : M ⟶ M ⋙ U φ) (a : SimplexCategory) (b : S') (x : M.obj a) :
    @Eq ((E).obj (M.obj a)) ((tensorFrobenius hq t).app a (b ⊗ₜ[S,q] x))
      (φ' b ⊗ₜ[S,q] t.app a x) := by
  let y (z : M.obj a) : (E).obj (M.obj a) := (1 : S') ⊗ₜ[S,q] z
  have hy (c : S') (z : M.obj a) : c • y z = c ⊗ₜ[S,q] z :=
    congrArg (fun c : S' => c ⊗ₜ[S,q] z) (mul_one c)
  have h := (hy b x).symm
  have h' := hy (φ' b) (t.app a x)
  refine (congrArg ((tensorFrobenius hq t).app a) h).trans ?_
  refine (map_smul ((tensorFrobenius hq t).app a).hom b _).trans ?_
  exact (congrArg (fun y : (E).obj (M.obj a) => φ' b • y) (tensorFrobenius_one hq t a x)).trans h'

/-- A map out of the tensor products which is compatible with the semilinear maps on the elements
`1 ⊗ x` is compatible with them on all elements. -/
theorem tensorFrobenius_square (hq : φ'.comp q = q.comp φ)
    (t : M ⟶ M ⋙ U φ) (s : M ⋙ E ⟶ M') (f : M' ⟶ M' ⋙ U φ')
    (h : ∀ (a : SimplexCategory) (x : M.obj a),
      s.app a ((1 : S') ⊗ₜ[S,q] t.app a x) = f.app a (s.app a ((1 : S') ⊗ₜ[S,q] x))) :
    tensorFrobenius hq t ≫ Functor.whiskerRight s (U φ') = s ≫ f := by
  apply NatTrans.ext
  funext a
  apply ((ad).homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (congrArg (s.app a) (tensorFrobenius_one hq t a x)).trans (h a x)

/-- Under the hypothesis of `tensorFrobenius_square` the map out of the derived scalar extension is
compatible with the derived semilinear maps. -/
theorem scalarFrobenius_tensorCochains (hq : φ'.comp q = q.comp φ)
    (t : M ⟶ M ⋙ U φ) (s : M ⋙ E ⟶ M') (f : M' ⟶ M' ⋙ U φ')
    (h : ∀ (a : SimplexCategory) (x : M.obj a),
      s.app a ((1 : S') ⊗ₜ[S,q] t.app a x) = f.app a (s.app a ((1 : S') ⊗ₜ[S,q] x))) :
    let c := (totalDerivedExtensionScalars.{u,u,0} q).comparison.app (alternatingCochains M) ≫
      DerivedCategory.Q.map (tensorCochains q s)
    scalarFrobenius hq (derivedMap φ (semilinearCochains φ t)) ≫
        (U φ').mapDerivedCategory.map c =
      c ≫ derivedMap φ' (semilinearCochains φ' f) := by
  intro c
  apply scalarFrobenius_square
  have hc : (scalarAdjunction q).homEquiv _ _ c =
      derivedMap q (semilinearCochains q (tensorRestriction q s)) :=
    homEquiv_comparison_tensorCochains q s _ fun _ _ => rfl
  rw [hc]
  exact derivedMap_square hq _ _ _ _
    (semilinearCochains_square hq t (tensorRestriction q s) f h)

end TensorFrobenius

end Masullo.ADIV.PrimeComparison.SemilinearBaseChange
