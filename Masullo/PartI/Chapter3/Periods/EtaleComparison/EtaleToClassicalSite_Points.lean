module

public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.IsLocalHomeomorph
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Points_Imports

/-!
# Étale maps on the classical space of complex points

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Openness follows from the
implicit function theorem on relative standard smooth presentations.
For an étale map the diagonal is an open immersion. Thus near any point
the two projections of the fibre product agree, giving local injectivity.

The private polynomial and openness arguments adapt Tau Ceti's
`Algebra/MvPolynomial/Sum`, `PointTopology/Smooth/Basic` and
`PointTopology/Scheme/Smooth`. The limit argument adapts
`PointTopology/Scheme/Functor` to the project's point functor.
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite

open Topology
open scoped TauCeti.PointTopology

section Implicit
universe u v

open MvPolynomial TauCeti

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]

/-- Evaluating the two variable families separately agrees with joint evaluation. -/
private theorem eval₂_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S)
    (p : MvPolynomial (σ ⊕ τ) R) :
    eval₂ (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂ f (Sum.elim x y) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

/-- Evaluating a polynomial after substituting an algebra map into its coefficient variables
agrees with evaluating all variables at once. -/
private theorem aevalTower_map_sumAlgEquiv {A : Type*} [CommSemiring A] [Algebra R A] [Algebra R S]
    (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial τ R →ₐ[R] A)
    (y : A →ₐ[R] S) (x : σ → S) :
    aevalTower y x (map q (sumAlgEquiv R σ τ p)) =
      aeval (Sum.elim x (fun i ↦ y (q (X i)))) p := by
  have h : (y : A →+* S).comp (q : MvPolynomial τ R →+* A) =
      eval₂Hom (algebraMap R S) (fun i ↦ y (q (X i))) :=
    congrArg AlgHom.toRingHom (aeval_unique (y.comp q))
  calc
    _ = eval₂ (y : A →+* S) x (map q (sumAlgEquiv R σ τ p)) := (rfl)
    _ = eval₂ (eval₂Hom (algebraMap R S) (fun i ↦ y (q (X i)))) x
        (sumAlgEquiv R σ τ p) := by rw [eval₂_map, h]
    _ = _ := eval₂_sumAlgEquiv _ _ _ _


/-- A finite family of polynomials over a commutative algebra uses only finitely many
coefficients. It therefore lifts to polynomials over the base semiring after adjoining a finite
family of coefficient variables, separated by `MvPolynomial.sumAlgEquiv`. -/
private theorem exists_finite_coefficient_lift {k R : Type*} {ι : Type u} {σ : Type v}
    [CommSemiring k] [CommSemiring R] [Algebra k R] [Finite σ]
    (r : σ → MvPolynomial ι R) :
    ∃ (τ : Type (max u v)) (_ : Fintype τ) (q : MvPolynomial τ k →ₐ[k] R)
      (p : σ → MvPolynomial (ι ⊕ τ) k),
      ∀ j, map q (sumAlgEquiv k ι τ (p j)) = r j := by
  classical
  let := Fintype.ofFinite σ
  let τ := Σ j, (r j).support
  let q : MvPolynomial τ k →ₐ[k] R := aeval fun i ↦ (r i.1).coeff i.2
  have h (j : σ) : r j ∈ Set.range (MvPolynomial.map (q : MvPolynomial τ k →+* R)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨X ⟨j, ⟨d, hd⟩⟩, aeval_X _ _⟩
  choose p hp using h
  exact ⟨τ, inferInstance, q, fun j ↦ (sumAlgEquiv k ι τ).symm (p j),
    fun j ↦ by simpa only [AlgEquiv.apply_symm_apply] using hp j⟩


end Implicit

section Relative
open MvPolynomial TauCeti

universe u v

variable {k K R S τ : Type*} {ι : Type u} {σ : Type v} [CommRing k] [NontriviallyNormedField K]
  [CommRing R] [CommRing S] [Algebra k K] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]

variable [Finite σ] (P : Algebra.SubmersivePresentation R S ι σ)

omit [Algebra k S] [IsScalarTower k R S] in
/-- Joint evaluation of a lifted relation agrees with the original tower evaluation. -/
private theorem eval_liftedRelation
    (q : MvPolynomial τ k →ₐ[k] R) (p : σ → MvPolynomial (ι ⊕ τ) k)
    (hp : ∀ j, map q (sumAlgEquiv k ι τ (p j)) = P.relation j)
    (y : R →ₐ[k] K) (v : ι → K) (j : σ) :
    eval (Sum.elim v (fun i ↦ y (q (X i)))) (map (algebraMap k K) (p j)) =
      aevalTower y v (P.relation j) := by
  rw [← hp j, aevalTower_map_sumAlgEquiv, ← eval₂_eq_eval_map, ← aeval_def]

/-- The relative Jacobian minor is preserved by lifting the coefficient polynomials. -/
private theorem isUnit_det_liftedRelations [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial τ k →ₐ[k] R) (p : σ → MvPolynomial (ι ⊕ τ) k)
    (hp : ∀ j, MvPolynomial.map q (sumAlgEquiv k ι τ (p j)) = P.relation j)
    (x : S →ₐ[k] K) :
    IsUnit (((jacobiMatrixAt (fun j ↦ map (algebraMap k K) (p j)) (Sum.elim (fun i ↦ x (P.val i))
      (fun i ↦ (x.comp (IsScalarTower.toAlgHom k R S)) (q (X i))))).submatrix
        _root_.id (Sum.inl ∘ P.map)).det) := by
  let y := x.comp (IsScalarTower.toAlgHom k R S)
  let v := fun i ↦ x (P.val i)
  have h := P.isUnit_det_jacobiMatrix_solution (k := k)
    ⟨(y, v), fun j ↦ by
      rw [P.aevalTower_comp_toAlgHom_val, P.aeval_val_relation, map_zero]⟩
  convert h using 1
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [jacobiMatrixAt_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Function.comp_apply, id_eq, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rw [pderiv_map, ← eval₂_eq_eval_map, ← aeval_def]
  rw [← aevalTower_map_sumAlgEquiv _ q y v, ← pderiv_sumAlgEquiv, ← pderiv_map, hp]

/-- Send a point to the zero set of the finitely parameterized relations. -/
private noncomputable def liftedPoint (q : MvPolynomial τ k →ₐ[k] R)
    (p : σ → MvPolynomial (ι ⊕ τ) k)
    (hp : ∀ j, map q (sumAlgEquiv k ι τ (p j)) = P.relation j) (x : S →ₐ[k] K) :
    {v : (ι ⊕ τ) → K | (fun j ↦ eval v (map (algebraMap k K) (p j))) = 0} :=
  ⟨Sum.elim (fun i ↦ x (P.val i))
    (fun i ↦ (x.comp (IsScalarTower.toAlgHom k R S)) (q (X i))), by
    ext j
    rw [Pi.zero_apply, eval_liftedRelation P q p hp,
      P.aevalTower_comp_toAlgHom_val, P.aeval_val_relation, map_zero]⟩

/-- Recover a presentation point while retaining the prescribed full coefficient point. -/
private theorem exists_point_of_lifted_solution (q : MvPolynomial τ k →ₐ[k] R)
    (p : σ → MvPolynomial (ι ⊕ τ) k)
    (hp : ∀ j, map q (sumAlgEquiv k ι τ (p j)) = P.relation j)
    (y : R →ₐ[k] K) (v : (ι ⊕ τ) → K)
    (hv : ∀ j, eval v (map (algebraMap k K) (p j)) = 0)
    (hbase : ∀ i, v (.inr i) = y (q (X i)))
    (U : Set ((R →ₐ[k] K) × (ι → K))) (hU : (y, v ∘ Sum.inl) ∈ U) :
    ∃ x : S →ₐ[k] K, (P.toPresentation.pointsHomeomorph x).val ∈ U ∧
      x.comp (IsScalarTower.toAlgHom k R S) = y := by
  have hcoord : Sum.elim (v ∘ Sum.inl) (fun i ↦ y (q (X i))) = v := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (hbase i).symm
  let sol : {z : (R →ₐ[k] K) × (ι → K) //
      ∀ j, aevalTower z.1 z.2 (P.relation j) = 0} :=
    ⟨(y, v ∘ Sum.inl), fun j ↦ by rw [← eval_liftedRelation P q p hp, hcoord, hv]⟩
  refine ⟨P.toPresentation.pointsHomeomorph.symm sol, ?_,
    P.toPresentation.pointsHomeomorph_symm_comp sol⟩
  simpa only [P.toPresentation.pointsHomeomorph.apply_symm_apply] using hU

variable [CompleteSpace K] [Finite ι]

include P in
/-- Restriction along a submersive presentation is open on points valued in a complete
nontrivially normed field, over an arbitrary commutative base ring. -/
private theorem isOpenMap_comap :
    IsOpenMap (fun x : S →ₐ[k] K ↦ x.comp (IsScalarTower.toAlgHom k R S)) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  obtain ⟨τ, _, q, p, hp⟩ := exists_finite_coefficient_lift (k := k) P.relation
  let pK (j : σ) := map (algebraMap k K) (p j)
  let lifted := liftedPoint (K := K) P q p hp
  let H := P.toPresentation.pointsHomeomorph (k := k) (E := K)
  intro s hs
  obtain ⟨U, hU, hUs⟩ := (IsEmbedding.subtypeVal.comp H.isEmbedding).isInducing.isOpen_iff.mp hs
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  let m : σ → ι ⊕ τ := Sum.inl ∘ P.map
  obtain ⟨e, he, heval⟩ := exists_openPartialHomeomorph_zeroSet pK
    (lifted x) (isUnit_det_liftedRelations P q p hp x)
  let w (y' : R →ₐ[k] K) (i : ↥(Set.range m)ᶜ) :=
    Sum.elim (fun i ↦ x (P.val i)) (fun j ↦ y' (q (X j))) i.val
  have hw : Continuous w := continuous_pi fun ⟨i, _⟩ ↦ by
    cases i with
    | inl i => exact continuous_const
    | inr i => exact PointTopology.continuous_eval _
  let t (y' : R →ₐ[k] K) := (y', (e.symm (w y')).val ∘ Sum.inl)
  have ht : ContinuousOn t (w ⁻¹' e.target) := continuousOn_id.prodMk <|
    continuousOn_pi.mpr fun i ↦
      ((continuous_apply (Sum.inl i)).comp continuous_subtypeVal).comp_continuousOn
        (e.symm.continuousOn.comp hw.continuousOn (fun _ h ↦ h))
  have hwx : w (x.comp (IsScalarTower.toAlgHom k R S)) = e (lifted x) :=
    (funext (heval (lifted x))).symm
  have hex : e.symm (w (x.comp (IsScalarTower.toAlgHom k R S))) = lifted x := by
    rw [hwx, e.left_inv he]
  refine ⟨w ⁻¹' e.target ∩ t ⁻¹' U, ?_,
    ht.isOpen_inter_preimage (e.open_target.preimage hw) hU, ?_⟩
  · rintro y' ⟨hy', hyt⟩
    let z := e.symm (w y')
    have hzright (i : τ) : z.val (.inr i) = y' (q (X i)) := by
      let a : ↥(Set.range m)ᶜ := ⟨.inr i, by simp [m, Set.mem_range]⟩
      exact (heval z a).symm.trans (congrFun (e.right_inv hy') a)
    obtain ⟨b, hb, hby⟩ := exists_point_of_lifted_solution P q p hp y' z.val
      (fun j ↦ congrFun z.property j) hzright U hyt
    exact ⟨b, by rwa [← hUs], hby⟩
  · constructor
    · simp only [Set.mem_preimage]
      rw [hwx]
      exact e.map_source he
    · have hmem : (H x).val ∈ U := by rwa [← hUs] at hx
      simp only [Set.mem_preimage, t]
      rw [hex]
      simpa only [H, Algebra.Presentation.pointsHomeomorph_apply_coe, lifted, liftedPoint,
        Function.comp_def, Sum.elim_inl] using hmem

end Relative

open AlgebraicGeometry CategoryTheory Limits Masullo.ADI.Scholze
open TauCeti.SchemePointTopology
open scoped TauCeti.SchemePointTopology

section Charts

universe u
variable {k K : Type u} [CommRing k] [NontriviallyNormedField K] [CompleteSpace K]
  [Algebra k K]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- A smooth morphism over a commutative ring is open on points valued in a complete
nontrivially normed field algebra, with the chart topology. -/
private theorem isOpenMap_map_of_smooth (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [Smooth g] : IsOpenMap (map (R := K) g hg) := by
  refine IsOpenMap.of_nhds_le fun x ↦ ?_
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    Smooth.exists_isStandardSmooth g (x.val (IsLocalRing.closedPoint K))
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let q : R →+* S := (g.appLE U V hVU).hom
  let a : k →+* R := (Spec.preimage (hU.fromSpec ≫ fY)).hom
  let : Algebra k R := a.toAlgebra
  let : Algebra R S := q.toAlgebra
  let : Algebra k S := (q.comp a).toAlgebra
  let : IsScalarTower k R S := .of_algebraMap_eq' rfl
  let φ := IsScalarTower.toAlgHom k R S
  let A := CommAlgCat.of k R
  let B := CommAlgCat.of k S
  have ha : algebraMap k R = a := RingHom.algebraMap_toAlgebra a
  have hq : algebraMap R S = q := RingHom.algebraMap_toAlgebra q
  have hφq : φ.toRingHom = q := (IsScalarTower.coe_toAlgHom k R S).trans hq
  have hA : hU.fromSpec ≫ fY = Spec.algebraMap k A := by
    unfold Spec.algebraMap
    rw [ha]
    exact (Spec.map_preimage _).symm
  have hcomm :
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec = hV.fromSpec ≫ g := by
    simpa only [hφq, q, CommRingCat.ofHom_hom] using
      IsAffineOpen.SpecMap_appLE_fromSpec g hU hV hVU
  have hB : hV.fromSpec ≫ fX = Spec.algebraMap k B := by
    rw [← hg, ← Category.assoc, ← hcomm, Category.assoc, hA]
    exact (Spec.homEquivAlgHom.symm φ).property
  have hφ : IsOpenMap (fun z : S →ₐ[k] K ↦ z.comp φ) := by
    have : Algebra.IsStandardSmooth R S := RingHom.isStandardSmooth_algebraMap.mp
      (by rwa [hq])
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R S›.out
    exact isOpenMap_comap P
  obtain ⟨z, rfl⟩ : x ∈ Set.range (chartPoint fX B hV.fromSpec hB) := by
    apply (mem_range_chartPoint_iff_closedPoint fX B hV.fromSpec hB x).2
    simpa only [IsAffineOpen.opensRange_fromSpec] using hxV
  have hmap (z' : S →ₐ[k] K) :
      map g hg (chartPoint fX B hV.fromSpec hB z') =
        chartPoint fY A hU.fromSpec hA (z'.comp φ) := by
    simpa only [map_chartPoint, hcomm] using
      chartPoint_spec_map_comp (A := B) (C := A) fY hU.fromSpec hA φ
        (by rw [hcomm, Category.assoc, hg, hB]) z'
  have hw := (isOpenEmbedding_chartPoint (R := K) fY A hU.fromSpec hA).isOpenMap.comp hφ
  rw [← (isOpenEmbedding_chartPoint (R := K) fX B hV.fromSpec hB).map_nhds_eq z,
    Filter.map_map]
  have heq : map (R := K) g hg ∘ chartPoint fX B hV.fromSpec hB =
      chartPoint fY A hU.fromSpec hA ∘ (fun z' : S →ₐ[k] K ↦ z'.comp φ) := funext hmap
  rw [heq, hmap]
  exact hw.nhds_le z

end Charts

section Diagonal

private theorem local_of_open_diagonal {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hc : Continuous f) (ho : IsOpenMap f)
    (hd : IsOpen {z : {p : A × A // f p.1 = f p.2} | z.val.1 = z.val.2}) :
    IsLocalHomeomorph f := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x ↦ ?_
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp hd
  have hx : (x, x) ∈ W := by
    change (⟨(x,x), rfl⟩ : {p : A × A // f p.1 = f p.2}) ∈ Subtype.val ⁻¹' W
    rw [he]
    exact rfl
  obtain ⟨U,V,hu,hv,hxU,hxV,hsub⟩ := isOpen_prod_iff.mp hW x x hx
  refine ⟨U ∩ V, (hu.inter hv).mem_nhds ⟨hxU,hxV⟩,
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtypeVal) ?_ (ho.domRestrict (hu.inter hv))⟩
  intro a b hab
  have h : (⟨(a.val,b.val), hab⟩ : {p : A × A // f p.1 = f p.2}) ∈ Subtype.val ⁻¹' W :=
    hsub ⟨a.property.1, b.property.2⟩
  rw [he] at h
  exact Subtype.ext h

private theorem etale_local {X Y : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {t : Y ⟶ Spec (.of ℂ)}
    (g : X ⟶ Y) (hg : g ≫ t = s) [Etale g] :
    IsLocalHomeomorph (map (R := ℂ) g hg) := by
  refine local_of_open_diagonal _ (continuous_map _ _) (isOpenMap_map_of_smooth _ _) ?_
  let d := pullback.diagonal g
  let r := pullback.fst g g ≫ s
  have hd : d ≫ r = s := by rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  let e := pointsHomeomorphOfIsPullback (R := ℂ) (IsPullback.of_hasPullback g g)
    (fP := r) rfl hg hg
  have hopen := e.isOpenMap _ (isOpenEmbedding_of_isOpenImmersion (R := ℂ) d hd).isOpen_range
  convert hopen using 1
  ext z
  have hdiag (a : Points (R := ℂ) s) : (e (map d hd a)).val = (a,a) := by
    rw [coe_pointsHomeomorphOfIsPullback, pointsEquivOfIsPullback_apply_coe]
    apply Prod.ext <;> apply Subtype.ext <;> simp only [d, map_val, Category.assoc,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]
  constructor
  · intro hz
    exact ⟨_, Set.mem_range_self (f := map d hd) z.val.1,
      Subtype.ext ((hdiag z.val.1).trans (Prod.ext rfl hz))⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    change (e (map d hd a)).val.1 = (e (map d hd a)).val.2
    rw [hdiag]

end Diagonal

section Topology

local notation "pt" => Spec (CommRingCat.of ℂ)

private theorem base_id : Spec.algebraMap ℂ ℂ = 𝟙 pt := by
  apply Spec.map_eq_id.mpr
  ext z
  rfl

variable {Z : Scheme.{0}} (s : Z ⟶ pt)

/-- Compare the two final topologies by evaluating on affine open charts. -/
private def pointChartHomeo : complexPointSpace s ≃ₜ Points (R := ℂ) s where
  toFun x := ⟨x.val, x.property.trans base_id.symm⟩
  invFun y := ⟨y.val, y.property.trans base_id⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_iSup_dom.mpr fun A ↦ continuous_iSup_dom.mpr fun α ↦
      continuous_iSup_dom.mpr fun j ↦ continuous_iSup_dom.mpr fun hj ↦
      continuous_iSup_dom.mpr fun ho ↦ continuous_coinduced_dom.mpr ?_
    let : Algebra ℂ A := α.hom.toAlgebra
    let B := CommAlgCat.of ℂ A
    let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
    let b : ComplexPointSet (Spec.map α) → (B →ₐ[ℂ] ℂ) :=
      fun p ↦ Spec.homEquivAlgHom ⟨p.val, p.property.trans base_id.symm⟩
    have hb : Continuous b := by
      apply TauCeti.PointTopology.isEmbedding_coeFn.isInducing.continuous_iff.mpr
      exact (continuous_induced_dom (f := affineComplexEval α)).congr fun _ ↦ rfl
    refine ((continuous_chartPoint s B j hj).comp hb).congr fun p ↦ ?_
    apply Subtype.ext
    rw [Function.comp_apply, chartPoint_val]
    exact congrArg (· ≫ j) (Spec.map_preimage p.val)
  continuous_invFun := by
    refine (TauCeti.SchemePointTopology.continuous_iff s _).mpr fun A j hj ho ↦ ?_
    let α := CommRingCat.ofHom (algebraMap ℂ A)
    let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
    let c : ComplexPointSet (Spec.map α) → complexPointSpace s :=
      fun p ↦ ⟨p.val ≫ j, by rw [Category.assoc, hj, p.property]⟩
    have hc : Continuous c := continuous_iff_coinduced_le.mpr
      (le_iSup_of_le (.of A) (le_iSup_of_le α (le_iSup_of_le j
        (le_iSup_of_le hj (le_iSup_of_le ho le_rfl)))))
    let b : (A →ₐ[ℂ] ℂ) → ComplexPointSet (Spec.map α) :=
      fun x ↦ ⟨Spec.map (CommRingCat.ofHom x.toRingHom),
        (Spec.map_algHom_comp_map_algebraMap x).trans base_id⟩
    have hb : Continuous b := by
      apply continuous_induced_rng.mpr
      refine TauCeti.PointTopology.isEmbedding_coeFn.continuous.congr fun x ↦ ?_
      funext a
      change x a = (Spec.preimage (Spec.map (CommRingCat.ofHom x.toRingHom))).hom a
      rw [Spec.preimage_map]
      rfl
    exact (hc.comp hb).congr fun x ↦ Subtype.ext (chartPoint_val s A j hj x).symm

private theorem chart_val (x : complexPointSpace s) : (pointChartHomeo s x).val = x.val := rfl

private theorem inv_val (x : Points (R := ℂ) s) : ((pointChartHomeo s).symm x).val = x.val := rfl

end Topology

local notation "pt" => Spec (CommRingCat.of ℂ)

section Limits

variable {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}

/-- Postcomposition on the actual complex point space of the Betti realization. -/
public def pointMap (g : X ⟶ Y) (hg : g ≫ t = s) :
    complexPointSpace s ⟶ complexPointSpace t :=
  letI := complexPointTopology s
  letI := complexPointTopology t
  @TopCat.ofHom _ _ (complexPointTopology s) (complexPointTopology t) ⟨fun x ↦ ⟨x.val ≫ g, by rw [Category.assoc, hg, x.property]⟩, by
    refine ((pointChartHomeo t).symm.continuous.comp
      ((continuous_map g hg).comp (pointChartHomeo s).continuous)).congr fun x ↦ ?_
    apply Subtype.ext
    rw [Function.comp_apply, inv_val, Function.comp_apply, map_val, chart_val]⟩

public theorem pointMap_apply (g : X ⟶ Y) (hg : g ≫ t = s) (x : complexPointSpace s) :
    (pointMap g hg x).val = x.val ≫ g := by rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every étale morphism of complex
schemes induces a local homeomorphism in the classical topology. -/
public theorem isLocalHomeomorph_pointMap (g : X ⟶ Y) (hg : g ≫ t = s) [Etale g] :
    IsLocalHomeomorph (pointMap g hg) := by
  have he : ⇑(pointMap g hg) =
      (pointChartHomeo t).symm ∘ map g hg ∘ pointChartHomeo s := by
    funext x
    apply Subtype.ext
    rw [pointMap_apply, Function.comp_apply, inv_val, Function.comp_apply, map_val, chart_val]
  rw [he]
  exact (pointChartHomeo t).symm.isLocalHomeomorph.comp
    ((etale_local g hg).comp (pointChartHomeo s).isLocalHomeomorph)

/-- Lifting a closed point in the image uses the Nullstellensatz on the fibre. -/
public theorem pointMap_lift (g : X ⟶ Y) (hg : g ≫ t = s) [LocallyOfFiniteType g]
    (y : complexPointSpace t) (hy : y.val (IsLocalRing.closedPoint ℂ) ∈ Set.range g) :
    ∃ x, pointMap g hg x = y := by
  obtain ⟨a, ha⟩ := (g.exists_comp_eq_iff_mem_range y.val).mpr hy
  exact ⟨⟨a, by rw [← hg, ← Category.assoc, ha, y.property]⟩, Subtype.ext ((pointMap_apply _ _ _).trans ha)⟩

/-- Nonempty locally finite-type complex schemes have classical points. -/
public theorem nonempty_complexPointSpace (s : X ⟶ pt) [LocallyOfFiniteType s] [Nonempty X] :
    Nonempty (complexPointSpace s) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := (s.exists_comp_eq_iff_mem_range (𝟙 pt)).mpr
    ⟨x, Subsingleton.elim (α := pt) _ _⟩
  exact ⟨⟨a, ha⟩⟩

/-- The classical point functor on schemes over the complex field. -/
@[expose] public def points : Over pt ⥤ TopCat.{0} where
  obj X := complexPointSpace X.hom
  map g := pointMap g.left (Over.w g)
  map_id X := TopCat.ext fun x ↦ Subtype.ext ((pointMap_apply _ _ x).trans (Category.comp_id _))
  map_comp g h := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    rw [ConcreteCategory.comp_apply, pointMap_apply, pointMap_apply, pointMap_apply,
      Over.comp_left, Category.assoc]

/-- The classical base space is a singleton. -/
public def baseHomeomorph : complexPointSpace (𝟙 pt) ≃ₜ PUnit :=
  (pointChartHomeo _).trans (Homeomorph.homeomorphOfUnique _ _)

private instance pointTerminal : PreservesLimit (Functor.empty.{0} (Over pt)) points :=
  preservesLimit_of_preserves_limit_cone Over.mkIdTerminal
    ((isLimitMapConeEmptyConeEquiv _ _).symm
      (TopCat.isTerminalPUnit.ofIso (TopCat.isoOfHomeo baseHomeomorph).symm))

private instance pointEmpty : PreservesLimitsOfShape (Discrete.{0} PEmpty) points :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

private def chartFunctor : Over pt ⥤ TopCat.{0} where
  obj X := TopCat.of (Points (R := ℂ) X.hom)
  map g := TopCat.ofHom ⟨map g.left (Over.w g), continuous_map g.left (Over.w g)⟩
  map_id _ := TopCat.ext fun x ↦ map_id x
  map_comp g h := TopCat.ext fun x ↦ (map_map g.left h.left (Over.w g) (Over.w h) x).symm

private def chartIso : points ≅ chartFunctor :=
  NatIso.ofComponents (fun X ↦ TopCat.isoOfHomeo (pointChartHomeo X.hom)) (by
    intro X Y f
    apply TopCat.ext
    intro x
    exact Subtype.ext ((pointMap_apply f.left (Over.w f) x).trans
      (map_val f.left (Over.w f) (pointChartHomeo X.hom x)).symm))

private theorem chartPullback {P X Y Z : Over pt} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z} (h : IsPullback p₁ p₂ g₁ g₂) :
    IsPullback (chartFunctor.map p₁) (chartFunctor.map p₂)
      (chartFunctor.map g₁) (chartFunctor.map g₂) := by
  have hS : IsPullback p₁.left p₂.left g₁.left g₂.left := h.map (Over.forget _)
  let e := pointsHomeomorphOfIsPullback (R := ℂ) hS (Over.w p₁) (Over.w g₁) (Over.w g₂)
  let hlim := TopCat.pullbackConeIsLimit (chartFunctor.map g₁) (chartFunctor.map g₂)
  let c := (h.toCommSq.map chartFunctor).cone
  have he : ∀ x, (hlim.lift c x).val = (e x).val := fun x ↦ by
    rw [coe_pointsHomeomorphOfIsPullback]
    exact (pointsEquivOfIsPullback_apply_coe hS (Over.w p₁) (Over.w g₁) (Over.w g₂) x).symm
  have : IsIso (hlim.lift c) := by
    rw [TopCat.isIso_iff_isHomeomorph]
    exact (funext fun x ↦ Subtype.ext (he x) : ⇑(hlim.lift c) = ⇑e) ▸ e.isHomeomorph
  exact .of_isLimit' (h.toCommSq.map _) (IsLimit.ofPointIso hlim)

private instance chartCospan {X Y Z : Over pt} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) chartFunctor :=
  (IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.mpr
    (chartPullback (IsPullback.of_hasPullback f g))

private instance chartPullbacks : PreservesLimitsOfShape WalkingCospan chartFunctor :=
  ⟨fun {K} ↦ preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm⟩

/-- Fibre products are taken with their subspace topology, even without separatedness. -/
public instance pointsFiniteLimits : PreservesFiniteLimits points := by
  have : PreservesLimitsOfShape WalkingCospan points :=
    preservesLimitsOfShape_of_natIso chartIso.symm
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks points

end Limits

end Masullo.Complete.EtaleToClassicalSite
