module

public import Masullo.PartI.Chapter2.Crystals.Series
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Finite-precision projection onto a single Newton term of a local Taylor series
(Complete Lemma I.2.2.2.2, p. 59). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
  Masullo.ADII.Site Masullo.Complete.Globalisation
open scoped Simplicial TensorProduct

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {U : ToricPresentation n T} {V : ToricPresentation m T'}

private theorem presentationMap_ext {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem fractional_coeff (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[n]) :
    ToricPresentation.fractionalMap g (algebraMap P[n] (U.toAmbient.Bf U.J) x) =
      algebraMap P[m] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  rw [fractionalMap_eq_tensorMap, g.tensorMap_algebraMap]
end


section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R)

private theorem labels_deg {a a' : SimplexCategory} (r : ℕ+) (θ : a ⟶ a')
    (b : Fin (a.len + 1)) (i : Fin ℓ.generators.val.card) :
    Index.Hom.labels (Index.degMap R (⟨ℓ, r⟩ : Chart R) θ) (finProdFinEquiv (b, i)) =
      finProdFinEquiv (θ.toOrderHom b, i) := by
  let V := ℓ.generators
  have he : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val,
      (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm i).2⟩ : V.val) = V.val.equivFin.symm i := by
    apply Subtype.ext
    change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  simp only [Index.Hom.labels, Equiv.symm_apply_apply]
  exact congrArg finProdFinEquiv (Prod.ext rfl
    ((congrArg V.val.equivFin he).trans (V.val.equivFin.apply_symm_apply i)))

private theorem init_res (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
      (Index.res (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R) b) =
    Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (initMap (labelPresentation ℓ) 0 b) := by
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  have hl : Index.Hom.labels f = initLabels (e := ℓ.generators.val.card) 0 := by
    funext i
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    have he : (b : Fin 1) = 0 := (show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0) b
    subst b
    exact (labels_deg ℓ r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) 0 j).trans
      (by simp only [initLabels, Equiv.symm_apply_apply]; rfl)
  have he : g = (exists_initMap (labelPresentation ℓ) 0).choose :=
    presentationMap_ext (hg.trans ((congrArg (fun l => (MvPolynomial.rename l (R := S)).toRingHom)
      hl).trans (exists_initMap (labelPresentation ℓ) 0).choose_spec.symm))
  subst g
  exact h b

end

section
open scoped Pointwise
variable {e : ℕ} {A : Type} [CommRing A] [Algebra S A] (U : ToricPresentation e A)

private def newtonBasis : (Exps e →₀ BV U 0) ≃+ BV U 1 :=
  let f : (Exps e →₀ BV U 0) →+ BV U 1 :=
    { toFun z := z.sum fun ν x => initMap U 0 x * newtonB U ν
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
        (fun _ _ _ => by rw [map_add, add_mul]) }
  AddEquiv.ofBijective f (newton_basis_last U 0 0)

private theorem newtonBasis_mul (a : BV U 0) (f : Exps e →₀ BV U 0) :
    newtonBasis U (a • f) = initMap U 0 a * newtonBasis U f := by
  change (a • f).sum (fun ν x => initMap U 0 x * newtonB U ν) =
    initMap U 0 a * f.sum (fun ν x => initMap U 0 x * newtonB U ν)
  rw [Finsupp.sum_smul_index (fun _ => by rw [map_zero, zero_mul])]
  simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]

private def projectTerm (ν : Exps e) : BV U 1 →+ BV U 1 :=
  (newtonBasis U).toAddMonoidHom.comp
    ((Finsupp.singleAddHom ν).comp ((Finsupp.applyAddHom ν).comp (newtonBasis U).symm.toAddMonoidHom))

private theorem projectTerm_linear (ν : Exps e) (a : BV U 0) (b : BV U 1) :
    projectTerm U ν (initMap U 0 a * b) = initMap U 0 a * projectTerm U ν b := by
  obtain ⟨f, rfl⟩ := (newtonBasis U).surjective b
  rw [← newtonBasis_mul]
  change newtonBasis U (Finsupp.single ν ((newtonBasis U).symm (newtonBasis U (a • f)) ν)) =
    initMap U 0 a * newtonBasis U (Finsupp.single ν ((newtonBasis U).symm (newtonBasis U f) ν))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, Finsupp.smul_apply, ← newtonBasis_mul,
    Finsupp.smul_single]

private theorem projectTerm_F (ν : Exps e) (r : ℕ) {b : BV U 1}
    (hb : b ∈ (U.blocks 1).fractional.F r) :
    projectTerm U ν b ∈ (U.blocks 1).fractional.F r := by
  let f := (newtonBasis U).symm b
  have h : newtonBasis U f ∈ (U.blocks 1).fractional.F r := ((newtonBasis U).apply_symm_apply b).symm ▸ hb
  have hf := (newton_filtration_last U 0 0 r f).mp h
  apply (newton_filtration_last U 0 0 r (Finsupp.single ν (f ν))).mpr
  intro μ
  by_cases hμ : μ = ν
  · subst μ
    rw [Finsupp.single_eq_same]
    exact hf ν
  · rw [Finsupp.single_eq_of_ne hμ]
    exact Ideal.zero_mem _

private theorem initMap_scalar (p : S) : initMap U 0 (scalarB U 0 p) = scalarB U 1 p := by
  let g := (exists_initMap U 0).choose
  exact (fractional_coeff g (algebraMap S P[(0 + 1) * e] p)).trans
    (congrArg (algebraMap P[(1 + 1) * e] (BV U 1)) (g.over p))

private theorem projectTerm_G (ν : Exps e) (r : ℕ+) {b : BV U 1}
    (hb : b ∈ (U.blocks 1).fractional.G r.val) :
    projectTerm U ν b ∈ (U.blocks 1).fractional.G r.val := by
  let G : Ideal (BV U 1) := (U.blocks 1).fractional.G r.val
  let F : Ideal (BV U 1) := (U.blocks 1).fractional.F r.val
  have hG : G = scalarB U 1 (dScalar r.val) • F := by
    dsimp only [G, F]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
    rw [hn]
    rfl
  have hb' : b ∈ G := hb
  change projectTerm U ν b ∈ G
  rw [hG, Submodule.mem_smul_pointwise_iff_exists] at hb' ⊢
  obtain ⟨x, hx, rfl⟩ := hb'
  refine ⟨projectTerm U ν x, projectTerm_F U ν r.val hx, ?_⟩
  change scalarB U 1 (dScalar r.val) * projectTerm U ν x =
    projectTerm U ν (scalarB U 1 (dScalar r.val) * x)
  rw [← initMap_scalar U (dScalar r.val), projectTerm_linear]

open scoped Classical in
private theorem projectTerm_on_newton (ν μ : Exps e) :
    projectTerm U ν (newtonB U μ) = if μ = ν then newtonB U μ else 0 := by
  classical
  have he : newtonBasis U (Finsupp.single μ 1) = newtonB U μ := by
    change (Finsupp.single μ (1 : BV U 0)).sum (fun ν x => initMap U 0 x * newtonB U ν) = _
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul]), map_one, one_mul]
  rw [← he]
  change newtonBasis U (Finsupp.single ν ((newtonBasis U).symm (newtonBasis U (Finsupp.single μ 1)) ν)) =
    if μ = ν then newtonBasis U (Finsupp.single μ 1) else 0
  rw [AddEquiv.symm_apply_apply]
  by_cases h : μ = ν
  · subst μ
    rw [Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_zero, map_zero, ite_eq_right h]

end

section
open Masullo.PartII.Chapter2
variable {A₀ B₀ A B : Type} [CommRing A₀] [CommRing B₀] [CommRing A] [CommRing B]

private theorem quotientTensorProjection (i : A₀ →+* B₀) (p : A →+* B)
    (qa : A₀ →+* A) (qb : B₀ →+* B) (ha : Function.Surjective qa) (hb : Function.Surjective qb)
    (h : ∀ a, p (qa a) = qb (i a))
    (P : B₀ →+ B₀) (hP : ∀ a b, P (i a * b) = i a * P b)
    (hk : ∀ b, qb b = 0 → qb (P b) = 0)
    (M : ModuleCat.{0} A) :
    ∃ L : Pull p M →+ Pull p M, ∀ b v,
      L (qb b • pullGen p M v) = qb (P b) • pullGen p M v := by
  let q := qb.toAddMonoidHom
  let k := q.comp P
  have hker : q.ker ≤ k.ker := hk
  obtain ⟨l, hl⟩ := hb.hasRightInverse
  let u := q.liftOfRightInverseAux l hl k hker
  have hu (b : B₀) : u (qb b) = qb (P b) :=
    q.liftOfRightInverseAux_comp_apply l hl k hker b
  let := p.toAlgebra
  let F : B →ₗ[A] B :=
    { toFun := u
      map_add' := u.map_add
      map_smul' := by
        intro a b
        obtain ⟨x, rfl⟩ := ha a
        obtain ⟨y, rfl⟩ := hb b
        rw [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, h, ← map_mul, hu, hP, map_mul, hu,
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, h] }
  let L : B ⊗[A] M →ₗ[A] B ⊗[A] M := TensorProduct.map F LinearMap.id
  refine ⟨L.toAddMonoidHom, fun b v => ?_⟩
  have e (b : B) : b • pullGen p M v = b ⊗ₜ[A] v := by
    exact (ExtendScalars.smul_tmul p b 1 v).trans
      (congrArg (fun c : B => (c ⊗ₜ[A] v : B ⊗[A] M)) (mul_one b))
  rw [e, e]
  exact (TensorProduct.map_tmul F LinearMap.id _ _).trans
    (congrArg (fun x => x ⊗ₜ[A] v) (hu b))
end

section
open Masullo.PartII.Chapter2
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private def resB (a : ℕ) (r : ℕ+) : BV (labelPresentation ℓ) a →+* (cosimp R ⟨ℓ, r⟩).obj ⦋a⦌ :=
  Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)

open scoped Classical in
private theorem projector_exists (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    ∃ P : powModule M ℓ 1 r →+ powModule M ℓ 1 r,
      ∀ μ (v : systemModule M ℓ r), P (newtonTerm ℓ μ r v) =
        if μ = ν then newtonTerm ℓ μ r v else 0 := by
  classical
  let U := labelPresentation ℓ
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let p := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
  let qa := resB ℓ 0 r
  let qb := resB ℓ 1 r
  let P := projectTerm U ν
  have ha : Function.Surjective qa := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋0⦌⟩ : Index R)
  have hb : Function.Surjective qb := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R)
  have hker (b : BV U 1) (h : qb b = 0) : qb (P b) = 0 := by
    let I : Ideal (BV U 1) := (U.blocks 1).fractional.G r.val
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
      (projectTerm_G U ν r ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp h))
  obtain ⟨L, hL⟩ := quotientTensorProjection (initMap U 0) p.hom qa qb ha hb
    (init_res ℓ r) P (projectTerm_linear U ν) hker (systemModule M ℓ r)
  refine ⟨L, fun μ v => ?_⟩
  have he := (hL (newtonB U μ) v).trans (congrArg (fun b => qb b • powUnit M ℓ 1 r v)
    (projectTerm_on_newton U ν μ))
  by_cases h : μ = ν
  · rw [ite_eq_left h] at he ⊢
    exact he
  · rw [ite_eq_right h] at he ⊢
    exact he.trans ((congrArg (fun b => b • powUnit M ℓ 1 r v) (map_zero qb)).trans (zero_smul _ _))

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. At finite precision each Newton term
has an additive projection. In particular, when the sum of an admissible series
is zero, every term is zero at that precision. -/
theorem localSeriesAt_term_zero (r : ℕ+) (w : Exps ℓ.generators.val.card → Mlim M ℓ)
    (hw : SeriesCondition ℓ w) (h : seriesAt ℓ w r = 0) (ν : Exps ℓ.generators.val.card) :
    newtonTerm ℓ ν r ((w ν).val r) = 0 := by
  classical
  obtain ⟨P, hP⟩ := projector_exists (M := M) ℓ r ν
  have he : P (seriesAt ℓ w r) = newtonTerm ℓ ν r ((w ν).val r) := by
    refine (P.map_finsum (seriesAt_finite ℓ w hw r)).trans ?_
    rw [finsum_eq_single _ ν]
    · exact (hP ν _).trans (ite_eq_left rfl)
    · intro μ hμ
      exact (hP μ _).trans (ite_eq_right hμ)
  exact he.symm.trans ((congrArg P h).trans (map_zero P))
end

end Masullo.Complete.Crystals
