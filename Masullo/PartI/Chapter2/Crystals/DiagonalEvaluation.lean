module
public import Masullo.PartI.Chapter2.Crystals.Systems
public import Masullo.PartI.Chapter2.Crystals.EdgeCoherence
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.CrystallineSite.Diagram
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Diagonal restriction of Newton expansions, the scalar rule for Jackson
operators on edge sections, and differentiation of the triple-diagonal cocycle
(Complete Proposition I.2.2.1.1 and Theorem I.2.2.3.3). -/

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
variable {e : ℕ} {A : Type} [CommRing A] [Algebra S A] (U : ToricPresentation e A)

private theorem newton_scalar_regular (a : ℕ) (ν : Exps e) : IsLeftRegular (scalarB U a ν.c) := by
  classical
  let V := U.blocks a
  have hz : algebraMap S P[(a + 1) * e] ν.c ∈ adamsDenoms P[(a + 1) * e] := by
    rw [Exps.c_def, map_prod]
    refine Submonoid.prod_mem _ fun i _ => ?_
    rw [cScalar, map_prod]
    refine Submonoid.prod_mem _ fun m hm => ?_
    rw [map_pow]
    exact Submonoid.pow_mem _ (cyclotomic_mem_adamsDenoms _
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) _
  have reg (z : P[(a + 1) * e]) (hz : z ∈ adamsDenoms P[(a + 1) * e]) :
      IsLeftRegular (algebraMap P[(a + 1) * e] (V.toAmbient.Bf V.J) z) := by
    have hu := IsLocalization.map_units (Localization (adamsDenoms P[(a + 1) * e]))
      (⟨z, hz⟩ : adamsDenoms P[(a + 1) * e])
    intro x y hxy
    apply V.toAmbient.multiplication_injective V.J
    have he := congrArg (V.toAmbient.multiplication V.J) hxy
    simp only [map_mul, AlgHom.commutes] at he
    exact hu.mul_right_inj.mp he
  exact reg (algebraMap S P[(a + 1) * e] ν.c) hz

private theorem collapse_newton (F : BV U 1 →+* BV U 0)
    (hs : ∀ p, F (scalarB U 1 p) = scalarB U 0 p)
    (hv : ∀ i v, F (varB U 1 i v) = varB U 0 0 v) (ν : Exps e) :
    F (newtonB U ν) = if ν.deg = 0 then 1 else 0 := by
  have hn := congrArg F (newtonAt_spec U 1 0 1 (by decide) ν)
  rw [map_mul, hs] at hn
  change scalarB U 0 ν.c * F (newtonB U ν) = F (newtonNumeratorAt U 1 0 1 ν) at hn
  by_cases hd : ν.deg = 0
  · have hν : ν = 0 := by
      rw [Exps.deg_def, Finset.sum_eq_zero_iff] at hd
      exact DFunLike.ext _ _ fun i => hd i (Finset.mem_univ _)
    subst ν
    rw [Exps.c_zero, map_one, one_mul] at hn
    simp only [Exps.deg_zero, ite_true]
    exact hn.trans (by simp only [newtonNumeratorAt, Exps.zero_apply, Finset.range_zero,
      Finset.prod_empty, Finset.prod_const_one, map_one])
  · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! h
      exact hd (by simp only [Exps.deg_def, h, Finset.sum_const_zero])
    have hnum : F (newtonNumeratorAt U 1 0 1 ν) = 0 := by
      rw [newtonNumeratorAt, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi))
      rw [map_sub, map_mul, hv, hv, hs, pow_zero, map_one, one_mul, sub_self]
    rw [ite_eq_right hd]
    exact newton_scalar_regular U 0 ν (hn.trans (hnum.trans (mul_zero _).symm))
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

private theorem degenerate_newton (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom
      (Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) (newtonB (labelPresentation ℓ) ν)) =
      if ν.deg = 0 then 1 else 0 := by
  let U := labelPresentation ℓ
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) (SimplexCategory.σ (0 : Fin 1))
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  let g' : PresentationMap (U.blocks 1).toAmbient (U.blocks 1).J
      (U.blocks 0).toAmbient (U.blocks 0).J := g
  have hg' : g'.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom := hg
  let F : BV U 1 →+* BV U 0 := ToricPresentation.fractionalMap g'
  have hs (p : S) : F (scalarB U 1 p) = scalarB U 0 p := by
    exact (fractional_coeff (U := U.blocks 1) (V := U.blocks 0) g' (algebraMap S P[(1 + 1) * ℓ.generators.val.card] p)).trans
      (congrArg (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0))
        ((RingHom.congr_fun hg' _).trans ((MvPolynomial.rename (Index.Hom.labels f)).commutes p)))
  have hv (i : Fin 2) (v : Fin ℓ.generators.val.card) : F (varB U 1 i v) = varB U 0 0 v := by
    have he : g'.toRingHom (MvPolynomial.X (finProdFinEquiv (i, v))) =
        MvPolynomial.X (finProdFinEquiv (0, v)) := by
      rw [hg', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        labels_deg ℓ r (SimplexCategory.σ (0 : Fin 1)) i v]
      have hσ : (SimplexCategory.σ (0 : Fin 1)).toOrderHom i = (0 : Fin 1) :=
        (show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0) _
      rw [hσ]
    exact (fractional_coeff (U := U.blocks 1) (V := U.blocks 0) g' (MvPolynomial.X (finProdFinEquiv (i, v)))).trans
      (congrArg (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)) he)
  have hF := collapse_newton U F hs hv ν
  let q := Ideal.Quotient.mk ((U.blocks 0).fractional.G r.val)
  exact (h _).trans ((congrArg q hF).trans (by split <;> first | exact map_one q | exact map_zero q))

end

section
open Masullo.PartII.Chapter2
variable {A B D : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (h : f ≫ g = k) (M : ModuleCat.{0} A)

private theorem pullComp_gen_inv (x : M) :
    (pullComp f g k h M).inv (pullGen k.hom M x) =
      pullGen g.hom (Pull f.hom M) (pullGen f.hom M x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem pullComp_gen_hom (x : M) :
    (pullComp f g k h M).hom (pullGen g.hom (Pull f.hom M) (pullGen f.hom M x)) =
      pullGen k.hom M x := by
  rw [← pullComp_gen_inv f g k h M x]
  exact congrArg (fun a => a (pullGen k.hom M x)) (pullComp f g k h M).inv_hom_id

private theorem pullBase_comp (x : Pull f.hom M) :
    pullBase g.hom (congrArg CommRingCat.Hom.hom h) M x =
      (pullComp f g k h M).hom (pullGen g.hom (Pull f.hom M) x) := by
  let u : Pull f.hom M →ₛₗ[g.hom] Pull k.hom M :=
    (pullComp f g k h M).hom.hom.comp (pullGen g.hom (Pull f.hom M))
  have he : pullBase g.hom (congrArg CommRingCat.Hom.hom h) M = u := by
    apply pull_semilinear_ext
    intro y
    exact (pullBase_gen _ _ _ y).trans (pullComp_gen_hom f g k h M y).symm
  exact congrArg (fun t => t x) he
end

section
open Masullo.PartII.Chapter2
variable (B : SimplexCategory ⥤ CommRingCat.{0}) (M : ModuleCat.{0} (B.obj ⦋0⦌))

private def edgePos (i : Fin 2) := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
private def mergeEdge := B.map (SimplexCategory.σ (0 : Fin 1))
private def zeroPos := B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)

private theorem merge_position (i : Fin 2) : edgePos B i ≫ mergeEdge B = zeroPos B := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ (0 : Fin 1) =
      SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    exact (show ∀ a b : Fin 1 →o Fin 1, a = b from fun a b => Subsingleton.elim a b) _ _
  exact (B.map_comp _ _).symm.trans (congrArg B.map h)

private theorem normalized_generator (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (hn : StratNormalized B ε) (x : M) :
    pullBase (mergeEdge B).hom (congrArg CommRingCat.Hom.hom (merge_position B 0)) M
      (ε.hom (pullGen (edgePos B 1).hom M x)) = pullGen (zeroPos B).hom M x := by
  let i₁ := pullComp (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) M
  let i₀ := pullComp (edgePos B 0) (mergeEdge B) (zeroPos B) (merge_position B 0) M
  have h : i₁.inv ≫ (extendScalars (mergeEdge B).hom).map ε.hom ≫ i₀.hom = 𝟙 _ := hn
  have he := congrArg (fun t => t (pullGen (zeroPos B).hom M x)) h
  have hgen := pullComp_gen_inv (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) M x
  have hm := pullMap_gen (mergeEdge B).hom ε.hom (pullGen (edgePos B 1).hom M x)
  exact (pullBase_comp (edgePos B 0) (mergeEdge B) (zeroPos B) (merge_position B 0) M _).trans
    ((congrArg i₀.hom hm).symm.trans ((congrArg (fun y => i₀.hom
      ((extendScalars (mergeEdge B).hom).map ε.hom y)) hgen).symm.trans he))
private theorem generator_normalized (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (h : ∀ x : M, pullBase (mergeEdge B).hom (congrArg CommRingCat.Hom.hom (merge_position B 0)) M
      (ε.hom (pullGen (edgePos B 1).hom M x)) = pullGen (zeroPos B).hom M x) :
    StratNormalized B ε := by
  let i₁ := pullComp (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) M
  let i₀ := pullComp (edgePos B 0) (mergeEdge B) (zeroPos B) (merge_position B 0) M
  change i₁.inv ≫ (extendScalars (mergeEdge B).hom).map ε.hom ≫ i₀.hom = 𝟙 _
  apply pull_hom_ext
  intro x
  have hgen := pullComp_gen_inv (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) M x
  have hm := pullMap_gen (mergeEdge B).hom ε.hom (pullGen (edgePos B 1).hom M x)
  exact (congrArg (fun y => i₀.hom ((extendScalars (mergeEdge B).hom).map ε.hom y)) hgen).trans
    ((congrArg i₀.hom hm).trans ((pullBase_comp (edgePos B 0) (mergeEdge B) (zeroPos B)
      (merge_position B 0) M _).symm.trans (h x)))

end

section
open Masullo.PartII.Chapter2
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private def resB (a : ℕ) (r : ℕ+) : BV (labelPresentation ℓ) a →+* (cosimp R ⟨ℓ, r⟩).obj ⦋a⦌ :=
  Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)

private def pureAdd (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) :
    BV (labelPresentation ℓ) a →+ powModule M ℓ a r :=
  { toFun b := pureB M ℓ a r b v
    map_zero' := (congrArg (fun b => b • powUnit M ℓ a r v) (map_zero (resB ℓ a r))).trans (zero_smul _ _)
    map_add' := fun b d => (congrArg (fun b => b • powUnit M ℓ a r v)
      (map_add (resB ℓ a r) b d)).trans (add_smul _ _ _) }

private theorem zeroPos_eq_id (B : SimplexCategory ⥤ CommRingCat.{0}) :
    zeroPos B = 𝟙 (B.obj ⦋0⦌) := by
  exact (congrArg B.map SimplexCategory.const_eq_id).trans (B.map_id _)

private theorem merge_init (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    (mergeEdge (cosimp R ⟨ℓ, r⟩)).hom (resB ℓ 1 r (initMap (labelPresentation ℓ) 0 b)) =
      resB ℓ 0 r b := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let p := edgePos B 0
  let s := mergeEdge B
  have h : p ≫ s = 𝟙 (B.obj ⦋0⦌) := (merge_position B 0).trans (zeroPos_eq_id B)
  exact (congrArg s.hom (init_res ℓ r b).symm).trans
    (congrArg (fun t : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => t.hom (resB ℓ 0 r b)) h)

private theorem last_eval_pure (L : LastOps M ℓ 0 0) (r : ℕ+) (v : systemModule M ℓ r)
    (b : BV (labelPresentation ℓ) 1) :
    L.ev r (pureB M ℓ 1 r b v) =
      pullBase (mergeEdge (cosimp R ⟨ℓ, r⟩)).hom
        (congrArg CommRingCat.Hom.hom (merge_position (cosimp R ⟨ℓ, r⟩) 0))
        (systemModule M ℓ r) (pureB M ℓ 1 r b v) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let U := labelPresentation ℓ
  let E := pullBase (mergeEdge B).hom (congrArg CommRingCat.Hom.hom (merge_position B 0))
    (systemModule M ℓ r)
  let u := pureAdd ℓ 1 r v
  let d := (L.ev r).comp u
  let q := E.toAddMonoidHom.comp u
  have hterm (ν : Exps ℓ.generators.val.card) (a : BV U 0) :
      d (initMap U 0 a * newtonB U ν) = q (initMap U 0 a * newtonB U ν) := by
    have hV := L.ev_spec r ν a v
    have hE : q (initMap U 0 a * newtonB U ν) =
        (if ν.deg = 0 then pureB M ℓ 0 r a v else 0) := by
      change E (resB ℓ 1 r (initMap U 0 a * newtonB U ν) • powUnit M ℓ 1 r v) = _
      have hsmul := E.map_smulₛₗ (resB ℓ 1 r (initMap U 0 a * newtonB U ν)) (powUnit M ℓ 1 r v)
      have hcoeff : (mergeEdge B).hom (resB ℓ 1 r (initMap U 0 a * newtonB U ν)) =
          resB ℓ 0 r a * (if ν.deg = 0 then 1 else 0) :=
        ((congrArg (mergeEdge B).hom ((resB ℓ 1 r).map_mul _ _)).trans
          ((mergeEdge B).hom.map_mul _ _)).trans
          (congrArg₂ (· * ·) (merge_init ℓ r a) (degenerate_newton ℓ r ν))
      have hgen : E (powUnit M ℓ 1 r v) = powUnit M ℓ 0 r v := pullBase_gen _ _ _ v
      exact hsmul.trans ((congrArg₂ (· • ·) hcoeff hgen).trans (by
        split
        · rw [mul_one]
          rfl
        · rw [mul_zero]
          exact zero_smul (B.obj ⦋0⦌) (powUnit M ℓ 0 r v)))
    exact hV.trans hE.symm
  obtain ⟨f, hf⟩ := (newton_basis_last U 0 (0 : Fin 1)).2 b
  have he : d b = q b := by
    rw [← hf]
    change d (∑ ν ∈ f.support, initMap U 0 (f ν) * newtonB U ν) =
      q (∑ ν ∈ f.support, initMap U 0 (f ν) * newtonB U ν)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => hterm ν (f ν)
  exact he

private theorem last_eval (L : LastOps M ℓ 0 0) (r : ℕ+) (z : powModule M ℓ 1 r) :
    L.ev r z = pullBase (mergeEdge (cosimp R ⟨ℓ, r⟩)).hom
      (congrArg CommRingCat.Hom.hom (merge_position (cosimp R ⟨ℓ, r⟩) 0))
      (systemModule M ℓ r) z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let E := pullBase (mergeEdge B).hom (congrArg CommRingCat.Hom.hom (merge_position B 0))
    (systemModule M ℓ r)
  refine pull_induction (edgePos B 0).hom (systemModule M ℓ r)
    (P := fun w => L.ev r w = E w) (fun b v => ?_) (fun x y hx hy => ?_) z
  · have hs : ∃ b' : BV (labelPresentation ℓ) 1, resB ℓ 1 r b' = b :=
      Index.res_surjective (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) b
    obtain ⟨b', rfl⟩ := hs
    exact last_eval_pure ℓ L r v b'
  · exact ((L.ev r).map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (E.map_add x y).symm)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The normalized edge transport
restricts to the identity under the diagonal evaluation of the Newton expansion. -/
theorem normalized_edge_eval (X : Stratified R) (L : LastOps X.M ℓ 0 0)
    (r : ℕ+) (v : systemModule X.M ℓ r) :
    L.ev r ((X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r v)) = powUnit X.M ℓ 0 r v :=
  (last_eval ℓ L r _).trans (normalized_generator (cosimp R ⟨ℓ, r⟩)
    (systemModule X.M ℓ r) (X.strat ⟨ℓ, r⟩).ε (X.strat ⟨ℓ, r⟩).normalized v)
/-- Paper: Complete Theorem I.2.2.3.3, p. 62. An edge isomorphism is normalized
when its values on scalar-extension generators evaluate to the original vectors. -/
theorem normalized_of_edge_eval (L : LastOps M ℓ 0 0) (r : ℕ+)
    (ε : pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ≅ powModule M ℓ 1 r)
    (h : ∀ v : systemModule M ℓ r, L.ev r (ε.hom.hom (pullUnitOne M ℓ r v)) = powUnit M ℓ 0 r v) :
    StratNormalized (cosimp R ⟨ℓ, r⟩) ε :=
  generator_normalized _ _ ε (fun v => (last_eval ℓ L r _).symm.trans (h v))


/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The diagonal normalization follows
from evaluation on the scalar-extension generators, before invertibility has
been established. -/
theorem normalized_edgeHom_of_eval (L : LastOps M ℓ 0 0) (r : ℕ+)
    (e : pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ⟶ powModule M ℓ 1 r)
    (h : ∀ v : systemModule M ℓ r, L.ev r (e.hom (pullUnitOne M ℓ r v)) = powUnit M ℓ 0 r v) :
    EdgeHomNormalized e := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let N := systemModule M ℓ r
  let i₁ := pullComp (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) N
  let i₀ := pullComp (edgePos B 0) (mergeEdge B) (zeroPos B) (merge_position B 0) N
  change i₁.inv ≫ (extendScalars (mergeEdge B).hom).map e ≫ i₀.hom = 𝟙 _
  apply pull_hom_ext
  intro x
  have hgen := pullComp_gen_inv (edgePos B 1) (mergeEdge B) (zeroPos B) (merge_position B 1) N x
  have hm := pullMap_gen (mergeEdge B).hom e (pullGen (edgePos B 1).hom N x)
  exact (congrArg (fun y => i₀.hom ((extendScalars (mergeEdge B).hom).map e y)) hgen).trans
    ((congrArg i₀.hom hm).trans ((pullBase_comp (edgePos B 0) (mergeEdge B) (zeroPos B)
      (merge_position B 0) N _).symm.trans ((last_eval ℓ L r _).symm.trans (h x))))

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

open scoped Classical in
private theorem projector_exists (r : ℕ+) (ν : Exps ℓ.generators.val.card) :
    ∃ P : powModule M ℓ 1 r →+ powModule M ℓ 1 r,
      ∀ μ (v : systemModule M ℓ r), P (newtonTerm ℓ μ r v) =
        if μ = ν then newtonTerm ℓ μ r v else 0 := by
  classical
  let U := labelPresentation ℓ
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let p := edgePos B 0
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
theorem seriesAt_term_zero (r : ℕ+) (w : Exps ℓ.generators.val.card → Mlim M ℓ)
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

section
open Masullo.ADII.Scholze.RelativeNerve

private theorem shift_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (j : Fin m)
    (hu : ∀ k, u k = j ↔ k = i) (x : P[n]) :
    MvPolynomial.rename u (jacksonShift i x) = jacksonShift j (MvPolynomial.rename u x) := by
  suffices h : (MvPolynomial.rename u).comp (jacksonShift i) =
      (jacksonShift j).comp (MvPolynomial.rename u) from DFunLike.congr_fun h x
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, jacksonShift, MvPolynomial.rename_X, MvPolynomial.aeval_X,
    apply_ite (MvPolynomial.rename u), map_mul, MvPolynomial.rename_C, hu]

private theorem jackson_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (j : Fin m)
    (hu : ∀ k, u k = j ↔ k = i) (x : P[n]) :
    MvPolynomial.rename u (jacksonPolynomial i x) =
      jacksonPolynomial j (MvPolynomial.rename u x) := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero j))
  have hd := congrArg (MvPolynomial.rename u) (jacksonPolynomial_difference i x)
  rw [map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, (hu i).mpr rfl,
    map_sub, shift_rename u i j hu] at hd
  rw [hd, jacksonPolynomial_difference]

private theorem denominator_partial_zero {n : ℕ} (i : Fin n) {s : P[n]} (hs : s ∈ adamsDenoms P[n]) :
    jacksonPolynomial i s = 0 := by
  rw [adamsDenoms_def] at hs
  refine Submonoid.closure_induction (motive := fun x _ => jacksonPolynomial i x = 0) ?_ ?_ ?_ hs
  · rintro _ ⟨m, hm, rfl⟩
    exact polynomial_C i (Polynomial.cyclotomic m ℤ)
  · have h := polynomial_C i (1 : S)
    rwa [map_one] at h
  · intro a b ha hb hda hdb
    rw [jacksonPolynomial_mul, hda, hdb, zero_mul, mul_zero, add_zero]

private theorem regular_coefficient {n : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation n A) (z : P[n]) (hz : z ∈ adamsDenoms P[n]) :
    IsLeftRegular (algebraMap P[n] (U.toAmbient.Bf U.J) z) := by
  have hu := IsLocalization.map_units (Localization (adamsDenoms P[n])) (⟨z, hz⟩ : adamsDenoms P[n])
  intro x y hxy
  apply U.toAmbient.multiplication_injective U.J
  have he := congrArg (U.toAmbient.multiplication U.J) hxy
  simp only [map_mul, AlgHom.commutes] at he
  exact hu.mul_right_inj.mp he

private theorem fractional_rename_partial {n m : ℕ} {A B : Type}
    [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (U : ToricPresentation n A) (V : ToricPresentation m B)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (u : Fin n → Fin m) (hg : g.toRingHom = (MvPolynomial.rename u (R := S)).toRingHom)
    (i : Fin n) (j : Fin m) (hu : ∀ k, u k = j ↔ k = i) (x : U.toAmbient.Bf U.J) :
    ToricPresentation.fractionalMap g (fractionPartial U i x) =
      fractionPartial V j (ToricPresentation.fractionalMap g x) := by
  let F := ToricPresentation.fractionalMap g
  let ι := algebraMap P[n] (U.toAmbient.Bf U.J)
  let κ := algebraMap P[m] (V.toAmbient.Bf V.J)
  have hc (b : P[n]) : F (ι b) = κ (MvPolynomial.rename u b) :=
    (fractional_coeff g b).trans (congrArg κ (RingHom.congr_fun hg b))
  have hd (b : P[n]) : F (fractionPartial U i (ι b)) = fractionPartial V j (F (ι b)) :=
    (congrArg F (fractionPartial_coeff U i b)).trans ((hc (jacksonPolynomial i b)).trans
      ((congrArg κ (jackson_rename u i j hu b)).trans
        ((fractionPartial_coeff V j (MvPolynomial.rename u b)).symm.trans
          (congrArg (fractionPartial V j) (hc b)).symm)))
  obtain ⟨s, hs, a, he⟩ := exists_clear U x
  have hs₀ : fractionPartial U i (ι s) = 0 :=
    (fractionPartial_coeff U i s).trans ((congrArg ι (denominator_partial_zero i hs)).trans (map_zero ι))
  have hs₁ : fractionPartial V j (F (ι s)) = 0 := (hd s).symm.trans
    ((congrArg F hs₀).trans (map_zero F))
  have h₀ : ι s * fractionPartial U i x = fractionPartial U i (ι a) := by
    have h := congrArg (fractionPartial U i) he
    rw [fractionPartial_mul, hs₀, zero_mul, mul_zero, add_zero, zero_add] at h
    exact h
  have he' : F (ι s) * F x = F (ι a) := (F.map_mul _ _).symm.trans (congrArg F he)
  have h₁ : F (ι s) * fractionPartial V j (F x) = fractionPartial V j (F (ι a)) := by
    have h := congrArg (fractionPartial V j) he'
    rw [fractionPartial_mul, hs₁, zero_mul, mul_zero, add_zero, zero_add] at h
    exact h
  have hs' : MvPolynomial.rename u s ∈ adamsDenoms P[m] :=
    (RingHom.congr_fun hg s) ▸ g.maps_adamsDenoms hs
  have hreg : IsLeftRegular (F (ι s)) := (hc s).symm ▸ regular_coefficient V _ hs'
  exact hreg (((F.map_mul _ _).symm.trans (congrArg F h₀)).trans ((hd a).trans h₁.symm))

private theorem posMap_partial {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (a : ℕ) (j : Fin (a + 1)) (i : Fin e) (x : BV U 0) :
    posMap U a j (fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) x) =
      fractionPartial (U.blocks a) (finProdFinEquiv (j, i)) (posMap U a j x) := by
  let u := posLabels (e := e) a j
  have hu : Function.Injective u := by
    intro x y h
    obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨c, l⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [u, posLabels, Equiv.symm_apply_apply] at h
    have he : k = l := congrArg Prod.snd (finProdFinEquiv.injective h)
    exact congrArg finProdFinEquiv (Prod.ext
      ((show ∀ b c : Fin 1, b = c from fun b c => Subsingleton.elim b c) b c) he)
  have hpos : u (finProdFinEquiv ((0 : Fin 1), i)) = finProdFinEquiv (j, i) := by
    simp only [u, posLabels, Equiv.symm_apply_apply]
  exact fractional_rename_partial (U.blocks 0) (U.blocks a) (exists_posMap U a j).choose u
    (exists_posMap U a j).choose_spec _ _
    (fun k => ⟨fun hk => hu (hk.trans hpos.symm), fun hk => hk ▸ hpos⟩) x
end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R)

private theorem position_res (a : ℕ) (j : Fin (a + 1)) (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j)).hom (resB ℓ 0 r b) =
      resB ℓ a r (posMap (labelPresentation ℓ) a j b) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ j
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) θ
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  have hl : Index.Hom.labels f = posLabels (e := ℓ.generators.val.card) a j := by
    funext i
    obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact (labels_deg ℓ r θ b k).trans (by simp only [posLabels, Equiv.symm_apply_apply]; rfl)
  have he : g = (exists_posMap (labelPresentation ℓ) a j).choose :=
    presentationMap_ext (hg.trans ((congrArg (fun l => (MvPolynomial.rename l (R := S)).toRingHom)
      hl).trans (exists_posMap (labelPresentation ℓ) a j).choose_spec.symm))
  subst g
  exact h b

open Masullo.ADII.Scholze.RelativeNerve in
private theorem scalar_representative (a : coeffA ℓ) (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ∃ b : BV (labelPresentation ℓ) 0,
      coeffProj ℓ (r + 1) a = resB ℓ 0 (r + 1) b ∧
      coeffProj ℓ r a = resB ℓ 0 r b ∧
      coeffProj ℓ r (coeffPartial ℓ i a) =
        resB ℓ 0 r (fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b) := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let j := finProdFinEquiv ((0 : Fin 1), i)
  let x : X.HSystem.limit := a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (3 * r.val + 1)))
  have ha (s : ℕ+) (h : 3 * s.val ≤ 3 * (3 * r.val + 1)) :
      coeffProj ℓ s a = resB ℓ 0 s b := by
    change Ideal.Quotient.factor (X.H_three_le_G s.val) (x.val (3 * s.val)) = _
    exact (congrArg (Ideal.Quotient.factor (X.H_three_le_G s.val)) (Residue.lower X.HSystem h hb.symm)).trans
      (Ideal.Quotient.factor_mk _ _)
  have hd : ((envelopePartial U j a : X.HSystem.limit)).val (3 * r.val) =
      Ideal.Quotient.mk (X.H (3 * r.val)) (fractionPartial U j b) :=
    envelopePartial_residue U j (3 * r.val) a b hb.symm
  refine ⟨b, ha (r + 1) (by change 3 * (r.val + 1) ≤ _; omega), ha r (by omega), ?_⟩
  change Ideal.Quotient.factor (X.H_three_le_G r.val)
    ((envelopePartial U j a : X.HSystem.limit).val (3 * r.val)) = _
  exact (congrArg (Ideal.Quotient.factor (X.H_three_le_G r.val)) hd).trans (Ideal.Quotient.factor_mk _ _)
end

section
open Masullo.PartII.Chapter2
variable {A B D : CommRingCat.{0}}

private theorem cast_gen (f g : A ⟶ B) (h : f = g) (M : ModuleCat.{0} A) (v : M) :
    (eqToIso (congrArg (fun f : A ⟶ B => (extendScalars f.hom).obj M) h)).hom
      (pullGen f.hom M v) = pullGen g.hom M v := by
  subst g
  rfl

private theorem swap_gen {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
    {n : ℕ} (i : Fin (n + 1)) (M : ModuleCat.{0} (B'.obj ⦋0⦌)) (v : M) :
    (pullSwap α i).hom (pullGen (α.app ⦋n⦌).hom (pull B' i M)
      (pullGen (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom M v)) =
    pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom ((extendScalars (α.app ⦋0⦌).hom).obj M)
      (pullGen (α.app ⦋0⦌).hom M v) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let e := α.naturality θ
  let t := eqToIso (congrArg (fun a : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ => (extendScalars a.hom).obj M) e)
  let j := pullComp (α.app ⦋0⦌) (B.map θ) _ rfl M
  exact (congrArg j.inv ((congrArg t.hom
    (pullComp_gen_hom (B'.map θ) (α.app ⦋n⦌) _ rfl M v)).trans (cast_gen _ _ e M v))).trans
      (pullComp_gen_inv _ _ _ rfl M v)
end

section
open Masullo.PartII.Chapter2 Masullo.ADII.Scholze.RelativeNerve
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem powTrans_unit (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (powUnit M ℓ a s v) = powUnit M ℓ a r (systemTrans M ℓ h v) := by
  let α := cosimpMap R (precisionHom ℓ h)
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ 0
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule M ℓ s
  let Q := systemModule M ℓ r
  let adj := extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map (precisionHom ℓ h).op)
  have hbc : bc.hom (pullGen (α.app ⦋0⦌).hom P v) = systemTrans M ℓ h v :=
    (extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (swap_gen α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M ℓ a r w) hbc)

private def powTransAdd (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s) :
    powModule M ℓ a s →+ powModule M ℓ a r :=
  ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := M.obj (op ⟨ℓ, s⟩))
    (0 : Fin (a + 1)) ≪≫ pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1))
      (@asIso _ _ _ _ _ (hM.bc h))).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom).unit.app
      (powModule M ℓ a s)).hom.toAddMonoidHom)

private theorem powTrans_smul (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌) (v : powModule M ℓ a s) :
    powTrans ℓ hM a h (b • v) =
      ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom b • powTrans ℓ hM a h v := by
  let α := cosimpMap R (precisionHom ℓ h)
  let f := (α.app ⦋a⦌).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (powModule M ℓ a s)).hom
  let e := (pullSwap α (M' := M.obj (op ⟨ℓ, s⟩)) (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1)) (@asIso _ _ _ _ _ (hM.bc h))).hom.hom
  exact (congrArg e (u.map_smul b v)).trans (e.map_smul (f b) (u v))

private theorem powTrans_pure (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : BV (labelPresentation ℓ) a) (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (pureB M ℓ a s b v) =
      pureB M ℓ a r b (systemTrans M ℓ h v) :=
  (powTrans_smul ℓ hM a h (resB ℓ a s b) (powUnit M ℓ a s v)).trans
    (congrArg₂ (· • ·) (Index.ringMap_precision ℓ ⦋a⦌ h b) (powTrans_unit ℓ hM a h v))

private theorem pureB_mul (a : ℕ) (r : ℕ+) (b d : BV (labelPresentation ℓ) a)
    (v : systemModule M ℓ r) :
    pureB M ℓ a r (b * d) v = resB ℓ a r b • pureB M ℓ a r d v :=
  (congrArg (fun z => z • powUnit M ℓ a r v) ((resB ℓ a r).map_mul b d)).trans (mul_smul _ _ _)

private theorem last_diff_product (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (a : BV (labelPresentation ℓ) 1)
    (z : powModule M ℓ 1 (r + 1)) :
    let U := (labelPresentation ℓ).blocks 1
    let j := finProdFinEquiv (Fin.last 1, i)
    let D : BV (labelPresentation ℓ) 1 →+ BV (labelPresentation ℓ) 1 := (fractionPartial U j).toAddMonoidHom
    let k := algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 1)
      (MvPolynomial.C h * MvPolynomial.X j)
    L.diff i r (resB ℓ 1 (r + 1) a • z) =
      resB ℓ 1 r (D a) • powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z +
      resB ℓ 1 r (a + k * D a) • L.diff i r z := by
  intro U j D k
  let hrs : r ≤ r + 1 := Nat.le_succ _
  let F := (smulAddHom _ (powModule M ℓ 1 r) (resB ℓ 1 r (D a))).comp
    (powTransAdd ℓ hM 1 hrs)
  let G := (smulAddHom _ (powModule M ℓ 1 r) (resB ℓ 1 r (a + k * D a))).comp (L.diff i r)
  let H := (L.diff i r).comp (smulAddHom _ (powModule M ℓ 1 (r + 1)) (resB ℓ 1 (r + 1) a))
  change H z = (F + G) z
  let B := cosimp R (⟨ℓ, r + 1⟩ : Chart R)
  refine pull_induction (edgePos B 0).hom (systemModule M ℓ (r + 1))
    (P := fun w => H w = (F + G) w)
    (fun b v => ?_) (fun x y hx hy => (H.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((F + G).map_add x y).symm)) z
  have hs : ∃ b' : BV (labelPresentation ℓ) 1, resB ℓ 1 (r + 1) b' = b :=
    Index.res_surjective (⟨⟨ℓ, r + 1⟩, ⦋1⦌⟩ : Index R) b
  obtain ⟨b', rfl⟩ := hs
  let v' := systemTrans M ℓ hrs v
  change L.diff i r (resB ℓ 1 (r + 1) a • pureB M ℓ 1 (r + 1) b' v) =
    resB ℓ 1 r (D a) • powTrans ℓ hM 1 hrs (pureB M ℓ 1 (r + 1) b' v) +
      resB ℓ 1 r (a + k * D a) • L.diff i r (pureB M ℓ 1 (r + 1) b' v)
  have hd : D (a * b') = D a * b' + (a + k * D a) * D b' := fractionPartial_mul U j a b'
  have e₁ : L.diff i r (resB ℓ 1 (r + 1) a • pureB M ℓ 1 (r + 1) b' v) =
      pureB M ℓ 1 r (D a * b' + (a + k * D a) * D b') v' :=
    (congrArg (L.diff i r) (pureB_mul ℓ 1 (r + 1) a b' v).symm).trans
      ((L.diff_spec i r (a * b') v).trans (congrArg (fun b => pureB M ℓ 1 r b v') hd))
  have e₂ := (pureAdd ℓ 1 r v').map_add (D a * b') ((a + k * D a) * D b')
  have e₃ := (pureB_mul ℓ 1 r (D a) b' v').trans (congrArg (resB ℓ 1 r (D a) • ·)
    (powTrans_pure ℓ hM 1 hrs b' v).symm)
  have e₄ := (pureB_mul ℓ 1 r (a + k * D a) (D b') v').trans (congrArg
    (resB ℓ 1 r (a + k * D a) • ·) (L.diff_spec i r b' v).symm)
  exact e₁.trans (e₂.trans (congrArg₂ (· + ·) e₃ e₄))

private theorem coeffProj_of (r : ℕ+) (b : BV (labelPresentation ℓ) 0) :
    coeffProj ℓ r (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) = resB ℓ 0 r b := rfl

private theorem posMap_factor (i : Fin ℓ.generators.val.card) :
    let U := labelPresentation ℓ
    posMap U 1 (1 : Fin 2)
      (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))) =
      algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i))) := by
  let U := labelPresentation ℓ
  let g := (exists_posMap U 1 (1 : Fin 2)).choose
  refine (fractional_coeff g _).trans (congrArg (algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)) ?_)
  rw [(exists_posMap U 1 (1 : Fin 2)).choose_spec, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, posLabels, Equiv.symm_apply_apply]
  rfl

private theorem scalar_sigma_rep (i : Fin ℓ.generators.val.card) (r : ℕ+) (f : coeffA ℓ)
    (b : BV (labelPresentation ℓ) 0)
    (hf : coeffProj ℓ r f = resB ℓ 0 r b)
    (hd : coeffProj ℓ r (coeffPartial ℓ i f) =
      resB ℓ 0 r (fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)) :
    coeffProj ℓ r (coeffSigma ℓ i f) = resB ℓ 0 r
      (b + algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 0)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) *
        (show BV (labelPresentation ℓ) 0 from
          fractionPartial ((labelPresentation ℓ).blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)) := by
  let U := labelPresentation ℓ
  let k : BV U 0 := algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))
  have hk : coeffProj ℓ r (coeffHX ℓ i) = resB ℓ 0 r k := coeffProj_of ℓ r k
  rw [coeffSigma_def, map_add, map_mul, hf, hd, hk]
  rw [map_add]
  exact congrArg (resB ℓ 0 r b + ·)
    ((resB ℓ 0 r).map_mul k (show BV U 0 from
      fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i)) b)).symm

/-- Paper: Complete Theorem I.2.2.3.3, pp. 61–62. The last-position derivative applied
to a scalar from position one times a section has the twisted Leibniz rule, with the
scalar partial derivative and the shift coming from the coefficient limit. -/
theorem last_diff_position_smul (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (f : coeffA ℓ)
    (z : powModule M ℓ 1 (r + 1)) :
    L.diff i r (((cosimp R (⟨ℓ, r + 1⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ (r + 1) f) • z) =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r (coeffPartial ℓ i f)) •
        powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z +
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r (coeffSigma ℓ i f)) • L.diff i r z := by
  let U := labelPresentation ℓ
  let F := posMap U 1 (1 : Fin 2)
  let D₀ : BV U 0 →+ BV U 0 := (fractionPartial (U.blocks 0) (finProdFinEquiv ((0 : Fin 1), i))).toAddMonoidHom
  let D₁ : BV U 1 →+ BV U 1 := (fractionPartial (U.blocks 1) (finProdFinEquiv (Fin.last 1, i))).toAddMonoidHom
  let k₀ : BV U 0 := algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV U 0)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))
  let k₁ : BV U 1 := algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV U 1)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)))
  obtain ⟨b, hb₁, hb₀, hd⟩ := scalar_representative ℓ f i r
  have hσ := scalar_sigma_rep ℓ i r f b hb₀ hd
  let p := edgePos (cosimp R ⟨ℓ, r⟩) 1
  let p' := edgePos (cosimp R ⟨ℓ, r + 1⟩) 1
  have hb : p'.hom (coeffProj ℓ (r + 1) f) = resB ℓ 1 (r + 1) (F b) :=
    (congrArg p'.hom hb₁).trans (position_res ℓ 1 1 (r + 1) b)
  have hD : resB ℓ 1 r (D₁ (F b)) = p.hom (coeffProj ℓ r (coeffPartial ℓ i f)) :=
    (congrArg (resB ℓ 1 r) (posMap_partial U 1 1 i b).symm).trans
      ((position_res ℓ 1 1 r (D₀ b)).symm.trans (congrArg p.hom hd).symm)
  have hs : F (b + k₀ * D₀ b) = F b + k₁ * D₁ (F b) := by
    rw [map_add, map_mul]
    exact congrArg (F b + ·) (congrArg₂ (· * ·) (posMap_factor ℓ i) (posMap_partial U 1 1 i b))
  have hS : resB ℓ 1 r (F b + k₁ * D₁ (F b)) = p.hom (coeffProj ℓ r (coeffSigma ℓ i f)) :=
    (congrArg (resB ℓ 1 r) hs.symm).trans ((position_res ℓ 1 1 r _).symm.trans (congrArg p.hom hσ).symm)
  exact (congrArg (fun a => L.diff i r (a • z)) hb).trans
    ((last_diff_product ℓ hM L i r (F b) z).trans (congrArg₂ (· + ·)
      (congrArg (· • powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) z) hD)
      (congrArg (· • L.diff i r z) hS)))

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The diagonal evaluation of a section
is semilinear along the codegeneracy, which sends the scalar from position one to
the original scalar. -/
theorem last_eval_position_smul (L : LastOps M ℓ 0 0) (r : ℕ+)
    (a : (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋0⦌) (z : powModule M ℓ 1 r) :
    L.ev r (((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom a • z) = a • L.ev r z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let E := pullBase (mergeEdge B).hom (congrArg CommRingCat.Hom.hom (merge_position B 0))
    (systemModule M ℓ r)
  have hs : (mergeEdge B).hom ((edgePos B 1).hom a) = a :=
    congrArg (fun k : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => k.hom a) ((merge_position B 1).trans (zeroPos_eq_id B))
  exact (last_eval ℓ L r _).trans ((E.map_smulₛₗ ((edgePos B 1).hom a) z).trans
    (congrArg₂ (· • ·) hs (last_eval ℓ L r z).symm))

/-- The pure generator in degree zero is linear for the identity ring map. -/
theorem powUnit_zero_smul (r : ℕ+) (a : (chartRings0 R).obj (op ⟨ℓ, r⟩))
    (v : systemModule M ℓ r) :
    powUnit M ℓ 0 r (a • v) = (show (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋0⦌ from a) • powUnit M ℓ 0 r v := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let N : ModuleCat.{0} (B.obj ⦋0⦌) := systemModule M ℓ r
  let a' : B.obj ⦋0⦌ := a
  have h := (pullGen (zeroPos B).hom N).map_smulₛₗ a' (show N from v)
  exact h.trans (congrArg (fun b : B.obj ⦋0⦌ => b • powUnit M ℓ 0 r v)
    (congrArg (fun k : B.obj ⦋0⦌ ⟶ B.obj ⦋0⦌ => k.hom a') (zeroPos_eq_id B)))
private theorem systemTrans_comp {r s t : ℕ+} (h : r ≤ s) (k : s ≤ t) (v : systemModule M ℓ t) :
    systemTrans M ℓ h (systemTrans M ℓ k v) = systemTrans M ℓ (h.trans k) v := by
  have he : (precisionHom ℓ k).op ≫ (precisionHom ℓ h).op = (precisionHom ℓ (h.trans k)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (PresheafOfModules.map_comp_apply M (precisionHom ℓ k).op
    (precisionHom ℓ h).op v).symm.trans (M.congr_map_apply he v)

/-- Paper: Complete Lemma I.2.2.2.2, p. 59. Last-position differentiation
on compatible sections respects the reductions of precision. -/
theorem last_diff_compat (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card)
    (y : ∀ r, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y) :
    powCompat ℓ hM 1 (fun r => L.diff i r (y (r + 1))) := by
  intro r s h
  have hs : r + 1 ≤ s + 1 := Nat.add_le_add_right h 1
  let F := (L.diff i r).comp (powTransAdd ℓ hM 1 hs)
  let G := (powTransAdd ℓ hM 1 h).comp (L.diff i s)
  have e (z : powModule M ℓ 1 (s + 1)) : F z = G z := by
    let B := cosimp R (⟨ℓ, s + 1⟩ : Chart R)
    refine pull_induction (edgePos B 0).hom (systemModule M ℓ (s + 1))
      (P := fun z => F z = G z) (fun b v => ?_)
      (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
    have hb : ∃ b' : BV (labelPresentation ℓ) 1, resB ℓ 1 (s + 1) b' = b :=
      Index.res_surjective (⟨⟨ℓ, s + 1⟩, ⦋1⦌⟩ : Index R) b
    obtain ⟨b', rfl⟩ := hb
    let D : BV (labelPresentation ℓ) 1 →+ BV (labelPresentation ℓ) 1 :=
      (fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))).toAddMonoidHom
    let hr : r ≤ r + 1 := Nat.le_succ _
    let hs' : s ≤ s + 1 := Nat.le_succ _
    change L.diff i r (powTrans ℓ hM 1 hs (pureB M ℓ 1 (s + 1) b' v)) =
      powTrans ℓ hM 1 h (L.diff i s (pureB M ℓ 1 (s + 1) b' v))
    have e₁ := (congrArg (L.diff i r) (powTrans_pure ℓ hM 1 hs b' v)).trans
      (L.diff_spec i r b' (systemTrans M ℓ hs v))
    have e₂ := (congrArg (powTrans ℓ hM 1 h) (L.diff_spec i s b' v)).trans
      (powTrans_pure ℓ hM 1 h (D b') (systemTrans M ℓ hs' v))
    exact e₁.trans ((congrArg (pureB M ℓ 1 r (D b')) ((systemTrans_comp ℓ hr hs v).trans
      (systemTrans_comp ℓ h hs' v).symm)).trans e₂.symm)
  exact (congrArg (L.diff i r) (hy hs)).trans (e (y (s + 1)))

private theorem coeffProj_precision {r s : ℕ+} (h : r ≤ s) (a : coeffA ℓ) :
    ((chartRings0 R).map (precisionHom ℓ h).op).hom (coeffProj ℓ s a) = coeffProj ℓ r a := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let z : X.GSystem.limit := X.GHEquiv.symm a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val s.val)
  have hr := X.GSystem.compat z ((PNat.coe_le_coe _ _).mpr h)
  rw [← hb, Ideal.Quotient.factor_mk] at hr
  have h₁ : resB ℓ 0 s b = coeffProj ℓ s a := hb
  have h₂ : resB ℓ 0 r b = coeffProj ℓ r a := hr
  exact (congrArg _ h₁.symm).trans ((Index.ringMap_precision ℓ ⦋0⦌ h b).trans h₂)

/-- Multiplication by the second-position image of a compatible scalar
preserves the compatible families on the first diagonal. -/
theorem powCompat_position_smul (hM : TowerAt M ℓ) (a : coeffA ℓ)
    (y : ∀ r, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y) :
    powCompat ℓ hM 1 (fun r => ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (coeffProj ℓ r a) • y r) := by
  intro r s h
  let α := cosimpMap R (precisionHom ℓ h)
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let B' := cosimp R (⟨ℓ, s⟩ : Chart R)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  have he : (α.app ⦋1⦌).hom ((edgePos B' 1).hom (coeffProj ℓ s a)) =
      (edgePos B 1).hom (coeffProj ℓ r a) :=
    (congrArg (fun k : B'.obj ⦋0⦌ ⟶ B.obj ⦋1⦌ => k.hom (coeffProj ℓ s a))
      (α.naturality θ)).trans (congrArg (edgePos B 1).hom (coeffProj_precision ℓ h a))
  exact (congrArg₂ (· • ·) he.symm (hy h)).trans
    (powTrans_smul ℓ hM 1 h _ _).symm

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The two last-position Jackson
derivatives commute on the tensor modules, dropping precision twice. -/
theorem last_diff_commute (L : LastOps M ℓ 0 0)
    (i j : Fin ℓ.generators.val.card) (r : ℕ+) (z : powModule M ℓ 1 (r + 1 + 1)) :
    L.diff i r (L.diff j (r + 1) z) = L.diff j r (L.diff i (r + 1) z) := by
  let B := cosimp R (⟨ℓ, r + 1 + 1⟩ : Chart R)
  let p := edgePos B 0
  let F := (L.diff i r).comp (L.diff j (r + 1))
  let G := (L.diff j r).comp (L.diff i (r + 1))
  change F z = G z
  refine pull_induction p.hom (systemModule M ℓ (r + 1 + 1))
    (P := fun w => F w = G w)
    (fun b v => ?_) (fun x y hx hy =>
      (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  have hs : ∃ b' : BV (labelPresentation ℓ) 1, resB ℓ 1 (r + 1 + 1) b' = b :=
    Index.res_surjective (⟨⟨ℓ, r + 1 + 1⟩, ⦋1⦌⟩ : Index R) b
  obtain ⟨b', rfl⟩ := hs
  change L.diff i r (L.diff j (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v)) =
    L.diff j r (L.diff i (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v))
  let U := (labelPresentation ℓ).blocks 1
  let d (i : Fin ℓ.generators.val.card) := fractionPartial U (finProdFinEquiv (Fin.last 1, i))
  let w := systemTrans M ℓ (show r + 1 ≤ r + 1 + 1 from Nat.le_succ (r + 1).val) v
  let w' := systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) w
  have e (i j : Fin ℓ.generators.val.card) :
      L.diff i r (L.diff j (r + 1) (pureB M ℓ 1 (r + 1 + 1) b' v)) =
        pureB M ℓ 1 r (d i (d j b')) w' :=
    (congrArg (L.diff i r) (L.diff_spec j (r + 1) b' v)).trans (L.diff_spec i r (d j b') w)
  exact (e i j).trans ((congrArg (fun b => pureB M ℓ 1 r b w')
    (fractionPartial_commute U (finProdFinEquiv (Fin.last 1, i))
      (finProdFinEquiv (Fin.last 1, j)) b')).trans (e j i).symm)

end

section
open Masullo.PartII.Chapter2
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {N : ModuleCat.{0} (B.obj ⦋0⦌)}

private theorem degree_pos_comp {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1))
    (j : Fin (b + 1)) (h : θ.toOrderHom i = j) :
    B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) ≫ B.map θ =
      B.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ j) := by
  subst j
  rw [← B.map_comp]
  rfl

private def degreePull {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1))
    (j : Fin (b + 1)) (h : θ.toOrderHom i = j) :
    pull B i N →ₛₗ[(B.map θ).hom] pull B j N :=
  pullBase (B.map θ).hom (congrArg CommRingCat.Hom.hom (degree_pos_comp θ i j h)) N

private theorem degreePull_gen {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1))
    (j : Fin (b + 1)) (h : θ.toOrderHom i = j) (v : N) :
    degreePull θ i j h (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N v) =
      pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ j)).hom N v :=
  pullBase_gen _ _ _ _

private theorem degreePull_comp {a b c : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (φ : ⦋b⦌ ⟶ ⦋c⦌)
    (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1))
    (h : θ.toOrderHom i = j) (h' : φ.toOrderHom j = k) (z : pull B i N) :
    degreePull φ j k h' (degreePull θ i j h z) =
      degreePull (θ ≫ φ) i k (show (θ ≫ φ).toOrderHom i = k from (congrArg φ.toOrderHom h).trans h') z := by
  let F := (degreePull (N := N) φ j k h').toAddMonoidHom.comp (degreePull θ i j h).toAddMonoidHom
  let G := (degreePull (N := N) (θ ≫ φ) i k ((congrArg φ.toOrderHom h).trans h')).toAddMonoidHom
  change F z = G z
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N
    (P := fun z => F z = G z) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  let x : pull B i N := pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N v
  let h'' : (θ ≫ φ).toOrderHom i = k := (congrArg φ.toOrderHom h).trans h'
  let d := degreePull (N := N) θ i j h
  let e := degreePull (N := N) φ j k h'
  let t := degreePull (N := N) (θ ≫ φ) i k h''
  let b' := (B.map θ).hom b
  have e₁ := (congrArg e (d.map_smulₛₗ b x)).trans (e.map_smulₛₗ b' (d x))
  have e₂ := (congrArg e (degreePull_gen θ i j h v)).trans (degreePull_gen φ j k h' v)
  have e₃ := (t.map_smulₛₗ b x).trans (congrArg ((B.map (θ ≫ φ)).hom b • ·)
    (degreePull_gen (θ ≫ φ) i k h'' v))
  have es := congrArg (fun t : B.obj ⦋a⦌ ⟶ B.obj ⦋c⦌ => t.hom b) (B.map_comp θ φ).symm
  exact e₁.trans ((congrArg₂ (· • ·) es e₂).trans e₃.symm)

private theorem degreePull_id {a : ℕ} (i : Fin (a + 1)) (z : pull B i N) :
    degreePull (𝟙 ⦋a⦌) i i rfl z = z := by
  let F := (degreePull (N := N) (𝟙 ⦋a⦌) i i rfl).toAddMonoidHom
  change F z = z
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N
    (P := fun z => F z = z) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans (congrArg₂ (· + ·) hx hy)) z
  let x : pull B i N := pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N v
  let d := degreePull (N := N) (𝟙 ⦋a⦌) i i rfl
  have es := congrArg (fun t : B.obj ⦋a⦌ ⟶ B.obj ⦋a⦌ => t.hom b) (B.map_id _)
  exact (d.map_smulₛₗ b x).trans (congrArg₂ (· • ·) es (degreePull_gen (𝟙 ⦋a⦌) i i rfl v))

private theorem degreePull_eq_pullTrans {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1))
    (j : Fin (b + 1)) (h : θ.toOrderHom i = j) (z : pull B i N) :
    degreePull θ i j h z =
      ((pullTrans B θ i N) ≪≫ pullCongr B h N).hom.hom (pullGen (B.map θ).hom (pull B i N) z) := by
  subst j
  let e := (pullTrans B θ i N).hom.hom
  let f := pullGen (B.map θ).hom (pull B i N)
  let F := (degreePull (N := N) θ i (θ.toOrderHom i) rfl).toAddMonoidHom
  let G := e.toAddMonoidHom.comp f.toAddMonoidHom
  change F z = G z
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N
    (P := fun w => F w = G w) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  let x : pull B i N := pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N v
  let d := degreePull (N := N) θ i (θ.toOrderHom i) rfl
  let b' := (B.map θ).hom b
  have h := degreePull_gen θ i (θ.toOrderHom i) rfl v
  have he := (congrArg e (f.map_smulₛₗ b x)).trans (e.map_smul b' (f x))
  exact (d.map_smulₛₗ b x).trans ((congrArg (b' • ·) (h.trans (pullComp_gen_hom _ _ _ _ N v).symm)).trans he.symm)

private theorem stratAlong_gen (ε : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) (i j : Fin 3) (hi : θ.toOrderHom 1 = i) (hj : θ.toOrderHom 0 = j) (v : N) :
    (pullCongr B hi.symm N ≪≫ stratAlong B ε θ ≪≫ pullCongr B hj N).hom.hom
      (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)).hom N v) =
      degreePull θ 0 j hj (ε.hom.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)) := by
  subst i j
  have h := pullComp_gen_inv (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (B.map θ)
    (B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 1))) (degree_pos_comp θ 1 _ rfl) N v
  have e := Masullo.PartII.Chapter2.pullMap_gen (B.map θ).hom ε.hom
    (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)
  exact (congrArg (fun z => (pullTrans B θ 0 N).hom.hom (((extendScalars (B.map θ).hom).map ε.hom).hom z)) h).trans
    ((congrArg (pullTrans B θ 0 N).hom.hom e).trans (degreePull_eq_pullTrans θ 0 _ rfl _).symm)

private theorem cocycle_gen (ε : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N)
    (hc : StratCocycle B ε) (v : N) :
    degreePull (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) (0 : Fin 3) (by decide)
      (ε.hom.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)) =
      (stratEps01 B ε).hom.hom (degreePull (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) (1 : Fin 3) (by decide)
        (ε.hom.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v))) := by
  let z := pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).hom N v
  have h := congrArg (fun f => f.hom z) hc
  have h₁ := stratAlong_gen ε (SimplexCategory.δ (1 : Fin 3)) 2 0 (by decide) (by decide) v
  have h₂ := stratAlong_gen ε (SimplexCategory.δ (0 : Fin 3)) 2 1 (by decide) (by decide) v
  exact h₁.symm.trans (h.symm.trans (congrArg (stratEps01 B ε).hom.hom h₂))

end

section
open Masullo.PartII.Chapter2 Masullo.ADII.Scholze.RelativeNerve
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R)

private def degreeLabels {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    Fin ((a + 1) * ℓ.generators.val.card) → Fin ((b + 1) * ℓ.generators.val.card) :=
  fun t => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)

private theorem degreeLabels_eq {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (r : ℕ+) :
    Index.Hom.labels (Index.degMap R (⟨ℓ, r⟩ : Chart R) θ) = degreeLabels ℓ θ := by
  funext t
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
  exact (labels_deg ℓ r θ j v).trans (by simp only [degreeLabels, Equiv.symm_apply_apply])

private theorem degreeFrac_exists {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ g : PresentationMap ((labelPresentation ℓ).blocks a).toAmbient ((labelPresentation ℓ).blocks a).J
      ((labelPresentation ℓ).blocks b).toAmbient ((labelPresentation ℓ).blocks b).J,
      g.toRingHom = (MvPolynomial.rename (degreeLabels ℓ θ) (R := S)).toRingHom := by
  obtain ⟨g, h, _⟩ := Index.ringMap_spec (Index.degMap R (⟨ℓ, 1⟩ : Chart R) θ)
  exact ⟨g, h.trans (congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) (degreeLabels_eq ℓ θ 1))⟩

private def degreeFrac {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) : BV (labelPresentation ℓ) a →+* BV (labelPresentation ℓ) b :=
  ToricPresentation.fractionalMap (degreeFrac_exists ℓ θ).choose

private theorem degree_res {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (r : ℕ+) (x : BV (labelPresentation ℓ) a) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map θ).hom (resB ℓ a r x) = resB ℓ b r (degreeFrac ℓ θ x) := by
  obtain ⟨g, hg, he⟩ := Index.ringMap_spec (Index.degMap R (⟨ℓ, r⟩ : Chart R) θ)
  have eq : g = (degreeFrac_exists ℓ θ).choose := presentationMap_ext (hg.trans
    ((congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) (degreeLabels_eq ℓ θ r)).trans
      (degreeFrac_exists ℓ θ).choose_spec.symm))
  subst g
  exact he x

private theorem degreeFrac_partial (θ : ⦋1⦌ ⟶ ⦋2⦌) (h₀ : θ.toOrderHom 0 ≠ 2) (h₁ : θ.toOrderHom 1 = 2)
    (i : Fin ℓ.generators.val.card) (x : BV (labelPresentation ℓ) 1) :
    degreeFrac ℓ θ (fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i)) x) =
      fractionPartial ((labelPresentation ℓ).blocks 2) (finProdFinEquiv (Fin.last 2, i)) (degreeFrac ℓ θ x) := by
  refine fractional_rename_partial ((labelPresentation ℓ).blocks 1) ((labelPresentation ℓ).blocks 2)
    (degreeFrac_exists ℓ θ).choose (degreeLabels ℓ θ) (degreeFrac_exists ℓ θ).choose_spec _ _ ?_ x
  intro t
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [degreeLabels, Equiv.symm_apply_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
  fin_cases j
  · exact ⟨fun h => (h₀ h.1).elim, fun h => (by decide : (0 : Fin 2) ≠ 1) h.1 |>.elim⟩
  · exact ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨h₁, h.2⟩⟩

private theorem degreeFrac_init : degreeFrac ℓ (SimplexCategory.δ (2 : Fin 3)) = initMap (labelPresentation ℓ) 1 := by
  have h : degreeLabels ℓ (SimplexCategory.δ (2 : Fin 3)) = initLabels (e := ℓ.generators.val.card) 1 := by
    funext t
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
    simp only [degreeLabels, initLabels, Equiv.symm_apply_apply]
    exact congrArg (fun j => finProdFinEquiv (j, v)) (by fin_cases j <;> rfl)
  exact congrArg ToricPresentation.fractionalMap (presentationMap_ext
    ((degreeFrac_exists ℓ _).choose_spec.trans ((congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) h).trans
      (exists_initMap (labelPresentation ℓ) 1).choose_spec.symm)))

private theorem init_partial_zero (i : Fin ℓ.generators.val.card) (b : BV (labelPresentation ℓ) 1) :
    fractionPartial ((labelPresentation ℓ).blocks 2) (finProdFinEquiv (Fin.last 2, i))
      (initMap (labelPresentation ℓ) 1 b) = 0 := by
  let U := labelPresentation ℓ
  let V := U.blocks 2
  let g := (exists_initMap U 1).choose
  let j := finProdFinEquiv (Fin.last 2, i)
  have hd (x : P[(1 + 1) * ℓ.generators.val.card]) :
      fractionPartial V j (algebraMap P[(2 + 1) * ℓ.generators.val.card] (V.toAmbient.Bf V.J) (g.toRingHom x)) = 0 := by
    rw [fractionPartial_coeff, show g.toRingHom = _ from (exists_initMap U 1).choose_spec]
    have hs : (jacksonShift j).comp (MvPolynomial.rename (initLabels (e := ℓ.generators.val.card) 1) (R := S)) =
        MvPolynomial.rename (initLabels 1) := by
      apply MvPolynomial.algHom_ext
      intro t
      have hn : initLabels (e := ℓ.generators.val.card) 1 t ≠ j := fun h =>
        Fin.castSucc_ne_last _ (Prod.mk.inj (finProdFinEquiv.injective h)).1
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift,
        MvPolynomial.aeval_X, ite_eq_right hn]
    have H := jacksonPolynomial_difference j (MvPolynomial.rename (initLabels 1) x)
    rw [show jacksonShift j (MvPolynomial.rename (initLabels 1) x) = _
      from DFunLike.congr_fun hs x, sub_self, mul_eq_zero] at H
    exact (congrArg (algebraMap _ _) (H.resolve_left (mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by
        simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ)))) (MvPolynomial.X_ne_zero _)))).trans (map_zero _)
  obtain ⟨z, hz, x, hx⟩ := exists_clear (U.blocks 1) b
  have he := congrArg (ToricPresentation.fractionalMap g) hx
  erw [map_mul, fractional_coeff, fractional_coeff] at he
  have hh := congrArg (fractionPartial V j) he
  erw [fractionPartial_mul, hd, hd, zero_mul, mul_zero, add_zero, zero_add] at hh
  exact regular_coefficient V _ (g.maps_adamsDenoms hz) (hh.trans (mul_zero _).symm)
end

section
open Masullo.PartII.Chapter2 Masullo.ADII.Scholze.RelativeNerve
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private def edgeToTriple (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : θ.toOrderHom 0 = 0) (r : ℕ+) :
    powModule M ℓ 1 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map θ).hom] powModule M ℓ 2 r :=
  degreePull θ 0 0 h

private theorem edgeToTriple_pure (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : θ.toOrderHom 0 = 0) (r : ℕ+)
    (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ r) :
    edgeToTriple ℓ θ h r (pureB M ℓ 1 r b v) = pureB M ℓ 2 r (degreeFrac ℓ θ b) v := by
  let d := edgeToTriple (M := M) ℓ θ h r
  have hg : d (powUnit M ℓ 1 r v) = powUnit M ℓ 2 r v :=
    degreePull_gen (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (N := systemModule M ℓ r) θ 0 0 h v
  exact (d.map_smulₛₗ (resB ℓ 1 r b) (powUnit M ℓ 1 r v)).trans
    (congrArg₂ (· • ·) (degree_res ℓ θ r b) hg)

private theorem last_diff_face (L : LastOps M ℓ 0 0) (K : LastOps M ℓ 1 1)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : θ.toOrderHom 0 = 0) (h' : θ.toOrderHom 1 = 2)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (y : powModule M ℓ 1 (r + 1)) :
    K.diff i r (edgeToTriple ℓ θ h (r + 1) y) = edgeToTriple ℓ θ h r (L.diff i r y) := by
  let F := (K.diff i r).comp (edgeToTriple (M := M) ℓ θ h (r + 1)).toAddMonoidHom
  let G := (edgeToTriple (M := M) ℓ θ h r).toAddMonoidHom.comp (L.diff i r)
  change F y = G y
  let B := cosimp R (⟨ℓ, r + 1⟩ : Chart R)
  refine pull_induction (edgePos B 0).hom (systemModule M ℓ (r + 1))
    (P := fun z => F z = G z) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) y
  obtain ⟨b', rfl⟩ := (show ∃ b' : BV (labelPresentation ℓ) 1, resB ℓ 1 (r + 1) b' = b from
    Index.res_surjective (⟨⟨ℓ, r + 1⟩, ⦋1⦌⟩ : Index R) b)
  let v' := systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v
  let D := fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))
  let D' := fractionPartial ((labelPresentation ℓ).blocks 2) (finProdFinEquiv (Fin.last 2, i))
  have e₁ : F (pureB M ℓ 1 (r + 1) b' v) = pureB M ℓ 2 r (D' (degreeFrac ℓ θ b')) v' :=
    (congrArg (K.diff i r) (edgeToTriple_pure ℓ θ h (r + 1) b' v)).trans
      (K.diff_spec i r (degreeFrac ℓ θ b') v)
  have e₂ : G (pureB M ℓ 1 (r + 1) b' v) = pureB M ℓ 2 r (degreeFrac ℓ θ (D b')) v' :=
    (congrArg (edgeToTriple ℓ θ h r) (L.diff_spec i r b' v)).trans
      (edgeToTriple_pure ℓ θ h r (D b') v')
  exact e₁.trans ((congrArg (fun b => pureB M ℓ 2 r b v')
    (degreeFrac_partial ℓ θ (h ▸ (by decide : (0 : Fin 3) ≠ 2)) h' i b').symm).trans e₂.symm)

private theorem last_diff_earlier (hM : TowerAt M ℓ) (K : LastOps M ℓ 1 1)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (a : BV (labelPresentation ℓ) 1)
    (y : powModule M ℓ 1 (r + 1)) :
    let B := cosimp R (⟨ℓ, r + 1⟩ : Chart R)
    let B' := cosimp R (⟨ℓ, r⟩ : Chart R)
    let θ := SimplexCategory.δ (0 : Fin 3)
    let φ := SimplexCategory.δ (2 : Fin 3)
    let D := fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))
    K.diff i r ((B.map θ).hom (resB ℓ 1 (r + 1) a) • edgeToTriple ℓ φ (by decide) (r + 1) y) =
      (B'.map θ).hom (resB ℓ 1 r (D a)) • edgeToTriple ℓ φ (by decide) r
        (powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) y) := by
  intro B B' θ φ D
  let hrs : r ≤ r + 1 := Nat.le_succ _
  let U := labelPresentation ℓ
  let a' : BV U 2 := degreeFrac ℓ θ a
  let da : BV U 2 := degreeFrac ℓ θ (D a)
  let F := (K.diff i r).comp ((smulAddHom _ (powModule M ℓ 2 (r + 1)) ((B.map θ).hom (resB ℓ 1 (r + 1) a))).comp
    (edgeToTriple (M := M) ℓ φ (by decide) (r + 1)).toAddMonoidHom)
  let G := (smulAddHom _ (powModule M ℓ 2 r) ((B'.map θ).hom (resB ℓ 1 r (D a)))).comp
    ((edgeToTriple (M := M) ℓ φ (by decide) r).toAddMonoidHom.comp (powTransAdd ℓ hM 1 hrs))
  change F y = G y
  refine pull_induction (edgePos B 0).hom (systemModule M ℓ (r + 1))
    (P := fun z => F z = G z) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) y
  obtain ⟨b', rfl⟩ := (show ∃ b' : BV U 1, resB ℓ 1 (r + 1) b' = b from
    Index.res_surjective (⟨⟨ℓ, r + 1⟩, ⦋1⦌⟩ : Index R) b)
  let v' := systemTrans M ℓ hrs v
  let D' : BV U 2 →+ BV U 2 := (fractionPartial (U.blocks 2) (finProdFinEquiv (Fin.last 2, i))).toAddMonoidHom
  let b'' : BV U 2 := degreeFrac ℓ φ b'
  have hb : D' b'' = 0 := (congrArg (fun f : BV U 1 →+* BV U 2 => D' (f b')) (degreeFrac_init ℓ)).trans
    (init_partial_zero ℓ i b')
  have ha : D' a' = da := (degreeFrac_partial ℓ θ (by decide) (by decide) i a).symm
  let k : BV U 2 := algebraMap P[(2 + 1) * ℓ.generators.val.card] (BV U 2)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 2, i)))
  have hd : D' (a' * b'') = da * b'' := by
    have hmul : D' (a' * b'') = D' a' * b'' + (a' + k * D' a') * D' b'' := fractionPartial_mul _ _ _ _
    rw [ha, hb, mul_zero, add_zero] at hmul
    exact hmul
  have e₁ : F (pureB M ℓ 1 (r + 1) b' v) = pureB M ℓ 2 r (da * b'') v' := by
    have h₁ := congrArg₂ (· • ·) (degree_res ℓ θ (r + 1) a) (edgeToTriple_pure ℓ φ (by decide) (r + 1) b' v)
    exact (congrArg (K.diff i r) (h₁.trans (pureB_mul ℓ 2 (r + 1) a' b'' v).symm)).trans
      ((K.diff_spec i r (a' * b'') v).trans (congrArg (fun b => pureB M ℓ 2 r b v') hd))
  have e₂ : G (pureB M ℓ 1 (r + 1) b' v) = pureB M ℓ 2 r (da * b'') v' :=
    (congrArg₂ (· • ·) (degree_res ℓ θ r (D a))
      ((congrArg (edgeToTriple ℓ φ (by decide) r) (powTrans_pure ℓ hM 1 hrs b' v)).trans
        (edgeToTriple_pure ℓ φ (by decide) r b' v'))).trans (pureB_mul ℓ 2 r da b'' v').symm
  exact e₁.trans e₂.symm
end

section
open Masullo.PartII.Chapter2 Masullo.ADII.Scholze.RelativeNerve
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private def collapseTriple (r : ℕ+) :
    powModule M ℓ 2 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (1 : Fin 2))).hom]
      powModule M ℓ 1 r :=
  degreePull (SimplexCategory.σ (1 : Fin 2)) 0 0 (by decide)

private theorem collapse_face (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : θ.toOrderHom 0 = 0)
    (h' : θ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌) (r : ℕ+)
    (z : powModule M ℓ 1 r) : collapseTriple ℓ r (edgeToTriple ℓ θ h r z) = z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let σ := SimplexCategory.σ (1 : Fin 2)
  have e := degreePull_comp (B := B) θ σ (0 : Fin 2) 0 0 h (by decide) z
  have h₁ : ∀ (ψ : ⦋1⦌ ⟶ ⦋1⦌) (hp : ψ.toOrderHom 0 = 0), ψ = 𝟙 ⦋1⦌ →
      degreePull (B := B) ψ 0 0 hp z = z := by
    rintro _ _ rfl
    exact degreePull_id 0 z
  exact e.trans (h₁ (θ ≫ σ) _ h')

private def fromVertexOne (r : ℕ+) :
    powModule M ℓ 0 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom]
      pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) :=
  degreePull (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 1 rfl

private theorem last_eval_pureB (L : LastOps M ℓ 0 0) (r : ℕ+) (b : BV (labelPresentation ℓ) 1)
    (v : systemModule M ℓ r) :
    L.ev r (pureB M ℓ 1 r b v) =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom (resB ℓ 1 r b) •
        powUnit M ℓ 0 r v := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let d := degreePull (B := B) (N := systemModule M ℓ r) (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide)
  have e : L.ev r (pureB M ℓ 1 r b v) = d (pureB M ℓ 1 r b v) := last_eval ℓ L r _
  have hg : d (powUnit M ℓ 1 r v) = powUnit M ℓ 0 r v :=
    degreePull_gen (B := B) (N := systemModule M ℓ r) (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide) v
  exact e.trans ((d.map_smulₛₗ (resB ℓ 1 r b) (powUnit M ℓ 1 r v)).trans
    (congrArg ((B.map (SimplexCategory.σ (0 : Fin 1))).hom (resB ℓ 1 r b) • ·) hg))

private def edgeToMiddle (r : ℕ+) :
    powModule M ℓ 1 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.δ (0 : Fin 3))).hom]
      pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 3) (systemModule M ℓ r) :=
  degreePull (SimplexCategory.δ (0 : Fin 3)) 0 1 (by decide)

variable (X : Stratified R)

private def finiteEdgeValue (r : ℕ+) (v : systemModule X.M ℓ r) : powModule X.M ℓ 1 r :=
  (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r v)

private theorem finiteEdgeValue_compat {r s : ℕ+} (h : r ≤ s) (v : systemModule X.M ℓ s) :
    powTrans ℓ (TowerAt.of_finiteCartesian X.cart ℓ) 1 h (finiteEdgeValue ℓ X s v) =
      finiteEdgeValue ℓ X r (systemTrans X.M ℓ h v) := by
  let α := cosimpMap R (precisionHom ℓ h)
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let P := systemModule X.M ℓ s
  let Q := systemModule X.M ℓ r
  let adj := extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (X.M.map (precisionHom ℓ h).op)
  have hb : bc.hom (pullGen (α.app ⦋0⦌).hom P v) = systemTrans X.M ℓ h v :=
    (extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (extendScalars (B.map θ).hom).map bc
  have he := (congrArg b.hom (swap_gen α 1 P v)).trans
    (congrArg (fun w : Q => pullUnitOne X.M ℓ r w) hb)
  let z := pullGen (α.app ⦋1⦌).hom (pull (cosimp R (⟨ℓ, s⟩ : Chart R)) (1 : Fin 2) P)
    (pullUnitOne X.M ℓ s v)
  have hn := congrArg (fun f => f.hom z) (X.natural (precisionHom ℓ h))
  exact hn.symm.trans (congrArg (X.strat ⟨ℓ, r⟩).ε.hom.hom he)

private theorem finiteEdgeValue_cocycle (r : ℕ+) (v : systemModule X.M ℓ r) :
    edgeToTriple ℓ (SimplexCategory.δ (1 : Fin 3)) (by decide) r (finiteEdgeValue ℓ X r v) =
      (stratEps01 (cosimp R (⟨ℓ, r⟩ : Chart R)) (X.strat ⟨ℓ, r⟩).ε).hom.hom
        (edgeToMiddle ℓ r (finiteEdgeValue ℓ X r v)) :=
  cocycle_gen (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (N := systemModule X.M ℓ r)
    (X.strat ⟨ℓ, r⟩).ε (X.strat ⟨ℓ, r⟩).cocycle v

private theorem differentiated_composition (L : LastOps X.M ℓ 0 0) (K : LastOps X.M ℓ 1 1)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (z : powModule X.M ℓ 1 (r + 1)) :
    collapseTriple ℓ r (K.diff i r ((stratEps01 (cosimp R (⟨ℓ, r + 1⟩ : Chart R))
      (X.strat ⟨ℓ, r + 1⟩).ε).hom.hom
        (edgeToMiddle ℓ (r + 1) z))) =
      (X.strat ⟨ℓ, r⟩).ε.hom.hom (fromVertexOne ℓ r (L.ev r (L.diff i r z))) := by
  let B := cosimp R (⟨ℓ, r + 1⟩ : Chart R)
  let B' := cosimp R (⟨ℓ, r⟩ : Chart R)
  let θ := SimplexCategory.δ (0 : Fin 3)
  let φ := SimplexCategory.δ (2 : Fin 3)
  let σ := SimplexCategory.σ (1 : Fin 2)
  let τ := SimplexCategory.σ (0 : Fin 1)
  let p := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let N := systemModule X.M ℓ (r + 1)
  let ε := (X.strat ⟨ℓ, r + 1⟩).ε
  let ε' := (X.strat ⟨ℓ, r⟩).ε
  let e := (stratEps01 B ε).hom.hom
  let d := edgeToMiddle (M := X.M) ℓ (r + 1)
  let F := (collapseTriple (M := X.M) ℓ r).toAddMonoidHom.comp ((K.diff i r).comp
    (e.toAddMonoidHom.comp d.toAddMonoidHom))
  let G := ε'.hom.hom.toAddMonoidHom.comp ((fromVertexOne (M := X.M) ℓ r).toAddMonoidHom.comp
    ((L.ev r).comp (L.diff i r)))
  change F z = G z
  refine pull_induction (edgePos B 0).hom N (P := fun z => F z = G z) (fun b v => ?_)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add x y).symm)) z
  obtain ⟨a, rfl⟩ := (show ∃ a : BV (labelPresentation ℓ) 1, resB ℓ 1 (r + 1) a = b from
    Index.res_surjective (⟨⟨ℓ, r + 1⟩, ⦋1⦌⟩ : Index R) b)
  let a' := fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i)) a
  let v' := systemTrans X.M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v
  let b' := (B.map θ).hom (resB ℓ 1 (r + 1) a)
  let b'' := (B'.map θ).hom (resB ℓ 1 r a')
  let u := finiteEdgeValue ℓ X (r + 1) v
  let u' := finiteEdgeValue ℓ X r v'
  have hgen : e (d (powUnit X.M ℓ 1 (r + 1) v)) = edgeToTriple ℓ φ (by decide) (r + 1) u :=
    (congrArg e (degreePull_gen (B := B) (N := N) θ 0 1 (by decide) v)).trans
      (stratAlong_gen (B := B) (N := N) ε φ 1 0 (by decide) (by decide) v)
  have he : e (d (pureB X.M ℓ 1 (r + 1) a v)) = b' • edgeToTriple ℓ φ (by decide) (r + 1) u :=
    (congrArg e (d.map_smulₛₗ (resB ℓ 1 (r + 1) a) (powUnit X.M ℓ 1 (r + 1) v))).trans
      ((e.map_smul b' _).trans (congrArg (b' • ·) hgen))
  have hd := last_diff_earlier ℓ (TowerAt.of_finiteCartesian X.cart ℓ) K i r a u
  have hc : collapseTriple ℓ r (edgeToTriple ℓ φ (by decide) r
      (powTrans ℓ (TowerAt.of_finiteCartesian X.cart ℓ) 1 (show r ≤ r + 1 from Nat.le_succ r.val) u)) = u' :=
    (collapse_face ℓ φ (by decide) (by decide) r _).trans (finiteEdgeValue_compat ℓ X _ v)
  have h₁ : F (pureB X.M ℓ 1 (r + 1) a v) = (B'.map σ).hom b'' • u' :=
    (congrArg (fun z => collapseTriple ℓ r (K.diff i r z)) he).trans
      ((congrArg (collapseTriple ℓ r) hd).trans
        (((collapseTriple (M := X.M) ℓ r).map_smulₛₗ b'' _).trans
          (congrArg ((B'.map σ).hom b'' • ·) hc)))
  let a₀ := (B'.map τ).hom (resB ℓ 1 r a')
  let a₁ := (B'.map p).hom a₀
  have h₂ : G (pureB X.M ℓ 1 (r + 1) a v) = a₁ • u' := by
    have hd := (congrArg (L.ev r) (L.diff_spec i r a v)).trans (last_eval_pureB ℓ L r a' v')
    have hm := (fromVertexOne (M := X.M) ℓ r).map_smulₛₗ a₀ (powUnit X.M ℓ 0 r v')
    have he := congrArg (a₁ • ·) (degreePull_gen (B := B') (N := systemModule X.M ℓ r) p 0 1 rfl v')
    exact (congrArg (fun z => ε'.hom.hom (fromVertexOne ℓ r z)) hd).trans
      ((congrArg ε'.hom.hom (hm.trans he)).trans (ε'.hom.hom.map_smul a₁ _))
  have hmap : B'.map θ ≫ B'.map σ = B'.map τ ≫ B'.map p := by
    rw [← B'.map_comp, ← B'.map_comp]
    exact congrArg B'.map (by decide : θ ≫ σ = τ ≫ p)
  have hscalar : (B'.map σ).hom b'' = a₁ :=
    congrArg (fun f : B'.obj ⦋1⦌ ⟶ B'.obj ⦋1⦌ => f.hom (resB ℓ 1 r a')) hmap
  exact h₁.trans ((congrArg (· • u') hscalar).trans h₂.symm)

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.7), pp. 61–62.
Differentiating the cocycle in the last position and then evaluating on the middle
position transports the first diagonal derivative by the edge isomorphism. -/
theorem differentiated_edge_cocycle (L : LastOps X.M ℓ 0 0)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (v : systemModule X.M ℓ (r + 1))
    (x : systemModule X.M ℓ r)
    (hx : L.ev r (L.diff i r ((X.strat ⟨ℓ, r + 1⟩).ε.hom.hom (pullUnitOne X.M ℓ (r + 1) v))) =
      powUnit X.M ℓ 0 r x) :
    L.diff i r ((X.strat ⟨ℓ, r + 1⟩).ε.hom.hom (pullUnitOne X.M ℓ (r + 1) v)) =
      (X.strat ⟨ℓ, r⟩).ε.hom.hom (pullUnitOne X.M ℓ r x) := by
  obtain ⟨K⟩ := lastOps_exists (M := X.M) (ℓ := ℓ) 1 1
  let y := finiteEdgeValue ℓ X (r + 1) v
  let θ := SimplexCategory.δ (1 : Fin 3)
  have h₁ : collapseTriple ℓ r (K.diff i r (edgeToTriple ℓ θ (by decide) (r + 1) y)) = L.diff i r y :=
    (congrArg (collapseTriple ℓ r) (last_diff_face ℓ L K θ (by decide) (by decide) i r y)).trans
      (collapse_face ℓ θ (by decide) (by decide) r _)
  have h₂ := congrArg (fun z => collapseTriple ℓ r (K.diff i r z)) (finiteEdgeValue_cocycle ℓ X (r + 1) v)
  have h₃ := differentiated_composition ℓ X L K i r y
  let ε' := (X.strat ⟨ℓ, r⟩).ε
  have h₄ := (congrArg (fun z => ε'.hom.hom (fromVertexOne ℓ r z)) hx).trans
    (congrArg ε'.hom.hom (degreePull_gen (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (N := systemModule X.M ℓ r)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 1 rfl x))
  exact h₁.symm.trans (h₂.trans (h₃.trans h₄))
end
end Masullo.Complete.Crystals
