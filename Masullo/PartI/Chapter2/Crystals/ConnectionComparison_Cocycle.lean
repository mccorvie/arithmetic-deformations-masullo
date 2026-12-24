module

public import Masullo.PartI.Chapter2.Crystals.Systems
public import Masullo.PartI.Chapter2.Crystals.EdgeCoherence
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.CrystallineSite.Diagram
public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Last-position differentiation of families of edge maps, for Complete Theorem
I.2.2.3.3, p. 62. -/

noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site Masullo.Complete.Globalisation
  Masullo.PartII.Chapter2 Masullo.ADII.Scholze.RelativeNerve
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


end

private def edgePos (B : SimplexCategory ⥤ CommRingCat.{0}) (i : Fin 2) :=
  B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (ℓ : Label R)
private def resB (a : ℕ) (r : ℕ+) : BV (labelPresentation ℓ) a →+* (cosimp R ⟨ℓ, r⟩).obj ⦋a⦌ :=
  Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)
end

section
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

end

section
variable {A B : CommRingCat.{0}}
private theorem cast_gen (f g : A ⟶ B) (h : f = g) (M : ModuleCat.{0} A) (v : M) :
    (eqToIso (congrArg (fun f : A ⟶ B => (extendScalars f.hom).obj M) h)).hom
      (pullGen f.hom M v) = pullGen g.hom M v := by
  subst g
  rfl

/-- The base-change permutation of two scalar extensions on a pure generator. -/
public theorem comparison_swap_gen {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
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
  have he := congrArg b.hom (comparison_swap_gen α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M ℓ a r w) hbc)

private def powTransAdd (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s) :
    powModule M ℓ a s →+ powModule M ℓ a r :=
  ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := M.obj (op ⟨ℓ, s⟩))
    (0 : Fin (a + 1)) ≪≫ pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1))
      (@asIso _ _ _ _ _ (hM.bc h))).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom).unit.app
      (powModule M ℓ a s)).hom.toAddMonoidHom)

private theorem powTransAdd_apply (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (z : powModule M ℓ a s) : powTransAdd ℓ hM a h z = powTrans ℓ hM a h z := rfl

/-- Reduction of precision on a tensor module is semilinear. -/
private theorem comparison_powTrans_smul (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : (cosimp R (⟨ℓ, s⟩ : Chart R)).obj ⦋a⦌) (v : powModule M ℓ a s) :
    powTrans ℓ hM a h (b • v) =
      ((cosimpMap R (precisionHom ℓ h)).app ⦋a⦌).hom b • powTrans ℓ hM a h v := by
  let α := cosimpMap R (precisionHom ℓ h)
  let f := (α.app ⦋a⦌).hom
  let u := ((extendRestrictScalarsAdj f).unit.app (powModule M ℓ a s)).hom
  let e := (pullSwap α (M' := M.obj (op ⟨ℓ, s⟩)) (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin (a + 1)) (@asIso _ _ _ _ _ (hM.bc h))).hom.hom
  exact (congrArg e (u.map_smul b v)).trans (e.map_smul (f b) (u v))

/-- Reduction of precision on a pure tensor preserves its fractional scalar. -/
public theorem comparison_powTrans_pure (hM : TowerAt M ℓ) (a : ℕ) {r s : ℕ+} (h : r ≤ s)
    (b : BV (labelPresentation ℓ) a) (v : systemModule M ℓ s) :
    powTrans ℓ hM a h (pureB M ℓ a s b v) =
      pureB M ℓ a r b (systemTrans M ℓ h v) :=
  (comparison_powTrans_smul ℓ hM a h (resB ℓ a s b) (powUnit M ℓ a s v)).trans
    (congrArg₂ (· • ·) (Index.ringMap_precision ℓ ⦋a⦌ h b) (powTrans_unit ℓ hM a h v))

private theorem pureB_mul (a : ℕ) (r : ℕ+) (b d : BV (labelPresentation ℓ) a)
    (v : systemModule M ℓ r) :
    pureB M ℓ a r (b * d) v = resB ℓ a r b • pureB M ℓ a r d v :=
  (congrArg (fun z => z • powUnit M ℓ a r v) ((resB ℓ a r).map_mul b d)).trans (mul_smul _ _ _)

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

private theorem edgeAlong_gen {a : ℕ} (ε : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (θ : ⦋1⦌ ⟶ ⦋a⦌) (i j : Fin (a + 1)) (hi : θ.toOrderHom 1 = i) (hj : θ.toOrderHom 0 = j) (v : N) :
    (edgeHomAlong θ j i hj hi ε).hom
      (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)).hom N v) =
      degreePull θ 0 j hj (ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)) := by
  subst i j
  have h := pullComp_gen_inv (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (B.map θ)
    (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (θ.toOrderHom 1))) (degree_pos_comp θ 1 _ rfl) N v
  have e := Masullo.PartII.Chapter2.pullMap_gen (B.map θ).hom ε
    (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)
  exact (congrArg (fun z => (pullTrans B θ 0 N).hom.hom (((extendScalars (B.map θ).hom).map ε).hom z)) h).trans
    ((congrArg (pullTrans B θ 0 N).hom.hom e).trans (degreePull_eq_pullTrans θ 0 _ rfl _).symm)
private theorem pull_comp_ext {A T : Type} [CommRing A] [CommRing T]
    (p : A →+* T) (N : ModuleCat.{0} A) (L Q : ModuleCat.{0} T)
    (f : Pull p N ⟶ L) (g : L ⟶ Q) (k : Pull p N ⟶ Q)
    (h : ∀ v, g.hom (f.hom (pullGen p N v)) = k.hom (pullGen p N v)) : f ≫ g = k :=
  pull_hom_ext h

private theorem edgeHom_comp_eq_of_sections {a : ℕ}
    (θ φ ψ : ⦋1⦌ ⟶ ⦋a⦌) (i j k : Fin (a + 1))
    (hθ₀ : θ.toOrderHom 0 = j) (hθ₁ : θ.toOrderHom 1 = k)
    (hφ₀ : φ.toOrderHom 0 = i) (hφ₁ : φ.toOrderHom 1 = j)
    (hψ₀ : ψ.toOrderHom 0 = i) (hψ₁ : ψ.toOrderHom 1 = k)
    (ε : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (h : ∀ v : N,
      (edgeHomAlong φ i j hφ₀ hφ₁ ε).hom
        (degreePull θ 0 j hθ₀
          (ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v))) =
      degreePull ψ 0 i hψ₀
        (ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v))) :
    edgeHomAlong θ j k hθ₀ hθ₁ ε ≫ edgeHomAlong φ i j hφ₀ hφ₁ ε =
      edgeHomAlong ψ i k hψ₀ hψ₁ ε := by
  let p := (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)).hom
  let f : Pull p N ⟶ pull B j N := edgeHomAlong θ j k hθ₀ hθ₁ ε
  let g := edgeHomAlong φ i j hφ₀ hφ₁ ε
  let k' : Pull p N ⟶ pull B i N := edgeHomAlong ψ i k hψ₀ hψ₁ ε
  refine pull_comp_ext p N (pull B j N) (pull B i N) f g k' ?_
  intro v
  let z : Pull p N := pullGen p N v
  let u := ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v)
  have h₁ : f.hom z = degreePull (B := B) (N := N) θ 0 j hθ₀ u :=
    edgeAlong_gen ε θ k j hθ₁ hθ₀ v
  have h₂ : k'.hom z = degreePull (B := B) (N := N) ψ 0 i hψ₀ u :=
    edgeAlong_gen ε ψ k i hψ₁ hψ₀ v
  have h₃ : g.hom (f.hom z) = k'.hom z :=
    (congrArg g.hom h₁).trans ((h v).trans h₂.symm)
  simpa only [z] using h₃

private theorem cocycle_gen_of_eq (ε : pull B (1 : Fin 2) N ⟶ pull B (0 : Fin 2) N)
    (h : ∀ v : N,
      (edgeHomAlong (SimplexCategory.δ (2 : Fin 3)) 0 1 (by decide) (by decide) ε).hom
        (degreePull (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) (1 : Fin 3) (by decide)
          (ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v))) =
      degreePull (SimplexCategory.δ (1 : Fin 3)) (0 : Fin 2) (0 : Fin 3) (by decide)
        (ε.hom (pullGen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom N v))) :
    EdgeHomCocycle ε := by
  exact edgeHom_comp_eq_of_sections (SimplexCategory.δ (0 : Fin 3))
    (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (1 : Fin 3))
    0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ε h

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
      ((congrArg (edgeToTriple ℓ φ (by decide) r) (comparison_powTrans_pure ℓ hM 1 hrs b' v)).trans
        (edgeToTriple_pure ℓ φ (by decide) r b' v'))).trans (pureB_mul ℓ 2 r da b'' v').symm
  exact e₁.trans e₂.symm
end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem degreeFrac_scalar {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (p : S) :
    degreeFrac ℓ θ (scalarB (labelPresentation ℓ) a p) = scalarB (labelPresentation ℓ) b p := by
  let U := labelPresentation ℓ
  let g := (degreeFrac_exists ℓ θ).choose
  have h := (degreeFrac_exists ℓ θ).choose_spec
  exact (fractional_coeff g (algebraMap S P[(a + 1) * ℓ.generators.val.card] p)).trans
    (congrArg (algebraMap P[(b + 1) * ℓ.generators.val.card] (BV U b))
      ((RingHom.congr_fun h _).trans ((MvPolynomial.rename (degreeLabels ℓ θ)).commutes p)))

private theorem degreeFrac_var {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (j : Fin (a + 1))
    (v : Fin ℓ.generators.val.card) :
    degreeFrac ℓ θ (varB (labelPresentation ℓ) a j v) =
      varB (labelPresentation ℓ) b (θ.toOrderHom j) v := by
  let U := labelPresentation ℓ
  let g := (degreeFrac_exists ℓ θ).choose
  have h := (degreeFrac_exists ℓ θ).choose_spec
  exact (fractional_coeff g (MvPolynomial.X (finProdFinEquiv (j, v)))).trans
    (congrArg (algebraMap P[(b + 1) * ℓ.generators.val.card] (BV U b))
      ((RingHom.congr_fun h _).trans (by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
          degreeLabels, Equiv.symm_apply_apply])))

private theorem degreeFrac_newton_collapse {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌)
    (c d : Fin (a + 1)) (hcd : c ≠ d) (hc : θ.toOrderHom c = θ.toOrderHom d)
    (ν : Exps ℓ.generators.val.card) :
    degreeFrac ℓ θ (newtonAt (labelPresentation ℓ) a c d ν) = if ν.deg = 0 then 1 else 0 := by
  classical
  let U := labelPresentation ℓ
  let F := degreeFrac ℓ θ
  have hn := congrArg F (newtonAt_spec U a c d hcd ν)
  rw [map_mul, degreeFrac_scalar] at hn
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
    have hnum : F (newtonNumeratorAt U a c d ν) = 0 := by
      rw [newtonNumeratorAt, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi))
      rw [map_sub, map_mul, degreeFrac_var, degreeFrac_var, degreeFrac_scalar, hc,
        pow_zero, map_one, one_mul, sub_self]
    have hreg : IsLeftRegular (scalarB U b ν.c) := by
      apply regular_coefficient (U.blocks b)
      rw [Exps.c_def, map_prod]
      refine Submonoid.prod_mem _ fun i _ => ?_
      rw [cScalar, map_prod]
      refine Submonoid.prod_mem _ fun m hm => ?_
      rw [map_pow]
      exact Submonoid.pow_mem _ (cyclotomic_mem_adamsDenoms _
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) _
    rw [ite_eq_right hd]
    exact hreg (hn.trans (hnum.trans (mul_zero _).symm))

private theorem degreeFrac_init_face {a : ℕ} (θ : ⦋a⦌ ⟶ ⦋a + 1⦌)
    (hθ : ∀ j : Fin (a + 1), θ.toOrderHom j = j.castSucc) :
    degreeFrac ℓ θ = initMap (labelPresentation ℓ) a := by
  have h : degreeLabels ℓ θ = initLabels (e := ℓ.generators.val.card) a := by
    funext t
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
    simp only [degreeLabels, initLabels, Equiv.symm_apply_apply, hθ]
  exact congrArg ToricPresentation.fractionalMap (presentationMap_ext
    ((degreeFrac_exists ℓ _).choose_spec.trans ((congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) h).trans
      (exists_initMap (labelPresentation ℓ) a).choose_spec.symm)))

private def pureAdd (a : ℕ) (r : ℕ+) (v : systemModule M ℓ r) :
    BV (labelPresentation ℓ) a →+ powModule M ℓ a r :=
  { toFun b := pureB M ℓ a r b v
    map_zero' := (congrArg (fun b => b • powUnit M ℓ a r v) (map_zero (resB ℓ a r))).trans (zero_smul _ _)
    map_add' := fun b d => (congrArg (fun b => b • powUnit M ℓ a r v)
      (map_add (resB ℓ a r) b d)).trans (add_smul _ _ _) }

/-- Additive induction on the fractional scalar multiples of the generators. -/
public theorem comparison_pure_induction (a : ℕ) (r : ℕ+) (P : powModule M ℓ a r → Prop)
    (hp : ∀ b v, P (pureB M ℓ a r b v))
    (ha : ∀ x y, P x → P y → P (x + y))
    (z : powModule M ℓ a r) : P z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  refine pull_induction (B.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)).hom (systemModule M ℓ r)
    (fun b v => ?_) ha z
  obtain ⟨b', rfl⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, ⦋a⦌⟩ : Index R) b
  exact hp b' v

private theorem pure_eq {Q : Type} [AddCommMonoid Q] (a : ℕ) (r : ℕ+)
    (F G : powModule M ℓ a r →+ Q)
    (h : ∀ b v, F (pureB M ℓ a r b v) = G (pureB M ℓ a r b v))
    (z : powModule M ℓ a r) : F z = G z :=
  comparison_pure_induction ℓ a r (fun x => F x = G x) h
    (fun _ _ hx hy => (F.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add _ _).symm)) z

private def collapseMap {a : ℕ} (θ : ⦋a + 1⦌ ⟶ ⦋a⦌) (hθ : θ.toOrderHom 0 = 0)
    (r : ℕ+) :
    powModule M ℓ (a + 1) r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map θ).hom] powModule M ℓ a r :=
  degreePull θ 0 0 hθ

private theorem last_eval_collapse {a : ℕ} {c : Fin (a + 1)} (L : LastOps M ℓ a c)
    (θ : ⦋a + 1⦌ ⟶ ⦋a⦌) (hθ : θ.toOrderHom 0 = 0)
    (hc : θ.toOrderHom c.castSucc = θ.toOrderHom (Fin.last (a + 1)))
    (φ : ⦋a⦌ ⟶ ⦋a + 1⦌) (hφ : ∀ j : Fin (a + 1), φ.toOrderHom j = j.castSucc)
    (hcomp : φ ≫ θ = 𝟙 _) (r : ℕ+) (z : powModule M ℓ (a + 1) r) :
    L.ev r z = collapseMap ℓ θ hθ r z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let E := collapseMap (M := M) ℓ θ hθ r
  refine comparison_pure_induction ℓ (a + 1) r (fun z => L.ev r z = E z) ?_
    (fun x y hx hy => ((L.ev r).map_add _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (E.map_add _ _).symm)) z
  intro b v
  let U := labelPresentation ℓ
  let p := pureAdd ℓ (a + 1) r v
  let F := (L.ev r).comp p
  let G := E.toAddMonoidHom.comp p
  change F b = G b
  have ht (ν : Exps ℓ.generators.val.card) (x : BV U a) :
      F (initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν) =
      G (initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν) := by
    let N := newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν
    have hinit : (B.map θ).hom (resB ℓ (a + 1) r (initMap U a x)) = resB ℓ a r x := by
      rw [← degreeFrac_init_face ℓ φ hφ, ← degree_res ℓ φ r]
      exact congrArg (fun k : B.obj ⦋a⦌ ⟶ B.obj ⦋a⦌ => k.hom (resB ℓ a r x))
        ((B.map_comp φ θ).symm.trans ((congrArg B.map hcomp).trans (B.map_id _)))
    have hN : (B.map θ).hom (resB ℓ (a + 1) r N) = if ν.deg = 0 then 1 else 0 := by
      rw [degree_res ℓ θ r, degreeFrac_newton_collapse ℓ θ _ _ (Fin.castSucc_ne_last _) hc]
      split <;> first | exact map_one _ | exact map_zero _
    have hgen : E (powUnit M ℓ (a + 1) r v) = powUnit M ℓ a r v :=
      degreePull_gen (B := B) (N := systemModule M ℓ r) θ 0 0 hθ v
    have hG : G (initMap U a x * N) = if ν.deg = 0 then pureB M ℓ a r x v else 0 := by
      change E (resB ℓ (a + 1) r (initMap U a x * N) • powUnit M ℓ (a + 1) r v) = _
      rw [E.map_smulₛₗ, map_mul, map_mul, hinit, hN, hgen]
      split
      · rw [mul_one]; rfl
      · rw [mul_zero, zero_smul]
    exact (L.ev_spec r ν x v).trans hG.symm
  obtain ⟨f, rfl⟩ := (newton_basis_last U a c).surjective b
  simp only [Finsupp.sum, map_sum, ht]


private theorem edgeToTriple_trans (hM : TowerAt M ℓ) (θ : ⦋1⦌ ⟶ ⦋2⦌)
    (hθ : θ.toOrderHom 0 = 0) {r s : ℕ+} (hrs : r ≤ s) (z : powModule M ℓ 1 s) :
    powTrans ℓ hM 2 hrs (edgeToTriple ℓ θ hθ s z) =
      edgeToTriple ℓ θ hθ r (powTrans ℓ hM 1 hrs z) := by
  let F := (powTransAdd ℓ hM 2 hrs).comp (edgeToTriple (M := M) ℓ θ hθ s).toAddMonoidHom
  let G := (edgeToTriple (M := M) ℓ θ hθ r).toAddMonoidHom.comp (powTransAdd ℓ hM 1 hrs)
  change F z = G z
  refine comparison_pure_induction ℓ 1 s (fun x => F x = G x) ?_
    (fun _ _ hx hy => (F.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add _ _).symm)) z
  intro b v
  exact ((congrArg (powTrans ℓ hM 2 hrs) (edgeToTriple_pure ℓ θ hθ s b v)).trans
    (comparison_powTrans_pure ℓ hM 2 hrs _ v)).trans
    (((congrArg (edgeToTriple ℓ θ hθ r) (comparison_powTrans_pure ℓ hM 1 hrs b v)).trans
      (edgeToTriple_pure ℓ θ hθ r b (systemTrans M ℓ hrs v))).symm)

private def edgeToMiddle (r : ℕ+) :
    powModule M ℓ 1 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.δ (0 : Fin 3))).hom]
      pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 3) (systemModule M ℓ r) :=
  degreePull (SimplexCategory.δ (0 : Fin 3)) 0 1 (by decide)

private def mergeTriple (r : ℕ+) :
    powModule M ℓ 2 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (1 : Fin 2))).hom]
      powModule M ℓ 1 r :=
  degreePull (SimplexCategory.σ (1 : Fin 2)) 0 0 (by decide)

private theorem merge_face (θ : ⦋1⦌ ⟶ ⦋2⦌) (h : θ.toOrderHom 0 = 0)
    (h' : θ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌) (r : ℕ+)
    (z : powModule M ℓ 1 r) : mergeTriple ℓ r (edgeToTriple ℓ θ h r z) = z := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let σ := SimplexCategory.σ (1 : Fin 2)
  have e := degreePull_comp (B := B) θ σ (0 : Fin 2) 0 0 h (by decide) z
  have h₁ : ∀ (ψ : ⦋1⦌ ⟶ ⦋1⦌) (hp : ψ.toOrderHom 0 = 0), ψ = 𝟙 ⦋1⦌ →
      degreePull (B := B) ψ 0 0 hp z = z := by
    rintro _ _ rfl
    exact degreePull_id 0 z
  exact e.trans (h₁ (θ ≫ σ) _ h')

private theorem triple_eval (K : LastOps M ℓ 1 1) (r : ℕ+) (z : powModule M ℓ 2 r) :
    K.ev r z = mergeTriple ℓ r z :=
  last_eval_collapse ℓ K (SimplexCategory.σ (1 : Fin 2)) (by decide) (by decide)
    (SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide) r z

private def fromVertexOne (r : ℕ+) :
    powModule M ℓ 0 r →ₛₗ[((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom]
      pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) :=
  degreePull (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 1 rfl

private theorem edge_eval (L : LastOps M ℓ 0 0) (r : ℕ+) (z : powModule M ℓ 1 r) :
    L.ev r z = degreePull (B := cosimp R (⟨ℓ, r⟩ : Chart R)) (N := systemModule M ℓ r)
      (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide) z :=
  last_eval_collapse ℓ L (SimplexCategory.σ (0 : Fin 1)) (by decide) (by decide)
    (SimplexCategory.δ (1 : Fin 2)) (by decide) (by decide) r z

/-- The diagonal evaluation on a pure tensor is given by the simplicial codegeneracy. -/
public theorem comparison_edge_eval_pure (L : LastOps M ℓ 0 0) (r : ℕ+)
    (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ r) :
    L.ev r (pureB M ℓ 1 r b v) =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.σ (0 : Fin 1))).hom
        (Index.res (⟨⟨ℓ, r⟩, ⦋1⦌⟩ : Index R) b) • powUnit M ℓ 0 r v := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let d := degreePull (B := B) (N := systemModule M ℓ r) (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide)
  exact (edge_eval ℓ L r _).trans ((d.map_smulₛₗ _ _).trans
    (congrArg (fun z : powModule M ℓ 0 r => (B.map (SimplexCategory.σ (0 : Fin 1))).hom (resB ℓ 1 r b) • z)
      (degreePull_gen (B := B) (N := systemModule M ℓ r) (SimplexCategory.σ (0 : Fin 1)) 0 0 (by decide) v)))

variable (e : ∀ r : ℕ+, pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ⟶
      powModule M ℓ 1 r)

private def finiteEdge (r : ℕ+) (v : systemModule M ℓ r) : powModule M ℓ 1 r :=
  (e r).hom (pullUnitOne M ℓ r v)

private def composeEarlier (r : ℕ+) : powModule M ℓ 1 r →+ powModule M ℓ 2 r :=
  (edgeHomAlong (SimplexCategory.δ (2 : Fin 3)) 0 1 (by decide) (by decide) (e r)).hom.toAddMonoidHom.comp
    (edgeToMiddle (M := M) ℓ r).toAddMonoidHom

private theorem composeEarlier_pure (r : ℕ+) (b : BV (labelPresentation ℓ) 1)
    (v : systemModule M ℓ r) :
    composeEarlier ℓ e r (pureB M ℓ 1 r b v) =
      ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.δ (0 : Fin 3))).hom (resB ℓ 1 r b) •
        edgeToTriple ℓ (SimplexCategory.δ (2 : Fin 3)) (by decide) r (finiteEdge ℓ e r v) := by
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let θ := SimplexCategory.δ (0 : Fin 3)
  let φ := SimplexCategory.δ (2 : Fin 3)
  let f := (edgeHomAlong φ 0 1 (by decide) (by decide) (e r)).hom
  let d := edgeToMiddle (M := M) ℓ r
  have hgen : f (d (powUnit M ℓ 1 r v)) =
      edgeToTriple ℓ φ (by decide) r (finiteEdge ℓ e r v) :=
    (congrArg f (degreePull_gen (B := B) (N := systemModule M ℓ r) θ 0 1 (by decide) v)).trans
      (edgeAlong_gen (e r) φ 1 0 (by decide) (by decide) v)
  let a := (B.map θ).hom (resB ℓ 1 r b)
  exact (congrArg f (d.map_smulₛₗ (resB ℓ 1 r b) (powUnit M ℓ 1 r v))).trans
    ((f.map_smul a _).trans (congrArg (a • ·) hgen))

private theorem composeEarlier_diff (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0) (K : LastOps M ℓ 1 1)
    (hfin : ∀ (r : ℕ+) (v : systemModule M ℓ (r + 1)),
      powTrans ℓ hM 1 (show r ≤ r + 1 from Nat.le_succ r.val) (finiteEdge ℓ e (r + 1) v) =
        finiteEdge ℓ e r (systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v))
    (i : Fin ℓ.generators.val.card) (r : ℕ+) (z : powModule M ℓ 1 (r + 1)) :
    K.diff i r (composeEarlier ℓ e (r + 1) z) = composeEarlier ℓ e r (L.diff i r z) := by
  let F := (K.diff i r).comp (composeEarlier ℓ e (r + 1))
  let G := (composeEarlier ℓ e r).comp (L.diff i r)
  change F z = G z
  refine comparison_pure_induction ℓ 1 (r + 1) (fun z => F z = G z) ?_
    (fun _ _ hx hy => (F.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add _ _).symm)) z
  intro b v
  let D := fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))
  let u := finiteEdge ℓ e (r + 1) v
  have h₁ := (congrArg (K.diff i r) (composeEarlier_pure ℓ e (r + 1) b v)).trans
    (last_diff_earlier ℓ hM K i r b u)
  have h₂ := (congrArg (composeEarlier ℓ e r) (L.diff_spec i r b v)).trans
    (composeEarlier_pure ℓ e r (D b) (systemTrans M ℓ (show r ≤ r + 1 from Nat.le_succ r.val) v))
  exact h₁.trans ((congrArg (fun x =>
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.δ (0 : Fin 3))).hom (resB ℓ 1 r (D b)) •
      edgeToTriple ℓ (SimplexCategory.δ (2 : Fin 3)) (by decide) r x) (hfin r v)).trans h₂.symm)

private theorem composeEarlier_eval (L : LastOps M ℓ 0 0) (K : LastOps M ℓ 1 1)
    (r : ℕ+) (z : powModule M ℓ 1 r) :
    K.ev r (composeEarlier ℓ e r z) = (e r).hom (fromVertexOne ℓ r (L.ev r z)) := by
  let F := (K.ev r).comp (composeEarlier ℓ e r)
  let G := (e r).hom.toAddMonoidHom.comp ((fromVertexOne (M := M) ℓ r).toAddMonoidHom.comp (L.ev r))
  change F z = G z
  refine comparison_pure_induction ℓ 1 r (fun z => F z = G z) ?_
    (fun _ _ hx hy => (F.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add _ _).symm)) z
  intro b v
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let θ := SimplexCategory.δ (0 : Fin 3)
  let φ := SimplexCategory.δ (2 : Fin 3)
  let σ := SimplexCategory.σ (1 : Fin 2)
  let τ := SimplexCategory.σ (0 : Fin 1)
  let p := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let a := resB ℓ 1 r b
  let u := finiteEdge ℓ e r v
  have h₁ : F (pureB M ℓ 1 r b v) = (B.map σ).hom ((B.map θ).hom a) • u :=
    (congrArg (K.ev r) (composeEarlier_pure ℓ e r b v)).trans
      ((triple_eval ℓ K r _).trans (((mergeTriple (M := M) ℓ r).map_smulₛₗ _ _).trans
        (congrArg ((B.map σ).hom ((B.map θ).hom a) • ·)
          (merge_face ℓ φ (by decide) (by decide) r u))))
  have h₂ : G (pureB M ℓ 1 r b v) = (B.map p).hom ((B.map τ).hom a) • u := by
    let d := degreePull (B := B) (N := systemModule M ℓ r) τ 0 0 (by decide)
    have h₃ : L.ev r (pureB M ℓ 1 r b v) = (B.map τ).hom a • powUnit M ℓ 0 r v :=
      (edge_eval ℓ L r _).trans ((d.map_smulₛₗ a _).trans
        (congrArg ((B.map τ).hom a • ·) (degreePull_gen (B := B) (N := systemModule M ℓ r) τ 0 0 (by decide) v)))
    exact (congrArg (fun x => (e r).hom (fromVertexOne ℓ r x)) h₃).trans
      ((congrArg (e r).hom (((fromVertexOne (M := M) ℓ r).map_smulₛₗ _ _).trans
        (congrArg ((B.map p).hom ((B.map τ).hom a) • ·) (degreePull_gen (B := B) (N := systemModule M ℓ r) p 0 1 rfl v)))).trans
        ((e r).hom.map_smul _ _))
  have hmap : B.map θ ≫ B.map σ = B.map τ ≫ B.map p := by
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg B.map (by decide : θ ≫ σ = τ ≫ p)
  exact h₁.trans ((congrArg (fun f : B.obj ⦋1⦌ ⟶ B.obj ⦋1⦌ => f.hom a • u) hmap).trans h₂.symm)

private theorem composeEarlier_trans_pure (hM : TowerAt M ℓ)
    (hfin : ∀ {r s : ℕ+} (hrs : r ≤ s) (v : systemModule M ℓ s),
      powTrans ℓ hM 1 hrs (finiteEdge ℓ e s v) = finiteEdge ℓ e r (systemTrans M ℓ hrs v))
    {r s : ℕ+} (hrs : r ≤ s) (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ s) :
    powTrans ℓ hM 2 hrs (composeEarlier ℓ e s (pureB M ℓ 1 s b v)) =
      composeEarlier ℓ e r (powTrans ℓ hM 1 hrs (pureB M ℓ 1 s b v)) := by
  let θ := SimplexCategory.δ (0 : Fin 3)
  let φ := SimplexCategory.δ (2 : Fin 3)
  let B := cosimp R (⟨ℓ, r⟩ : Chart R)
  let B' := cosimp R (⟨ℓ, s⟩ : Chart R)
  let α := cosimpMap R (precisionHom ℓ hrs)
  let u := finiteEdge ℓ e s v
  have hcoeff : (α.app ⦋2⦌).hom ((B'.map θ).hom (resB ℓ 1 s b)) =
      (B.map θ).hom (resB ℓ 1 r b) :=
    (congrArg (fun f : B'.obj ⦋1⦌ ⟶ B.obj ⦋2⦌ => f.hom (resB ℓ 1 s b)) (α.naturality θ)).trans
      (congrArg (B.map θ).hom (Index.ringMap_precision ℓ ⦋1⦌ hrs b))
  have h₁ := (congrArg (powTrans ℓ hM 2 hrs) (composeEarlier_pure ℓ e s b v)).trans
    (comparison_powTrans_smul ℓ hM 2 hrs _ _)
  have h₂ := (edgeToTriple_trans ℓ hM φ (by decide) hrs u).trans
    (congrArg (edgeToTriple ℓ φ (by decide) r) (hfin hrs v))
  have h₃ := (congrArg (composeEarlier ℓ e r) (comparison_powTrans_pure ℓ hM 1 hrs b v)).trans
    (composeEarlier_pure ℓ e r b (systemTrans M ℓ hrs v))
  exact h₁.trans ((congrArg₂ (fun (a : B.obj ⦋2⦌) (x : powModule M ℓ 2 r) => a • x)
    hcoeff h₂).trans h₃.symm)

private theorem composeEarlier_trans (hM : TowerAt M ℓ)
    (hfin : ∀ {r s : ℕ+} (hrs : r ≤ s) (v : systemModule M ℓ s),
      powTrans ℓ hM 1 hrs (finiteEdge ℓ e s v) = finiteEdge ℓ e r (systemTrans M ℓ hrs v))
    {r s : ℕ+} (hrs : r ≤ s) (z : powModule M ℓ 1 s) :
    powTrans ℓ hM 2 hrs (composeEarlier ℓ e s z) = composeEarlier ℓ e r (powTrans ℓ hM 1 hrs z) := by
  let F := (powTransAdd ℓ hM 2 hrs).comp (composeEarlier ℓ e s)
  let G := (composeEarlier ℓ e r).comp (powTransAdd ℓ hM 1 hrs)
  have hEq : F z = G z := by
    refine pure_eq ℓ 1 s F G ?_ z
    intro b v
    exact (powTransAdd_apply ℓ hM 2 hrs _).trans
      ((composeEarlier_trans_pure ℓ e hM hfin hrs b v).trans
        (congrArg (composeEarlier ℓ e r) (powTransAdd_apply ℓ hM 1 hrs _).symm))
  exact (powTransAdd_apply ℓ hM 2 hrs _).symm.trans
    (hEq.trans (congrArg (composeEarlier ℓ e r) (powTransAdd_apply ℓ hM 1 hrs z)))

end

section
private theorem end_iterates {A B : Type} (f : A → B)
    {n : ℕ} (p : Fin n → Function.End A) (q : Fin n → Function.End B)
    (h : ∀ i x, f (p i x) = q i (f x)) (x : A) :
    f ((List.ofFn p).prod x) = (List.ofFn q).prod (f x) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0 _).trans (congrArg (q 0) (ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => h i.succ)))

private theorem end_powers {A B : Type} (f : A → B)
    (p : Function.End A) (q : Function.End B) (h : ∀ x, f (p x) = q (f x))
    (n : ℕ) (x : A) : f ((p ^ n) x) = (q ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _).trans (congrArg q ih)
end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

private theorem cocycle_jet_ext (hM : TowerAt M ℓ) (K : LastOps M ℓ 1 1)
    (D : Fin ℓ.generators.val.card → Function.End (Mlim M ℓ))
    (U V : Mlim M ℓ → ∀ r, powModule M ℓ 2 r)
    (hU : ∀ v, powCompat ℓ hM 2 (U v)) (hV : ∀ v, powCompat ℓ hM 2 (V v))
    (hUd : ∀ i v r, K.diff i r (U v (r + 1)) = U (D i v) r)
    (hVd : ∀ i v r, K.diff i r (V v (r + 1)) = V (D i v) r)
    (he : ∀ v r, K.ev r (U v r) = K.ev r (V v r)) (v : Mlim M ℓ) :
    U v = V v := by
  apply last_ext hM K _ _ (hU v) (hV v)
  intro ν r
  let d : Fin ℓ.generators.val.card → Function.End (∀ s, powModule M ℓ 2 s) :=
    fun i z s => K.diff i s (z (s + 1))
  let w := (List.ofFn fun i => D i ^ ν i).prod v
  have h₁ : U w = (List.ofFn fun i => d i ^ ν i).prod (U v) :=
    end_iterates U (fun i => D i ^ ν i) (fun i => d i ^ ν i)
      (fun i => end_powers U _ _ (fun x => funext fun s => (hUd i x s).symm) (ν i)) v
  have h₂ : V w = (List.ofFn fun i => d i ^ ν i).prod (V v) :=
    end_iterates V (fun i => D i ^ ν i) (fun i => d i ^ ν i)
      (fun i => end_powers V _ _ (fun x => funext fun s => (hVd i x s).symm) (ν i)) v
  exact (congrArg (fun y => K.ev r (y r)) h₁.symm).trans
    ((he w r).trans (congrArg (fun y => K.ev r (y r)) h₂))

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. A compatible family of linear edge
maps with the same differential recursion and diagonal normalization as the
Taylor sections satisfies the triple-diagonal cocycle by last-position jets. -/
public theorem edge_family_cocycle (hM : TowerAt M ℓ)
    (D : Fin ℓ.generators.val.card → Function.End (Mlim M ℓ))
    (E : Mlim M ℓ → ∀ r, powModule M ℓ 1 r)
    (hlift : ∀ (r : ℕ+) (x : systemModule M ℓ r), ∃ v : Mlim M ℓ, v.val r = x)
    (hcompat : ∀ v, powCompat ℓ hM 1 (E v))
    (L : LastOps M ℓ 0 0)
    (hderiv : ∀ i v r, L.diff i r (E v (r + 1)) = E (D i v) r)
    (heval : ∀ v r, L.ev r (E v r) = powUnit M ℓ 0 r (v.val r))
    (e : ∀ r : ℕ+, pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (systemModule M ℓ r) ⟶
      powModule M ℓ 1 r)
    (he : ∀ r v, (e r).hom (pullUnitOne M ℓ r (v.val r)) = E v r) :
    ∀ r, EdgeHomCocycle (e r) := by
  obtain ⟨K⟩ := lastOps_exists (M := M) (ℓ := ℓ) 1 1
  have hfin {r s : ℕ+} (hrs : r ≤ s) (v : systemModule M ℓ s) :
      powTrans ℓ hM 1 hrs (finiteEdge ℓ e s v) = finiteEdge ℓ e r (systemTrans M ℓ hrs v) := by
    obtain ⟨x, rfl⟩ := hlift s v
    exact (congrArg (powTrans ℓ hM 1 hrs) (he s x)).trans
      ((hcompat x hrs).symm.trans ((he r x).symm.trans
        (congrArg (finiteEdge ℓ e r) (x.property hrs))))
  let θ := SimplexCategory.δ (1 : Fin 3)
  let U : Mlim M ℓ → ∀ r, powModule M ℓ 2 r :=
    fun v r => edgeToTriple ℓ θ (by decide) r (E v r)
  let V : Mlim M ℓ → ∀ r, powModule M ℓ 2 r :=
    fun v r => composeEarlier ℓ e r (E v r)
  have hU (v : Mlim M ℓ) : powCompat ℓ hM 2 (U v) := by
    intro r s hrs
    exact (congrArg (edgeToTriple ℓ θ (by decide) r) (hcompat v hrs)).trans
      (edgeToTriple_trans ℓ hM θ (by decide) hrs (E v s)).symm
  have hV (v : Mlim M ℓ) : powCompat ℓ hM 2 (V v) := by
    intro r s hrs
    exact (congrArg (composeEarlier ℓ e r) (hcompat v hrs)).trans
      (composeEarlier_trans ℓ e hM hfin hrs (E v s)).symm
  have hUd (i v r) : K.diff i r (U v (r + 1)) = U (D i v) r :=
    (last_diff_face ℓ L K θ (by decide) (by decide) i r (E v (r + 1))).trans
      (congrArg (edgeToTriple ℓ θ (by decide) r) (hderiv i v r))
  have hVd (i v r) : K.diff i r (V v (r + 1)) = V (D i v) r :=
    (composeEarlier_diff ℓ e hM L K (fun r x => hfin _ x) i r (E v (r + 1))).trans
      (congrArg (composeEarlier ℓ e r) (hderiv i v r))
  have hEv (v : Mlim M ℓ) (r : ℕ+) : K.ev r (U v r) = K.ev r (V v r) := by
    have h₁ := (triple_eval ℓ K r (U v r)).trans (merge_face ℓ θ (by decide) (by decide) r (E v r))
    have h₂ := (composeEarlier_eval ℓ e L K r (E v r)).trans
      ((congrArg (fun z => (e r).hom (fromVertexOne ℓ r z)) (heval v r)).trans
        ((congrArg (e r).hom (degreePull_gen (B := cosimp R (⟨ℓ, r⟩ : Chart R))
          (N := systemModule M ℓ r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 1 rfl (v.val r))).trans
          (he r v)))
    exact h₁.trans h₂.symm
  have hUV (v : Mlim M ℓ) : U v = V v :=
    cocycle_jet_ext ℓ hM K D U V hU hV hUd hVd hEv v
  intro r
  apply cocycle_gen_of_eq
  intro x
  obtain ⟨v, rfl⟩ := hlift r x
  have h₁ : composeEarlier ℓ e r (finiteEdge ℓ e r (v.val r)) = V v r :=
    congrArg (composeEarlier ℓ e r) (he r v)
  have h₂ : edgeToTriple ℓ θ (by decide) r (finiteEdge ℓ e r (v.val r)) = U v r :=
    congrArg (edgeToTriple ℓ θ (by decide) r) (he r v)
  exact h₁.trans ((congrFun (hUV v) r).symm.trans h₂.symm)
end
end Masullo.Complete.Crystals
