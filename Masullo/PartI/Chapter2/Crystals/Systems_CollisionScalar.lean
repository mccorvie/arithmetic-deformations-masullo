module

public import Masullo.PartI.Chapter2.Crystals.Coefficients
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.Globalisation.EnvelopeFiltrations
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The scalar substitution calculation for collided coordinates, before and after
embedding the fractional algebra into the completion (Complete I.2.2.3.4, p. 61). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Scholze.RelativeNerve
open scoped Simplicial Classical

local notation "S" => Polynomial ℤ

section

variable {e f : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
  (U : ToricPresentation ((0+1)*e) A) (V : ToricPresentation ((0+1)*f) B)

/-- The underlying coefficient ring map determines a presentation map. -/
theorem presentationMap_ext_ring {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

/-- Fractional Jackson differentiation as an additive endomorphism, indexed in the first position. -/
@[expose] def fractionPartialOp (i : Fin e) : AddMonoid.End (U.toAmbient.Bf U.J) :=
  (fractionPartial U (finProdFinEquiv ((0 : Fin 1), i))).toAddMonoidHom

private def fracHX (i : Fin e) : U.toAmbient.Bf U.J :=
  algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))

private theorem fracPartial_C (i : Fin e) (s : S) :
    fractionPartialOp U i (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
      (MvPolynomial.C s)) = 0 := by
  change fractionPartial U _ (algebraMap _ _ (MvPolynomial.C s)) = _
  rw [fractionPartial_coeff, polynomial_C, map_zero]

private theorem jackson_X_equal {n : ℕ} (i k : Fin n) :
    jacksonPolynomial i (MvPolynomial.X k : MvPolynomial (Fin n) S) = if k = i then 1 else 0 := by
  by_cases hi : k = i
  · subst k
    rw [ite_eq_left rfl]
    simpa [qInt_eq_sum] using jacksonPolynomial_X_pow i 1
  · rw [ite_eq_right hi]
    have hh : h ≠ 0 := by
      simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    rw [mul_zero, jacksonPolynomial_difference, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right hi, sub_self]

private theorem fracPartial_X (i k : Fin e) :
    fractionPartialOp U i (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
      (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), k)))) = if k = i then 1 else 0 := by
  change fractionPartial U _ (algebraMap _ _ (MvPolynomial.X _)) = _
  rw [fractionPartial_coeff, jackson_X_equal]
  by_cases hi : k = i
  · subst k
    simp only [ite_true, map_one]
  · have hne : (finProdFinEquiv ((0 : Fin 1), k) : Fin ((0+1)*e)) ≠
        finProdFinEquiv ((0 : Fin 1), i) := fun h => hi (congrArg Prod.snd (finProdFinEquiv.injective h))
    simp only [ite_eq_right hi, ite_eq_right hne, map_zero]

private theorem fracPartial_one (i : Fin e) : fractionPartialOp U i 1 = 0 := by
  have he := fracPartial_C U i 1
  rw [map_one, map_one] at he
  exact he

private theorem fracPartial_mul (i : Fin e) (x y : U.toAmbient.Bf U.J) :
    fractionPartialOp U i (x*y) = fractionPartialOp U i x * y +
      (x + fracHX U i * fractionPartialOp U i x) * fractionPartialOp U i y :=
  fractionPartial_mul U (finProdFinEquiv ((0 : Fin 1), i)) x y

private theorem fracPartial_HX_ne (i k : Fin e) (hi : i ≠ k) :
    fractionPartialOp U i (fracHX U k) = 0 := by
  change fractionPartial U _ (algebraMap _ _ (MvPolynomial.C h * MvPolynomial.X _)) = _
  have hne : (finProdFinEquiv ((0 : Fin 1), k) : Fin ((0+1)*e)) ≠
    finProdFinEquiv ((0 : Fin 1), i) := fun h => hi (congrArg Prod.snd (finProdFinEquiv.injective h)).symm
  simp only [fractionPartial_coeff, jacksonPolynomial_mul, polynomial_C, jackson_X_equal, ite_eq_right hne,
    zero_mul, mul_zero, zero_add, map_zero]

private theorem fracProd_insert {i : Fin e} {E : Finset (Fin e)} (hi : i ∉ E) :
    ((insert i E).toList.map (fractionPartialOp U)).prod =
      (E.toList.map (fractionPartialOp U)).prod * fractionPartialOp U i := by
  have hc (j k : Fin e) : Commute (fractionPartialOp U j) (fractionPartialOp U k) :=
    AddMonoidHom.ext (fractionPartial_commute U _ _)
  have hpair (l : List (Fin e)) : (l.map (fractionPartialOp U)).Pairwise Commute := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun j k => hc j k)
  have he := ((Finset.toList_insert hi).map (fractionPartialOp U)).prod_eq' (hpair (insert i E).toList)
  rw [List.map_cons, List.prod_cons] at he
  refine he.trans ?_
  apply Commute.list_prod_right
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact hc i j

private theorem fracProd_HX (l : List (Fin e)) (i : Fin e) (hi : i ∉ l)
    (x : U.toAmbient.Bf U.J) :
    (l.map (fractionPartialOp U)).prod (fracHX U i * x) =
      fracHX U i * (l.map (fractionPartialOp U)).prod x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : j ≠ i := fun he => hi (he ▸ List.mem_cons_self)
    have hni : i ∉ l := fun hm => hi (List.mem_cons_of_mem _ hm)
    rw [List.map_cons, List.prod_cons]
    change fractionPartialOp U j ((l.map (fractionPartialOp U)).prod (fracHX U i * x)) =
      fracHX U i * fractionPartialOp U j ((l.map (fractionPartialOp U)).prod x)
    rw [ih hni, fracPartial_mul, fracPartial_HX_ne U j i hij]
    simp only [zero_mul, mul_zero, add_zero, zero_add]

private def fracCollision (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) (x : U.toAmbient.Bf U.J) : V.toAmbient.Bf V.J :=
  ∑ E ∈ I.powerset, if E = ∅ then 0 else fracHX V j ^ (E.card-1) *
    ToricPresentation.fractionalMap g ((E.toList.map (fractionPartialOp U)).prod x)

private theorem fracCollision_insert (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) {I : Finset (Fin e)} {i : Fin e} (hi : i ∉ I) (x : U.toAmbient.Bf U.J) :
    fracCollision U V g j (insert i I) x = fracCollision U V g j I x +
      ToricPresentation.fractionalMap g (fractionPartialOp U i x) +
      fracHX V j * fracCollision U V g j I (fractionPartialOp U i x) := by
  let c := fracHX V j
  let F := ToricPresentation.fractionalMap g
  let H (E : Finset (Fin e)) (x : U.toAmbient.Bf U.J) : V.toAmbient.Bf V.J :=
    if E = ∅ then 0 else c ^ (E.card-1) * F ((E.toList.map (fractionPartialOp U)).prod x)
  change (∑ E ∈ (insert i I).powerset, H E x) =
    (∑ E ∈ I.powerset, H E x) + F (fractionPartialOp U i x) +
      c * (∑ E ∈ I.powerset, H E (fractionPartialOp U i x))
  rw [Finset.sum_powerset_insert hi, add_assoc]
  congr 1
  have hterm (E : Finset (Fin e)) (hE : E ∈ I.powerset) :
      H (insert i E) x = (if E = ∅ then F (fractionPartialOp U i x) else 0) +
        c * H E (fractionPartialOp U i x) := by
    have hiE : i ∉ E := fun he => hi ((Finset.mem_powerset.mp hE) he)
    have hn : insert i E ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.insert_nonempty _ _)
    have hp := fracProd_insert U hiE
    by_cases hE0 : E = ∅
    · subst E
      simp only [H, ite_eq_right hn, Finset.card_insert_of_notMem hiE, Finset.card_empty,
        Nat.zero_add, Nat.sub_self, pow_zero, one_mul, ite_true,
        mul_zero, add_zero, hp, Finset.toList_empty, List.map_nil, List.prod_nil]
    · have hcard : 0 < E.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hE0)
      simp only [H, ite_eq_right hn, ite_eq_right hE0, zero_add, hp, Finset.card_insert_of_notMem hiE,
        Nat.add_sub_cancel, ← mul_assoc]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hcard)]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    ite_eq_left (Finset.empty_mem_powerset _)]

private theorem fracCollision_add (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) (x y : U.toAmbient.Bf U.J) :
    fracCollision U V g j I (x+y) = fracCollision U V g j I x + fracCollision U V g j I y := by
  unfold fracCollision
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E _
  by_cases hE : E = ∅
  · simp only [hE, ite_true, add_zero]
  · simp only [ite_eq_right hE, map_add, mul_add]

private theorem fracCollision_zero (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) : fracCollision U V g j I 0 = 0 := by
  unfold fracCollision
  apply Finset.sum_eq_zero
  intro E _
  split <;> simp only [map_zero, mul_zero]

private theorem fracCollision_C (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) (s : S) :
    fracCollision U V g j I (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
      (MvPolynomial.C s)) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp only [fracCollision, Finset.powerset_empty, Finset.sum_singleton, ite_true]
  | @insert i I hi ih =>
    rw [fracCollision_insert U V g j hi, ih, fracPartial_C, fracCollision_zero, map_zero, mul_zero, add_zero, add_zero]

private theorem fracMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (b : MvPolynomial (Fin ((0+1)*e)) S) :
    ToricPresentation.fractionalMap g (algebraMap _ _ b) =
      algebraMap (MvPolynomial (Fin ((0+1)*f)) S) (V.toAmbient.Bf V.J)
        (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
          finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) b) := by
  rw [Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap, g.tensorMap_algebraMap, hg]
  rfl

private theorem fracMap_HX (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (i : Fin e) :
    ToricPresentation.fractionalMap g (fracHX U i) = fracHX V (α i) := by
  rw [fracHX, fracHX, fracMap_polynomial U V g α hg, map_mul, MvPolynomial.rename_C,
    MvPolynomial.rename_X, Equiv.symm_apply_apply]

private theorem fracCollision_HX (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (j : Fin f) (I : Finset (Fin e)) (i : Fin e) (hi : i ∉ I) (hj : α i = j) (x : U.toAmbient.Bf U.J) :
    fracCollision U V g j I (fracHX U i * x) =
      fracHX V j * fracCollision U V g j I x := by
  unfold fracCollision
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  have hiE : i ∉ E.toList := fun he => hi ((Finset.mem_powerset.mp hE) (Finset.mem_toList.mp he))
  by_cases hE0 : E = ∅
  · simp only [hE0, ite_true, mul_zero]
  · rw [ite_eq_right hE0, ite_eq_right hE0, fracProd_HX U E.toList i hiE, map_mul, fracMap_HX U V g α hg i, hj]
    ring

private theorem fracCollision_mul (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (j : Fin f) (I : Finset (Fin e)) (hI : ∀ i ∈ I, α i = j) (x y : U.toAmbient.Bf U.J) :
    fracCollision U V g j I (x*y) =
      fracCollision U V g j I x * ToricPresentation.fractionalMap g y +
      (ToricPresentation.fractionalMap g x + fracHX V j * fracCollision U V g j I x) *
        fracCollision U V g j I y := by
  induction I using Finset.induction_on generalizing x y with
  | empty =>
    simp only [fracCollision, Finset.powerset_empty, Finset.sum_singleton, ite_true,
      zero_mul, mul_zero, add_zero]
  | @insert i I hi ih =>
    have hui := hI i (Finset.mem_insert_self _ _)
    have hI' (k) (hk : k ∈ I) := hI k (Finset.mem_insert_of_mem hk)
    have IH (x y) := ih hI' x y
    rw [fracCollision_insert U V g j hi, fracCollision_insert U V g j hi,
      fracCollision_insert U V g j hi, fracPartial_mul]
    simp only [map_add, map_mul, fracCollision_add, fracCollision_HX U V g α hg j I i hi hui,
      fracMap_HX U V g α hg i, hui, IH]
    ring

private theorem fracCollision_X (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) (i : Fin e) :
    fracCollision U V g j I (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
      (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)))) = if i ∈ I then 1 else 0 := by
  induction I using Finset.induction_on with
  | empty => simp only [fracCollision, Finset.powerset_empty, Finset.sum_singleton, ite_true,
      Finset.notMem_empty, ite_false]
  | @insert k I hk ih =>
    rw [fracCollision_insert U V g j hk, ih, fracPartial_X]
    by_cases hi : i = k
    · subst i
      have he := fracCollision_C U V g j I 1
      rw [map_one, map_one] at he
      simp only [hk, ite_false, ite_true, he, map_one, mul_zero, add_zero, zero_add,
        Finset.mem_insert_self]
    · simp only [hi, ite_false, fracCollision_zero, map_zero, mul_zero, add_zero,
        Finset.mem_insert, hi, false_or]

private theorem fracCollision_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (j : Fin f) (I : Finset (Fin e)) (hI : ∀ i, i ∈ I ↔ α i = j)
    (b : MvPolynomial (Fin ((0+1)*e)) S) :
    fractionPartialOp V j (ToricPresentation.fractionalMap g (algebraMap _ _ b)) =
      fracCollision U V g j I (algebraMap _ _ b) := by
  have hmem (i) (hi : i ∈ I) := (hI i).mp hi
  have hv (k : Fin ((0+1)*e)) :
      fractionPartialOp V j (ToricPresentation.fractionalMap g (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J) (MvPolynomial.X k))) =
        fracCollision U V g j I (algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J) (MvPolynomial.X k)) := by
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    have ha : a = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    subst a
    rw [fracMap_polynomial U V g α hg, MvPolynomial.rename_X, Equiv.symm_apply_apply,
      fracPartial_X, fracCollision_X]
    simp only [hI]
  induction b using MvPolynomial.induction_on with
  | C s =>
    rw [fracMap_polynomial U V g α hg, MvPolynomial.rename_C, fracPartial_C, fracCollision_C]
  | add a b ha hb =>
    simp only [map_add, fracCollision_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, fracPartial_mul, fracCollision_mul U V g α hg j I hmem, ha, hv]

private theorem fracDenom_partial_zero (i : Fin e) {s : MvPolynomial (Fin ((0+1)*e)) S}
    (hs : s ∈ adamsDenoms (MvPolynomial (Fin ((0+1)*e)) S)) :
    fractionPartialOp U i (algebraMap _ _ s) = 0 := by
  rw [adamsDenoms_def] at hs
  refine Submonoid.closure_induction (motive := fun x _ => fractionPartialOp U i (algebraMap _ _ x) = 0) ?_ ?_ ?_ hs
  · rintro _ ⟨m, hm, rfl⟩
    exact fracPartial_C U i (Polynomial.cyclotomic m ℤ)
  · rw [map_one]
    exact fracPartial_one U i
  · intro a b ha hb hda hdb
    rw [map_mul, fracPartial_mul, hda, hdb]
    simp only [zero_mul, mul_zero, add_zero]

private theorem fracCollision_denom (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (j : Fin f) (I : Finset (Fin e)) {s : MvPolynomial (Fin ((0+1)*e)) S}
    (hs : s ∈ adamsDenoms (MvPolynomial (Fin ((0+1)*e)) S)) :
    fracCollision U V g j I (algebraMap _ _ s) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp only [fracCollision, Finset.powerset_empty, Finset.sum_singleton, ite_true]
  | @insert i I hi ih =>
    rw [fracCollision_insert U V g j hi, ih, fracDenom_partial_zero U i hs, fracCollision_zero, map_zero]
    simp only [mul_zero, add_zero]

private theorem fracRegular_coefficient {n : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (W : ToricPresentation n A) (z : MvPolynomial (Fin n) S)
    (hz : z ∈ adamsDenoms (MvPolynomial (Fin n) S)) :
    IsLeftRegular (algebraMap (MvPolynomial (Fin n) S) (W.toAmbient.Bf W.J) z) := by
  have hu := IsLocalization.map_units (Localization (adamsDenoms (MvPolynomial (Fin n) S)))
    (⟨z, hz⟩ : adamsDenoms (MvPolynomial (Fin n) S))
  intro x y hxy
  apply W.toAmbient.multiplication_injective W.J
  have he := congrArg (W.toAmbient.multiplication W.J) hxy
  simp only [map_mul, AlgHom.commutes] at he
  exact hu.mul_right_inj.mp he

private theorem fracCollision_full (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (j : Fin f) (I : Finset (Fin e)) (hI : ∀ i, i ∈ I ↔ α i = j) (x : U.toAmbient.Bf U.J) :
    fractionPartialOp V j (ToricPresentation.fractionalMap g x) = fracCollision U V g j I x := by
  let F := ToricPresentation.fractionalMap g
  let ι := algebraMap (MvPolynomial (Fin ((0+1)*e)) S) (U.toAmbient.Bf U.J)
  let κ := algebraMap (MvPolynomial (Fin ((0+1)*f)) S) (V.toAmbient.Bf V.J)
  let u (t : Fin ((0+1)*e)) := finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)
  obtain ⟨s, hs, a, he⟩ := Masullo.Complete.Globalisation.exists_clear U x
  have hd := fracCollision_polynomial U V g α hg j I hI
  have hs₀ : fracCollision U V g j I (ι s) = 0 := fracCollision_denom U V g j I hs
  have hs₁ : fractionPartialOp V j (F (ι s)) = 0 := (hd s).trans hs₀
  have hmem (i) (hi : i ∈ I) := (hI i).mp hi
  have h₀ : F (ι s) * fracCollision U V g j I x = fracCollision U V g j I (ι a) := by
    have h := congrArg (fracCollision U V g j I) he
    rw [fracCollision_mul U V g α hg j I hmem, hs₀] at h
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using h
  have he' : F (ι s) * F x = F (ι a) := (F.map_mul _ _).symm.trans (congrArg F he)
  have h₁ : F (ι s) * fractionPartialOp V j (F x) = fractionPartialOp V j (F (ι a)) := by
    have h := congrArg (fractionPartialOp V j) he'
    rw [fracPartial_mul, hs₁] at h
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using h
  have hs' : MvPolynomial.rename u s ∈ adamsDenoms (MvPolynomial (Fin ((0+1)*f)) S) :=
    (RingHom.congr_fun hg s) ▸ g.maps_adamsDenoms hs
  have hc : F (ι s) = κ (MvPolynomial.rename u s) := fracMap_polynomial U V g α hg s
  have hreg : IsLeftRegular (F (ι s)) := hc.symm ▸ fracRegular_coefficient V _ hs'
  exact hreg (h₁.trans ((hd a).trans h₀.symm))

/-- Paper: Complete Equation (I.2.2.3.4), p. 61. On the uncompleted fractional
algebras the Jackson chain rule for a polynomial-variable substitution with
collisions is the sum of the nonempty subsets of the corresponding fibre.
The product is composition of the commuting coordinate Jackson derivatives. -/
theorem fractionPartial_collision
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (α : Fin e → Fin f)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*e) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (j : Fin f) (x : U.toAmbient.Bf U.J) :
    fractionPartial V (finProdFinEquiv ((0 : Fin 1), j)) (ToricPresentation.fractionalMap g x) =
      ∑ E ∈ (Finset.univ : Finset (Finset (Fin e))).filter
        (fun E => E.Nonempty ∧ ∀ i ∈ E, α i = j),
        (algebraMap (MvPolynomial (Fin ((0+1)*f)) S) (V.toAmbient.Bf V.J)
          (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), j)))) ^ (E.card-1) *
          ToricPresentation.fractionalMap g ((E.toList.map (fractionPartialOp U)).prod x) := by
  let I := Finset.univ.filter (fun i : Fin e => α i = j)
  have hI (i : Fin e) : i ∈ I ↔ α i = j := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
  refine (fracCollision_full U V g α hg j I hI x).trans ?_
  unfold fracCollision
  simp_rw [← ite_not (p := _ = ∅)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, hI, Finset.mem_univ, true_and,
      Finset.ne_empty_iff_nonempty]
    tauto
  · intro E _
    rfl

end

section

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {ℓ ℓ' : Label R}

/-- Two coefficient sections with the same residues at every positive precision are equal. -/
theorem coeffA_ext {a b : coeffA ℓ} (h : ∀ r : ℕ+, coeffProj ℓ r a = coeffProj ℓ r b) : a = b := by
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  apply X.GHEquiv.symm.injective
  apply Subtype.ext
  funext n
  by_cases hn : 0 < n
  · exact h ⟨n,hn⟩
  · have hn0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hsub : Subsingleton (U.toAmbient.Bf U.J ⧸ X.GSystem.level 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rfl)
    exact Subsingleton.elim _ _

/-- The coefficient Jackson derivative as an additive endomorphism, for composition. -/
@[expose] def coeffPartialOp (i : Fin ℓ.generators.val.card) : AddMonoid.End (coeffA ℓ) :=
  (coeffPartial ℓ i).toAddMonoidHom

private theorem coeffPartial_product_fractional (l : List (Fin ℓ.generators.val.card))
    (b : ((labelPresentation ℓ).blocks 0).toAmbient.Bf ((labelPresentation ℓ).blocks 0).J) :
    (l.map (coeffPartialOp (ℓ := ℓ))).prod
      (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) =
    ((labelPresentation ℓ).blocks 0).toHabiroEnvelope
      ((l.map (fractionPartialOp ((labelPresentation ℓ).blocks 0))).prod b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    change coeffPartial ℓ i ((l.map (coeffPartialOp (ℓ := ℓ))).prod
      (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b)) = _
    rw [ih]
    exact envelopePartial_of ((labelPresentation ℓ).blocks 0) _ _

/-- The fractional substitution identity gives the corresponding completed identity on
the image of every element of the fractional algebra. -/
theorem coeffPartial_collision_of_fraction
    (g : PresentationMap ((labelPresentation ℓ).blocks 0).toAmbient ((labelPresentation ℓ).blocks 0).J
      ((labelPresentation ℓ').blocks 0).toAmbient ((labelPresentation ℓ').blocks 0).J)
    (α : Fin ℓ.generators.val.card → Fin ℓ'.generators.val.card)
    (hg : g.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*ℓ.generators.val.card) =>
      finProdFinEquiv ((0 : Fin 1), α (finProdFinEquiv.symm t).2)) (R := S)).toRingHom)
    (F : coeffA ℓ → coeffA ℓ')
    (hF : ∀ b, F (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) =
      ((labelPresentation ℓ').blocks 0).toHabiroEnvelope (ToricPresentation.fractionalMap g b))
    (j : Fin ℓ'.generators.val.card)
    (b : ((labelPresentation ℓ).blocks 0).toAmbient.Bf ((labelPresentation ℓ).blocks 0).J) :
    coeffPartial ℓ' j (F (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b)) =
      ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
        (fun E => E.Nonempty ∧ ∀ i ∈ E, α i = j),
        coeffHX ℓ' j ^ (E.card-1) *
          F ((E.toList.map (coeffPartialOp (ℓ := ℓ))).prod
            (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b)) := by
  let U := (labelPresentation ℓ).blocks 0
  let V := (labelPresentation ℓ').blocks 0
  let z := V.toHabiroEnvelope
  refine (congrArg (coeffPartial ℓ' j) (hF b)).trans ?_
  refine (envelopePartial_of V (finProdFinEquiv ((0 : Fin 1), j)) _).trans ?_
  refine (congrArg z (fractionPartial_collision U V g α hg j b)).trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro E _
  rw [map_mul, map_pow, coeffPartial_product_fractional, hF]
  rfl

end
end Masullo.Complete.Crystals
