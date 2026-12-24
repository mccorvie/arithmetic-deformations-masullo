module

public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
public import Masullo.PartII.Chapter2.Globalisation.SixFraction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The class of the sixth fraction on a chart

Complete, Proposition II.2.3.1.2, pp. 165–166. Map fractions to the actual tower
of the site. For detection it suffices to project the tower to precision two.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Six
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ADIV.AllOrders Polynomial

section
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]

private theorem dvd_of_quot (t : A) (I : Ideal D) (hI : I ≤ Ideal.span {algebraMap A D t})
    (x : D) (y : D ⧸ I) (hy : t • y = Ideal.Quotient.mk I x) :
    algebraMap A D t ∣ x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : Ideal.Quotient.mk I (x - t • z) = 0 := by
    rw [map_sub, ← hy, ← Ideal.Quotient.mkₐ_eq_mk A, map_smul, sub_self]
  have hm := hI (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact Ideal.mem_span_singleton.mp ((Ideal.span {algebraMap A D t}).sub_mem_iff_left
    (by rw [Algebra.smul_def]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) |>.mp hm)

-- The differential lies in the normalized submodule. Regularity in degree
-- zero lets us cancel t after applying each codegeneracy to the quotient.
private theorem norm_dvd (t : A) (M : CosimplicialObject (ModuleCat.{0} A))
    (hreg : IsSMulRegular (M.obj (.mk 0)) t)
    (x : M.obj (.mk 0)) (y : M.obj (.mk 1))
    (hy : t • y = M.map (SimplexCategory.δ 0) x - M.map (SimplexCategory.δ 1) x) :
    ∃ z : Foundations.ChartSite.cosimplicialNormSubmodule M 1,
      t • z.val = Foundations.ChartSite.cosimplicialCofaceSum M 0 x := by
  have hd : t • y = Foundations.ChartSite.cosimplicialCofaceSum M 0 x := by
    rw [hy]
    simp [Foundations.ChartSite.cosimplicialCofaceSum, Fin.sum_univ_two, sub_eq_add_neg]
  refine ⟨⟨y, ?_⟩, hd⟩
  have hx := Foundations.ChartSite.cofaceSum_mem M 0 x Submodule.mem_top
  rw [← hd] at hx
  apply (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ M 0 y).mpr
  intro i
  apply hreg
  exact ((M.map (SimplexCategory.σ i)).hom.map_smul t y).symm.trans
    (((Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ M 0 _).mp hx i).trans
      (smul_zero t).symm)

end

local notation "A" => ℤ[X]
local notation "t" => (X + 1 : A)
local notation "v₆" => (cyclotomic 6 ℤ)
variable {G : Prism A} (N : Normalized G)
variable {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
local notation "F" C:arg n:arg => adams N (Chart.Variables C n) Choice.all (Chart.kernel C n)
local notation "B" C:arg n:arg => MvPolynomial (Chart.Variables C n) A
local notation "M" => completedLevels f N Choice.all
local notation "K" => normalizedCochains M

private def tower (C : Chart f) (a : SimplexCategory) :=
  (Functor.curry.obj (levelModules f N .all)).obj (C, a)

private def constantCone (C : Chart f) (a : SimplexCategory) : Cone (tower N C a) where
  pt := ModuleCat.of A (F C a.len)
  π :=
    { app := fun r => ModuleCat.ofHom (Ideal.Quotient.mkₐ A
        (N.factorialLevel .all (C.ideal_le_kernel a.len) (OrderDual.ofDual r))).toLinearMap
      naturality := fun r s g => by
        erw [Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        have he : N.adamsMap .all (Chart.substitute (𝟙 C) (𝟙 a))
            (Chart.kernel_substitute (𝟙 C) (𝟙 a)) x = x := by
          apply Subtype.ext
          exact RingHom.congr_fun (Normalized.renameLocalization_id (N := N)
            (σ := C.Variables a.len)) x.val
        exact congrArg (Ideal.Quotient.mk _) he.symm }

private def lift (C : Chart f) (a : SimplexCategory) :
    ModuleCat.of A (F C a.len) ⟶ ((M).obj C).obj a :=
  limit.lift _ (constantCone N C a)

private theorem lim_lift {J : Type} [SmallCategory J] {P Q : J ⥤ ModuleCat.{0} A}
    (g : P ⟶ Q) (c : Cone P) (d : Cone Q) (x : c.pt) (y : d.pt)
    (h : ∀ r, g.app r (c.π.app r x) = d.π.app r y) :
    lim.map g (limit.lift _ c x) = limit.lift _ d y := by
  apply Concrete.limit_ext Q
  intro r
  refine (ConcreteCategory.congr_hom (limMap_π g r) (limit.lift _ c x)).trans ?_
  rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply (limit.lift P c), limit.lift_π,
    ← ModuleCat.comp_apply (limit.lift Q d), limit.lift_π]
  exact h r

private theorem lift_naturality {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D)
    (θ : a ⟶ b) (x : F C a.len) :
    lim.map ((Functor.curry.obj (levelModules f N .all)).map (g, θ)) (lift N C a x) =
      lift N D b (N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ) x) := by
  exact lim_lift ((Functor.curry.obj (levelModules f N .all)).map (g, θ))
    (constantCone N C a) (constantCone N D b) x
    (N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ) x) (fun _ => rfl)

private theorem lift_detect (hG : Hyp G) (C : Chart f) (a : SimplexCategory)
    (x : F C a.len) (y : ((M).obj C).obj a) (hy : t • y = lift N C a x) :
    algebraMap A (F C a.len) t ∣ x := by
  let I := N.factorialLevel .all (C.ideal_le_kernel a.len) 2
  have h : I ≤ Ideal.span {algebraMap A (F C a.len) t} := by
    have hh : factorialIdeal G 2 = Ideal.span {t} := by
      rw [factorialIdeal, Finset.Icc_self, Finset.prod_singleton, Nat.div_self (by decide : 0 < 2),
        pow_one, hG.divisor 2 (by decide), cyclotomic_two]
    rw [show I = _ from N.factorialLevel_def .all _ _, show (2 : ℕ+).val = 2 from rfl,
      hh, Ideal.map_span, Set.image_singleton]
    exact Ideal.mul_le_left
  let p := limit.π (tower N C a) (OrderDual.toDual 2)
  refine dvd_of_quot t I h x (p y) ?_
  exact (p.hom.map_smul t y).symm.trans ((congrArg p hy).trans
    (ConcreteCategory.congr_hom (limit.lift_π (constantCone N C a) (OrderDual.toDual 2)) x))

private theorem adamsMap_X {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b)
    (i : C.Variables a.len) :
    N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ)
        (algebraMap (B C a.len) (F C a.len) (MvPolynomial.X i)) =
      algebraMap (B D b.len) (F D b.len) (MvPolynomial.X (Chart.substitute g θ i)) := by
  apply Subtype.ext
  exact (N.renameLocalization_algebraMap _ _).trans (congrArg (algebraMap _ _)
    (MvPolynomial.rename_X _ i))

private theorem detect_at_point {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
    (hG : Hyp G) (hI : G.I = Ideal.span {X - 1}) (D : Chart f)
    (ρ : D.U.left.unop →+* k) (i : D.Variables 0) (hi : i.2.val = 3)
    (V : F D 0) (hV : algebraMap A (F D 0) v₆ * V =
      algebraMap (B D 0) (F D 0) (MvPolynomial.X i) ^ 6 - 3) :
    ¬ algebraMap A (F D 0) t ∣ V - 8 := by
  choose r hr using fun j : D.Variables 0 => IsAlgClosed.exists_pow_nat_eq (ρ j.2.val) zero_lt_two
  have h3 : (3 : k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 3
  have hi' : r i = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [hr, hi, map_ofNat, h3]
  have he : (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom k) 1)
      (fun j => r j ^ 2)) = ρ.comp (D.evaluation 0) := by
    refine MvPolynomial.ringHom_ext' ?_ ?_
    · have hx : Ideal.Quotient.mk G.I X = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk G.I), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, hI]
        exact Ideal.mem_span_singleton_self _
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
        eval₂_X, RingHom.comp_apply, RingHom.comp_apply, Chart.evaluation, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply, hx, map_one, map_one]
    · intro j
      rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Chart.evaluation, MvPolynomial.eval₂Hom_X']
      exact hr j
  apply detect_six N r hG (D.kernel 0) _ i hi' V
  · rw [map_sub, map_pow, map_ofNat]
    exact hV
  · intro z hz
    rw [he, RingHom.comp_apply, show D.evaluation 0 z = 0 from hz, map_zero]

private theorem transport {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b)
    (i : C.Variables a.len) (V : F C a.len) (q : A) (n : ℕ)
    (hV : algebraMap A (F C a.len) q * V =
      algebraMap (B C a.len) (F C a.len) (MvPolynomial.X i) ^ n - 3) :
    algebraMap A (F D b.len) q *
      N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ) V =
      algebraMap (B D b.len) (F D b.len) (MvPolynomial.X (Chart.substitute g θ i)) ^ n - 3 := by
  have h := congrArg (N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ)) hV
  rwa [map_mul, AlgHom.commutes, map_sub, map_pow, adamsMap_X, map_ofNat] at h

private theorem three_mem (C : Chart f) (n : ℕ) (i : C.Variables n) (hi : i.2.val = 3) :
    MvPolynomial.X i - 3 ∈ C.kernel n := by
  rw [Chart.kernel, RingHom.mem_ker, map_sub, map_ofNat, Chart.evaluation,
    MvPolynomial.eval₂Hom_X', hi, sub_self]

private theorem lift_sub {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D)
    (θ : a ⟶ b) (x : F C a.len) :
    lim.map ((Functor.curry.obj (levelModules f N .all)).map (g, θ)) (lift N C a (x - 8)) =
      lift N D b (N.adamsMap .all (Chart.substitute g θ) (Chart.kernel_substitute g θ) x - 8) := by
  refine (lift_naturality N g θ (x - 8)).trans (congrArg (lift N D b) ?_)
  rw [map_sub, map_ofNat]

private def face (C : Chart f) (j : Fin 2) : (F C 0) →ₐ[A] (F C 1) :=
  N.adamsMap .all (Chart.substitute (𝟙 C) (SimplexCategory.δ j))
    (Chart.kernel_substitute (𝟙 C) (SimplexCategory.δ j))

private theorem difference (hG : Hyp G) (C : Chart f)
    (i : C.Variables 0) (hi : i.2.val = 3) (U V : F C 0)
    (hU : algebraMap A (F C 0) t * U = algebraMap (B C 0) (F C 0) (MvPolynomial.X i) ^ 2 - 3)
    (hV : algebraMap A (F C 0) v₆ * V = algebraMap (B C 0) (F C 0) (MvPolynomial.X i) ^ 6 - 3) :
    algebraMap A (F C 1) t ∣ (face N C 0 V - 8) - (face N C 1 V - 8) := by
  let θ (j : Fin 2) : SimplexCategory.mk 0 ⟶ .mk 1 := SimplexCategory.δ j
  have hr : IsLeftRegular (algebraMap A (F C 1) v₆) :=
    (six_div N hG _ _ (three_mem C 1 (0, i.2) hi)).1
  exact (congruence _ (face N C 0 U) (face N C 0 V) _ (face N C 1 U) (face N C 1 V) hr
    (transport N (𝟙 C) (θ 0) i U t 2 hU) (transport N (𝟙 C) (θ 0) i V v₆ 6 hV)
    (transport N (𝟙 C) (θ 1) i U t 2 hU) (transport N (𝟙 C) (θ 1) i V v₆ 6 hV)).2

private theorem lift_face (C : Chart f) (V : F C 0) (j : Fin 2) :
    ((M).obj C).map (SimplexCategory.δ j) (lift N C (.mk 0) (V - 8)) =
      lift N C (.mk 1) (face N C j V - 8) :=
  lift_sub N (𝟙 C) (SimplexCategory.δ j) V

private theorem differential (hG : Hyp G) (C : Chart f)
    (i : C.Variables 0) (hi : i.2.val = 3) (U V : F C 0)
    (hU : algebraMap A (F C 0) t * U = algebraMap (B C 0) (F C 0) (MvPolynomial.X i) ^ 2 - 3)
    (hV : algebraMap A (F C 0) v₆ * V = algebraMap (B C 0) (F C 0) (MvPolynomial.X i) ^ 6 - 3) :
    ∃ y : ((M).obj C).obj (.mk 1), t • y =
      ((M).obj C).map (SimplexCategory.δ 0) (lift N C (.mk 0) (V - 8)) -
      ((M).obj C).map (SimplexCategory.δ 1) (lift N C (.mk 0) (V - 8)) := by
  obtain ⟨w, hw⟩ := difference N hG C i hi U V hU hV
  let b := lift N C (.mk 1)
  refine ⟨b w, ?_⟩
  exact (b.hom.map_smul t w).symm.trans
    ((congrArg b ((Algebra.smul_def t w).trans hw.symm)).trans
      ((b.hom.map_sub _ _).trans
        (congrArg₂ (· - ·) (lift_face N C V 0).symm (lift_face N C V 1).symm)))

private theorem nondivisible (hG : Hyp G) (hI : G.I = Ideal.span {X - 1}) (C : Chart f)
    (i : C.Variables 0) (hi : i.2.val = 3) (V : F C 0)
    (hV : algebraMap A (F C 0) v₆ * V = algebraMap (B C 0) (F C 0) (MvPolynomial.X i) ^ 6 - 3)
    (D : Chart f) (g : C ⟶ D) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
    (ρ : D.U.left.unop →+* k) (y : ((M).obj D).obj (.mk 0)) :
    t • y ≠ ((M).map g).app (.mk 0) (lift N C (.mk 0) (V - 8)) := by
  let θ := 𝟙 (SimplexCategory.mk 0)
  have hj : (Chart.substitute g θ i).2.val = 3 :=
    (congrArg g.base.left.unop.hom hi).trans (map_ofNat _ _)
  have hn := lift_sub N g θ V
  intro he
  exact detect_at_point N hG hI D ρ _ hj _ (transport N g θ i V v₆ 6 hV)
    (lift_detect N hG D (.mk 0) _ y (he.trans hn))

/-- Paper: Complete Proposition II.2.3.1.2, pp. 165–166. The normalized cochain
is closed and killed by 3 modulo t. After every chart map with target admitting
a geometric point over 3, it remains nonzero modulo t. -/
public theorem chart_class (hG : Hyp G) (hI : G.I = Ideal.span {X - 1}) (C : Chart f)
    (h3 : (3 : C.U.left.unop) ∈ C.V) (hreg : IsSMulRegular (((M).obj C).obj (.mk 0)) t) :
    ∃ x : ((K).X 0).obj C,
      (∃ y, t • y = (3 : A) • x) ∧
      (∃ y, t • y = ((K).d 0 1).app C x) ∧
      ∀ (D : Chart f) (g : C ⟶ D) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
        (_ : D.U.left.unop →+* k) (y : ((K).X 0).obj D), t • y ≠ ((K).X 0).map g x := by
  let i : C.Variables 0 := (0, ⟨3, h3⟩)
  have hi := three_mem C 0 i rfl
  obtain ⟨hr, ⟨U, hU⟩, ⟨V, hV⟩⟩ := six_div N hG _ i hi
  refine ⟨⟨lift N C (.mk 0) (V - 8), Submodule.mem_top⟩, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (congruence _ U V _ U V hr hU.symm hV.symm hU.symm hV.symm).1
    let b := lift N C (.mk 0)
    have he : t • w = (3 : A) • (V - 8) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, hw]
    exact ⟨⟨b w, Submodule.mem_top⟩, Subtype.ext ((b.hom.map_smul t w).symm.trans
      ((congrArg b he).trans (b.hom.map_smul _ _)))⟩
  · obtain ⟨y, hy⟩ := differential N hG C i rfl U V hU.symm hV.symm
    obtain ⟨z, hz⟩ := norm_dvd t ((M).obj C) hreg _ y hy
    exact ⟨z, Subtype.ext hz⟩
  · intro D g k _ _ _ ρ y e
    exact nondivisible N hG hI C i rfl V hV.symm D g k ρ y.val (congrArg Subtype.val e)

end Masullo.PartII.Chapter2.Six
