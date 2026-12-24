module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.Foundations.PrismaticSite.FlatDescent.Tor
public import Masullo.Foundations.PrismaticSite.FlatDescent.Composition
public import Masullo.Foundations.PrismaticSite.FlatDescent.BoundedCompletion
public import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout
import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity_Imports

/-!
# Čech acyclicity and sheaf condition for the structure presheaf on bounded prisms

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Corollary 3.12, p. 33.

For any faithfully flat morphism `f : A ⟶ B` of bounded prisms, the iterated completed
pushouts `B^⊗̂(n+1)` over `A` form a cosimplicial bounded prism `FlatCechConerve f`
whose augmented alternating cochain complex is exact in every degree; consequently,
the structure presheaf `testModules P` is a sheaf for `testTopology P`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

universe u

/-- A Čech conerve for a faithfully flat morphism `f : A ⟶ B` in `BP.{u} p`:
an augmented cosimplicial object under `A` whose degree `n` term is the `(n + 1)`-fold
coproduct of `Under.mk f` in `Under A`, with every structure map from `A` faithfully flat. -/
structure FlatCechConerve {p : ℕ} [Fact p.Prime] {A B : BP.{u} p} (f : A ⟶ B) where
  /-- The underlying augmented cosimplicial object in `Under A`. -/
  obj : CosimplicialObject.Augmented (Under A)
  /-- The augmentation source is the initial object `𝟙 A` of `Under A`. -/
  left_eq : obj.left = Under.mk (𝟙 A)
  /-- Degree `0` is identified with `Under.mk f`. -/
  zero_iso : obj.right.obj ⦋0⦌ ≅ Under.mk f
  /-- The augmentation at degree `0` matches `f` under `left_eq` and `zero_iso`. -/
  hom_zero : (eqToHom left_eq.symm ≫ obj.hom.app ⦋0⦌ ≫ zero_iso.hom).right = f
  /-- Degree `n` is the `(n + 1)`-fold coproduct of `Under.mk f` in `Under A`. -/
  isCoproduct : ∀ n : ℕ,
    IsColimit (Cofan.mk (obj.right.obj ⦋n⦌)
      (fun i : Fin (n + 1) =>
        zero_iso.inv ≫ obj.right.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)))
  /-- Every structure map `A ⟶ B^⊗̂(n+1)` is faithfully flat. -/
  faithfullyFlat_obj : ∀ n : ℕ, IsFaithfullyFlat (obj.right.obj ⦋n⦌).hom.hom

/-- The alternating cochain complex of `testModules P` evaluated on a `FlatCechConerve`. -/
@[expose] def flatCechComplex {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p}
    (g : P ⟶ A) {f : A ⟶ B} (N : FlatCechConerve f) :
    CochainComplex (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)) ℕ :=
  (alternatingCofaceMapComplex _).obj (N.obj.right ⋙ Under.map g ⋙ testModules P)

/-- The augmentation map from `A` into degree `0` of `flatCechComplex g N`. -/
@[expose] def flatCechAug {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p}
    (g : P ⟶ A) {f : A ⟶ B} (N : FlatCechConerve f) :
    (testModules P).obj (Under.mk g) ⟶ (flatCechComplex g N).X 0 :=
  (testModules P).map (eqToHom (by
      change Under.mk g = (Under.map g).obj N.obj.left
      rw [N.left_eq]
      exact congrArg Under.mk (Category.comp_id g).symm) ≫ (Under.map g).map (N.obj.hom.app ⦋0⦌))

private theorem aug_comp_alternating_zero {C : Type*} [Category* C] [Preadditive C]
    (F : CosimplicialObject C) {X : C} (a : X ⟶ F.obj ⦋0⦌)
    (h : a ≫ F.δ 0 = a ≫ F.δ 1) :
    (a : X ⟶ ((alternatingCofaceMapComplex C).obj F).X 0) ≫
      ((alternatingCofaceMapComplex C).obj F).d 0 1 = 0 := by
  have hd : ((alternatingCofaceMapComplex C).obj F).d 0 (0 + 1) =
      AlternatingCofaceMapComplex.objD F 0 :=
    CochainComplex.of_d (fun n => F.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD F) 0
  have hd' : AlternatingCofaceMapComplex.objD F 0 = F.δ 0 - F.δ 1 := by
    rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, sub_eq_add_neg]
  exact ((congrArg (a ≫ ·) (hd.trans hd')).trans (Preadditive.comp_sub a (F.δ 0) (F.δ 1))).trans
    (sub_eq_zero.mpr h)

/-- The augmentation composed with the degree-0 alternating differential vanishes. -/
theorem flatCechAug_comp_d_zero {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p}
    (g : P ⟶ A) {f : A ⟶ B} (N : FlatCechConerve f) :
    flatCechAug g N ≫ (flatCechComplex g N).d 0 1 = 0 := by
  let F : CosimplicialObject (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)) :=
    N.obj.right ⋙ Under.map g ⋙ testModules P
  apply aug_comp_alternating_zero F (flatCechAug g N)
  have hnat (i : Fin 2) :
      N.obj.hom.app ⦋0⦌ ≫ N.obj.right.δ i = N.obj.hom.app ⦋1⦌ :=
    ((N.obj.hom.naturality (SimplexCategory.δ i)).symm).trans (Category.id_comp _)
  have heq :
      N.obj.hom.app ⦋0⦌ ≫ N.obj.right.δ 0 = N.obj.hom.app ⦋0⦌ ≫ N.obj.right.δ 1 :=
    (hnat 0).trans (hnat 1).symm
  change (testModules P).map _ ≫ (testModules P).map ((Under.map g).map (N.obj.right.δ 0)) =
    (testModules P).map _ ≫ (testModules P).map ((Under.map g).map (N.obj.right.δ 1))
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, heq]

/-!
## Proof strategy

At each positive power of `(p, I)`, completed pushouts reduce to ordinary tensor
products. We apply the faithfully flat Amitsur contraction at that level and choose
compatible primitives using exactness one degree earlier. Classical completeness of
bounded prisms then gives exactness on the rings themselves.
-/

open PrismReduction

section Conerve

variable {p : ℕ} [Fact p.Prime] {A B : BP.{u} p}

/-- Adjoining one summand by a pushout under the base. -/
private theorem consCofan {C : Under A} {f : A ⟶ B} {D : BP.{u} p}
    {b : B ⟶ D} {c : C.right ⟶ D} (h : IsPushout f C.hom b c)
    {n : ℕ} {ι : Fin n → (Under.mk f ⟶ C)} (hc : IsColimit (Cofan.mk C ι)) :
    ∃ j : Fin (n + 1) → (Under.mk f ⟶ Under.mk (C.hom ≫ c)),
      Nonempty (IsColimit (Cofan.mk _ j)) := by
  let T := Under.mk (C.hom ≫ c)
  let i : Under.mk f ⟶ T := Under.homMk b h.w
  let k : C ⟶ T := Under.homMk c rfl
  let j : Fin (n + 1) → (Under.mk f ⟶ T) := Fin.cases i fun a => ι a ≫ k
  have ex (s : Cofan (fun _ : Fin (n + 1) => Under.mk f)) :
      ∃! m : T ⟶ s.pt, ∀ a, j a ≫ m = s.inj a := by
    let l : C ⟶ s.pt := Cofan.IsColimit.desc hc (fun a => s.inj a.succ)
    have hl (a) : ι a ≫ l = s.inj a.succ :=
      Cofan.IsColimit.fac hc (fun a => s.inj a.succ) a
    have eq : f ≫ (s.inj 0).right = C.hom ≫ l.right :=
      (Under.w (s.inj 0)).trans (Under.w l).symm
    let d := h.desc _ _ eq
    let m : T ⟶ s.pt := Under.homMk d (by
      change (C.hom ≫ c) ≫ h.desc _ _ eq = _
      rw [Category.assoc, h.inr_desc, Under.w])
    have hi : i ≫ m = s.inj 0 := Under.UnderMorphism.ext (h.inl_desc _ _ eq)
    have hk : k ≫ m = l := Under.UnderMorphism.ext (h.inr_desc _ _ eq)
    refine ⟨m, ?_, ?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact hi
      | succ a =>
        change (ι a ≫ k) ≫ m = _
        rw [Category.assoc, hk, hl]
    · intro r hr
      have hrk : k ≫ r = l := by
        refine Cofan.IsColimit.hom_ext hc _ _ fun a => ?_
        change ι a ≫ k ≫ r = ι a ≫ l
        rw [← Category.assoc, hl]
        exact hr a.succ
      exact Under.UnderMorphism.ext (h.hom_ext
        (congrArg Under.Hom.right ((hr 0).trans hi.symm))
        (congrArg Under.Hom.right (hrk.trans hk.symm)))
  exact ⟨j, ⟨Cofan.IsColimit.mk _ (fun s => (ex s).choose)
    (fun s => (ex s).choose_spec.1) (fun s m hm => (ex s).choose_spec.2 m hm)⟩⟩

private theorem flatCofan (f : A ⟶ B) (hf : IsFaithfullyFlat f.hom) (n : ℕ) :
    ∃ (C : Under A) (ι : Fin (n + 1) → (Under.mk f ⟶ C)),
      Nonempty (IsColimit (Cofan.mk C ι)) ∧ IsFaithfullyFlat C.hom.hom := by
  induction n with
  | zero =>
    refine ⟨Under.mk f, fun _ => 𝟙 _, ⟨Cofan.IsColimit.mk _ (fun s => s.inj 0) ?_ ?_⟩, hf⟩
    · intro s i
      rw [Fin.eq_zero i]
      exact Category.id_comp _
    · intro s m hm
      exact (Category.id_comp m).symm.trans (hm 0)
  | succ n ih =>
    obtain ⟨C, ι, ⟨hc⟩, hC⟩ := ih
    obtain ⟨D, b, c, h, h', _⟩ := exists_completedPushout_reductions f C.hom hf
    obtain ⟨j, hj⟩ := consCofan h hc
    exact ⟨_, j, hj, isFaithfullyFlat_comp _ _ hC h'⟩

private theorem conerveOfCofans (f : A ⟶ B) (C : ℕ → Under A)
    (ι : ∀ n, Fin (n + 1) → (Under.mk f ⟶ C n))
    (hc : ∀ n, IsColimit (Cofan.mk (C n) (ι n)))
    (hf : ∀ n, IsFaithfullyFlat (C n).hom.hom) :
    Nonempty (FlatCechConerve f) := by
  let m {a b : SimplexCategory} (θ : a ⟶ b) : C a.len ⟶ C b.len :=
    Cofan.IsColimit.desc (hc a.len) fun i => ι b.len (θ.toOrderHom i)
  have fac {a b : SimplexCategory} (θ : a ⟶ b) (i) :
      ι a.len i ≫ m θ = ι b.len (θ.toOrderHom i) :=
    Cofan.IsColimit.fac (hc a.len) _ i
  let F : CosimplicialObject (Under A) :=
    { obj := fun a => C a.len
      map := fun θ => m θ
      map_id := fun a => by
        refine Cofan.IsColimit.hom_ext (hc a.len) _ _ fun i => ?_
        exact (fac _ i).trans (Category.comp_id _).symm
      map_comp := fun {a b c} θ ψ => by
        refine Cofan.IsColimit.hom_ext (hc a.len) _ _ fun i => ?_
        change ι a.len i ≫ m (θ ≫ ψ) = ι a.len i ≫ m θ ≫ m ψ
        rw [fac, ← Category.assoc, fac, fac]
        rfl }
  let α : (CosimplicialObject.const _).obj (Under.mk (𝟙 A)) ⟶ F :=
    { app := fun a => Under.homMk (C a.len).hom (Category.id_comp _)
      naturality := fun a b θ => by
        exact Under.UnderMorphism.ext ((Category.id_comp _).trans (Under.w (F.map θ)).symm) }
  let e : C 0 ≅ Under.mk f :=
    { hom := Cofan.IsColimit.desc (hc 0) (fun _ => 𝟙 _)
      inv := ι 0 0
      hom_inv_id := by
        refine Cofan.IsColimit.hom_ext (hc 0) _ _ fun i => ?_
        rw [← Category.assoc, Cofan.IsColimit.fac, Category.id_comp, Fin.eq_zero i]
        exact (Category.comp_id _).symm
      inv_hom_id := Cofan.IsColimit.fac (hc 0) _ 0 }
  refine ⟨⟨⟨Under.mk (𝟙 A), F, α⟩, rfl, e, ?_, ?_, hf⟩⟩
  · exact (Category.id_comp _).symm.trans (Under.w
      (𝟙 (Under.mk (𝟙 A)) ≫ α.app ⦋0⦌ ≫ e.hom))
  · intro n
    have h : (fun i : Fin (n + 1) => e.inv ≫ F.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) =
        ι n := funext fun i => fac (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) 0
    change IsColimit (Cofan.mk (C n) (fun i : Fin (n + 1) =>
      e.inv ≫ F.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)))
    rw [h]
    exact hc n

end Conerve

/-- Paper: BS Corollary 3.12, p. 33. Every faithfully flat morphism of bounded prisms
admits a Čech conerve built from iterated completed pushouts in `BP.{u} p`. -/
theorem exists_flatCechConerve
    {p : ℕ} [Fact p.Prime] {A B : BP.{u} p} (f : A ⟶ B)
    (hf : IsFaithfullyFlat f.hom) :
    Nonempty (FlatCechConerve f) := by
  choose C ι hc hf' using flatCofan f hf
  exact conerveOfCofans f C ι (fun n => (hc n).some) hf'

section Augmentation

variable {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p}

private def reindexHom (g : P ⟶ A) (T : Under A) :
    Under.mk g ⟶ (Under.map g).obj T :=
  Under.homMk T.hom rfl

private theorem reindexHom_comp (g : P ⟶ A) {T S : Under A} (h : T ⟶ S) :
    reindexHom g T ≫ (Under.map g).map h = reindexHom g S :=
  Under.UnderMorphism.ext (Under.w h)

private theorem reindexHom_eq (g : P ⟶ A) {T S : Under A}
    (e : T = Under.mk (𝟙 A)) (h : T ⟶ S) (e' : Under.mk g = (Under.map g).obj T) :
    eqToHom e' ≫ (Under.map g).map h = reindexHom g S := by
  subst T
  have aux {X : BP.{u} p} {a b : P ⟶ X} (q : a = b) :
      (eqToHom (congrArg Under.mk q)).right = 𝟙 X := by
    subst b
    rfl
  apply Under.UnderMorphism.ext
  change (eqToHom (congrArg Under.mk (Category.comp_id g).symm)).right ≫ h.right = S.hom
  rw [aux (Category.comp_id g).symm]
  exact Under.w h

private theorem aug_eq_map (g : P ⟶ A) {f : A ⟶ B} (N : FlatCechConerve f) :
    flatCechAug g N = (testModules P).map (reindexHom g (N.obj.right.obj ⦋0⦌)) :=
  congrArg (testModules P).map (reindexHom_eq g N.left_eq _ _)

end Augmentation

open scoped TensorProduct

section InverseLimit

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem eq_of_all_reductions (I : Ideal R) [IsHausdorff I R] {x y : R}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (I ^ (n + 1)) x = Ideal.Quotient.mk _ y) :
    x = y := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp (h n))

private theorem lift_compatible (I : Ideal R) [IsPrecomplete I R] (y : ℕ → R)
    (h : ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) (y n) =
      Ideal.Quotient.mk _ (y (n + 1))) :
    ∃ r, ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) (y n) = Ideal.Quotient.mk _ r := by
  have hc {m n : ℕ} (hmn : m ≤ n) :
      Ideal.Quotient.mk (I ^ (m + 1)) (y m) = Ideal.Quotient.mk _ (y n) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      exact ih.trans (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right
        (Nat.succ_le_succ hmn) (Ideal.Quotient.eq.mp (h n))))
  obtain ⟨r, hr⟩ := IsPrecomplete.prec' (I := I) y (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.Quotient.eq.mp (hc hmn)))
  refine ⟨r, fun n => (h n).trans (Ideal.Quotient.eq.mpr ?_)⟩
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hr (n + 1)

/-- Given primitives modulo each power, choose compatible ones by subtracting a lift
of their difference in the preceding kernel. This is the Mittag-Leffler step. -/
private theorem lift_primitive (I : Ideal R) (J : Ideal S)
    [IsPrecomplete I R] [IsHausdorff J S] (d : R →+ S)
    (hd : ∀ (n : ℕ) (x y : R), Ideal.Quotient.mk (I ^ (n + 1)) x = Ideal.Quotient.mk _ y →
      Ideal.Quotient.mk (J ^ (n + 1)) (d x) = Ideal.Quotient.mk _ (d y))
    (hk : ∀ (n : ℕ) (z : R), Ideal.Quotient.mk (J ^ (n + 1)) (d z) = 0 →
      ∃ w, d w = 0 ∧ Ideal.Quotient.mk (I ^ (n + 1)) w = Ideal.Quotient.mk _ z)
    (x : S) (hx : ∀ n : ℕ, ∃ y, Ideal.Quotient.mk (J ^ (n + 1)) (d y) =
      Ideal.Quotient.mk _ x) : ∃ y, d y = x := by
  let Y (n : ℕ) := {y : R // Ideal.Quotient.mk (J ^ (n + 1)) (d y) = Ideal.Quotient.mk _ x}
  have next (n : ℕ) (y : Y n) : ∃ z : Y (n + 1),
      Ideal.Quotient.mk (I ^ (n + 1)) y.val = Ideal.Quotient.mk _ z.val := by
    obtain ⟨z, hz⟩ := hx (n + 1)
    have hz' : Ideal.Quotient.mk (J ^ (n + 1)) (d z) = Ideal.Quotient.mk _ x :=
      Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ _) (Ideal.Quotient.eq.mp hz))
    obtain ⟨w, hw, hw'⟩ := hk n (z - y.val) (by rw [map_sub, map_sub, hz', y.property, sub_self])
    refine ⟨⟨z - w, by rw [map_sub, hw, sub_zero, hz]⟩, ?_⟩
    change _ = Ideal.Quotient.mk _ (z - w)
    rw [map_sub, hw', map_sub, sub_sub_cancel]
  let y : ∀ n, Y n := Nat.rec ⟨_, (hx 0).choose_spec⟩ fun n t => (next n t).choose
  obtain ⟨r, hr⟩ := lift_compatible I (fun n => (y n).val) (fun n => (next n (y n)).choose_spec)
  exact ⟨r, eq_of_all_reductions J (fun n => (hd n _ _ (hr n)).symm.trans (y n).property)⟩

end InverseLimit

section Amitsur

open Stacks.Descent AlternatingCofaceMapComplex

variable {R : Type u} [CommRing R] (X : CosimplicialObject (CommAlgCat.{u} R))

private def modulesOf : CosimplicialObject (ModuleCat.{u} R) :=
  X ⋙ forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)

private def prependFactor (n : ℕ) :
    (X.obj ⦋0⦌) ⊗[R] (X.obj ⦋n⦌) →ₐ[R] X.obj ⦋n + 1⦌ :=
  Algebra.TensorProduct.productMap (X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).hom
    (X.δ 0).hom

private def shiftMap (n : ℕ) :
    (lTensorFunctor R (X.obj ⦋0⦌)).obj ((modulesOf X).obj ⦋n⦌) ⟶
      (modulesOf X).obj ⦋n + 1⦌ :=
  ModuleCat.ofHom (prependFactor X n).toLinearMap

private theorem shiftMap_coface (n : ℕ) (i : Fin (n + 2)) :
    (lTensorFunctor R (X.obj ⦋0⦌)).map ((modulesOf X).δ i) ≫ shiftMap X (n + 1) =
      shiftMap X n ≫ (modulesOf X).δ i.succ := by
  have h₀ : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ X.δ i.succ =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0) := by
    rw [CosimplicialObject.δ, ← X.map_comp, SimplexCategory.const_comp]
    simp [SimplexCategory.δ]
  have h₁ : X.δ 0 ≫ X.δ i.succ = X.δ i ≫ X.δ 0 := by
    simp only [CosimplicialObject.δ, ← X.map_comp, SimplexCategory.δ_comp_δ (Fin.zero_le i),
      Fin.castSucc_zero]
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a x => ?_
  change X.obj ⦋n⦌ at x
  change prependFactor X (n + 1) (a ⊗ₜ[R] ((X.δ i).hom x)) =
    (X.δ i.succ).hom (prependFactor X n (a ⊗ₜ[R] x))
  rw [prependFactor, prependFactor, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_mul]
  exact congrArg₂ (· * ·) (congrArg (fun f => CommAlgCat.Hom.hom f a) h₀.symm)
    (congrArg (fun f => CommAlgCat.Hom.hom f x) h₁.symm)

private theorem shiftMap_d (n : ℕ) :
    (lTensorFunctor R (X.obj ⦋0⦌)).map (objD (modulesOf X) n) ≫ shiftMap X (n + 1) =
      shiftMap X n ≫ shiftedCofaceSum (modulesOf X) (n + 1) := by
  rw [objD, shiftedCofaceSum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, shiftMap_coface]

private theorem shiftMap_aug :
    (shiftMap X 0).hom ∘ₗ LinearMap.lTensor (X.obj ⦋0⦌) (Algebra.linearMap R (X.obj ⦋0⦌)) =
      (shiftedCofaceSum (modulesOf X) 0).hom ∘ₗ
        (TensorProduct.rid R (X.obj ⦋0⦌)).toLinearMap := by
  rw [shiftedCofaceSum_zero]
  refine TensorProduct.ext' fun a r => ?_
  change prependFactor X 0 (a ⊗ₜ[R] algebraMap R (X.obj ⦋0⦌) r) =
    (X.δ (1 : Fin 2)).hom (TensorProduct.rid R _ (a ⊗ₜ[R] r))
  rw [prependFactor, Algebra.TensorProduct.productMap_apply_tmul,
    ← SimplexCategory.δ_one_eq_const, AlgHom.commutes, TensorProduct.rid_tmul,
    map_smul, Algebra.smul_def, mul_comm]
  rfl

/-- The shifted-coface contraction of Stacks 023M works directly on any presentation
of the tensor powers, so no choice of an isomorphism of entire conerves is needed. -/
private theorem reduced_exact [Module.FaithfullyFlat R (X.obj ⦋0⦌)]
    (h : ∀ n, Function.Bijective (prependFactor X n)) :
    Function.Exact (algebraMap R (X.obj ⦋0⦌)) (objD (modulesOf X) 0).hom ∧
    ∀ n, Function.Exact (objD (modulesOf X) n).hom (objD (modulesOf X) (n + 1)).hom := by
  let e (n : ℕ) := LinearEquiv.ofBijective (shiftMap X n).hom (h n)
  constructor
  · refine exact_of_lTensor_ladder R (X.obj ⦋0⦌) (Algebra.linearMap R (X.obj ⦋0⦌))
      (objD (modulesOf X) 0).hom (TensorProduct.rid R _) (e 0) (e 1)
      (shiftedCofaceSum (modulesOf X) 0).hom (shiftedCofaceSum (modulesOf X) 1).hom
      (fun x => LinearMap.congr_fun (shiftMap_aug X) x)
      (fun x => congr($(shiftMap_d X 0) x)) ?_ (exists_shiftedCofaceSum_eq _ 0)
    intro r
    rw [objD, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul,
      Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
    change (X.δ (0 : Fin 2)).hom (algebraMap R _ r) -
      (X.δ (1 : Fin 2)).hom (algebraMap R _ r) = 0
    rw [AlgHom.commutes, AlgHom.commutes, sub_self]
  · intro n
    exact exact_of_lTensor_ladder R (X.obj ⦋0⦌) _ _ (e n) (e (n + 1)) (e (n + 2))
      (shiftedCofaceSum (modulesOf X) (n + 1)).hom
      (shiftedCofaceSum (modulesOf X) (n + 2)).hom
      (fun x => congr($(shiftMap_d X n) x))
      (fun x => congr($(shiftMap_d X (n + 1)) x))
      (fun x => congr($(d_squared (modulesOf X) n) x))
      (exists_shiftedCofaceSum_eq _ (n + 1))

end Amitsur

section Reductions

variable {p : ℕ} [Fact p.Prime] {A B : BP.{u} p}

private def reducedAlgebras (A : BP.{u} p) (e : ℕ) :
    Under A ⥤ CommAlgCat.{u} (A.obj.carrier ⧸ prismIdeal A ^ e) where
  obj T :=
    letI := (reductionMap e T.hom).toAlgebra
    CommAlgCat.of _ (T.right.obj.carrier ⧸ prismIdeal T.right ^ e)
  map {T U} g :=
    letI := (reductionMap e T.hom).toAlgebra
    letI := (reductionMap e U.hom).toAlgebra
    CommAlgCat.ofHom
      { reductionMap e g.right with
        commutes' := by
          intro x
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          refine Eq.trans ?_ (congrArg (fun f : A ⟶ U.right =>
            Ideal.Quotient.mk (prismIdeal U.right ^ e) (f.hom.toRingHom x)) (Under.w g))
          exact congrArg (Ideal.Quotient.mk _) (TauCeti.Prism.Hom.comp_apply
            g.right.hom T.hom.hom x).symm }
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (TauCeti.Prism.Hom.id_apply _ x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (TauCeti.Prism.Hom.comp_apply g.right.hom f.right.hom x)

private theorem reduced_ff (T : Under A) (ht : IsFaithfullyFlat T.hom.hom)
    (e : ℕ) (he : 1 ≤ e) :
    Module.FaithfullyFlat (A.obj.carrier ⧸ prismIdeal A ^ e)
      ((reducedAlgebras A e).obj T) := by
  rw [← RingHom.faithfullyFlat_algebraMap_iff]
  exact reductionMap_faithfullyFlat _ ht e he

end Reductions

section Consecutive

variable {p : ℕ} [Fact p.Prime] {A B : BP.{u} p} {f : A ⟶ B}

/-- Split the vertices of the simplex into vertex zero and its complement.
The universal property of the given conerve identifies the resulting binary coproduct. -/
private theorem consecutiveCofan (N : FlatCechConerve f) (n : ℕ) :
    Nonempty (IsColimit (BinaryCofan.mk
      (N.obj.right.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) (N.obj.right.δ 0))) := by
  let X := N.obj.right
  let ι (m : ℕ) (i : Fin (m + 1)) := N.zero_iso.inv ≫
    X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)
  let b := X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
  let c := X.δ (0 : Fin (n + 2))
  have hc (i : Fin (n + 1)) : ι n i ≫ c = ι (n + 1) i.succ := by
    dsimp only [ι, c, CosimplicialObject.δ]
    rw [Category.assoc, ← X.map_comp, SimplexCategory.const_comp]
    simp [SimplexCategory.δ]
  let j (s : BinaryCofan (X.obj ⦋0⦌) (X.obj ⦋n⦌)) :
      Fin (n + 2) → (Under.mk f ⟶ s.pt) :=
    Fin.cases (N.zero_iso.inv ≫ s.inl) (fun i => ι n i ≫ s.inr)
  let d (s : BinaryCofan (X.obj ⦋0⦌) (X.obj ⦋n⦌)) :=
    Cofan.IsColimit.desc (N.isCoproduct (n + 1)) (j s)
  have hd (s) (i) : ι (n + 1) i ≫ d s = j s i :=
    Cofan.IsColimit.fac (N.isCoproduct (n + 1)) (j s) i
  refine ⟨BinaryCofan.isColimitMk d ?_ ?_ ?_⟩
  · intro s
    apply (cancel_epi N.zero_iso.inv).mp
    rw [← Category.assoc]
    exact hd s 0
  · intro s
    refine Cofan.IsColimit.hom_ext (N.isCoproduct n) _ _ fun i => ?_
    change ι n i ≫ c ≫ d s = ι n i ≫ s.inr
    rw [← Category.assoc, hc, hd]
    rfl
  · intro s r h₀ h₁
    refine Cofan.IsColimit.hom_ext (N.isCoproduct (n + 1)) _ _ fun i => ?_
    change ι (n + 1) i ≫ r = ι (n + 1) i ≫ d s
    rw [hd]
    cases i using Fin.cases with
    | zero => exact (Category.assoc _ _ _).trans (congrArg (N.zero_iso.inv ≫ ·) h₀)
    | succ i =>
      rw [← hc, Category.assoc]
      exact congrArg (ι n i ≫ ·) h₁

private theorem pushout_of_cofan {T U V : Under A} {b : T ⟶ V} {c : U ⟶ V}
    (h : IsColimit (BinaryCofan.mk b c)) :
    IsPushout T.hom U.hom b.right c.right :=
  IsPushout.of_isColimit (IsColimit.pushoutCoconeEquivBinaryCofanInverse
    (f := T.hom) (g := U.hom) (c := BinaryCofan.mk b c) h)

end Consecutive

section RingSquares

open CommRingCat

variable {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]

private theorem tensor_bijective [Algebra R B] [Algebra R C] [Algebra R D]
    (b : B →ₐ[R] D) (c : C →ₐ[R] D)
    (h : IsPushout (ofHom (algebraMap R B)) (ofHom (algebraMap R C))
      (ofHom b.toRingHom) (ofHom c.toRingHom)) :
    Function.Bijective (Algebra.TensorProduct.productMap b c) := by
  have t := CommRingCat.isPushout_tensorProduct R B C
  let i := t.isoIsPushout _ _ h
  have he : ofHom (Algebra.TensorProduct.productMap b c).toRingHom = i.hom := by
    apply t.hom_ext
    · rw [show _ ≫ i.hom = _ from t.inl_isoIsPushout_hom _ _ h]
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => by
        change Algebra.TensorProduct.productMap b c (x ⊗ₜ[R] 1) = b x
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    · rw [show _ ≫ i.hom = _ from t.inr_isoIsPushout_hom _ _ h]
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => by
        change Algebra.TensorProduct.productMap b c (1 ⊗ₜ[R] x) = c x
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  change Function.Bijective (ofHom (Algebra.TensorProduct.productMap b c).toRingHom).hom
  rw [he]
  exact i.commRingCatIsoToRingEquiv.bijective

end RingSquares

/-- Paper: BS Corollary 3.12, p. 33, proof. Reduction of a binary completed pushout
along a flat cover is the ordinary tensor product of the reductions. -/
private theorem reduced_pushout {p : ℕ} [Fact p.Prime] {A : BP.{u} p}
    {T U V : Under A} (b : T ⟶ V) (c : U ⟶ V)
    (h : IsPushout T.hom U.hom b.right c.right)
    (ht : IsFaithfullyFlat T.hom.hom) (e : ℕ) :
    Function.Bijective (Algebra.TensorProduct.productMap
      ((reducedAlgebras A e).map b).hom ((reducedAlgebras A e).map c).hom) := by
  obtain ⟨E, i, j, hE, _, hr⟩ := exists_completedPushout_reductions T.hom U.hom ht
  let F := reduceRings p e
  suffices IsPushout (F.map T.hom) (F.map U.hom) (F.map b.right) (F.map c.right) from
    tensor_bijective _ _ this
  have hred : IsPushout (F.map T.hom) (F.map U.hom) (F.map i) (F.map j) := hr e
  refine hred.of_iso (.refl _) (.refl _) (.refl _)
    (F.mapIso (hE.isoIsPushout _ _ h)) (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Functor.mapIso_hom, ← Functor.map_comp,
      hE.inl_isoIsPushout_hom, Category.id_comp]
  · rw [Iso.refl_hom, Functor.mapIso_hom, ← Functor.map_comp,
      hE.inr_isoIsPushout_hom, Category.id_comp]

section Lift

open AlternatingCofaceMapComplex

variable {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p} {f : A ⟶ B}
    (N : FlatCechConerve f)

private def term (n : ℕ) := N.obj.right.obj ⦋n⦌

/-- The alternating differential on the underlying rings, before lifting universes. -/
private def rawD (n : ℕ) :
    (term N n).right.obj.carrier →+ (term N (n + 1)).right.obj.carrier :=
  (objD (modulesOf (N.obj.right ⋙ underAlgebras A)) n).hom.toAddMonoidHom

private theorem rawD_sq (n : ℕ) (x : (term N n).right.obj.carrier) :
    rawD N (n + 1) (rawD N n x) = 0 :=
  congr($(d_squared (modulesOf (N.obj.right ⋙ underAlgebras A)) n) x)

private theorem rawD_aug (x : A.obj.carrier) :
    rawD N 0 ((term N 0).hom.hom.toRingHom x) = 0 := by
  let Y : CosimplicialObject (CommAlgCat A.obj.carrier) := N.obj.right ⋙ underAlgebras A
  change (objD (modulesOf Y) 0).hom (algebraMap A.obj.carrier (Y.obj ⦋0⦌) x) = 0
  rw [objD, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul,
    Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  change (Y.δ (0 : Fin 2)).hom (algebraMap _ _ x) -
    (Y.δ (1 : Fin 2)).hom (algebraMap _ _ x) = 0
  rw [AlgHom.commutes, AlgHom.commutes, sub_self]

private theorem objD_apply {R : Type*} [Ring R] (Y : CosimplicialObject (ModuleCat.{u} R))
    (n : ℕ) (x : Y.obj ⦋n⦌) :
    (objD Y n).hom x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Y.δ i).hom x := by
  simp only [objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply]

private theorem objD_natural.{v} {R S : Type*} [Ring R] [Ring S]
    (Y : CosimplicialObject (ModuleCat.{u} R)) (Z : CosimplicialObject (ModuleCat.{v} S))
    (n : ℕ) (a : Y.obj ⦋n⦌ →+ Z.obj ⦋n⦌) (b : Y.obj ⦋n + 1⦌ →+ Z.obj ⦋n + 1⦌)
    (x : Y.obj ⦋n⦌) (h : ∀ i : Fin (n + 2), b ((Y.δ i).hom x) = (Z.δ i).hom (a x)) :
    b ((objD Y n).hom x) = (objD Z n).hom (a x) := by
  rw [objD_apply, objD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, h]

private theorem rawD_mod (n e : ℕ) (x : (term N n).right.obj.carrier) :
    Ideal.Quotient.mk (prismIdeal (term N (n + 1)).right ^ e) (rawD N n x) =
      (objD (modulesOf (N.obj.right ⋙ reducedAlgebras A e)) n).hom
        (Ideal.Quotient.mk (prismIdeal (term N n).right ^ e) x) := by
  exact objD_natural (modulesOf (N.obj.right ⋙ underAlgebras A))
    (modulesOf (N.obj.right ⋙ reducedAlgebras A e)) n
    (Ideal.Quotient.mk (prismIdeal (term N n).right ^ e)).toAddMonoidHom
    (Ideal.Quotient.mk (prismIdeal (term N (n + 1)).right ^ e)).toAddMonoidHom x (fun _ => rfl)

private theorem rawD_congr (n e : ℕ) (x y : (term N n).right.obj.carrier)
    (h : Ideal.Quotient.mk (prismIdeal (term N n).right ^ e) x = Ideal.Quotient.mk _ y) :
    Ideal.Quotient.mk (prismIdeal (term N (n + 1)).right ^ e) (rawD N n x) =
      Ideal.Quotient.mk _ (rawD N n y) := by
  rw [rawD_mod, rawD_mod, h]

/-- Prepending a factor to the reduced conerve is an isomorphism, so the
faithfully flat Amitsur argument applies at this level. -/
private theorem reduction_exact (e : ℕ) (he : 1 ≤ e) :
    let Y := N.obj.right ⋙ reducedAlgebras A e
    Function.Exact (algebraMap (A.obj.carrier ⧸ prismIdeal A ^ e) (Y.obj ⦋0⦌))
      (objD (modulesOf Y) 0).hom ∧
    ∀ n, Function.Exact (objD (modulesOf Y) n).hom (objD (modulesOf Y) (n + 1)).hom := by
  intro Y
  have : Module.FaithfullyFlat (A.obj.carrier ⧸ prismIdeal A ^ e) (Y.obj ⦋0⦌) :=
    reduced_ff _ (N.faithfullyFlat_obj 0) e he
  refine reduced_exact Y fun n => ?_
  exact reduced_pushout _ _ (pushout_of_cofan (consecutiveCofan N n).some)
    (N.faithfullyFlat_obj 0) e

private theorem approx_aug (e : ℕ) (he : 1 ≤ e) (x : (term N 0).right.obj.carrier)
    (hx : Ideal.Quotient.mk (prismIdeal (term N 1).right ^ e) (rawD N 0 x) = 0) :
    ∃ y, Ideal.Quotient.mk (prismIdeal (term N 0).right ^ e)
      ((term N 0).hom.hom.toRingHom y) = Ideal.Quotient.mk _ x := by
  rw [rawD_mod] at hx
  obtain ⟨y, hy⟩ := ((reduction_exact N e he).1 _).mp hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y, hy⟩

private theorem approx_d (n e : ℕ) (he : 1 ≤ e) (x : (term N (n + 1)).right.obj.carrier)
    (hx : Ideal.Quotient.mk (prismIdeal (term N (n + 2)).right ^ e) (rawD N (n + 1) x) = 0) :
    ∃ y, Ideal.Quotient.mk (prismIdeal (term N (n + 1)).right ^ e) (rawD N n y) =
      Ideal.Quotient.mk _ x := by
  rw [rawD_mod] at hx
  obtain ⟨y, hy⟩ := ((reduction_exact N e he).2 n _).mp hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y, (rawD_mod N n e y).trans hy⟩

private theorem aug_inj_mod (e : ℕ) (he : 1 ≤ e) :
    Function.Injective (reductionMap e (term N 0).hom) :=
  (reductionMap_faithfullyFlat _ (N.faithfullyFlat_obj 0) e he).injective

private theorem complete_ring (C : BP.{u} p) :
    IsAdicComplete (prismIdeal C) C.obj.carrier :=
  prism_complete C.obj.prism C.property

private theorem raw_inj : Function.Injective (term N 0).hom.hom.toRingHom := by
  have := complete_ring A
  intro x y h
  exact eq_of_all_reductions (prismIdeal A) fun n =>
    aug_inj_mod N _ (Nat.succ_pos n)
      (congrArg (Ideal.Quotient.mk (prismIdeal (term N 0).right ^ (n + 1))) h)

private theorem raw_exact_aug (x : (term N 0).right.obj.carrier) (hx : rawD N 0 x = 0) :
    ∃ y, (term N 0).hom.hom.toRingHom y = x := by
  have := complete_ring A
  have := complete_ring (term N 0).right
  refine lift_primitive (prismIdeal A) (prismIdeal (term N 0).right)
    (term N 0).hom.hom.toRingHom.toAddMonoidHom ?_ ?_ x
    (fun n => approx_aug N _ (Nat.succ_pos n) x (by rw [hx, map_zero]))
  · exact fun n _ _ h => congrArg (reductionMap (n + 1) (term N 0).hom) h
  · intro n z hz
    refine ⟨0, map_zero _, ?_⟩
    rw [map_zero]
    apply aug_inj_mod N _ (Nat.succ_pos n)
    rw [map_zero]
    exact hz.symm

private theorem raw_exact_d (n : ℕ) (x : (term N (n + 1)).right.obj.carrier)
    (hx : rawD N (n + 1) x = 0) : ∃ y, rawD N n y = x := by
  have := complete_ring (term N n).right
  have := complete_ring (term N (n + 1)).right
  refine lift_primitive (prismIdeal (term N n).right) (prismIdeal (term N (n + 1)).right)
    (rawD N n) (fun e => rawD_congr N n (e + 1)) ?_ x
    (fun e => approx_d N n _ (Nat.succ_pos e) x (by rw [hx, map_zero]))
  intro e z hz
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := approx_aug N _ (Nat.succ_pos e) z hz
    exact ⟨_, rawD_aug N y, hy⟩
  | succ n =>
    obtain ⟨y, hy⟩ := approx_d N n _ (Nat.succ_pos e) z hz
    exact ⟨_, rawD_sq N n y, hy⟩

end Lift

section Transport

variable {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p} (g : P ⟶ A)
    {f : A ⟶ B} (N : FlatCechConerve f)

private theorem aug_down (x : (testModules P).obj (Under.mk g)) :
    (flatCechAug g N x).down = (term N 0).hom.hom.toRingHom x.down := by
  rw [aug_eq_map]
  rfl

private theorem d_down (n : ℕ) (x : (flatCechComplex g N).X n) :
    ((flatCechComplex g N).d n (n + 1) x).down = rawD N n x.down := by
  let F : CosimplicialObject (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)) :=
    N.obj.right ⋙ Under.map g ⋙ testModules P
  have hd : (flatCechComplex g N).d n (n + 1) = AlternatingCofaceMapComplex.objD F n :=
    alternatingCofaceMapComplex_obj_d F n
  rw [hd]
  exact objD_natural F (modulesOf (N.obj.right ⋙ underAlgebras A)) n
    (AddEquiv.ulift (α := (term N n).right.obj.carrier)).toAddMonoidHom
    (AddEquiv.ulift (α := (term N (n + 1)).right.obj.carrier)).toAddMonoidHom x (fun _ => rfl)

end Transport

/-- Paper: BS Corollary 3.12, p. 33. For any faithfully flat morphism `f : A ⟶ B` of bounded
prisms and any `FlatCechConerve f`, the augmented Čech cochain complex
`0 → A → B → B ⊗̂_A B → ⋯` is exact in every degree:
1. the augmentation `A → B` is injective;
2. `A → B → B ⊗̂_A B` is exact;
3. `B^⊗̂(n+1) → B^⊗̂(n+2) → B^⊗̂(n+3)` is exact for every `n : ℕ`. -/
theorem flatCechConerve_exact
    {p : ℕ} [Fact p.Prime] {P A B : BP.{u} p} (g : P ⟶ A) {f : A ⟶ B}
    (N : FlatCechConerve f) :
    Mono (flatCechAug g N) ∧
    (ShortComplex.mk (flatCechAug g N) ((flatCechComplex g N).d 0 1)
      (flatCechAug_comp_d_zero g N)).Exact ∧
    ∀ n : ℕ, (flatCechComplex g N).ExactAt (n + 1) := by
  refine ⟨(ModuleCat.mono_iff_injective _).mpr ?_,
    (ShortComplex.moduleCat_exact_iff _).mpr ?_, fun n => ?_⟩
  · intro x y h
    apply ULift.ext
    apply raw_inj N
    rw [← aug_down g N x, ← aug_down g N y, h]
  · intro x hx
    have h : rawD N 0 x.down = 0 := (d_down g N 0 x).symm.trans (congrArg ULift.down hx)
    obtain ⟨y, hy⟩ := raw_exact_aug N _ h
    exact ⟨ULift.up y, ULift.ext ((aug_down g N _).trans hy)⟩
  · rw [HomologicalComplex.exactAt_iff' _ n _ (n + 2)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    have h : rawD N (n + 1) x.down = 0 :=
      (d_down g N (n + 1) x).symm.trans (congrArg ULift.down hx)
    obtain ⟨y, hy⟩ := raw_exact_d N n _ h
    exact ⟨ULift.up y, ULift.ext ((d_down g N n _).trans hy)⟩

section Sheaf

open Opposite

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

private theorem flatSquare {U V W : (Under P)ᵒᵖ} (a : V ⟶ U) (g : W ⟶ U)
    (ha : IsFaithfullyFlat a.unop.right.hom) :
    ∃ (T : (Under P)ᵒᵖ) (b : T ⟶ V) (c : T ⟶ W),
      b ≫ a = c ≫ g ∧ IsFaithfullyFlat c.unop.right.hom := by
  obtain ⟨D, b, c, hpo, hc, _⟩ :=
    exists_completedPushout_reductions a.unop.right g.unop.right ha
  have h := hpo.w
  let T := Under.mk (W.unop.hom ≫ c)
  let d : W.unop ⟶ T := Under.homMk c rfl
  let e : V.unop ⟶ T := Under.homMk b (by
    rw [← Under.w a.unop, Category.assoc, h, ← Category.assoc, Under.w g.unop]
    rfl)
  exact ⟨op T, e.op, d.op, Quiver.Hom.unop_inj (Under.UnderMorphism.ext h), hc⟩

/-- The sieves containing a single flat cover form a topology that contains
the generators of the test topology. -/
private theorem containsFlat {U : (Under P)ᵒᵖ} (S : Sieve U) (h : S ∈ testTopology P U) :
    ∃ (V : (Under P)ᵒᵖ) (a : V ⟶ U), S a ∧ IsFaithfullyFlat a.unop.right.hom := by
  let J : GrothendieckTopology (Under P)ᵒᵖ :=
    { sieves := fun X => {R | ∃ (Y : (Under P)ᵒᵖ) (a : Y ⟶ X), R a ∧
          IsFaithfullyFlat a.unop.right.hom}
      top_mem' := fun X => ⟨X, 𝟙 X, trivial, isFaithfullyFlat_id _⟩
      pullback_stable' := by
        rintro X Y R g ⟨V, a, ha, hf⟩
        obtain ⟨T, b, c, he, hc⟩ := flatSquare a g hf
        exact ⟨T, c, show R (c ≫ g) from he ▸ R.downward_closed ha b, hc⟩
      transitive' := by
        rintro X R ⟨V, a, ha, hf⟩ T ht
        obtain ⟨W, b, hb, hg⟩ := ht ha
        exact ⟨W, b ≫ a, hb, isFaithfullyFlat_comp _ _ hf hg⟩ }
  exact (show testTopology P ≤ J from sInf_le (fun _ _ hx => hx)) _ h

private theorem differential_zero {R : Type*} [Ring R]
    (F : CosimplicialObject (ModuleCat.{u+1} R)) :
    ((alternatingCofaceMapComplex _).obj F).d 0 1 =
      (F.δ 0 - F.δ 1 : F.obj ⦋0⦌ ⟶ F.obj ⦋1⦌) := by
  refine (CochainComplex.of_d (fun n => F.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD F) 0).trans ?_
  rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, sub_eq_add_neg]

/-- The first two exactness assertions give unique descent along one flat cover. -/
private theorem flatDescentElement {U V : Under P} (a : U ⟶ V)
    (ha : IsFaithfullyFlat a.right.hom) (x : (testModules P).obj V)
    (hx : ∀ {W : Under P} (b c : V ⟶ W), a ≫ b = a ≫ c →
      (testModules P).map b x = (testModules P).map c x) :
    ∃! y : (testModules P).obj U, (testModules P).map a y = x := by
  obtain ⟨N⟩ := exists_flatCechConerve _ ha
  let g := U.hom
  let F := testModules P
  let G := Under.map g
  let T := N.obj.right.obj ⦋0⦌
  let k : U ⟶ G.obj T := reindexHom g T
  let e : G.obj T ≅ V := G.mapIso N.zero_iso ≪≫
    Under.isoMk (Iso.refl _) (by
      change (U.hom ≫ a.right) ≫ 𝟙 _ = V.hom
      rw [Category.comp_id, Under.w])
  have he : k ≫ e.hom = a :=
    Under.UnderMorphism.ext (by
      change T.hom ≫ N.zero_iso.hom.right ≫ 𝟙 _ = a.right
      rw [Category.comp_id]
      exact Under.w N.zero_iso.hom)
  have hi : a ≫ e.inv = k := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨hm, h0, _⟩ := flatCechConerve_exact g N
  have hinj : Function.Injective (F.map k) := by
    rw [aug_eq_map] at hm
    exact (ModuleCat.mono_iff_injective _).mp hm
  let b (i : Fin 2) := G.map (N.obj.right.δ i)
  have hb (i : Fin 2) : k ≫ b i = reindexHom g (N.obj.right.obj ⦋1⦌) :=
    reindexHom_comp g _
  have h : F.map (b 0) (F.map e.inv x) = F.map (b 1) (F.map e.inv x) := by
    rw [← F.map_comp_apply, ← F.map_comp_apply]
    exact hx _ _ (by rw [← Category.assoc, ← Category.assoc, hi, hb, hb])
  have hz : (flatCechComplex g N).d 0 1 (F.map e.inv x) = 0 := by
    unfold flatCechComplex
    rw [differential_zero]
    exact sub_eq_zero.mpr h
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h0 _ hz
  change flatCechAug g N y = F.map e.inv x at hy
  rw [aug_eq_map] at hy
  refine ⟨y, ?_, ?_⟩
  · change F.map a y = x
    rw [← he, F.map_comp_apply, show F.map k y = _ from hy, ← F.map_comp_apply,
      e.inv_hom_id, F.map_id]
    rfl
  · intro z hz'
    apply hinj
    rw [show F.map k y = _ from hy, ← hi, F.map_comp_apply, show F.map a z = x from hz']

end Sheaf

open Opposite

/-- Paper: BS Corollary 3.12, p. 33. The structure presheaf `testModules P` is a sheaf
for `testTopology P` on `(Under P)ᵒᵖ`. -/
theorem testModules_isSheaf
    {p : ℕ} [Fact p.Prime] (P : BP.{u} p) :
    Presheaf.IsSheaf (testTopology P) ((opOpEquivalence (Under P)).functor ⋙ testModules P) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  let F := (opOpEquivalence (Under P)).functor ⋙ testModules P ⋙ forget _
  have desc {U V : (Under P)ᵒᵖ} (a : V ⟶ U) (ha : IsFaithfullyFlat a.unop.right.hom)
      (x : F.obj (Opposite.op V))
      (hx : ∀ {W : (Under P)ᵒᵖ} (b c : W ⟶ V), b ≫ a = c ≫ a →
        F.map b.op x = F.map c.op x) :
      ∃! y, F.map a.op y = x :=
    flatDescentElement a.unop ha x fun b c h => hx b.op c.op (Quiver.Hom.unop_inj h)
  have inj {U V : (Under P)ᵒᵖ} (a : V ⟶ U) (ha : IsFaithfullyFlat a.unop.right.hom) :
      Function.Injective (F.map a.op) := by
    intro x y h
    have h' := desc a ha (F.map a.op x) (fun b c e => by
      rw [← F.map_comp_apply, ← F.map_comp_apply, ← op_comp, ← op_comp, e])
    exact h'.unique rfl h.symm
  intro U S hS x hx
  obtain ⟨V, a, ha, hf⟩ := containsFlat S hS
  obtain ⟨y, hy, -⟩ := desc a hf (x a ha) fun b c => hx b c ha ha
  refine ⟨y, ?_, fun z hz => inj a hf ((hz a ha).trans hy.symm)⟩
  intro W g hg
  obtain ⟨T, b, c, h, hc⟩ := flatSquare a g hf
  apply inj c hc
  change F.map c.op (F.map g.op y) = F.map c.op (x g hg)
  rw [← F.map_comp_apply, ← op_comp, ← h, op_comp, F.map_comp_apply, hy]
  exact hx b c ha hg h

end Masullo.Foundations.PrismaticSite

end
end
