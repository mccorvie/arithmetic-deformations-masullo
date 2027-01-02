module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Analytic
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Analytic charts as formal models

Complete, Theorem II.3.8.4.1, pp. 210–212. The nearby cycles are defined by restricting an analytic
sheaf along `adicModel`, which regards an affinoid chart as the formal model of its plus ring. We
prove that `adicModel` is fully faithful. Thus no morphisms of charts are lost or added, and the
sections over the generic fibre of a chart are its actual sections.

The proof shows that maps of formal models `Spf T ⟶ Spf S` over the residue ring are the same as maps
of algebras `S ⟶ T` when `T` is `p`-adically complete.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open scoped TensorProduct

universe u

section Quotient

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private theorem quotient_pullback (I : Ideal R) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R A)))))
      (Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap (I.map (algebraMap R A)) (algebraMap R A) Ideal.le_comap_map)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  apply isPullback_SpecMap_of_isPushout
  let e : (A ⊗[R] (R ⧸ I)) ≃+* (A ⧸ I.map (algebraMap R A)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm.toRingEquiv
  refine (CommRingCat.isPushout_tensorProduct R A (R ⧸ I)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) e.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext a
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm (a ⊗ₜ[R] 1) = _
    rw [← map_one (Ideal.Quotient.mk I),
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, one_smul]
    rfl
  · ext r
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm
      (1 ⊗ₜ[R] Ideal.Quotient.mk I r) = _
    simp [Algebra.algebraMap_eq_smul_one]

end Quotient

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

section Models

variable (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))

/-- The ideal of the reduction modulo `p ^ (n + 1)`, extended from the residue ring. -/
@[expose] def levelIdeal (n : ℕ) : Ideal T :=
  (Ideal.span {(p : P.obj.carrier ⧸ P.obj.prism.ideal)} ^ (n + 1)).map (algebraMap _ T)

theorem levelIdeal_eq (n : ℕ) : levelIdeal T n = Ideal.span {(p : T)} ^ (n + 1) := by
  rw [levelIdeal, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The projection from a reduction of a formal model to the spectrum of its ring. -/
@[expose] def modelFst (n : ℕ) : ((models P).obj (op T)).level n ⟶ Spec (CommRingCat.of T) :=
  pullback.fst _ _

private theorem exists_levelPoint (n : ℕ) :
    ∃ e : Spec (CommRingCat.of (T ⧸ levelIdeal T n)) ≅ ((models P).obj (op T)).level n,
      e.hom ≫ modelFst T n = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (levelIdeal T n))) :=
  ⟨(quotient_pullback (A := T)
    (Ideal.span {(p : P.obj.carrier ⧸ P.obj.prism.ideal)} ^ (n + 1))).isoPullback,
    IsPullback.isoPullback_hom_fst _⟩

/-- The reduction of a formal model modulo `p ^ (n + 1)` is the spectrum of the quotient ring. -/
def levelPoint (n : ℕ) :
    Spec (CommRingCat.of (T ⧸ levelIdeal T n)) ≅ ((models P).obj (op T)).level n :=
  (exists_levelPoint T n).choose

theorem levelPoint_fst (n : ℕ) : (levelPoint T n).hom ≫ modelFst T n =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (levelIdeal T n))) :=
  (exists_levelPoint T n).choose_spec

theorem modelFst_step (n : ℕ) :
    ((models P).obj (op T)).step n ≫ modelFst T (n + 1) = modelFst T n :=
  pullback.lift_fst _ _ _

theorem modelFst_over (n : ℕ) : modelFst T n ≫
    Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) T)) =
      ((models P).obj (op T)).proj n ≫ baseMap P n :=
  pullback.condition

variable {T} {S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem models_map_fst (f : S ⟶ T) (n : ℕ) : ((models P).map f.op).app n ≫ modelFst S n =
    modelFst T n ≫ Spec.map (CommRingCat.ofHom f.hom.toRingHom) :=
  pullback.lift_fst _ _ _

/-- Maps into a formal affine model are determined by their maps to the spectrum. -/
theorem models_hom_ext {Y : PadicFormalTarget P} {a b : Y ⟶ (models P).obj (op S)}
    (h : ∀ n, a.app n ≫ modelFst S n = b.app n ≫ modelFst S n) : a = b :=
  PadicFormalTarget.Hom.ext (funext fun n => pullback.hom_ext (h n) ((a.over n).trans (b.over n).symm))

/-- The ring map underlying a map of formal models at precision `n`. -/
@[expose] def levelMap (g : (models P).obj (op T) ⟶ (models P).obj (op S)) (n : ℕ) :
    S →+* T ⧸ levelIdeal T n :=
  (Spec.preimage ((levelPoint T n).hom ≫ g.app n ≫ modelFst S n)).hom

theorem levelMap_spec (g : (models P).obj (op T) ⟶ (models P).obj (op S)) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (levelMap g n)) = (levelPoint T n).hom ≫ g.app n ≫ modelFst S n :=
  Spec.map_preimage _

private theorem spec_inj {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem spec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

theorem levelMap_map (f : S ⟶ T) (n : ℕ) :
    levelMap ((models P).map f.op) n = (Ideal.Quotient.mk (levelIdeal T n)).comp f.hom.toRingHom := by
  refine spec_inj ((levelMap_spec _ n).trans ?_)
  rw [models_map_fst, ← Category.assoc, levelPoint_fst]
  exact (spec_comp _ _).symm

theorem levelIdeal_succ_le (n : ℕ) : levelIdeal T (n + 1) ≤ levelIdeal T n :=
  Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ _))

theorem levelPoint_step (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (levelIdeal_succ_le (T := T) n))) ≫
      (levelPoint T (n + 1)).hom = (levelPoint T n).hom ≫ ((models P).obj (op T)).step n := by
  have hm : Mono (modelFst T (n + 1)) := by
    have : IsClosedImmersion (baseMap P (n + 1)) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    exact inferInstanceAs (Mono (pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) T)))
      (baseMap P (n + 1))))
  apply (cancel_mono (modelFst T (n + 1))).mp
  rw [Category.assoc, Category.assoc, levelPoint_fst, modelFst_step, levelPoint_fst]
  exact (spec_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) rfl)

theorem levelMap_succ (g : (models P).obj (op T) ⟶ (models P).obj (op S)) (n : ℕ) :
    (Ideal.Quotient.factor (levelIdeal_succ_le (T := T) n)).comp (levelMap g (n + 1)) =
      levelMap g n := by
  refine spec_inj ((spec_comp _ _).trans ?_)
  rw [levelMap_spec, levelMap_spec, ← Category.assoc, levelPoint_step, Category.assoc,
    ← Category.assoc (((models P).obj (op T)).step n), g.naturality, Category.assoc, modelFst_step]

theorem levelMap_base (g : (models P).obj (op T) ⟶ (models P).obj (op S)) (n : ℕ)
    (x : P.obj.carrier ⧸ P.obj.prism.ideal) :
    levelMap g n (algebraMap _ S x) = Ideal.Quotient.mk _ (algebraMap _ T x) := by
  refine DFunLike.congr_fun (f := (levelMap g n).comp (algebraMap _ S))
    (g := (Ideal.Quotient.mk _).comp (algebraMap _ T)) (spec_inj ?_) x
  rw [spec_comp, spec_comp, levelMap_spec, Category.assoc, Category.assoc, modelFst_over,
    ← Category.assoc (g.app n), g.over, ← modelFst_over, ← Category.assoc, levelPoint_fst]

theorem models_map_injective (hT : IsHausdorff (Ideal.span {(p : T)}) T) {f g : S ⟶ T}
    (h : (models P).map f.op = (models P).map g.op) : f = g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : T)})).mpr fun n => ?_
  have e : Ideal.Quotient.mk (levelIdeal T n) (f.hom x) = Ideal.Quotient.mk (levelIdeal T n) (g.hom x) := by
    exact DFunLike.congr_fun ((levelMap_map f n).symm.trans
      ((congrArg (fun k => levelMap k n) h).trans (levelMap_map g n))) x
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  rw [Ideal.Quotient.eq, levelIdeal_eq] at e
  exact Ideal.pow_le_pow_right (Nat.le_succ n) e

theorem models_map_surjective (hT : IsAdicComplete (Ideal.span {(p : T)}) T)
    (g : (models P).obj (op T) ⟶ (models P).obj (op S)) : ∃ f : S ⟶ T, (models P).map f.op = g := by
  let I := Ideal.span {(p : T)}
  have hle (n : ℕ) : levelIdeal T n ≤ I ^ n :=
    (le_of_eq (levelIdeal_eq T n)).trans (Ideal.pow_le_pow_right (Nat.le_succ n))
  let F (n : ℕ) : S →+* T ⧸ I ^ n := (Ideal.Quotient.factor (hle n)).comp (levelMap g n)
  have hF {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow I hmn).comp (F n) = F m := by
    induction n, hmn using Nat.le_induction with
    | base =>
      refine RingHom.ext fun x => ?_
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (F m x)
      rw [RingHom.comp_apply, ← hy]
      rfl
    | succ n hmn ih =>
      rw [← ih]
      refine RingHom.ext fun x => ?_
      have e : Ideal.Quotient.factor (levelIdeal_succ_le (T := T) n) (levelMap g (n + 1) x) =
        levelMap g n x := DFunLike.congr_fun (levelMap_succ g n) x
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (levelMap g (n + 1) x)
      change Ideal.Quotient.factorPow I (hmn.trans (Nat.le_succ n))
          (Ideal.Quotient.factor (hle (n + 1)) (levelMap g (n + 1) x)) =
        Ideal.Quotient.factorPow I hmn (Ideal.Quotient.factor (hle n) (levelMap g n x))
      rw [← e, ← hy]
      rfl
  let f₀ : S →+* T := IsAdicComplete.liftRingHom I F hF
  have hf₀ (n : ℕ) (x : S) : Ideal.Quotient.mk (levelIdeal T n) (f₀ x) = levelMap g n x := by
    have e : F (n + 1) x = Ideal.Quotient.mk (I ^ (n + 1)) (f₀ x) :=
      (IsAdicComplete.mk_liftRingHom I F hF (n + 1) x).symm
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (levelMap g (n + 1) x)
    have e' : Ideal.Quotient.mk (I ^ (n + 1)) y = Ideal.Quotient.mk (I ^ (n + 1)) (f₀ x) := by
      rw [← e]
      change _ = Ideal.Quotient.factor (hle (n + 1)) (levelMap g (n + 1) x)
      rw [← hy]
      rfl
    rw [← DFunLike.congr_fun (levelMap_succ g n) x, RingHom.comp_apply, ← hy]
    change _ = Ideal.Quotient.mk (levelIdeal T n) y
    rw [Ideal.Quotient.eq] at e' ⊢
    rw [levelIdeal_eq, ← neg_sub]
    exact neg_mem e'
  have hb (x : P.obj.carrier ⧸ P.obj.prism.ideal) : f₀ (algebraMap _ S x) = algebraMap _ T x := by
    refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_
    have e := (hf₀ n _).trans (levelMap_base g n x)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    rw [Ideal.Quotient.eq] at e
    exact hle n e
  let f : S ⟶ T := CommAlgCat.ofHom { f₀ with commutes' := hb }
  refine ⟨f, models_hom_ext fun n => ?_⟩
  apply (cancel_epi (levelPoint T n).hom).mp
  rw [← levelMap_spec, ← levelMap_spec, levelMap_map]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext (hf₀ n))

end Models

section Charts

variable (X : PadicFormalTarget P)

/-- The plus ring of every analytic chart is `p`-adically complete. -/
theorem chart_plusRing (U : AdicEt (eta X)) : PlusRing p (ULift.down U.unop).obj.obj := by
  obtain ⟨S, V, W, j, -, -, a, b, c, -, -, hc, -⟩ := (ULift.down U.unop).property
  exact hc.1

theorem adicModel_map_left {U V : AdicEt (eta X)} (f : U ⟶ V) :
    ((adicModel X).map f).left = (models P).map f.unop.down.hom.hom.op := by rfl

/-- Two maps of analytic charts agree if their maps of formal models do. -/
instance instAdicModelFaithful : (adicModel X).Faithful where
  map_injective {U V f g} h := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply ObjectProperty.hom_ext
    apply Functor.Elements.hom_ext
    exact models_map_injective (chart_plusRing X U).1.toIsHausdorff
      (congrArg (fun k : (adicModel X).obj U ⟶ (adicModel X).obj V => k.left) h)

/-- Every map of formal models over `X` between analytic charts is a map of charts. -/
instance instAdicModelFull : (adicModel X).Full where
  map_surjective {U V} g := by
    obtain ⟨f, hf⟩ := models_map_surjective (chart_plusRing X U).1 g.left
    have hw : (models P).map f.op ≫ (ULift.down V.unop).obj.val = (ULift.down U.unop).obj.val := by
      rw [hf]
      exact Over.w g
    exact ⟨Quiver.Hom.op (ULift.up (ObjectProperty.homMk (Functor.Elements.homMk f hw))),
      Over.OverMorphism.ext hf⟩

end Charts

end Masullo.Foundations.PrismaticSite
