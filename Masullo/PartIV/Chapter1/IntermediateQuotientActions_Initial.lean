module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry
public import Mathlib.Algebra.Ring.Aut
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Initial_Imports

/-! Complete §IV.1.8.3, p. 399. Extending the action on an initial test and
retaining the specified cyclic descent on the special fibre. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient
open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion TauCeti
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {a : Generator D} {B : Base D}

local notation "E" => D.v.adicCompletion F

section
open Algebra.TensorProduct
variable {K K' R S P Q : Type} [CommRing K] [CommRing K'] [CommRing R] [CommRing S]
  [CommRing P] [CommRing Q] [Algebra K R] [Algebra R S] [Algebra K S]
  [IsScalarTower K R S] [Algebra K P] [Algebra K' S] [Algebra K' Q]

private theorem tensor_twist (eK : K ≃+* K') (eP : P ≃+* Q)
    (hs : algebraMap K S = (algebraMap K' S).comp eK.toRingHom)
    (hp : eP.toRingHom.comp (algebraMap K P) = (algebraMap K' Q).comp eK.toRingHom) :
    ∃ e : S ⊗[R] (R ⊗[K] P) ≃ₐ[S] S ⊗[K'] Q,
      ∀ r p, e (1 ⊗ₜ[R] (r ⊗ₜ[K] p)) = (algebraMap R S r) ⊗ₜ[K'] eP p := by
  have hs' : algebraMap K' S = (algebraMap K S).comp eK.symm.toRingHom := by
    ext x
    rw [RingHom.comp_apply, hs, RingHom.comp_apply]
    exact congrArg (algebraMap K' S) (eK.apply_symm_apply x).symm
  have hp' : eP.symm.toRingHom.comp (algebraMap K' Q) = (algebraMap K P).comp eK.symm.toRingHom := by
    ext x
    apply eP.injective
    change eP (eP.symm (algebraMap K' Q x)) = eP (algebraMap K P (eK.symm x))
    rw [RingEquiv.apply_symm_apply]
    exact (congrArg (algebraMap K' Q) (eK.apply_symm_apply x)).symm.trans
      (RingHom.congr_fun hp (eK.symm x)).symm
  let f : S ⊗[K] P →+* S ⊗[K'] Q :=
    mapRingHom eK.toRingHom (RingHom.id S) eP.toRingHom (by rw [RingHom.id_comp, hs]) hp
  let g : S ⊗[K'] Q →+* S ⊗[K] P :=
    mapRingHom eK.symm.toRingHom (RingHom.id S) eP.symm.toRingHom (by rw [RingHom.id_comp, hs']) hp'
  have hf (s : S) (p : P) : f (s ⊗ₜ p) = s ⊗ₜ eP p := mapRingHom_tmul _ _ _ _ _ _ _
  have hg (s : S) (q : Q) : g (s ⊗ₜ q) = s ⊗ₜ eP.symm q := mapRingHom_tmul _ _ _ _ _ _ _
  have hgf : g.comp f = RingHom.id _ := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s p => rw [RingHom.comp_apply, hf, hg, eP.symm_apply_apply, RingHom.id_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfg : f.comp g = RingHom.id _ := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s q => rw [RingHom.comp_apply, hg, hf, eP.apply_symm_apply, RingHom.id_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let f' : S ⊗[K] P →ₐ[S] S ⊗[K'] Q :=
    { f with commutes' := fun s ↦ (hf s 1).trans (congrArg (fun q ↦ s ⊗ₜ[K'] q) eP.map_one) }
  let g' : S ⊗[K'] Q →ₐ[S] S ⊗[K] P :=
    { g with commutes' := fun s ↦ (hg s 1).trans (congrArg (fun p ↦ s ⊗ₜ[K] p) eP.symm.map_one) }
  let e := AlgEquiv.ofAlgHom f' g' (AlgHom.ext (RingHom.congr_fun hfg))
    (AlgHom.ext (RingHom.congr_fun hgf))
  refine ⟨(cancelBaseChange K R S S P).trans e, fun r p ↦ ?_⟩
  rw [AlgEquiv.trans_apply, cancelBaseChange_tmul, Algebra.smul_def, mul_one]
  exact hf _ _

end

/-- A test initial for the arrows with trivial scalar. The special fibre admits such a test. -/
structure InitialTest (M : IntegralModel c) (B : Base D) where
  test : X M B
  initial : ∀ Z : X M B, ∃! _ : LocalCompletion.Arrow ⟨B, ⊥⟩ test Z, True

namespace InitialTest
variable (I : InitialTest M B)

private def translatedTest (s : Eˣ) (Z : X M B) : X M B :=
  { Z with pt := (translate D s Z.toIntegralLocalTest).pt }

private theorem point_one (Z : X M B) : (translate D 1 Z.toIntegralLocalTest).pt = Z.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) Z).1
  have h := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at h
  exact h

private def ordinaryBot (Z : X M B) : LocalCompletion.Arrow ⟨B, ⊥⟩ I.test Z :=
  (I.initial Z).exists.choose

private theorem ordinaryBot_one (Z : X M B) : (I.ordinaryBot Z).a = 1 :=
  Subgroup.mem_bot.mp (I.ordinaryBot Z).allowed

private def ordinary (a : Generator D) (Z : X M B) :
    LocalCompletion.Arrow (cyclic a B) I.test Z :=
  ⟨(I.ordinaryBot Z).a, bot_le (α := Subgroup _) (I.ordinaryBot Z).allowed,
    (I.ordinaryBot Z).φ, (I.ordinaryBot Z).coeff, (I.ordinaryBot Z).point⟩

private theorem ordinary_one (a : Generator D) (Z : X M B) : (I.ordinary a Z).a = 1 :=
  I.ordinaryBot_one Z

private def scalar (s : Eˣ) (Z : X M B) : LocalCompletion.Arrow ⟨B, ⊤⟩ I.test Z := by
  let j := I.ordinaryBot (translatedTest s Z)
  refine ⟨s, Subgroup.mem_top _, j.φ, j.coeff, ?_⟩
  have h := j.point
  rw [show j.a = 1 from I.ordinaryBot_one _, point_one] at h
  exact h

private theorem phi_unique {Z : X M B} (f h : LocalCompletion.Arrow ⟨B, ⊤⟩ I.test Z)
    (he : f.a = h.a) : f.φ = h.φ := by
  let j : LocalCompletion.Arrow ⟨B, ⊥⟩ I.test (translatedTest f.a Z) :=
    ⟨1, Subgroup.one_mem _, f.φ, f.coeff, f.point.trans (point_one (translatedTest f.a Z)).symm⟩
  let k : LocalCompletion.Arrow ⟨B, ⊥⟩ I.test (translatedTest f.a Z) :=
    ⟨1, Subgroup.one_mem _, h.φ, h.coeff, by
      rw [point_one]
      exact h.point.trans (by rw [he]; rfl)⟩
  obtain ⟨t, _, ht⟩ := I.initial (translatedTest f.a Z)
  exact congrArg (fun t : LocalCompletion.Arrow ⟨B, ⊥⟩ I.test (translatedTest f.a Z) ↦ t.φ)
    ((ht j trivial).trans (ht k trivial).symm)

-- Work with all scalar labels (including the chosen uniformizer) on the initial test.
def baseMap (s : Eˣ) : I.test.test ⟶ I.test.test := (I.scalar s I.test).φ

private theorem baseMap_one : I.baseMap 1 = 𝟙 I.test.test := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) I.test).1
  exact (I.phi_unique (I.scalar 1 I.test) f ha.symm).trans hφ

private theorem baseMap_mul (s t : Eˣ) : I.baseMap (s * t) = I.baseMap s ≫ I.baseMap t := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) I.test).2
    (I.scalar s I.test) (I.scalar t I.test)
  exact (I.phi_unique (I.scalar (s * t) I.test) f ha.symm).trans hφ

private theorem baseMap_continuous (b : I.test.test.carrier) :
    Continuous (fun u : D.units ↦ (I.baseMap u.val).toRingHom b) := by
  obtain ⟨O⟩ := unitOrbit_nonempty (D := D) I.test
  let j := I.scalar 1 O.test
  refine (O.eval_continuous (j.φ.toRingHom b)).congr fun u ↦ ?_
  obtain ⟨f, hf, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) I.test).2 j (O.eval u)
  have he : f.a = u.val := hf.trans (by rw [show j.a = 1 from rfl, O.eval_scalar, one_mul])
  exact congrArg (fun v : I.test.test ⟶ I.test.test ↦ v.toRingHom b)
    (hφ.symm.trans (I.phi_unique f (I.scalar u.val I.test) he))

private def cycScalar (s : (cyclic a B).scalars) :
    LocalCompletion.Arrow (cyclic a B) I.test I.test :=
  let f := I.scalar s.val I.test
  ⟨f.a, s.property, f.φ, f.coeff, f.point⟩

def cyclicOp (T : Cover M (cyclic a B)) (s : (cyclic a B).scalars) :
    (T.alg I.test).obj →+* (T.alg I.test).obj := T.pull (I.cycScalar s)


private theorem cyclicOp_one (T : Cover M (cyclic a B)) : I.cyclicOp T 1 = RingHom.id _ :=
  T.descent.identity _ rfl I.baseMap_one

private theorem cyclicOp_mul (T : Cover M (cyclic a B)) (s t : (cyclic a B).scalars) :
    I.cyclicOp T (s * t) = (I.cyclicOp T t).comp (I.cyclicOp T s) :=
  T.descent.composition _ _ _ rfl (I.baseMap_mul s.val t.val)


section
variable (T : Cover M (cyclic a B))

private theorem pull_smul {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (r : Y.test.carrier) (x : (T.alg Y).obj) : T.pull f (r • x) = f.φ.toRingHom r • T.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := T.descent.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : Z.test.carrier)) ⊗ₜ[Y.test.carrier] x) :=
      congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

private theorem cyclicOp_over (s : (cyclic a B).scalars) (b : I.test.test.carrier) :
    I.cyclicOp T s (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap s.val).toRingHom b) := by
  -- The scalar formula is the case of the section 1.
  have h := pull_smul T (I.cycScalar s) b 1
  simp only [Algebra.smul_def, map_one, mul_one] at h
  exact h

private def base (Z : X M B) : I.test.test.carrier →+* Z.test.carrier :=
  (I.ordinary a Z).φ.toRingHom

private def ordinaryTop (Z : X M B) : LocalCompletion.Arrow ⟨B, ⊤⟩ I.test Z :=
  let f := I.ordinaryBot Z
  ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩

private theorem base_square {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) :
    f.φ.toRingHom.comp (I.base (a := a) Y) = (I.base (a := a) Z).comp (I.baseMap f.a).toRingHom := by
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) I.test).2 (I.ordinaryTop Y) f
  obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) I.test).2
    (I.scalar f.a I.test) (I.ordinaryTop Z)
  have he : j.a = k.a := by
    rw [hj, hk, show (I.ordinaryTop Y).a = 1 from I.ordinaryBot_one Y,
      show (I.ordinaryTop Z).a = 1 from I.ordinaryBot_one Z, one_mul, mul_one]; rfl
  exact congrArg UniformTateTest.Hom.toRingHom (hj'.symm.trans ((I.phi_unique j k he).trans hk'))

private def sectionsEquiv (Z : X M B) :
    letI := (I.base (a := a) Z).toAlgebra
    (Z.test.carrier ⊗[I.test.test.carrier] (T.alg I.test).obj) ≃ₐ[Z.test.carrier] (T.alg Z).obj :=
  (T.descent.cartesian (I.ordinary a Z)).choose

private theorem sectionsEquiv_tmul (Z : X M B) (r : Z.test.carrier) (p : (T.alg I.test).obj) :
    letI := (I.base (a := a) Z).toAlgebra
    I.sectionsEquiv T Z (r ⊗ₜ p) = r • T.pull (I.ordinary a Z) p := by
  let := (I.base (a := a) Z).toAlgebra
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  exact congrArg (r • ·) ((T.descent.cartesian (I.ordinary a Z)).choose_spec p)

/-- A pullback on a labelled arrow is determined by the operator on the initial test
and the given ring map of the two tests. -/
def pull {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (ψ : (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hψ : ∀ b, ψ (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap f.a).toRingHom b)) :
    (T.alg Y).obj →+* (T.alg Z).obj := by
  let := (I.base (a := a) Y).toAlgebra
  let := (I.base (a := a) Z).toAlgebra
  let p := Algebra.TensorProduct.mapRingHom (I.baseMap f.a).toRingHom f.φ.toRingHom ψ
    (I.base_square (a := a) f) (RingHom.ext hψ)
  exact (I.sectionsEquiv T Z).toRingHom.comp (p.comp (I.sectionsEquiv T Y).symm.toRingHom)

private theorem pull_sections {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (ψ : (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hψ : ∀ b, ψ (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap f.a).toRingHom b))
    (r : Y.test.carrier) (p : (T.alg I.test).obj) :
    I.pull T f ψ hψ (r • T.pull (I.ordinary a Y) p) =
      f.φ.toRingHom r • T.pull (I.ordinary a Z) (ψ p) := by
  let := (I.base (a := a) Y).toAlgebra
  let := (I.base (a := a) Z).toAlgebra
  rw [← I.sectionsEquiv_tmul T Y r p, ← I.sectionsEquiv_tmul T Z (f.φ.toRingHom r) (ψ p)]
  simp only [pull, RingHom.comp_apply]
  rw [show (I.sectionsEquiv T Y).symm.toRingEquiv.toRingHom
    (I.sectionsEquiv T Y (r ⊗ₜ p)) = r ⊗ₜ p from (I.sectionsEquiv T Y).symm_apply_apply _,
    Algebra.TensorProduct.mapRingHom_tmul]
  rfl

private theorem pull_ext {Y : X M B} {A : Type} [CommRing A] (f h : (T.alg Y).obj →+* A)
    (he : ∀ (r : Y.test.carrier) (p : (T.alg I.test).obj),
      f (r • T.pull (I.ordinary a Y) p) = h (r • T.pull (I.ordinary a Y) p)) : f = h := by
  let := (I.base (a := a) Y).toAlgebra
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := (I.sectionsEquiv T Y).surjective z
  induction x using TensorProduct.inductionOn with
  | tmul r p => rw [I.sectionsEquiv_tmul]; exact he r p
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private def cyclicTop {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z :=
  ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩

theorem pull_cyclic {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) (hφ : j.φ = f.φ)
    (ψ : (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hψ : ∀ b, ψ (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap j.a).toRingHom b))
    (he : ψ = I.cyclicOp T ⟨f.a, f.allowed⟩) : I.pull T j ψ hψ = T.pull f := by
  apply I.pull_ext T
  intro r p
  rw [I.pull_sections, pull_smul, hφ, he]
  obtain ⟨f₁, hf₁, hf₁'⟩ := (arrow_laws (Q := cyclic a B) I.test).2 (I.ordinary a Y) f
  let s : (cyclic a B).scalars := ⟨f.a, f.allowed⟩
  obtain ⟨f₂, hf₂, hf₂'⟩ := (arrow_laws (Q := cyclic a B) I.test).2 (I.cycScalar s) (I.ordinary a Z)
  have hscalar : f₁.a = f₂.a := by
    rw [hf₁, hf₂, I.ordinary_one, I.ordinary_one, one_mul, mul_one]; rfl
  have hφ' := I.phi_unique (cyclicTop f₁) (cyclicTop f₂) hscalar
  have he' : f₁ = f₂ := by
    cases f₁; cases f₂; cases hscalar; cases hφ'; rfl
  have h₁ := T.descent.composition (I.ordinary a Y) f f₁ hf₁ hf₁'
  have h₂ := T.descent.composition (I.cycScalar s) (I.ordinary a Z) f₂ hf₂ hf₂'
  rw [he', h₂] at h₁
  exact congrArg (f.φ.toRingHom r • ·) (RingHom.congr_fun h₁ p)

theorem pull_comp {Y Z W : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (g : LocalCompletion.Arrow ⟨B, ⊤⟩ Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hφ : j.φ = f.φ ≫ g.φ)
    (ψf ψg ψj : (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hf : ∀ b, ψf (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap f.a).toRingHom b))
    (hg : ∀ b, ψg (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap g.a).toRingHom b))
    (hj : ∀ b, ψj (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap j.a).toRingHom b))
    (he : ψj = ψg.comp ψf) : I.pull T j ψj hj = (I.pull T g ψg hg).comp (I.pull T f ψf hf) := by
  apply I.pull_ext T
  intro r p
  rw [RingHom.comp_apply, I.pull_sections, I.pull_sections, I.pull_sections, hφ, he]
  rfl


private def baseRingEquiv (s : Eˣ) : I.test.test.carrier ≃+* I.test.test.carrier :=
  RingEquiv.ofRingHom (I.baseMap s).toRingHom (I.baseMap s⁻¹).toRingHom
    (by
      have h := (I.baseMap_mul s⁻¹ s).symm
      rw [inv_mul_cancel, I.baseMap_one] at h
      exact congrArg UniformTateTest.Hom.toRingHom h)
    (by
      have h := (I.baseMap_mul s s⁻¹).symm
      rw [mul_inv_cancel, I.baseMap_one] at h
      exact congrArg UniformTateTest.Hom.toRingHom h)

end

section
variable {K K' R S P Q : Type} [CommRing K] [CommRing K'] [CommRing R] [CommRing S]
  [CommRing P] [CommRing Q] [Algebra K P] [Algebra K' Q]

private theorem tensor_twist_maps (i : K →+* R) (j : K' →+* S) (φ : R →+* S)
    (eK : K ≃+* K') (eP : P ≃+* Q)
    (hs : φ.comp i = j.comp eK.toRingHom)
    (hp : eP.toRingHom.comp (algebraMap K P) = (algebraMap K' Q).comp eK.toRingHom) :
    letI := i.toAlgebra
    letI := φ.toAlgebra
    letI := j.toAlgebra
    ∃ e : S ⊗[R] (R ⊗[K] P) ≃ₐ[S] S ⊗[K'] Q,
      ∀ r p, e (1 ⊗ₜ[R] (r ⊗ₜ[K] p)) = φ r ⊗ₜ[K'] eP p := by
  let := i.toAlgebra
  let := φ.toAlgebra
  let := j.toAlgebra
  let : Algebra K S := (φ.comp i).toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq' rfl
  exact tensor_twist eK eP hs hp
end

section
variable (T : Cover M (cyclic a B))

theorem pull_cartesian {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (ψ : (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hψ : ∀ b, ψ (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap f.a).toRingHom b))
    (hbij : Function.Bijective ψ) : Cartesian (R := T.alg Y) (S := T.alg Z) f (I.pull T f ψ hψ) := by
  let := (I.base (a := a) Y).toAlgebra
  let := (I.base (a := a) Z).toAlgebra
  let := f.φ.toRingHom.toAlgebra
  let eψ := RingEquiv.ofBijective ψ hbij
  obtain ⟨b, hb⟩ := tensor_twist_maps (I.base (a := a) Y) (I.base (a := a) Z) f.φ.toRingHom
    (I.baseRingEquiv f.a) eψ (I.base_square (a := a) f) (RingHom.ext hψ)
  let c := Algebra.TensorProduct.congr (AlgEquiv.refl : Z.test.carrier ≃ₐ[Z.test.carrier] Z.test.carrier)
    (I.sectionsEquiv T Y).symm
  refine ⟨c.trans (b.trans (I.sectionsEquiv T Z)), fun x ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (I.sectionsEquiv T Y).surjective x
  induction w using TensorProduct.inductionOn with
  | tmul r p =>
    have hc : c (1 ⊗ₜ[Y.test.carrier] I.sectionsEquiv T Y (r ⊗ₜ p)) =
        1 ⊗ₜ[Y.test.carrier] (r ⊗ₜ[I.test.test.carrier] p) := by
      simp only [c, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        map_one, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rw [AlgEquiv.trans_apply, hc, AlgEquiv.trans_apply, hb, I.sectionsEquiv_tmul, I.sectionsEquiv_tmul,
      I.pull_sections]
    rfl
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]

theorem pull_continuous {L : Type} [TopologicalSpace L] {Y Z : X M B}
    (f : L → LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (ψ : L → (T.alg I.test).obj →+* (T.alg I.test).obj)
    (hψ : ∀ t b, ψ t (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap (f t).a).toRingHom b))
    (hbase : ∀ r, Continuous (fun t ↦ (f t).φ.toRingHom r))
    (hc : letI := moduleTopology I.test.test.carrier (T.alg I.test).obj;
      ∀ p, Continuous (fun t ↦ ψ t p)) (x : (T.alg Y).obj) :
    letI := moduleTopology Z.test.carrier (T.alg Z).obj
    Continuous (fun t ↦ I.pull T (f t) (ψ t) (hψ t) x) := by
  let := moduleTopology I.test.test.carrier (T.alg I.test).obj
  let := moduleTopology Z.test.carrier (T.alg Z).obj
  have := IsModuleTopology.toContinuousAdd Z.test.carrier (T.alg Z).obj
  let j := I.ordinary a Z
  let l : (T.alg I.test).obj →ₛₗ[j.φ.toRingHom] (T.alg Z).obj :=
    ⟨(T.pull j).toAddMonoidHom, pull_smul T j⟩
  have hl : Continuous (T.pull j) := IsModuleTopology.continuous_of_linearMapₛₗ j.φ.continuous_toRingHom l
  let := (I.base (a := a) Y).toAlgebra
  obtain ⟨w, rfl⟩ := (I.sectionsEquiv T Y).surjective x
  induction w using TensorProduct.inductionOn with
  | tmul r p =>
    refine ((hbase r).smul (hl.comp (hc p))).congr fun t ↦ ?_
    rw [I.sectionsEquiv_tmul, I.pull_sections]
    rfl
  | add x y hx hy => simp only [map_add]; exact hx.add hy

end

section LocalOperators

private def actionAut {G P : Type} [CommGroup G] [CommRing P] (op : G → P →+* P)
    (h1 : op 1 = RingHom.id P) (hm : ∀ u v, op (u * v) = (op v).comp (op u)) :
    G →* RingAut P where
  toFun u := RingEquiv.ofRingHom (op u) (op u⁻¹)
    (by rw [← hm, inv_mul_cancel, h1]) (by rw [← hm, mul_inv_cancel, h1])
  map_one' := RingEquiv.ext fun x ↦ RingHom.congr_fun h1 x
  map_mul' u v := RingEquiv.ext fun x ↦ by
    change op (u * v) x = op u (op v x)
    rw [mul_comm u v, hm]; rfl

/-- The prescribed cyclic descent defines automorphisms of the initial section algebra. -/
def cyclicAut (T : Cover M (cyclic a B)) : (cyclic a B).scalars →* RingAut (T.alg I.test).obj :=
  actionAut (I.cyclicOp T) (I.cyclicOp_one T) (I.cyclicOp_mul T)

private theorem cyclicAut_apply (T : Cover M (cyclic a B)) (s : (cyclic a B).scalars)
    (x : (T.alg I.test).obj) : I.cyclicAut T s x = I.cyclicOp T s x := rfl

/-- A local unit action on the initial section algebra commuting with the cyclic action. -/
structure LocalOperators (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units) where
  act : U →* RingAut (T.alg I.test).obj
  base_compatible : ∀ u b, act u (algebraMap _ _ b) = algebraMap _ _ ((I.baseMap u.val.val).toRingHom b)
  commute : ∀ u s, Commute (act u) (I.cyclicAut T s)
  continuous : letI := moduleTopology I.test.test.carrier (T.alg I.test).obj
    ∀ y, Continuous (fun u ↦ act u y)

/-- The affine lifting argument on the initial test preserves the chosen generator and all its powers. -/
theorem localOperators_nonempty (T : Cover M (cyclic a B)) :
    ∃ U : OpenSubgroup D.units, Nonempty (I.LocalOperators T U) := by
  let A := (T.alg I.test).obj
  have : Module.FinitePresentation I.test.test.carrier A :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective I.test.test.carrier A := Module.Flat.projective_of_finitePresentation
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : NonarchimedeanGroup D.units := inferInstance
  have : ZeroDimensionalSpace D.units := inferInstance
  let gen : (cyclic a B).scalars := ⟨a.localScalar, Subgroup.mem_zpowers _⟩
  obtain ⟨U, op, hover, h1, hmul, hcomm, hc⟩ := affine_local_action I.test.test A
    (fun u : D.units ↦ I.baseMap u.val) I.baseMap_one (fun u v ↦ I.baseMap_mul u.val v.val)
    I.baseMap_continuous (I.baseMap a.localScalar) (I.cyclicOp T gen) (I.cyclicOp_over T gen)
    (fun u ↦ (I.baseMap_mul _ _).symm.trans ((congrArg I.baseMap (mul_comm u.val a.localScalar)).trans
      (I.baseMap_mul _ _)))
  let α := actionAut op h1 hmul
  have hgen (u : U) : Commute (α u) (I.cyclicAut T gen) := by
    apply RingEquiv.ext
    intro x
    exact RingHom.congr_fun (hcomm u) x
  refine ⟨U, ⟨α, hover, fun u s ↦ ?_, hc⟩⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp s.property
  have he : gen ^ n = s := Subtype.ext hn
  rw [← he, map_zpow]
  exact (hgen u).zpow_right n

variable {I} {T : Cover M (cyclic a B)} {U : OpenSubgroup D.units} (op : I.LocalOperators T U)

/-- Apply the unit and cyclic operators to the initial section algebra for a labelled scalar. -/
def LocalOperators.operator (u : U) (s : Eˣ) (hs : s * u.val.val⁻¹ ∈ (cyclic a B).scalars) :
    RingAut (T.alg I.test).obj := op.act u * I.cyclicAut T ⟨s * u.val.val⁻¹, hs⟩

theorem LocalOperators.operator_over (u : U) (s : Eˣ) (hs : s * u.val.val⁻¹ ∈ (cyclic a B).scalars)
    (b : I.test.test.carrier) : op.operator u s hs (algebraMap _ _ b) =
      algebraMap _ _ ((I.baseMap s).toRingHom b) := by
  rw [operator, RingAut.mul_apply, cyclicAut_apply, I.cyclicOp_over, op.base_compatible]
  have h := I.baseMap_mul (s * u.val.val⁻¹) u.val.val
  rw [inv_mul_cancel_right] at h
  exact congrArg (fun f : I.test.test ⟶ I.test.test ↦ algebraMap _ _ (f.toRingHom b)) h.symm

theorem LocalOperators.operator_cyclic (s : Eˣ) (hs : s * ((1 : U).val.val)⁻¹ ∈ (cyclic a B).scalars)
    (t : (cyclic a B).scalars) (he : s = t.val) :
    (op.operator 1 s hs).toRingHom = I.cyclicOp T t := by
  have h : (⟨s * ((1 : U).val.val)⁻¹, hs⟩ : (cyclic a B).scalars) = t :=
    Subtype.ext (by simp only [OneMemClass.coe_one, inv_one, mul_one, he])
  rw [operator, h, map_one, one_mul]
  exact RingHom.ext (I.cyclicAut_apply T t)

theorem LocalOperators.operator_pure (u : U) (s : Eˣ) (hs : s * u.val.val⁻¹ ∈ (cyclic a B).scalars)
    (he : s = u.val.val) : op.operator u s hs = op.act u := by
  have h : (⟨s * u.val.val⁻¹, hs⟩ : (cyclic a B).scalars) = 1 :=
    Subtype.ext (by change s * u.val.val⁻¹ = 1; rw [he, mul_inv_cancel])
  rw [operator, h, map_one, mul_one]

theorem LocalOperators.operator_mul (u v : U) (s t w : Eˣ)
    (hs : s * u.val.val⁻¹ ∈ (cyclic a B).scalars)
    (ht : t * v.val.val⁻¹ ∈ (cyclic a B).scalars)
    (hw : w * (u * v).val.val⁻¹ ∈ (cyclic a B).scalars) (he : w = s * t) :
    op.operator (u * v) w hw = op.operator v t ht * op.operator u s hs := by
  let c₁ : (cyclic a B).scalars := ⟨s * u.val.val⁻¹, hs⟩
  let c₂ : (cyclic a B).scalars := ⟨t * v.val.val⁻¹, ht⟩
  have h : (⟨w * (u * v).val.val⁻¹, hw⟩ : (cyclic a B).scalars) = c₂ * c₁ := by
    apply Subtype.ext
    change w * (u.val.val * v.val.val)⁻¹ = (t * v.val.val⁻¹) * (s * u.val.val⁻¹)
    rw [he, mul_inv_rev]
    ac_rfl
  have hc : op.act (u * v) = op.act v * op.act u := by rw [mul_comm u v, map_mul]
  rw [operator, h, hc, map_mul, operator, operator]
  change (op.act v * op.act u) * (I.cyclicAut T c₂ * I.cyclicAut T c₁) =
    (op.act v * I.cyclicAut T c₂) * (op.act u * I.cyclicAut T c₁)
  calc
    _ = op.act v * (op.act u * I.cyclicAut T c₂) * I.cyclicAut T c₁ := by simp only [mul_assoc]
    _ = _ := by rw [(op.commute u c₂).eq]; simp only [mul_assoc]

end LocalOperators
end InitialTest
end Masullo.PartIV.Chapter1.IntermediateQuotient
