module

public import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Bands
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Restriction_Imports

/-! Complete IV.1.8.2, p. 398. Extend an isomorphism of two given covers
by taking sections of the finite étale scheme of isomorphisms. The
classification argument follows LargeGenericLocus_Comparison, retaining
the scalar in every composition of arrows. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {B : Base D} {a : Generator D} {t : TowerParameter D.w M}
  {U W Z : X M B}

section Restriction

variable {T Y : Cover M (cyclic a B)}

-- Classify maps on the actual pullbacks, keeping track of the images
-- of 1 ⊗ x so that functoriality holds for every scalar.
private structure IsoRep (T Y : Cover M (cyclic a B)) (U : X M B) where
  alg : CommAlgCat.FiniteEtale.{0} U.test.carrier
  classify : ∀ (S : Type) [CommRing S] [Algebra U.test.carrier S],
    (alg.obj →ₐ[U.test.carrier] S) ≃
      ((S ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[S] (S ⊗[U.test.carrier] (T.alg U).obj))
  natural : ∀ {S R : Type} [CommRing S] [CommRing R]
    [Algebra U.test.carrier S] [Algebra U.test.carrier R]
    (φ : S →ₐ[U.test.carrier] R) (x : alg.obj →ₐ[U.test.carrier] S) (r : (Y.alg U).obj),
      Algebra.TensorProduct.map φ (AlgHom.id _ (T.alg U).obj)
        (classify S x (1 ⊗ₜ[U.test.carrier] r)) =
          classify R (φ.comp x) (1 ⊗ₜ[U.test.carrier] r)

private theorem isoRep_nonempty (T Y : Cover M (cyclic a B)) (U : X M B) :
    Nonempty (IsoRep T Y U) := by
  obtain ⟨I,_,_,_,_,rep,hrep⟩ :=
    finiteEtale_isom_representable (R := U.test.carrier) (Y.alg U).obj (T.alg U).obj
  exact ⟨⟨CommAlgCat.FiniteEtale.of U.test.carrier I,rep,fun φ x r ↦ hrep φ x r⟩⟩

private def bc (T : Cover M (cyclic a B)) (f : Arrow (cyclic a B) U W) :
    letI := f.φ.toRingHom.toAlgebra
    W.test.carrier ⊗[U.test.carrier] (T.alg U).obj ≃ₐ[W.test.carrier] (T.alg W).obj :=
  (T.descent.cartesian f).choose

private theorem bc_one (T : Cover M (cyclic a B)) (f : Arrow (cyclic a B) U W) (x : (T.alg U).obj) :
    letI := f.φ.toRingHom.toAlgebra
    bc T f (1 ⊗ₜ[U.test.carrier] x) = T.pull f x :=
  (T.descent.cartesian f).choose_spec x

private def IsoRep.decode (I : IsoRep T Y U) (f : Arrow (cyclic a B) U W) :
    letI := f.φ.toRingHom.toAlgebra
    (I.alg.obj →ₐ[U.test.carrier] W.test.carrier) ≃ ((Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj) :=
  letI := f.φ.toRingHom.toAlgebra
  (I.classify W.test.carrier).trans (AlgEquiv.equivCongr (bc Y f) (bc T f))

private theorem IsoRep.apply (I : IsoRep T Y U) (f : Arrow (cyclic a B) U W) :
    letI := f.φ.toRingHom.toAlgebra
    ∀ (s : I.alg.obj →ₐ[U.test.carrier] W.test.carrier) (x : (Y.alg U).obj),
      I.decode f s (Y.pull f x) = bc T f (I.classify W.test.carrier s (1 ⊗ₜ[U.test.carrier] x)) := by
  let := f.φ.toRingHom.toAlgebra
  intro s x
  rw [← bc_one Y f x]
  exact congrArg (fun z ↦ bc T f (I.classify W.test.carrier s z)) ((bc Y f).symm_apply_apply _)

private def baseHom (f : Arrow (cyclic a B) U W) (h : Arrow (cyclic a B) W Z)
    (j : Arrow (cyclic a B) U Z) (hφ : j.φ = f.φ ≫ h.φ) :
    letI := f.φ.toRingHom.toAlgebra
    letI := j.φ.toRingHom.toAlgebra
    W.test.carrier →ₐ[U.test.carrier] Z.test.carrier :=
  letI := f.φ.toRingHom.toAlgebra
  letI := j.φ.toRingHom.toAlgebra
  { h.φ.toRingHom with commutes' := fun r ↦
      RingHom.congr_fun (congrArg UniformTateTest.Hom.toRingHom hφ.symm) r }

private theorem bc_comp (T : Cover M (cyclic a B))
    (f : Arrow (cyclic a B) U W) (h : Arrow (cyclic a B) W Z)
    (j : Arrow (cyclic a B) U Z) (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    letI := f.φ.toRingHom.toAlgebra
    letI := j.φ.toRingHom.toAlgebra
    ∀ x : W.test.carrier ⊗[U.test.carrier] (T.alg U).obj,
      bc T j (Algebra.TensorProduct.map (baseHom f h j hφ) (AlgHom.id _ (T.alg U).obj) x) =
        T.pull h (bc T f x) := by
  let := f.φ.toRingHom.toAlgebra
  let := j.φ.toRingHom.toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.tmul_eq_smul_one_tmul,
      map_smul, bc_one, TensorProduct.tmul_eq_smul_one_tmul, map_smul, bc_one,
      Algebra.smul_def, Algebra.smul_def, map_mul, pull_base]
    exact congrArg (algebraMap Z.test.carrier (T.alg Z).obj (h.φ.toRingHom r) * ·)
      (RingHom.congr_fun (T.descent.composition f h j ha hφ) x)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem IsoRep.comp (I : IsoRep T Y U)
    (f : Arrow (cyclic a B) U W) (h : Arrow (cyclic a B) W Z)
    (j : Arrow (cyclic a B) U Z) (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    letI := f.φ.toRingHom.toAlgebra
    letI := j.φ.toRingHom.toAlgebra
    ∀ (s : I.alg.obj →ₐ[U.test.carrier] W.test.carrier) (x : (Y.alg U).obj),
      I.decode j ((baseHom f h j hφ).comp s) (Y.pull j x) = T.pull h (I.decode f s (Y.pull f x)) := by
  let := f.φ.toRingHom.toAlgebra
  let := j.φ.toRingHom.toAlgebra
  intro s x
  rw [I.apply, I.apply, ← I.natural, bc_comp T f h j ha hφ]

private theorem decode_ext (f : Arrow (cyclic a B) U W)
    {e d : (Y.alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj}
    (he : ∀ x, e (Y.pull f x) = d (Y.pull f x)) : e = d :=
  AlgEquiv.ext (pull_ext Y f (φ := e.toRingEquiv.toRingHom) (ψ := d.toRingEquiv.toRingHom)
    he (fun r ↦ (e.commutes r).trans (d.commutes r).symm))

-- For each fixed U, the values on all patch arrows out of U give a
-- compatible family of sections of Isom over U. Decode the glued
-- section on the identity arrow to get the requested isomorphism.
private theorem extend_test (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (b : ∀ Z : Patch a t B, (Y.alg Z.test).obj ≃ₐ[Z.test.test.carrier] (T.alg Z.test).obj)
    (hb : ∀ (Z V : Patch a t B) (h : Arrow (cyclic a B) Z.test V.test) x,
      b V (Y.pull h x) = T.pull h (b Z x)) (U : X M B) :
    ∃ e : (Y.alg U).obj ≃ₐ[U.test.carrier] (T.alg U).obj,
      ∀ (Z : Patch a t B) (f : Arrow (cyclic a B) U Z.test) x, b Z (Y.pull f x) = T.pull f (e x) := by
  obtain ⟨I⟩ := isoRep_nonempty T Y U
  let r (Z : Patch a t B) (f : Arrow (cyclic a B) U Z.test) :
      letI := f.φ.toRingHom.toAlgebra
      I.alg.obj →ₐ[U.test.carrier] Z.test.test.carrier :=
    letI := f.φ.toRingHom.toAlgebra
    (I.decode f).symm (b Z)
  let p (Z : Patch a t B) (f : Arrow (cyclic a B) U Z.test) : I.alg.obj →+* Z.test.test.carrier :=
    letI := f.φ.toRingHom.toAlgebra
    (r Z f).toRingHom
  have hr (Z f) : letI := f.φ.toRingHom.toAlgebra
      I.decode f (r Z f) = b Z := by
    let := f.φ.toRingHom.toAlgebra
    exact (I.decode f).apply_symm_apply _
  have hp (Z f x) : p Z f (algebraMap _ _ x) = f.φ.toRingHom x := by
    let := f.φ.toRingHom.toAlgebra
    exact (r Z f).commutes x
  have hn (Z V : Patch a t B) (f : Arrow (cyclic a B) U Z.test)
      (h : Arrow (cyclic a B) Z.test V.test) (j : Arrow (cyclic a B) U V.test)
      (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
      ∀ x, p V j x = h.φ.toRingHom (p Z f x) := by
    let := f.φ.toRingHom.toAlgebra
    let := j.φ.toRingHom.toAlgebra
    suffices he : r V j = (baseHom f h j hφ).comp (r Z f) from AlgHom.congr_fun he
    apply (I.decode j).injective
    apply decode_ext (Y := Y) (T := T) j
    intro x
    rw [I.comp f h j ha hφ, hr V j, hr Z f, Y.descent.composition f h j ha hφ,
      RingHom.comp_apply, hb Z V]
  obtain ⟨s,hs⟩ := glue_sections (U := U) hB p hp hn
  obtain ⟨i,hi,hi'⟩ := (arrow_laws (Q := cyclic a B) U).1
  let s₀ := s.toRingHom
  have hs₀ (x) : s₀ (algebraMap _ _ x) = x := s.commutes x
  let := i.φ.toRingHom.toAlgebra
  have hi'' (x) : i.φ.toRingHom x = x := by rw [hi']; rfl
  let s' : I.alg.obj →ₐ[U.test.carrier] U.test.carrier :=
    { s₀ with commutes' := fun x ↦ (hs₀ x).trans (hi'' x).symm }
  refine ⟨I.decode i s', fun Z f x ↦ ?_⟩
  let := f.φ.toRingHom.toAlgebra
  have ha : f.a = i.a * f.a := by rw [hi,one_mul]
  have hφ : f.φ = i.φ ≫ f.φ := by rw [hi',Category.id_comp]
  have h : (baseHom i f f hφ).comp s' = r Z f := AlgHom.ext (hs Z f)
  have he := I.comp i f f ha hφ s' x
  rw [h,hr Z f,Y.descent.identity i hi hi',RingHom.id_apply] at he
  exact he

private theorem extend_patches (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (b : ∀ Z : Patch a t B, (Y.alg Z.test).obj ≃ₐ[Z.test.test.carrier] (T.alg Z.test).obj)
    (hb : ∀ (Z V : Patch a t B) (h : Arrow (cyclic a B) Z.test V.test) x,
      b V (Y.pull h x) = T.pull h (b Z x)) :
    ∃ i : T ≅ Y, ∀ Z x, i.hom.app Z.test x = b Z x := by
  choose e he using extend_test (Y := Y) (T := T) hB b hb
  have hn {W Z : X M B} (f : Arrow (cyclic a B) W Z) (x : (Y.alg W).obj) :
      e Z (Y.pull f x) = T.pull f (e W x) := by
    apply patches_ext (t := t) hB T
    intro V h
    obtain ⟨j,ha,hφ⟩ := (arrow_laws (Q := cyclic a B) _).2 f h
    rw [← he Z V h, ← RingHom.comp_apply, ← RingHom.comp_apply (T.pull h),
      ← Y.descent.composition f h j ha hφ, ← T.descent.composition f h j ha hφ, he W V]
  let g : T ⟶ Y := ⟨fun W ↦ (e W).toAlgHom, fun f x ↦ hn f x⟩
  let k : Y ⟶ T := ⟨fun W ↦ (e W).symm.toAlgHom, fun {W Z} f x ↦ by
    apply (e Z).injective
    change e Z ((e Z).symm (T.pull f x)) = e Z (Y.pull f ((e W).symm x))
    exact ((e Z).apply_symm_apply (T.pull f x)).trans
      (((hn f ((e W).symm x)).trans (congrArg (T.pull f) ((e W).apply_symm_apply _))).symm)⟩
  refine ⟨⟨g,k,?_,?_⟩, ?_⟩
  · exact Cover.Hom.ext (funext fun W ↦ AlgHom.ext fun x ↦ (e W).apply_symm_apply x)
  · exact Cover.Hom.ext (funext fun W ↦ AlgHom.ext fun x ↦ (e W).symm_apply_apply x)
  · intro Z x
    obtain ⟨i,hi,hi'⟩ := (arrow_laws (Q := cyclic a B) Z.test).1
    have hh := he Z.test Z i x
    rw [Y.descent.identity i hi hi', T.descent.identity i hi hi', RingHom.id_apply,
      RingHom.id_apply] at hh
    exact hh.symm

/-- Extend compatible comparisons on the band and its enclosure to an isomorphism
of covers, recovering the prescribed values on every annular patch. -/
theorem extend (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (K : Diagram a t B)
    (e : (Y.alg K.large).obj ≃ₐ[K.large.test.carrier] (T.alg K.large).obj)
    (d : (Y.alg K.band).obj ≃ₐ[K.band.test.carrier] (T.alg K.band).obj)
    (hl : ∀ x, d (Y.pull K.left x) = T.pull K.left (e x))
    (hr : ∀ x, d (Y.pull K.right x) = T.pull K.right (e x)) :
    ∃ i : T ≅ Y, ∀ (U : Patch a t B) (f : Arrow (cyclic a B) K.band U.test) x,
      i.hom.app U.test (Y.pull f x) = T.pull f (d x) := by
  obtain ⟨b,hb,hv⟩ := on_patches (Y := Y) (T := T) K e d hl hr
  obtain ⟨i,hi⟩ := extend_patches (Y := Y) (T := T) hB b hb
  exact ⟨i, fun U f x ↦ (hi U _).trans (hv U f x)⟩

end Restriction

end Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonBands
