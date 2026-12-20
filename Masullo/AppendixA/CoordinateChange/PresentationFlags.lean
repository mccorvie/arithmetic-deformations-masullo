module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Mathlib.Data.Finset.Sort
import Masullo.AppendixA.CoordinateChange.PresentationFlags_Imports

/-! Complete, Appendix A.

ADI v1, §§3.3.7, 3.6.2. The constant flag gives simultaneous presentations
of a single algebra. In a general flag augmentation uses its last retained algebra. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open scoped Classical TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Lemma A.3.3.17, p. 479. Inverting the diagonal idempotent of an étale algebra
identifies its relative self-product with the diagonal by multiplication. -/
theorem diagonal_idempotent {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]
    (_he : Algebra.Etale C R) :
    let μ : (R ⊗[C] R) →ₐ[C] R := Algebra.TensorProduct.lmul' C
    ∃ e : R ⊗[C] R, IsIdempotentElem e ∧ μ e = 1 ∧
      (∀ z, μ z = 0 → e*z = 0) ∧
      ∃ f : Localization.Away e ≃+* R, ∀ z, f (algebraMap _ _ z) = μ z := by
  intro μ
  obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := C)).mp
    (inferInstance : Algebra.FormallyUnramified C R)
  have hker : ∀ z, μ z = 0 → t * z = 0 := by
    intro z hz
    have hz' : z ∈ KaehlerDifferential.ideal C R := hz
    rw [← KaehlerDifferential.span_range_eq_ideal] at hz'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨s, rfl⟩; rw [mul_comm]; exact ht s
    · exact mul_zero t
    · intro x y _ _ hx hy; rw [mul_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have hμ1 : μ (1 - t) = 0 := by rw [map_sub, map_one, ht1, sub_self]
  have hidem : IsIdempotentElem t := by
    have := hker _ hμ1
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  refine ⟨t, hidem, ht1, hker, ?_⟩
  let _ : Algebra (R ⊗[C] R) R := μ.toRingHom.toAlgebra
  have hsurj : Function.Surjective μ := fun r ↦ ⟨r ⊗ₜ 1, by
    simp only [μ, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩
  have hK : RingHom.ker (algebraMap (R ⊗[C] R) R) = Ideal.span {1 - t} := by
    apply le_antisymm
    · intro z hz
      have hz : μ z = 0 := hz
      rw [Ideal.mem_span_singleton]
      exact ⟨z, by rw [sub_mul, one_mul, hker z hz, sub_zero]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hμ1
  have := IsLocalization.away_of_isIdempotentElem hidem hK hsurj
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) R).toRingEquiv,
    fun z ↦ (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) R).commutes z⟩

/-- Paper: Complete Definition A.3.6.10, p. 504. Extending Definition 3.3.15 (p. 20), a finite ordered flag, its regular
factor presentations and one auxiliary chart on the first algebra. Each parameter lift
is chosen once, before passing to any face. -/
structure PresentationFlag (n : ℕ) where
  rings : Fin (n+1) ⥤ CommAlgCat.{0} S
  etale : ∀ {i j} (hij : i ≤ j), (rings.map (homOfLE hij)).hom.toRingHom.Etale
  nonzero : ∀ i, Nontrivial (rings.obj i)
  vertex : ∀ i, PolynomialPresentation (rings.obj i)
  regular : ∀ i, (vertex i).data.RegularEquations
  dim : ℕ
  aux : Chart S (rings.obj 0) dim
  lift : ∀ i, Fin dim → P[(vertex i).vars]
  lift_spec : ∀ i k, (vertex i).data.ε (lift i k) =
    (rings.map (homOfLE (Fin.zero_le i))).hom (aux.map (MvPolynomial.X k))

namespace PresentationFlag
variable {n : ℕ} (F : PresentationFlag n)
local notation "Idx" => Fin (n+1)

/-- Paper: Complete Definition A.3.6.10, p. 504. The selector polynomial represents the idempotent
in Rᵢ ⊗_C Rⱼ. This tensor product is presented by imposing both factor kernels and all
auxiliary parameter differences. Its graph value is one and it kills every graph difference. -/
@[expose] def IsSelector {i j : Idx} (hij : i < j) (s : P[(F.vertex i).vars + (F.vertex j).vars]) : Prop :=
  let l := Graph.left ((F.vertex i).vars) ((F.vertex j).vars)
  let r := Graph.right ((F.vertex i).vars) ((F.vertex j).vars)
  let f := (F.vertex i).data.ε
  let g := (F.vertex j).data.ε
  let φ := (F.rings.map (homOfLE hij.le)).hom
  let J := (RingHom.ker f.toRingHom).map l ⊔ (RingHom.ker g.toRingHom).map r ⊔
    Ideal.span (Set.range fun k ↦ r (F.lift j k) - l (F.lift i k))
  let ε := MvPolynomial.aeval (Fin.addCases (fun k ↦ φ (f (MvPolynomial.X k)))
    (fun k ↦ g (MvPolynomial.X k)))
  ε s = 1 ∧ s*s-s ∈ J ∧ ∀ b c, φ (f b) = g c → s * (l b - r c) ∈ J

/-- Paper: Complete Definition A.3.3.19, p. 480. Choose a lift of each pair's graph idempotent. -/
structure Selectors where
  value : ∀ {i j : Idx}, i < j → P[(F.vertex i).vars + (F.vertex j).vars]
  spec : ∀ {i j : Idx} (h : i < j), F.IsSelector h (value h)

section SelectorHelpers

private theorem sel_exists_factor {A B Q : Type*} [CommRing A] [Algebra S A] [CommRing B]
    [Algebra S B] [CommRing Q] [Algebra S Q] (f : A →ₐ[S] B) (hf : Function.Surjective f)
    (g : A →ₐ[S] Q) (h : ∀ a, f a = 0 → g a = 0) : ∃ α : B →ₐ[S] Q, ∀ a, α (f a) = g a := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, fun a ↦ ?_⟩
  show Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha ↦ h a ha)
    ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a)) = g a
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

private theorem sel_map_comp {n : ℕ} (F : PresentationFlag n) {i j k : Fin (n+1)}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (x : F.rings.obj i) :
    (F.rings.map (homOfLE hjk)).hom ((F.rings.map (homOfLE hij)).hom x) =
      (F.rings.map (homOfLE hik)).hom x := by
  rw [← CommAlgCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem sel_abstract {d : ℕ} {Pi Pj P Ri Rj : Type*} [CommRing Pi] [Algebra S Pi]
    [CommRing Pj] [Algebra S Pj] [CommRing P] [Algebra S P] [CommRing Ri] [Algebra S Ri]
    [CommRing Rj] [Algebra S Rj]
    (f : Pi →ₐ[S] Ri) (hf : Function.Surjective f) (g : Pj →ₐ[S] Rj) (hg : Function.Surjective g)
    (φ : Ri →ₐ[S] Rj) (ψ : MvPolynomial (Fin d) S →ₐ[S] Ri) (hψ : ψ.toRingHom.Etale)
    (li : Fin d → Pi) (lj : Fin d → Pj) (hli : ∀ k, f (li k) = ψ (MvPolynomial.X k))
    (hlj : ∀ k, g (lj k) = φ (ψ (MvPolynomial.X k)))
    (l : Pi →ₐ[S] P) (r : Pj →ₐ[S] P) (ε : P →ₐ[S] Rj)
    (hεl : ∀ b, ε (l b) = φ (f b)) (hεr : ∀ c, ε (r c) = g c) :
    let J := (RingHom.ker f.toRingHom).map l ⊔ (RingHom.ker g.toRingHom).map r ⊔
      Ideal.span (Set.range fun k ↦ r (lj k) - l (li k))
    ∃ s : P, ε s = 1 ∧ s*s-s ∈ J ∧ ∀ b c, φ (f b) = g c → s * (l b - r c) ∈ J := by
  intro J
  let Q := P ⧸ J
  let π : P →ₐ[S] Q := Ideal.Quotient.mkₐ S J
  have hπ : ∀ x, π x = 0 ↔ x ∈ J := fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨α, hα⟩ := sel_exists_factor f hf (π.comp l) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨β, hβ⟩ := sel_exists_factor g hg (π.comp r) (fun a ha ↦ by
    rw [AlgHom.comp_apply, hπ]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨εb, hεb⟩ : ∃ εb : Q →ₐ[S] Rj, ∀ x, εb (π x) = ε x := by
    refine ⟨Ideal.Quotient.liftₐ J ε (fun x hx ↦ ?_), fun x ↦ rfl⟩
    have hJ : J ≤ RingHom.ker ε := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        rw [Ideal.mem_comap, RingHom.mem_ker, hεl,
          show f b = 0 from hb, map_zero]
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, hεr]
        exact hc
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hεl, hεr, hli, hlj, sub_self]
    exact hJ hx
  have hεα : ∀ x, εb (α x) = φ x := fun x ↦ by
    obtain ⟨b, rfl⟩ := hf x
    rw [hα, AlgHom.comp_apply, hεb, hεl]
  have hεβ : ∀ x, εb (β x) = x := fun x ↦ by
    obtain ⟨c, rfl⟩ := hg x
    rw [hβ, AlgHom.comp_apply, hεb, hεr]
  let T := MvPolynomial (Fin d) S
  let _ : Algebra T Ri := ψ.toRingHom.toAlgebra
  have hψ' : Algebra.Etale T Ri := hψ
  let _ : Algebra T Q := (α.toRingHom.comp ψ.toRingHom).toAlgebra
  have hcompat : ∀ t, β (φ (ψ t)) = α (ψ t) := by
    have : ((β.comp φ).comp ψ : T →ₐ[S] Q) = (α.comp ψ) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← hlj, ← hli, hα, hβ,
        AlgHom.comp_apply, AlgHom.comp_apply]
      rw [← sub_eq_zero, ← map_sub, hπ]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
    exact fun t ↦ AlgHom.congr_fun this t
  let αT : Ri →ₐ[T] Q := { toRingHom := (α : Ri →+* Q), commutes' := fun _ ↦ rfl }
  let βT : Ri →ₐ[T] Q :=
    { toRingHom := ((β.comp φ : Ri →ₐ[S] Q) : Ri →+* Q), commutes' := fun t ↦ hcompat t }
  let Φ : Ri ⊗[T] Ri →ₐ[T] Q := Algebra.TensorProduct.lift αT βT (fun _ _ ↦ Commute.all _ _)
  have hΦ : ∀ x y, Φ (x ⊗ₜ y) = α x * β (φ y) := fun x y ↦ by
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  obtain ⟨e, he, he1, hekill, -⟩ := diagonal_idempotent hψ'
  have hεΦ : ∀ z, εb (Φ z) = φ (Algebra.TensorProduct.lmul' T z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΦ, map_mul, hεα, hεβ, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Φ e)
  have hs' : π s = Φ e := hs
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [← hεb, hs', hεΦ, he1, map_one]
  · rw [← hπ, map_sub, map_mul, hs', ← map_mul, he.eq, sub_self]
  · intro b c hbc
    rw [← hπ, map_mul, map_sub, hs', ← AlgHom.comp_apply π l, ← AlgHom.comp_apply π r,
      ← hα, ← hβ, ← hbc]
    have h1 : α (f b) = Φ (f b ⊗ₜ 1) := by rw [hΦ, map_one, map_one, mul_one]
    have h2 : β (φ (f b)) = Φ (1 ⊗ₜ f b) := by rw [hΦ, map_one, one_mul]
    rw [h1, h2, ← map_sub, ← map_mul, hekill, map_zero]
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one, one_mul, sub_self]

private theorem sel_pair {n : ℕ} (F : PresentationFlag n) {i j : Fin (n+1)} (hij : i < j) :
    ∃ s, F.IsSelector hij s := by
  have hψ : ((F.rings.map (homOfLE (Fin.zero_le i))).hom.comp F.aux.map).toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ F.aux.etale (F.etale (Fin.zero_le i))
  refine sel_abstract (F.vertex i).data.ε (F.vertex i).data.onto (F.vertex j).data.ε
    (F.vertex j).data.onto (F.rings.map (homOfLE hij.le)).hom _ hψ (F.lift i) (F.lift j)
    (fun k ↦ F.lift_spec i k)
    (fun k ↦ by rw [F.lift_spec j k, AlgHom.comp_apply, sel_map_comp])
    (Graph.left _ _) (Graph.right _ _) _ (fun b ↦ ?_) (fun c ↦ ?_)
  · refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_ :
      (MvPolynomial.aeval _).comp (Graph.left _ _) =
        (F.rings.map (homOfLE hij.le)).hom.comp (F.vertex i).data.ε) b
    simp only [AlgHom.comp_apply, Graph.left, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.addCases_left]
  · refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_ :
      (MvPolynomial.aeval _).comp (Graph.right _ _) = (F.vertex j).data.ε) c
    simp only [AlgHom.comp_apply, Graph.right, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.addCases_right]

end SelectorHelpers

/-- Paper: Complete Definition A.3.6.10, p. 504. The simultaneous selector choices exist. -/
theorem exists_selectors : Nonempty F.Selectors :=
  ⟨⟨fun h ↦ (sel_pair F h).choose, fun h ↦ (sel_pair F h).choose_spec⟩⟩

/-- Paper: Complete (A.3.6.8), p. 504. Number of ambient variables of the polynomial face ring. -/
@[expose] def faceSize (E : Finset Idx) : ℕ :=
  Fintype.card (((i : E) × Fin (F.vertex i.val).vars) ⊕ {p : E × E // p.1 < p.2})

/-- Paper: Complete (A.3.6.8), p. 504. Variables of a face are the disjoint polynomial blocks and one
extra variable for each ordered pair i<j. A finite enumeration identifies the ambient ring
with the finite polynomial rings of §2. -/
@[expose] def faceIndex (E : Finset Idx) :=
  Fintype.equivFin (((i : E) × Fin ((F.vertex i.val).vars)) ⊕ {p : E × E // p.1 < p.2})

/-- Paper: Complete Definition A.3.3.19, p. 480. Inclusion of a whole vertex ring in the face ambient. -/
@[expose] def block (E : Finset Idx) (i : E) :=
  MvPolynomial.rename (R := S) fun k : Fin ((F.vertex i.val).vars) ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)

/-- Paper: Complete Definition A.3.3.19, p. 480. The single ordered list for a face, retaining all vertex
lists, consecutive parameter differences, and every selector equation in lexicographic order. -/
@[expose] def equations (s : F.Selectors) (E : Finset Idx) : List (P[F.faceSize E]) :=
  let indices : List E := Finset.univ.sort (· ≤ ·)
  let blocks := indices.flatMap fun i ↦ (List.ofFn (F.vertex i.val).data.equation).map (F.block E i)
  let differences := (indices.zipWith (fun i j ↦ List.ofFn (fun k : Fin F.dim ↦
    F.block E j (F.lift j.val k) - F.block E i (F.lift i.val k))) indices.tail).flatten
  let selectors := indices.flatMap fun i ↦ indices.filterMap fun j ↦
    if h : i < j then
      let t := MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩))
      let inc := MvPolynomial.rename (Fin.addCases
        (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩)))
      some (t * inc (s.value h) - 1)
    else none
  blocks ++ differences ++ selectors

/-- Paper: Complete (A.3.6.8), p. 504. Each retained factor maps to the last algebra via the flag.
All the pair variables augment to one. -/
@[expose] def augment (E : Finset Idx) (hne : E.Nonempty) :
    P[F.faceSize E] →ₐ[S] (F.rings.obj (E.max' hne)) :=
  MvPolynomial.aeval (fun k ↦ match (F.faceIndex E).symm k with
    | Sum.inl ⟨i,t⟩ => (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom
        ((F.vertex i.val).data.ε (MvPolynomial.X t))
    | Sum.inr _ => (1 : F.rings.obj (E.max' hne)))

section GenerateHelpers

private theorem gen_chain {α R Q : Type*} [CommRing R] [CommRing Q] (π : R →+* Q) {d : ℕ}
    (D : α → Fin d → R) (L : List α)
    (h : ∀ x ∈ (L.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) L.tail).flatten, π x = 0) :
    ∀ a ∈ L, ∀ b ∈ L, ∀ k, π (D a k) = π (D b k) := by
  induction L with
  | nil => intro a ha; simp at ha
  | cons a L ih =>
    cases L with
    | nil =>
      intro x hx y hy k
      rw [List.mem_singleton] at hx hy
      rw [hx, hy]
    | cons b L =>
      have hab : ∀ k, π (D a k) = π (D b k) := fun k ↦ by
        have := h (D b k - D a k) (List.mem_flatten.mpr ⟨_, List.mem_cons_self .., by
          rw [List.mem_ofFn]; exact ⟨k, rfl⟩⟩)
        rw [map_sub, sub_eq_zero] at this
        exact this.symm
      have ih' := ih (fun x hx ↦ h x (by
        rw [List.tail_cons, List.zipWith_cons_cons, List.flatten_cons, List.mem_append]
        exact Or.inr hx))
      intro x hx y hy k
      have key : ∀ z ∈ a :: b :: L, π (D z k) = π (D b k) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hab k
        · exact ih' z hz b (List.mem_cons_self ..) k
      rw [key x hx, key y hy]

private theorem gen_mem_zip {α R : Type*} [Ring R] {d : ℕ} (D : α → Fin d → R) (L M : List α)
    (x : R) (hx : x ∈ (L.zipWith (fun i j ↦ List.ofFn fun k ↦ D j k - D i k) M).flatten) :
    ∃ a b k, x = D b k - D a k := by
  induction L generalizing M with
  | nil => simp at hx
  | cons a L ih =>
    cases M with
    | nil => simp at hx
    | cons b M =>
      rw [List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        exact ⟨a, b, k, rfl⟩
      · exact ih M hx

end GenerateHelpers

section GenerateHelpers2
variable (s : F.Selectors) (E : Finset (Fin (n+1)))

/-- The pair-variable equation of a face, as it appears in `equations`. -/
private def gen_selEq (i j : E) (h : i < j) : P[F.faceSize E] :=
  MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)) * MvPolynomial.rename (Fin.addCases
    (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩))) (s.value h) - 1

private theorem gen_cases {z : P[F.faceSize E]} (hz : z ∈ F.equations s E) :
    (∃ (i : E) (m : Fin (F.vertex i.val).data.arity), z = F.block E i ((F.vertex i.val).data.equation m)) ∨
    (∃ (i j : E) (k : Fin F.dim), z = F.block E j (F.lift j.val k) - F.block E i (F.lift i.val k)) ∨
    (∃ (i j : E) (h : i < j), z = gen_selEq F s E i j h) := by
  rcases List.mem_append.mp hz with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hp
      exact Or.inl ⟨i, m, rfl⟩
    · obtain ⟨i, j, k, hk⟩ := gen_mem_zip (fun i k ↦ F.block E i (F.lift i.val k)) _ _ z h
      exact Or.inr (Or.inl ⟨i, j, k, hk⟩)
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hi
    split at hj
    · exact Or.inr (Or.inr ⟨i, j, by assumption, (Option.some.inj hj).symm⟩)
    · exact absurd hj (by simp)

private theorem gen_block_mem (i : E) (m : Fin (F.vertex i.val).data.arity) :
    F.block E i ((F.vertex i.val).data.equation m) ∈ F.equations s E :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
    ⟨i, (Finset.mem_sort _).mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨m, rfl⟩, rfl⟩⟩))))

private theorem gen_sel_mem (i j : E) (h : i < j) : gen_selEq F s E i j h ∈ F.equations s E := by
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨i, (Finset.mem_sort _).mpr (Finset.mem_univ _), List.mem_filterMap.mpr
      ⟨j, (Finset.mem_sort _).mpr (Finset.mem_univ _), ?_⟩⟩))
  split
  · rfl
  · contradiction

private theorem gen_diff {Q : Type*} [CommRing Q] (π : P[F.faceSize E] →+* Q)
    (hπ : ∀ z ∈ F.equations s E, π z = 0) (i j : E) (k : Fin F.dim) :
    π (F.block E i (F.lift i.val k)) = π (F.block E j (F.lift j.val k)) :=
  gen_chain π (fun i k ↦ F.block E i (F.lift i.val k)) _
    (fun x hx ↦ hπ x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))))
    i ((Finset.mem_sort _).mpr (Finset.mem_univ _)) j ((Finset.mem_sort _).mpr (Finset.mem_univ _)) k

/-- The pair-variable inclusion `P[vᵢ + vⱼ] → P[faceSize E]`. -/
private def gen_inc (i j : E) : P[(F.vertex i.val).vars + (F.vertex j.val).vars] →ₐ[S] P[F.faceSize E] :=
  MvPolynomial.rename (Fin.addCases
    (fun k ↦ F.faceIndex E (Sum.inl ⟨i,k⟩)) (fun k ↦ F.faceIndex E (Sum.inl ⟨j,k⟩)))

private theorem gen_selEq_eq (i j : E) (h : i < j) :
    gen_selEq F s E i j h =
      MvPolynomial.X (σ := Fin (F.faceSize E)) (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)) *
        gen_inc F E i j (s.value h) - 1 := rfl

private theorem gen_inc_left (i j : E) (b : P[(F.vertex i.val).vars]) :
    gen_inc F E i j (Graph.left _ _ b) = F.block E i b := by
  rw [gen_inc, Graph.left, MvPolynomial.rename_rename, block]
  exact congrArg (fun f ↦ MvPolynomial.rename f _) (funext fun k ↦ by
    rw [Function.comp_apply]
    exact Fin.addCases_left (motive := fun _ ↦ Fin (F.faceSize E)) k)

private theorem gen_inc_right (i j : E) (c : P[(F.vertex j.val).vars]) :
    gen_inc F E i j (Graph.right _ _ c) = F.block E j c := by
  rw [gen_inc, Graph.right, MvPolynomial.rename_rename, block]
  exact congrArg (fun f ↦ MvPolynomial.rename f _) (funext fun k ↦ by
    rw [Function.comp_apply]
    exact Fin.addCases_right (motive := fun _ ↦ Fin (F.faceSize E)) k)

private theorem gen_pair {Q : Type*} [CommRing Q] [Algebra S Q] (π : P[F.faceSize E] →ₐ[S] Q)
    (hπ : ∀ z ∈ F.equations s E, π z = 0) (α : ∀ i : E, F.rings.obj i.val →ₐ[S] Q)
    (hα : ∀ i p, α i ((F.vertex i.val).data.ε p) = π (F.block E i p))
    (i j : E) (h : i < j) :
    π (MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩))) = 1 ∧
      ∀ x, α i x = α j ((F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom x) := by
  obtain ⟨-, hidem, hkill⟩ := s.spec (show i.val < j.val from h)
  set J : Ideal P[(F.vertex i.val).vars + (F.vertex j.val).vars] :=
    (RingHom.ker (F.vertex i.val).data.ε.toRingHom).map (Graph.left _ _) ⊔
      (RingHom.ker (F.vertex j.val).data.ε.toRingHom).map (Graph.right _ _) ⊔
      Ideal.span (Set.range fun k ↦ Graph.right _ _ (F.lift j.val k) - Graph.left _ _ (F.lift i.val k))
  have hJ : ∀ z ∈ J, π (gen_inc F E i j z) = 0 := by
    intro z hz
    have hle : J ≤ RingHom.ker (π.comp (gen_inc F E i j)) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, gen_inc_left, ← hα]
        rw [show (F.vertex i.val).data.ε b = 0 from hb, map_zero]
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, gen_inc_right, ← hα]
        rw [show (F.vertex j.val).data.ε c = 0 from hc, map_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, map_sub, map_sub, gen_inc_left,
          gen_inc_right, sub_eq_zero]
        exact gen_diff F s E π.toRingHom hπ j i k
    exact hle hz
  set u := π (gen_inc F E i j (s.value h)) with hu_def
  set t := π (MvPolynomial.X (F.faceIndex E (Sum.inr ⟨(i,j),h⟩)))
  have htu : t * u = 1 := by
    have := hπ _ (gen_sel_mem F s E i j h)
    rw [gen_selEq_eq, map_sub, map_mul, map_one, sub_eq_zero] at this
    exact this
  have huu : u * u = u := by
    have := hJ _ hidem
    rw [map_sub, map_mul, map_sub, map_mul, sub_eq_zero] at this
    exact this
  have hu1 : u = 1 := by
    calc u = t * u * u := by rw [htu, one_mul]
      _ = t * u := by rw [mul_assoc, huu]
      _ = 1 := htu
  refine ⟨by rw [← htu, hu1, mul_one], fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (F.vertex i.val).data.onto x
  obtain ⟨c, hc⟩ := (F.vertex j.val).data.onto
    ((F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom ((F.vertex i.val).data.ε b))
  have := hJ _ (hkill b c hc.symm)
  rw [map_mul, map_mul, ← hu_def, hu1, one_mul, map_sub, map_sub, gen_inc_left, gen_inc_right,
    sub_eq_zero] at this
  rw [← hc, hα, hα, this]

private theorem face_augment_block (hne : E.Nonempty) (i : E) (p : P[(F.vertex i.val).vars]) :
    F.augment E hne (F.block E i p) = (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom
      ((F.vertex i.val).data.ε p) := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun t ↦ ?_ :
    (F.augment E hne).comp (F.block E i) =
      (F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom.comp (F.vertex i.val).data.ε) p
  show F.augment E hne (F.block E i (MvPolynomial.X t)) = _
  rw [block, MvPolynomial.rename_X, augment]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem gen_aug_inr (hne : E.Nonempty) (p : {p : E × E // p.1 < p.2}) :
    F.augment E hne (MvPolynomial.X (σ := Fin (F.faceSize E)) (F.faceIndex E (Sum.inr p))) = 1 := by
  rw [augment]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]

private theorem gen_aug_inc (hne : E.Nonempty) (i j : E) (h : i < j)
    (q : P[(F.vertex i.val).vars + (F.vertex j.val).vars]) :
    F.augment E hne (gen_inc F E i j q) =
      (F.rings.map (homOfLE (Finset.le_max' E j.val j.property))).hom
        (MvPolynomial.aeval (Fin.addCases
          (fun k ↦ (F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom
            ((F.vertex i.val).data.ε (MvPolynomial.X k)))
          (fun k ↦ (F.vertex j.val).data.ε (MvPolynomial.X k))) q) := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun m ↦ ?_ :
    (F.augment E hne).comp (gen_inc F E i j) =
      (F.rings.map (homOfLE (Finset.le_max' E j.val j.property))).hom.comp
        (MvPolynomial.aeval (Fin.addCases
          (fun k ↦ (F.rings.map (homOfLE (show i.val ≤ j.val from h.le))).hom
            ((F.vertex i.val).data.ε (MvPolynomial.X k)))
          (fun k ↦ (F.vertex j.val).data.ε (MvPolynomial.X k))))) q
  induction m using Fin.addCases with
  | left k =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      show (MvPolynomial.X (Fin.castAdd _ k) : P[_ + _]) = Graph.left _ _ (MvPolynomial.X k) from
        (MvPolynomial.rename_X _ _).symm, gen_inc_left, face_augment_block, Graph.left,
      MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_left, sel_map_comp]
  | right k =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      show (MvPolynomial.X (Fin.natAdd _ k) : P[_ + _]) = Graph.right _ _ (MvPolynomial.X k) from
        (MvPolynomial.rename_X _ _).symm, gen_inc_right, face_augment_block, Graph.right,
      MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_right]

end GenerateHelpers2

/-- Paper: Complete Proposition A.3.6.11, p. 504. The displayed list generates the entire
augmentation ideal, including the constant flag of Proposition 3.3.18 (p. 20). -/
theorem equations_generate (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    Ideal.span {z | z ∈ F.equations s E} = RingHom.ker (F.augment E hne).toRingHom := by
  set I := Ideal.span {z | z ∈ F.equations s E}
  let π : P[F.faceSize E] →ₐ[S] P[F.faceSize E] ⧸ I := Ideal.Quotient.mkₐ S I
  have hπ : ∀ z ∈ F.equations s E, π z = 0 := fun z hz ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz)
  have hker : ∀ i : E, ∀ m, (F.vertex i.val).data.ε ((F.vertex i.val).data.equation m) = 0 :=
    fun i m ↦ by
      have h : (F.vertex i.val).data.equation m ∈ RingHom.ker (F.vertex i.val).data.ε.toRingHom := by
        rw [← (F.vertex i.val).data.generates]
        exact Ideal.subset_span ⟨m, rfl⟩
      exact h
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases gen_cases F s E hz with ⟨i, m, rfl⟩ | ⟨i, j, k, rfl⟩ | ⟨i, j, h, rfl⟩
    · rw [face_augment_block, hker, map_zero]
    · refine (map_sub (F.augment E hne) _ _).trans ?_
      rw [face_augment_block, face_augment_block, F.lift_spec j.val k, F.lift_spec i.val k,
        sel_map_comp F _ _ (Fin.zero_le _), sel_map_comp F _ _ (Fin.zero_le _), sub_self]
    · obtain ⟨hs1, -, -⟩ := s.spec (show i.val < j.val from h)
      rw [gen_selEq_eq, map_sub, map_mul, map_one, gen_aug_inr, one_mul, gen_aug_inc F E hne i j h,
        hs1, map_one, sub_self]
  · intro x hx
    have hα : ∀ i : E, ∃ α : F.rings.obj i.val →ₐ[S] P[F.faceSize E] ⧸ I,
        ∀ p, α ((F.vertex i.val).data.ε p) = π (F.block E i p) := fun i ↦
      sel_exists_factor (F.vertex i.val).data.ε (F.vertex i.val).data.onto (π.comp (F.block E i))
        (fun a ha ↦ by
          have hle : RingHom.ker (F.vertex i.val).data.ε.toRingHom ≤
              RingHom.ker (π.comp (F.block E i)) := by
            rw [← (F.vertex i.val).data.generates, Ideal.span_le]
            rintro _ ⟨m, rfl⟩
            exact hπ _ (gen_block_mem F s E i m)
          exact hle ha)
    choose α hα using hα
    let mx : E := ⟨E.max' hne, E.max'_mem hne⟩
    have hσ : ∀ i : E, ∀ y,
        α mx ((F.rings.map (homOfLE (Finset.le_max' E i.val i.property))).hom y) = α i y := by
      intro i y
      rcases (E.le_max' i.val i.property).lt_or_eq with hlt | heq
      · exact ((gen_pair F s E π hπ α hα i mx hlt).2 y).symm
      · obtain ⟨v, hv⟩ := i
        have heq' : v = E.max' hne := heq
        clear heq
        subst heq'
        have hid : ∀ h : E.max' hne ≤ E.max' hne, homOfLE h = 𝟙 (E.max' hne) := fun _ ↦ rfl
        rw [hid, F.rings.map_id, CommAlgCat.hom_id, AlgHom.id_apply]
    have hcomp : (α mx).comp (F.augment E hne) = π := by
      refine MvPolynomial.algHom_ext fun v ↦ ?_
      obtain ⟨a, rfl⟩ := (F.faceIndex E).surjective v
      rcases a with ⟨i, t⟩ | p
      · have hX : (MvPolynomial.X (F.faceIndex E (Sum.inl ⟨i, t⟩)) : P[F.faceSize E]) =
            F.block E i (MvPolynomial.X t) :=
          (MvPolynomial.rename_X (fun k ↦ F.faceIndex E (Sum.inl ⟨i, k⟩)) t).symm
        rw [AlgHom.comp_apply, hX, face_augment_block, hσ, hα]
      · rw [AlgHom.comp_apply, gen_aug_inr, map_one]
        obtain ⟨⟨i, j⟩, h⟩ := p
        exact ((gen_pair F s E π hπ α hα i j h).1).symm
    have h0 : π x = 0 := by
      rw [← hcomp, AlgHom.comp_apply, show F.augment E hne x = 0 from hx, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/- The finite tensor-product and fresh-variable arguments adapt the
   corresponding regularity proof in PresentationSites/WordComplexes.lean
   to the distinct vertex algebras of an étale flag. -/
section FaceRegularTensor

open scoped PiTensorProduct

private theorem sw339_11_lift_single {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {B : Type*}
    [CommRing B] [Algebra k B] (f : ∀ i, A i →ₐ[k] B) :
    ∃ g : (⨂[k] i, A i) →ₐ[k] B, ∀ i x, g (PiTensorProduct.singleAlgHom i x) = f i x := by
  refine ⟨PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k ι B).compLinearMap fun i ↦ (f i).toLinearMap) ?_ ?_, ?_⟩
  · simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one]
  · intro x y
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  · intro i x
    rw [PiTensorProduct.singleAlgHom_apply]
    refine (PiTensorProduct.lift.tprod (R := k) _).trans ?_
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply]
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

section FaceTensorCons

variable {k : Type} [CommRing k]

/-- Splitting off the first factor of a finite tensor product of algebras. -/
private theorem sw339_11_cons {m : ℕ} (A : Fin (m + 1) → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] :
    ∃ e : (⨂[k] i, A i) ≃ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ),
      (∀ x, e (PiTensorProduct.singleAlgHom 0 x) = x ⊗ₜ 1) ∧
      ∀ i x, e (PiTensorProduct.singleAlgHom i.succ x) =
        1 ⊗ₜ PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i x := by
  obtain ⟨f, hf⟩ := sw339_11_lift_single (k := k) (A := A)
    (B := A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
    (fun i ↦ Fin.cases (motive := fun i ↦ A i →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
      Algebra.TensorProduct.includeLeft
      (fun i ↦ Algebra.TensorProduct.includeRight.comp
        (PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i)) i)
  obtain ⟨g, hg⟩ := sw339_11_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
    (B := ⨂[k] i, A i) (fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := A) i.succ)
  have h0 : ∀ x, f (PiTensorProduct.singleAlgHom 0 x) = x ⊗ₜ 1 := fun x ↦ hf 0 x
  have hs : ∀ (i : Fin m) x, f (PiTensorProduct.singleAlgHom i.succ x) =
      1 ⊗ₜ PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i x :=
    fun i x ↦ hf i.succ x
  let g' : A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ) →ₐ[k] (⨂[k] i, A i) :=
    Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (R := k) (A := A) 0) g
  refine ⟨AlgEquiv.ofAlgHom f g' ?_ ?_, h0, hs⟩
  · refine Algebra.TensorProduct.ext' fun x y ↦ ?_
    have h2 : (f.comp g) = Algebra.TensorProduct.includeRight :=
      PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
        change f (g (PiTensorProduct.singleAlgHom i x)) = 1 ⊗ₜ PiTensorProduct.singleAlgHom i x
        rw [hg, hs]
    change f (g' (x ⊗ₜ y)) = x ⊗ₜ y
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, h0]
    refine (congrArg _ (DFunLike.congr_fun h2 y)).trans ?_
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  · refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
    change g' (f (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    refine Fin.cases (motive := fun i ↦ ∀ x : A i, g' (f (PiTensorProduct.singleAlgHom i x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := A) i x) (fun x ↦ ?_) (fun i x ↦ ?_) i x
    · rw [h0, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    · rw [hs, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, hg]

/-- A finite tensor product of flat algebras is flat. -/
private theorem sw339_11_flat : ∀ {m : ℕ} (A : Fin m → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Module.Flat k (A i)], Module.Flat k (⨂[k] i, A i)
  | 0, A, _, _, _ => Module.Flat.of_linearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
  | m + 1, A, _, _, _ => by
    obtain ⟨e, -, -⟩ := sw339_11_cons (k := k) A
    have := sw339_11_flat (fun i : Fin m ↦ A i.succ)
    exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- A finite tensor product of flat ring maps is flat. -/
private theorem sw339_11_flat_map : ∀ {m : ℕ} (A B : Fin m → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (f : ∀ i, A i →ₐ[k] B i) (_ : ∀ i, (f i).toRingHom.Flat)
    (F : (⨂[k] i, A i) →ₐ[k] ⨂[k] i, B i)
    (_ : ∀ i x, F (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i (f i x)),
    F.toRingHom.Flat
  | 0, A, B, _, _, _, _, f, _, F, _ => by
    refine RingHom.Flat.of_bijective ?_
    let a := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := A)
    let b := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := B)
    have h : ∀ x, F x = b.symm (a x) := fun x ↦ by
      refine LinearMap.congr_fun (f := F.toLinearMap) (g := (a.trans b.symm).toLinearMap)
        (PiTensorProduct.ext (MultilinearMap.ext fun y ↦ ?_)) x
      have hy : PiTensorProduct.tprod k y = 1 :=
        congrArg (PiTensorProduct.tprod k) (Subsingleton.elim _ _)
      change F (PiTensorProduct.tprod k y) = b.symm (a (PiTensorProduct.tprod k y))
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod, hy, map_one, LinearEquiv.eq_symm_apply]
      exact PiTensorProduct.isEmptyEquiv_apply_tprod (R := k) (Fin 0) (s := B) 1
    have h' : (F.toRingHom : (⨂[k] i, A i) → ⨂[k] i, B i) = (a.trans b.symm) := funext h
    rw [h']
    exact (a.trans b.symm).bijective
  | m + 1, A, B, _, _, _, _, f, hf, F, hF => by
    obtain ⟨e, he0, hes⟩ := sw339_11_cons (k := k) A
    obtain ⟨e', he0', hes'⟩ := sw339_11_cons (k := k) B
    obtain ⟨G, hG⟩ := sw339_11_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
      (B := ⨂[k] i : Fin m, B i.succ) (fun i ↦ (PiTensorProduct.singleAlgHom (R := k)
        (A := fun i : Fin m ↦ B i.succ) i).comp (f i.succ))
    have hGf := sw339_11_flat_map (fun i : Fin m ↦ A i.succ) (fun i : Fin m ↦ B i.succ)
      (fun i ↦ f i.succ) (fun i ↦ hf i.succ) G hG
    have hcomp : F = (e'.symm.toAlgHom.comp (Algebra.TensorProduct.map (f 0) G)).comp
        e.toAlgHom := by
      refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
      change F (PiTensorProduct.singleAlgHom i x) =
        e'.symm (Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
      rw [hF, AlgEquiv.eq_symm_apply]
      refine Fin.cases (motive := fun i ↦ ∀ x : A i, e' (PiTensorProduct.singleAlgHom i (f i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
        (fun x ↦ ?_) (fun i x ↦ ?_) i x
      · rw [he0, he0', Algebra.TensorProduct.map_tmul, map_one]
      · rw [hes, hes', Algebra.TensorProduct.map_tmul, map_one, hG]
        rfl
    rw [hcomp]
    have he : (e.toAlgHom.toRingHom).Flat := RingHom.Flat.of_bijective e.bijective
    have he' : (e'.symm.toAlgHom.toRingHom).Flat := RingHom.Flat.of_bijective e'.symm.bijective
    exact he.comp ((RingHom.Flat.tensorProductMap (hf 0) hGf).comp he')

end FaceTensorCons

section FaceTensorRegular

open RingTheory.Sequence

private theorem sw339_11_wr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
    {l : List A} (hl : IsWeaklyRegular A l) : IsWeaklyRegular B (l.map f) := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  exact hl.of_flat

/-- Concatenation through a quotient ring. -/
private theorem sw339_11_wr_append {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) {l l' : List A} (hk : RingHom.ker f = Ideal.ofList l)
    (hl : IsWeaklyRegular A l) (hl' : IsWeaklyRegular B (l'.map f)) :
    IsWeaklyRegular A (l ++ l') := by
  let := f.toAlgebra
  have hk' : (Ideal.ofList l • ⊤ : Submodule A A) = LinearMap.ker (Algebra.linearMap A B) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hk]
    rfl
  rw [isWeaklyRegular_append_iff]
  refine ⟨hl, ?_⟩
  rw [((Submodule.quotEquivOfEq _ _ hk').trans
    ((Algebra.linearMap A B).quotKerEquivOfSurjective hf)).isWeaklyRegular_congr]
  have h : IsWeaklyRegular B (l'.map (algebraMap A B)) := hl'
  exact (isWeaklyRegular_map_algebraMap_iff B B l').mp h

/-- The factor lists, in the order of the factors, form a weakly regular sequence of a finite
tensor product with quotient the tensor product of the quotients. -/
private theorem sw339_11_factors {k : Type} [CommRing k] : ∀ {m : ℕ} (A B : Fin m → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    [∀ i, Module.Flat k (A i)] [∀ i, Module.Flat k (B i)]
    (f : ∀ i, A i →ₐ[k] B i) (_ : ∀ i, Function.Surjective (f i)) (l : ∀ i, List (A i))
    (_ : ∀ i, RingHom.ker (f i) = Ideal.ofList (l i)) (_ : ∀ i, IsWeaklyRegular (A i) (l i))
    (F : (⨂[k] i, A i) →ₐ[k] ⨂[k] i, B i)
    (_ : ∀ i x, F (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i (f i x)),
    Function.Surjective F ∧
      RingHom.ker F = Ideal.ofList ((List.finRange m).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) ∧
      IsWeaklyRegular (⨂[k] i, A i) ((List.finRange m).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i))
  | 0, A, B, _, _, _, _, _, _, f, _, l, _, _, F, _ => by
    let a := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := A)
    let b := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := B)
    have h : ∀ x, F x = b.symm (a x) := fun x ↦ by
      refine LinearMap.congr_fun (f := F.toLinearMap) (g := (a.trans b.symm).toLinearMap)
        (PiTensorProduct.ext (MultilinearMap.ext fun y ↦ ?_)) x
      have hy : PiTensorProduct.tprod k y = 1 :=
        congrArg (PiTensorProduct.tprod k) (Subsingleton.elim _ _)
      change F (PiTensorProduct.tprod k y) = b.symm (a (PiTensorProduct.tprod k y))
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod, hy, map_one, LinearEquiv.eq_symm_apply]
      exact PiTensorProduct.isEmptyEquiv_apply_tprod (R := k) (Fin 0) (s := B) 1
    have h' : (F : (⨂[k] i, A i) → ⨂[k] i, B i) = (a.trans b.symm) := funext h
    have hb : Function.Bijective F := h' ▸ (a.trans b.symm).bijective
    refine ⟨hb.2, ?_, ?_⟩
    · rw [List.finRange_zero, List.flatMap_nil, Ideal.ofList_nil]
      exact (RingHom.injective_iff_ker_eq_bot (F : (⨂[k] i, A i) →+* ⨂[k] i, B i)).mp hb.1
    · rw [List.finRange_zero, List.flatMap_nil]
      exact .nil _ _
  | m + 1, A, B, _, _, _, _, _, _, f, hf, l, hk, hl, F, hF => by
    obtain ⟨e, he0, hes⟩ := sw339_11_cons (k := k) A
    obtain ⟨e', he0', hes'⟩ := sw339_11_cons (k := k) B
    obtain ⟨G, hG⟩ := sw339_11_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
      (B := ⨂[k] i : Fin m, B i.succ) (fun i ↦ (PiTensorProduct.singleAlgHom (R := k)
        (A := fun i : Fin m ↦ B i.succ) i).comp (f i.succ))
    obtain ⟨hGs, hGk, hGl⟩ := sw339_11_factors (fun i : Fin m ↦ A i.succ)
      (fun i : Fin m ↦ B i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ l i.succ)
      (fun i ↦ hk i.succ) (fun i ↦ hl i.succ) G hG
    have hFe : ∀ x, e' (F x) = Algebra.TensorProduct.map (f 0) G (e x) := by
      refine DFunLike.congr_fun (F := (⨂[k] i, A i) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, B i.succ))
        (f := e'.toAlgHom.comp F)
        (g := (Algebra.TensorProduct.map (f 0) G).comp e.toAlgHom) ?_
      refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
      change e' (F (PiTensorProduct.singleAlgHom i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x))
      rw [hF]
      refine Fin.cases (motive := fun i ↦ ∀ x : A i, e' (PiTensorProduct.singleAlgHom i (f i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
        (fun x ↦ ?_) (fun i x ↦ ?_) i x
      · rw [he0, he0', Algebra.TensorProduct.map_tmul, map_one]
      · rw [hes, hes', Algebra.TensorProduct.map_tmul, map_one, hG]
        rfl
    set Λ := (List.finRange m).flatMap fun i ↦
      (l i.succ).map (PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i)
      with hΛ
    have hlist : ((List.finRange (m + 1)).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)).map e =
        (l 0).map (Algebra.TensorProduct.includeLeft :
          A 0 →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)) ++
        Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)) := by
      rw [List.finRange_succ, List.flatMap_cons, List.map_append, List.map_map, hΛ]
      congr 1
      · exact List.map_congr_left fun x _ ↦ he0 x
      · rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
        refine congrArg (fun q ↦ List.flatMap q (List.finRange m)) (funext fun i ↦ ?_)
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun x _ ↦ hes i x
    have hflat := sw339_11_flat (k := k) (fun i : Fin m ↦ A i.succ)
    have hl0 : IsWeaklyRegular (A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
        ((l 0).map (Algebra.TensorProduct.includeLeft :
          A 0 →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))) :=
      (hl 0).of_flat
    have hΛr : IsWeaklyRegular (B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
        (Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))) := by
      refine sw339_11_wr_map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)).toRingHom ?_ hGl
      let := Algebra.TensorProduct.rightAlgebra (R := k) (A := B 0) (B := ⨂[k] i : Fin m, A i.succ)
      exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
        (Algebra.TensorProduct.commRight k (⨂[k] i : Fin m, A i.succ) (B 0)).symm.toLinearEquiv)
    have happ := sw339_11_wr_append
      (Algebra.TensorProduct.map (f 0) (AlgHom.id k (⨂[k] i : Fin m, A i.succ))).toRingHom
      (TensorProduct.map_surjective (hf 0) Function.surjective_id)
      (l' := Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)))
      ((Algebra.TensorProduct.rTensor_ker _ (hf 0)).trans (by
        rw [hk 0]; exact Ideal.map_ofList _ _)) hl0 (by
        rw [List.map_map]
        convert hΛr using 1
        refine List.map_congr_left fun x _ ↦ ?_
        change Algebra.TensorProduct.map (f 0) (AlgHom.id k _) (1 ⊗ₜ x) = 1 ⊗ₜ x
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl)
    have hsurj : Function.Surjective (Algebra.TensorProduct.map (f 0) G) :=
      TensorProduct.map_surjective (hf 0) hGs
    refine ⟨fun y ↦ ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hsurj (e' y)
      exact ⟨e.symm z, e'.injective (by rw [hFe, e.apply_symm_apply, hz])⟩
    · have hker : RingHom.ker (Algebra.TensorProduct.map (f 0) G) = Ideal.ofList
          (((List.finRange (m + 1)).flatMap fun i ↦
            (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)).map e) := by
        rw [hlist, Ideal.ofList_append, Algebra.TensorProduct.map_ker _ _ (hf 0) hGs, hk 0, hGk]
        exact congrArg₂ _ (Ideal.map_ofList _ _) (Ideal.map_ofList _ _)
      have h1 := (Ideal.map_ofList e.toRingEquiv.toRingHom _).trans hker.symm
      refine Ideal.ext fun x ↦ ?_
      have h2 : x ∈ RingHom.ker F ↔ e x ∈ RingHom.ker (Algebra.TensorProduct.map (f 0) G) := by
        rw [RingHom.mem_ker, RingHom.mem_ker, ← hFe]
        exact (map_eq_zero_iff e' e'.injective).symm
      rw [h2, ← h1]
      exact Ideal.mem_map_of_equiv e.toRingEquiv _ |>.trans
        ⟨fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
    · refine (AddEquiv.isWeaklyRegular_congr (e := e.toLinearEquiv.toAddEquiv) (bs := List.map e _)
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ map_mul e r x))).mpr ?_
      rw [hlist]
      exact happ

end FaceTensorRegular

section FaceElimination

open RingTheory.Sequence

/-- Weak regularity of a list, tested at each element modulo an arbitrary admissible prefix. -/
private theorem sw339_11_prefix {W α : Type} [CommRing W] {l₀ : List W} (h₀ : IsWeaklyRegular W l₀)
    (eq : α → W) (r : α → α → Prop) (H : ∀ a (L' : List α), (∀ b ∈ L', r b a) →
      IsSMulRegular (W ⧸ Ideal.ofList (l₀ ++ L'.map eq)) (eq a)) (L : List α) (hL : L.Pairwise r) :
    IsWeaklyRegular W (l₀ ++ L.map eq) := by
  induction L using List.reverseRecOn with
  | nil => rwa [List.map_nil, List.append_nil]
  | append_singleton L a ih =>
    rw [List.pairwise_append] at hL
    rw [List.map_append, ← List.append_assoc, isWeaklyRegular_append_iff]
    refine ⟨ih hL.1, (isWeaklyRegular_singleton_iff _ _).mpr ?_⟩
    have h : (Ideal.ofList (l₀ ++ L.map eq) • ⊤ : Submodule W W) =
        Ideal.ofList (l₀ ++ L.map eq) := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [h]
    exact H a L fun b hb ↦ hL.2.2 b hb a (List.mem_singleton_self a)

/-- A ring map to polynomials over a quotient that splits the quotient map detects regularity. -/
private theorem sw339_11_nzd {W : Type} [CommRing W] (l : List W)
    (θ : W →+* Polynomial (W ⧸ Ideal.ofList l)) (hl : ∀ g ∈ l, θ g = 0) (a : W ⧸ Ideal.ofList l)
    (ev : ∀ w, (θ w).eval a = Ideal.Quotient.mk (Ideal.ofList l) w) (x : W)
    (hx : ∀ g, θ x * g = 0 → g = 0) : IsSMulRegular (W ⧸ Ideal.ofList l) x := by
  have hJ : Ideal.ofList l ≤ RingHom.ker θ := Ideal.span_le.mpr fun g hg ↦ hl g hg
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun m hm ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
  have h1 : x * f ∈ Ideal.ofList l := Ideal.Quotient.eq_zero_iff_mem.mp hm
  have h2 : θ x * θ f = 0 := by rw [← map_mul]; exact hJ h1
  rw [← ev, hx _ h2, Polynomial.eval_zero]

/-- Multiplication by `aX - 1` is injective on polynomials, for every `a`. -/
private theorem sw339_11_mul_X_sub_one {B : Type} [CommRing B] (a : B) (g : Polynomial B)
    (h : (Polynomial.C a * Polynomial.X - 1) * g = 0) : g = 0 := by
  have hg : g = Polynomial.C a * (Polynomial.X * g) := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at h
    exact h.symm
  ext n
  rw [Polynomial.coeff_zero]
  induction n with
  | zero => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ n ih => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih, mul_zero]

/-- The equations `U_p s_p - 1` in distinct fresh variables extend any weakly regular sequence. -/
private theorem sw339_11_pairs {T σ : Type} [CommRing T] {l₀ : List T} (h₀ : IsWeaklyRegular T l₀)
    (s : σ → T) (L : List σ) (hL : L.Nodup) :
    IsWeaklyRegular (MvPolynomial σ T) (l₀.map MvPolynomial.C ++
      L.map fun p ↦ MvPolynomial.X p * MvPolynomial.C (s p) - 1) := by
  classical
  refine sw339_11_prefix (sw339_11_wr_map MvPolynomial.C
    (RingHom.flat_algebraMap_iff.mpr inferInstance) h₀) _ (· ≠ ·) (fun q L' hq ↦ ?_) L hL
  set l := l₀.map MvPolynomial.C ++
    L'.map fun p ↦ (MvPolynomial.X p * MvPolynomial.C (s p) - 1 : MvPolynomial σ T) with hl
  let mk := Ideal.Quotient.mk (Ideal.ofList l)
  have hmk : ∀ g ∈ l, mk g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  let θ : MvPolynomial σ T →+* Polynomial (MvPolynomial σ T ⧸ Ideal.ofList l) :=
    MvPolynomial.eval₂Hom ((Polynomial.C.comp mk).comp MvPolynomial.C) fun p ↦
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p))
  have hC : ∀ t, θ (MvPolynomial.C t) = Polynomial.C (mk (MvPolynomial.C t)) := fun t ↦
    MvPolynomial.eval₂Hom_C _ _ _
  have hX : ∀ p, θ (MvPolynomial.X p) =
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p)) := fun p ↦ MvPolynomial.eval₂Hom_X' _ _ _
  refine sw339_11_nzd l θ (fun g hg ↦ ?_) 1 (fun w ↦ ?_) _ fun g hg ↦ ?_
  · have hg0 := hmk g hg
    rw [hl, List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨t, -, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hC, hg0, map_zero]
    · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_right (hq p hp), ← map_mul, ← map_one Polynomial.C,
        ← map_sub, ← map_one mk, ← map_mul, ← map_sub, hg0, map_zero]
  · refine RingHom.congr_fun (f := (Polynomial.evalRingHom 1).comp θ) (g := mk)
      (MvPolynomial.ringHom_ext (fun t ↦ ?_) fun p ↦ ?_) w
    · change (θ (MvPolynomial.C t)).eval 1 = _
      rw [hC, Polynomial.eval_C]
    · change (θ (MvPolynomial.X p)).eval 1 = _
      rw [hX]
      split_ifs
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
      · rw [Polynomial.eval_C]
  · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_left rfl, mul_right_comm, ← map_mul] at hg
    exact sw339_11_mul_X_sub_one _ g hg

/-- The consecutive differences of the variables in a tensor power of a polynomial ring form a
weakly regular sequence. -/
private theorem sw339_11_differences (k : Type) [CommRing k] (n d : ℕ) :
    IsWeaklyRegular (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k)
      (((List.finRange n).flatMap fun b ↦ (List.finRange d).map fun j ↦ (b, j)).map fun p ↦
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
          p.1.succ (MvPolynomial.X p.2) -
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
          p.1.castSucc (MvPolynomial.X p.2)) := by
  set t : Fin (n + 1) → Fin d → ⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k := fun b j ↦
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
      b (MvPolynomial.X j) with ht
  change IsWeaklyRegular _ (List.map (fun p : Fin n × Fin d ↦
    t p.1.succ p.2 - t p.1.castSucc p.2) _)
  rw [← List.nil_append (List.map _ _)]
  refine sw339_11_prefix (.nil _ _) _
    (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) (fun q L' hq ↦ ?_) _ ?_
  · set l := ([] : List (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k)) ++
      L'.map (fun p : Fin n × Fin d ↦ t p.1.succ p.2 - t p.1.castSucc p.2) with hl
    let mk := Ideal.Quotient.mkₐ k (Ideal.ofList l)
    have hmk : ∀ g ∈ l, mk g = 0 := fun g hg ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
    obtain ⟨θ, hθ⟩ := sw339_11_lift_single (k := k)
      (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
      (B := Polynomial ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l))
      (fun b ↦ MvPolynomial.aeval fun j ↦ if b = q.1.succ ∧ j = q.2 then Polynomial.X
        else Polynomial.C (mk (t b j)))
    have hθt : ∀ b j, θ (t b j) = if b = q.1.succ ∧ j = q.2 then Polynomial.X
        else Polynomial.C (mk (t b j)) := fun b j ↦
      (hθ b _).trans (MvPolynomial.aeval_X _ _)
    have hc : ∀ j, θ (t q.1.castSucc j) = Polynomial.C (mk (t q.1.castSucc j)) := fun j ↦ by
      rw [hθt, ite_eq_right fun h ↦ (Fin.castSucc_lt_succ (i := q.1)).ne h.1]
    refine sw339_11_nzd l θ.toRingHom (fun g hg ↦ ?_) (mk (t q.1.succ q.2)) (fun w ↦ ?_) _ fun g hg ↦ ?_
    · have hg0 := hmk g hg
      rw [hl, List.nil_append, List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      change θ (t p.1.succ p.2 - t p.1.castSucc p.2) = 0
      have h1 : ¬ (p.1.succ = q.1.succ ∧ p.2 = q.2) := fun h ↦ by
        have h' := Fin.succ_injective _ h.1
        rcases hq p hp with h2 | h2
        · exact h2.ne h'
        · exact h2.2 h.2
      have h2 : ¬ (p.1.castSucc = q.1.succ ∧ p.2 = q.2) := fun h ↦ by
        have h' := congrArg Fin.val h.1
        rw [Fin.val_castSucc, Fin.val_succ] at h'
        rcases hq p hp with h2 | h2
        · have := Fin.lt_def.mp h2
          omega
        · rw [h2.1] at h'
          omega
      rw [map_sub, hθt, hθt, ite_eq_right h1, ite_eq_right h2, ← map_sub, ← map_sub, hg0, map_zero]
    · let evk : Polynomial ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l) →ₐ[k]
          ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l) :=
        (Polynomial.aeval (R := (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l)
          (mk (t q.1.succ q.2))).restrictScalars k
      have hev : ∀ f, evk f = f.eval (mk (t q.1.succ q.2)) := fun f ↦
        congrFun (Polynomial.coe_aeval_eq_eval _) f
      refine (hev _).symm.trans (DFunLike.congr_fun (f := evk.comp θ) (g := mk) ?_ w)
      refine PiTensorProduct.algHom_ext fun b ↦ MvPolynomial.algHom_ext fun j ↦ ?_
      change evk (θ (t b j)) = mk (t b j)
      rw [hev, hθt]
      split_ifs with h
      · rw [Polynomial.eval_X, h.1, h.2]
      · rw [Polynomial.eval_C]
    · change θ (t q.1.succ q.2 - t q.1.castSucc q.2) * g = 0 at hg
      rw [map_sub, hc, hθt, ite_eq_left ⟨rfl, rfl⟩] at hg
      exact (Polynomial.monic_X_sub_C _).mul_right_eq_zero_iff.mp hg
  · refine List.pairwise_flatMap.mpr ⟨fun b _ ↦ ?_, ?_⟩
    · exact List.pairwise_map.mpr ((List.nodup_finRange d).imp fun h ↦ .inr ⟨rfl, h⟩)
    · refine (List.pairwise_lt_finRange n).imp fun {b c} h x hx y hy ↦ ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hy
      exact .inl h

end FaceElimination

end FaceRegularTensor

section FaceRegular

open RingTheory.Sequence
open scoped PiTensorProduct

private theorem sw339_11_tensor_regular {k : Type} [CommRing k] {m d : ℕ}
    (A B : Fin (m + 1) → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Module.Flat k (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    [∀ i, Module.Flat k (B i)] (f : ∀ i, A i →ₐ[k] B i) (hf : ∀ i, Function.Surjective (f i))
    (l : ∀ i, List (A i)) (hk : ∀ i, RingHom.ker (f i) = Ideal.ofList (l i))
    (hl : ∀ i, IsWeaklyRegular (A i) (l i)) (a : ∀ i, Fin d → A i)
    (g : ∀ i, MvPolynomial (Fin d) k →ₐ[k] B i) (hg : ∀ i, (g i).toRingHom.Flat)
    (ha : ∀ i j, f i (a i j) = g i (MvPolynomial.X j)) :
    IsWeaklyRegular (⨂[k] i, A i) (((List.finRange (m + 1)).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) ++
      ((List.finRange m).flatMap fun b ↦ (List.finRange d).map fun j ↦ (b, j)).map fun p ↦
        PiTensorProduct.singleAlgHom (R := k) (A := A) p.1.succ (a p.1.succ p.2) -
        PiTensorProduct.singleAlgHom (R := k) (A := A) p.1.castSucc (a p.1.castSucc p.2)) := by
  obtain ⟨φ, hφ⟩ := sw339_11_lift_single (k := k) (A := A)
    (fun i ↦ (PiTensorProduct.singleAlgHom (R := k) (A := B) i).comp (f i))
  obtain ⟨γ, hγ⟩ := sw339_11_lift_single (k := k)
    (A := fun _ : Fin (m + 1) ↦ MvPolynomial (Fin d) k)
    (fun i ↦ (PiTensorProduct.singleAlgHom (R := k) (A := B) i).comp (g i))
  obtain ⟨hφs, hφk, hφl⟩ := sw339_11_factors A B f hf l hk hl φ hφ
  have hγf := sw339_11_flat_map (fun _ : Fin (m + 1) ↦ MvPolynomial (Fin d) k) B g hg γ hγ
  refine sw339_11_wr_append φ.toRingHom hφs hφk hφl ?_
  have h := sw339_11_wr_map γ.toRingHom hγf (sw339_11_differences k m d)
  rw [List.map_map] at h ⊢
  convert h using 1
  refine List.map_congr_left fun p _ ↦ ?_
  change φ (_ - _) = γ (_ - _)
  rw [map_sub, map_sub, hφ, hφ, hγ, hγ, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgHom.comp_apply, ha, ha]

private theorem sw339_11_ofFn {A : Type} [CommRing A] {m : ℕ} (f : Fin m → A) :
    Ideal.span (Set.range f) = Ideal.ofList (List.ofFn f) :=
  congrArg Ideal.span (Set.ext fun p ↦ (List.mem_ofFn' f p).symm)

private theorem sw339_11_zip_tail {α β : Type} {m : ℕ} (e : Fin (m + 1) → α)
    (f : α → α → β) :
    (List.ofFn e).zipWith f (List.ofFn e).tail =
      List.ofFn (fun i : Fin m ↦ f (e i.castSucc) (e i.succ)) := by
  apply List.ext_getElem
  · simp only [List.length_zipWith, List.length_tail, List.length_ofFn]
    omega
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_tail, List.getElem_ofFn]
    rfl

private def sw339_11_pairList {α : Type} [LT α] [DecidableLT α] (l : List α) :
    List {p : α × α // p.1 < p.2} :=
  l.flatMap fun i ↦ l.filterMap fun j ↦ if h : i < j then some ⟨(i,j),h⟩ else none

private theorem sw339_11_pairList_nodup {α : Type} [LT α] [DecidableLT α]
    (l : List α) (hl : l.Nodup) : (sw339_11_pairList l).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · refine hl.filterMap fun j j' p hj hj' ↦ ?_
    rw [Option.mem_def] at hj hj'
    split_ifs at hj hj'
    exact (congrArg (fun q : {q : α × α // q.1 < q.2} ↦ q.1.2) (Option.some_inj.mp hj)).trans
      (congrArg (fun q : {q : α × α // q.1 < q.2} ↦ q.1.2) (Option.some_inj.mp hj')).symm
  · refine hl.imp fun {i i'} h p hp hp' ↦ h ?_
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hp
    obtain ⟨j', -, hj'⟩ := List.mem_filterMap.mp hp'
    split_ifs at hj hj'
    exact (congrArg (fun q : {q : α × α // q.1 < q.2} ↦ q.1.1) (Option.some_inj.mp hj)).trans
      (congrArg (fun q : {q : α × α // q.1 < q.2} ↦ q.1.1) (Option.some_inj.mp hj')).symm

variable (E : Finset (Fin (n + 1))) {m : ℕ} (e : Fin (m + 1) ≃ E)

local notation "Pair(" E ")" => {p : E × E // Prod.fst p < Prod.snd p}
local notation "Factors(" F "," e ")" =>
  (fun i ↦ P[PolynomialPresentation.vars (PresentationFlag.vertex F (Subtype.val (e i)))])
local notation "Tensor(" F "," e ")" => (⨂[S] i, Factors(F,e) i)
local notation "Ambient(" F "," E ")" =>
  P[Fintype.card (((i : E) × Fin (PolynomialPresentation.vars
    (PresentationFlag.vertex F (Subtype.val i)))) ⊕ Pair(E))]

private theorem sw339_11_ambient :
    ∃ u : Ambient(F,E) ≃ₐ[S] MvPolynomial Pair(E) Tensor(F,e),
      (∀ i x, u (F.block E (e i) x) = MvPolynomial.C (PiTensorProduct.singleAlgHom i x)) ∧
      ∀ p : Pair(E), u (MvPolynomial.X (F.faceIndex E (Sum.inr p))) = MvPolynomial.X p := by
  let label := Equiv.sigmaCongrLeft (β := fun i : E ↦ Fin (F.vertex i.val).vars) e
  let b : ∀ i, Factors(F,e) i →ₐ[S] MvPolynomial Pair(E) Tensor(F,e) := fun i ↦
    (IsScalarTower.toAlgHom S Tensor(F,e) (MvPolynomial Pair(E) Tensor(F,e))).comp (PiTensorProduct.singleAlgHom (R := S) (A := Factors(F,e)) i)
  let f : Ambient(F,E) →ₐ[S] MvPolynomial Pair(E) Tensor(F,e) := MvPolynomial.aeval
    (fun k ↦ match (F.faceIndex E).symm k with
      | Sum.inl p => b (label.symm p).1 (MvPolynomial.X (label.symm p).2)
      | Sum.inr p => MvPolynomial.X p)
  have hb : ∀ i x, f (F.block E (e i) x) = b i x := by
    intro i x
    refine AlgHom.congr_fun (φ₁ := f.comp (F.block E (e i))) (φ₂ := b i)
      (MvPolynomial.algHom_ext fun t ↦ ?_) x
    simp only [AlgHom.comp_apply, block, MvPolynomial.rename_X, f, MvPolynomial.aeval_X,
      Equiv.symm_apply_apply]
    exact congrArg (fun p : (i : Fin (m + 1)) × Fin (F.vertex (e i).val).vars ↦
      b p.1 (MvPolynomial.X p.2)) (label.symm_apply_apply ⟨i, t⟩)
  have hv : ∀ p : Pair(E), f (MvPolynomial.X (F.faceIndex E (Sum.inr p))) = MvPolynomial.X p :=
    fun p ↦ by simp only [f, MvPolynomial.aeval_X, Equiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := sw339_11_lift_single (k := S) (A := Factors(F,e))
    (fun i ↦ F.block E (e i))
  let v : MvPolynomial Pair(E) Tensor(F,e) →ₐ[S] Ambient(F,E) :=
    MvPolynomial.aevalTower g (fun p ↦ MvPolynomial.X (F.faceIndex E (Sum.inr p)))
  have hcb : ∀ i x, v (b i x) = F.block E (e i) x := fun i x ↦ by
    simp only [b, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', v, MvPolynomial.aevalTower_algebraMap, hg]
  have hcv : ∀ p, v (MvPolynomial.X p) = MvPolynomial.X (F.faceIndex E (Sum.inr p)) :=
    MvPolynomial.aevalTower_X _ _
  refine ⟨AlgEquiv.ofAlgHom f v ?_ ?_, hb, hv⟩
  · refine MvPolynomial.algHom_ext' (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
      (fun p ↦ ?_)
    · change f (v (b i x)) = b i x
      rw [hcb, hb]
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hcv, hv]
  · refine MvPolynomial.algHom_ext fun k ↦ ?_
    obtain ⟨c, rfl⟩ := (F.faceIndex E).surjective k
    rcases c with ⟨i, t⟩ | p
    · obtain ⟨j, rfl⟩ := e.surjective i
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← show F.block E (e j) (MvPolynomial.X t) =
        MvPolynomial.X (F.faceIndex E (Sum.inl ⟨e j,t⟩)) from MvPolynomial.rename_X _ _,
        hb, hcb]
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hv, hcv]

private theorem sw339_11_constants (s : F.Selectors) :
    ∃ c : Pair(E) → Tensor(F,e),
      ∀ (u : Ambient(F,E) ≃ₐ[S] MvPolynomial Pair(E) Tensor(F,e))
        (_hu : ∀ i x, u (F.block E (e i) x) = MvPolynomial.C (PiTensorProduct.singleAlgHom i x))
        (p : Pair(E)), u (gen_inc F E p.1.1 p.1.2 (s.value p.2)) = MvPolynomial.C (c p) := by
  let label := Equiv.sigmaCongrLeft (β := fun i : E ↦ Fin (F.vertex i.val).vars) e
  let φ : ∀ i : E, P[(F.vertex i.val).vars] →ₐ[S] Tensor(F,e) := fun i ↦ MvPolynomial.aeval
    (fun k ↦ let p := label.symm ⟨i,k⟩
      PiTensorProduct.singleAlgHom (R := S) (A := Factors(F,e)) p.1 (MvPolynomial.X p.2))
  let ψ : ∀ p : Pair(E), P[(F.vertex p.1.1.val).vars + (F.vertex p.1.2.val).vars] →ₐ[S] Tensor(F,e) :=
    fun p ↦ MvPolynomial.aeval (Fin.addCases (fun k ↦ φ p.1.1 (MvPolynomial.X k))
      (fun k ↦ φ p.1.2 (MvPolynomial.X k)))
  refine ⟨fun p ↦ ψ p (s.value p.2), fun u hu p ↦ ?_⟩
  have hφ (i : E) (x : P[(F.vertex i.val).vars]) :
      u (F.block E i x) = MvPolynomial.C (φ i x) := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hu]
    apply congrArg MvPolynomial.C
    refine AlgHom.congr_fun (φ₁ := PiTensorProduct.singleAlgHom (R := S) (A := Factors(F,e)) j) (φ₂ := φ (e j))
      (MvPolynomial.algHom_ext fun k ↦ ?_) x
    have hlabel : label.symm ⟨e j, k⟩ = ⟨j, k⟩ := label.symm_apply_apply ⟨j, k⟩
    simpa only [φ, MvPolynomial.aeval_X] using congrArg (fun p : (i : Fin (m + 1)) × Fin (F.vertex (e i).val).vars ↦
      PiTensorProduct.singleAlgHom (R := S) (A := Factors(F,e)) p.1 (MvPolynomial.X p.2))
      hlabel.symm
  refine AlgHom.congr_fun (φ₁ := u.toAlgHom.comp (gen_inc F E p.1.1 p.1.2))
    (φ₂ := (IsScalarTower.toAlgHom S Tensor(F,e) (MvPolynomial Pair(E) Tensor(F,e))).comp (ψ p))
    (MvPolynomial.algHom_ext fun k ↦ ?_) (s.value p.2)
  induction k using Fin.addCases with
  | left k =>
    change u (gen_inc F E p.1.1 p.1.2 (MvPolynomial.X (Fin.castAdd _ k))) = _
    have h := congrArg u (gen_inc_left F E p.1.1 p.1.2 (MvPolynomial.X k))
    rw [← show Graph.left _ _ (MvPolynomial.X k) =
      (MvPolynomial.X (Fin.castAdd _ k) : P[_ + _]) from MvPolynomial.rename_X _ _]
    exact h.trans ((hφ _ _).trans (by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ψ,
        Graph.left, MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_left, MvPolynomial.algebraMap_eq]))
  | right k =>
    change u (gen_inc F E p.1.1 p.1.2 (MvPolynomial.X (Fin.natAdd _ k))) = _
    have h := congrArg u (gen_inc_right F E p.1.1 p.1.2 (MvPolynomial.X k))
    rw [← show Graph.right _ _ (MvPolynomial.X k) =
      (MvPolynomial.X (Fin.natAdd _ k) : P[_ + _]) from MvPolynomial.rename_X _ _]
    exact h.trans ((hφ _ _).trans (by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ψ,
        Graph.right, MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.addCases_right, MvPolynomial.algebraMap_eq]))

variable (s : F.Selectors)

private theorem sw339_11_face_weaklyRegular (hl : Finset.univ.sort (· ≤ ·) = List.ofFn e) :
    IsWeaklyRegular P[F.faceSize E] (F.equations s E) := by
  let g : ∀ i, P[F.dim] →ₐ[S] F.rings.obj (e i).val := fun i ↦
    (F.rings.map (homOfLE (Fin.zero_le (e i).val))).hom.comp F.aux.map
  have hg : ∀ i, (g i).toRingHom.Flat := fun i ↦
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp
      (RingHom.Etale.stableUnderComposition _ _ F.aux.etale (F.etale (Fin.zero_le (e i).val)))).1
  have hflat : ∀ i : Fin (m + 1), Module.Flat S (F.rings.obj (e i).val) := by
    intro i
    refine RingHom.flat_algebraMap_iff.mp ?_
    rw [← (g i).comp_algebraMap]
    exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp (hg i)
  have hT := sw339_11_tensor_regular Factors(F,e) (fun i ↦ F.rings.obj (e i).val)
    (fun i ↦ (F.vertex (e i).val).data.ε) (fun i ↦ (F.vertex (e i).val).data.onto)
    (fun i ↦ List.ofFn (F.vertex (e i).val).data.equation)
    (fun i ↦ (F.vertex (e i).val).data.generates.symm.trans (sw339_11_ofFn _))
    (fun i ↦ (F.regular (e i).val).toIsWeaklyRegular)
    (fun i ↦ F.lift (e i).val) g hg (fun i k ↦ F.lift_spec (e i).val k)
  obtain ⟨u, hu, hv⟩ := sw339_11_ambient F E e
  obtain ⟨c, hc⟩ := sw339_11_constants F E e s
  have h := sw339_11_pairs hT c (sw339_11_pairList (List.ofFn e))
    (sw339_11_pairList_nodup _ (List.nodup_ofFn.mpr e.injective))
  refine (u.toRingEquiv.toAddEquiv.isWeaklyRegular_congr (bs := (F.equations s E).map u)
    (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x ↦ map_mul u r x))).mpr ?_
  convert h using 1
  simp only [equations, hl, sw339_11_zip_tail, faceSize, List.map_append]
  let append := @List.append (MvPolynomial Pair(E) Tensor(F,e))
  refine congrArg₂ append (congrArg₂ append ?_ ?_) ?_
  · rw [List.ofFn_eq_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    refine congrArg (fun f ↦ List.flatMap f (List.finRange (m + 1))) (funext fun i ↦ ?_)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ ↦ hu i p
  · rw [List.ofFn_eq_map, ← List.flatMap_def, List.map_flatMap, List.map_map, List.map_flatMap]
    refine congrArg (fun f ↦ List.flatMap f (List.finRange m)) (funext fun i ↦ ?_)
    simp only [List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun k _ ↦ by simp only [Function.comp_apply, map_sub, hu]
  · rw [sw339_11_pairList, List.map_flatMap, List.map_flatMap]
    refine congrArg (fun f ↦ List.flatMap f (List.ofFn e)) (funext fun i ↦ ?_)
    rw [List.map_filterMap, List.map_filterMap]
    refine congrArg (fun f ↦ List.filterMap f (List.ofFn e)) (funext fun j ↦ ?_)
    split_ifs with hij
    · let p : Pair(E) := ⟨(i,j),hij⟩
      change some (u (gen_selEq F s E i j hij)) = some (MvPolynomial.X p * MvPolynomial.C (c p) - 1)
      apply congrArg some
      calc
        u (gen_selEq F s E i j hij) =
            u ((MvPolynomial.X (F.faceIndex E (Sum.inr p)) : Ambient(F,E)) *
              (show Ambient(F,E) from gen_inc F E i j (s.value hij)) - 1) :=
          congrArg u (gen_selEq_eq F s E i j hij)
        _ = _ := by
          have hcoeff := hc u hu p
          change u (gen_inc F E i j (s.value hij)) = _ at hcoeff
          rw [map_sub, map_mul, map_one, hv, hcoeff]
    · rfl

end FaceRegular

/-- Paper: Complete Proposition A.3.6.11, p. 504. The ordered face list is regular. -/
theorem equations_regular (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    RingTheory.Sequence.IsRegular (P[F.faceSize E]) (F.equations s E) := by
  let L : List E := Finset.univ.sort (· ≤ ·)
  have hpos : 0 < L.length := by
    rw [Finset.length_sort, Finset.card_univ]
    let : Nonempty E := ⟨⟨_, E.max'_mem hne⟩⟩
    exact Fintype.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := Fintype.orderIsoFinOfCardEq E (by
    simpa only [L, Finset.length_sort, Finset.card_univ] using hm)
  have hL : L = List.ofFn e.toEquiv := by
    apply (Finset.univ.sortedLT_sort).eq_of_mem_iff
    · rw [List.ofFn_eq_map, List.sortedLT_iff_pairwise, List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp fun hij ↦ e.strictMono hij
    · intro i
      rw [Finset.mem_sort, List.mem_ofFn]
      exact ⟨fun _ ↦ e.surjective i, fun _ ↦ Finset.mem_univ i⟩
  refine ⟨sw339_11_face_weaklyRegular F E e.toEquiv s hL, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  let := F.nonzero (E.max' hne)
  exact ((F.equations_generate s E hne) ▸ (RingHom.ker_ne_top (F.augment E hne).toRingHom)).symm

section FaceHelpers

private theorem face_augment_surjective {n : ℕ} (F : PresentationFlag n) (E : Finset (Fin (n+1)))
    (hne : E.Nonempty) : Function.Surjective (F.augment E hne) := by
  intro y
  obtain ⟨p, hp⟩ := (F.vertex (E.max' hne)).data.onto y
  refine ⟨F.block E ⟨E.max' hne, E.max'_mem hne⟩ p, ?_⟩
  rw [face_augment_block]
  have h : homOfLE (Finset.le_max' E (E.max' hne) (E.max'_mem hne)) = 𝟙 (E.max' hne) := rfl
  rw [h, F.rings.map_id, CommAlgCat.hom_id, AlgHom.id_apply, hp]

end FaceHelpers

/-- Paper: Complete Proposition A.3.6.11, p. 504. The face has a toric §2 presentation with precisely
these equations and this augmentation. -/
theorem exists_face (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    ∃ U : Presentation P[F.faceSize E] (F.rings.obj (E.max' hne)), U.ε = F.augment E hne ∧
      List.ofFn U.equation = F.equations s E ∧
      ∀ j, U.lambda.IsLine (MvPolynomial.X j) := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (F.faceSize E))
  let U : Presentation P[F.faceSize E] (F.rings.obj (E.max' hne)) :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := (F.vertex (E.max' hne)).data.smooth
      ε := F.augment E hne
      onto := face_augment_surjective F E hne
      arity := (F.equations s E).length
      equation := (F.equations s E).get
      generates := by
        rw [Set.range_list_get]
        exact F.equations_generate s E hne }
  exact ⟨U, rfl, List.ofFn_get _, hline⟩

/-- Paper: Complete Definition A.3.6.10, p. 504. The ambient polynomial presentation used to define K_E. -/
@[expose] def face (s : F.Selectors) (E : Finset Idx) (hne : E.Nonempty) :
    PolynomialPresentation (F.rings.obj (E.max' hne)) :=
  ⟨F.faceSize E, (F.exists_face s E hne).choose, (F.exists_face s E hne).choose_spec.2.2⟩

/-- Paper: Complete Proposition A.3.6.11, p. 504. The inclusion of variable indices for E⊆G sends
an old parameter or pair variable to the corresponding variable with the same labels. -/
@[expose] def inclusion {E G : Finset Idx} (hEG : E ⊆ G) :=
  let inc := fun i : E ↦ (⟨i.val,hEG i.property⟩ : G)
  fun k ↦ F.faceIndex G (match (F.faceIndex E).symm k with
    | Sum.inl ⟨i,t⟩ => Sum.inl ⟨inc i,t⟩
    | Sum.inr ⟨(i,j),h⟩ => Sum.inr ⟨(inc i,inc j),h⟩)

section WitnessHelpers

/-- Translation `X ↦ X + c` on the line. -/
private def tw_shift (c : ℕ) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + (c : P[1])

private def tw_unshift (c : ℕ) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 - (c : P[1])

private theorem tw_unshift_shift (c : ℕ) (p : P[1]) : tw_unshift c (tw_shift c p) = p := by
  have h : (tw_unshift c).comp (tw_shift c) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, tw_shift, MvPolynomial.aeval_X, map_add, map_natCast, tw_unshift,
      MvPolynomial.aeval_X, AlgHom.id_apply, sub_add_cancel, Subsingleton.elim k 0]
  exact AlgHom.congr_fun h p

private theorem tw_shift_unshift (c : ℕ) (p : P[1]) : tw_shift c (tw_unshift c p) = p := by
  have h : (tw_shift c).comp (tw_unshift c) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, tw_unshift, MvPolynomial.aeval_X, map_sub, map_natCast, tw_shift,
      MvPolynomial.aeval_X, AlgHom.id_apply, add_sub_cancel_right, Subsingleton.elim k 0]
  exact AlgHom.congr_fun h p

/-- The line presentation with augmentation `X ↦ X + c` and no equations. -/
private def tw_vertex (Λ : TauCeti.PreLambdaStructure P[1]) (hs : Λ.IsSpecial)
    (hq : Λ.IsLine (MvPolynomial.C Polynomial.X)) (hline : ∀ i, Λ.IsLine (MvPolynomial.X i))
    (c : ℕ) : PolynomialPresentation P[1] where
  vars := 1
  data :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := ⟨inferInstance, inferInstance⟩
      ε := tw_shift c
      onto := fun y ↦ ⟨tw_unshift c y, tw_shift_unshift c y⟩
      arity := 0
      equation := Fin.elim0
      generates := by
        rw [Set.range_eq_empty, Ideal.span_empty]
        refine ((RingHom.injective_iff_ker_eq_bot _).mp fun x y hxy ↦ ?_).symm
        rw [← tw_unshift_shift c x, ← tw_unshift_shift c y]
        exact congrArg (tw_unshift c) hxy }
  toric := hline

private theorem tw_selector_mem (u v : ℕ) (b c : P[1]) (hbc : tw_shift u b = tw_shift v c) :
    Graph.left 1 1 b - Graph.right 1 1 c ∈ Ideal.span (Set.range fun _ : Fin 1 ↦
      Graph.right 1 1 (MvPolynomial.X 0 - (v : P[1])) -
        Graph.left 1 1 (MvPolynomial.X 0 - (u : P[1]))) := by
  let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + (v : P[1]) - (u : P[1])
  have heq : (fun _ : Fin 1 ↦ Graph.right 1 1 (MvPolynomial.X 0 - (v : P[1])) -
      Graph.left 1 1 (MvPolynomial.X 0 - (u : P[1]))) = Graph.equation a := by
    funext k
    rw [Subsingleton.elim k 0, Graph.equation]
    simp only [a, map_sub, map_add, map_natCast, Graph.left, Graph.right, MvPolynomial.rename_X]
    ring
  rw [heq, ← Graph.ker_augment, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, sub_eq_zero]
  have h1 := AlgHom.congr_fun (Graph.augment_factors a).1 b
  have h2 := AlgHom.congr_fun (Graph.augment_factors a).2 c
  rw [AlgHom.comp_apply] at h1 h2
  rw [h1, h2, AlgHom.id_apply, ← tw_unshift_shift u b, hbc, Graph.substitution, tw_shift,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext k
  rw [tw_unshift, map_add, map_natCast, MvPolynomial.aeval_X]
  ring

private theorem tw_inclusion_injective {n : ℕ} (F : PresentationFlag n)
    {E G : Finset (Fin (n+1))} (hEG : E ⊆ G) : Function.Injective (F.inclusion hEG) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (F.faceIndex E).surjective x
  obtain ⟨b, rfl⟩ := (F.faceIndex E).surjective y
  simp only [inclusion, Equiv.symm_apply_apply] at hxy
  have h := (F.faceIndex G).injective hxy
  congr 1
  rcases a with ⟨i, t⟩ | ⟨⟨i, j⟩, hij⟩ <;> rcases b with ⟨i', t'⟩ | ⟨⟨i', j'⟩, hij'⟩
  · simp only [Sum.inl.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    subst h1'
    rw [heq_iff_eq] at h2
    rw [h2]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : i = i' := Subtype.ext h1
    have h2' : j = j' := Subtype.ext h2
    subst h1' h2'
    rfl

end WitnessHelpers

/-- Paper: Complete Example A.3.3.22, p. 482. On three copies of the line one can choose the three
translated parameters, lift the common auxiliary parameter by subtracting 0,1,2, and use
the constant polynomial one for every selector. -/
theorem translated_flag_witness :
    let B := P[1]
    ∃ (F : PresentationFlag 2) (s : F.Selectors),
      F.dim = 1 ∧ (∀ i, Nonempty (F.rings.obj i ≃ₐ[S] B)) ∧
      (∀ i, (F.vertex i).vars = 1 ∧ (F.vertex i).data.arity = 0) ∧
      (∀ i k, ∃ j, F.lift i k = MvPolynomial.X j - (i.val : P[(F.vertex i).vars])) ∧
      (∀ {i j} (h : i < j), s.value h = 1) ∧
      (F.equations s Finset.univ).length = 5 ∧
      Function.Injective (F.inclusion (Finset.subset_univ ({0,2} : Finset (Fin 3)))) ∧
      (∃ j, F.block Finset.univ ⟨0,Finset.mem_univ _⟩ (MvPolynomial.X j) ≠ 0) := by
  intro B
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin 1)
  let R : Fin (2+1) ⥤ CommAlgCat.{0} S := (Functor.const _).obj (CommAlgCat.of S P[1])
  let F : PresentationFlag 2 :=
    { rings := R
      etale := fun _ ↦ RingHom.Etale.of_bijective Function.bijective_id
      nonzero := fun _ ↦ inferInstanceAs (Nontrivial P[1])
      vertex := fun i ↦ tw_vertex Λ hs hq hline i.val
      regular := fun _ ↦ by
        show RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
        rw [List.ofFn_zero]
        exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
      dim := 1
      aux :=
        { tower := inferInstanceAs (IsScalarTower S S P[1])
          flatBase := inferInstance
          smooth := ⟨inferInstanceAs (Algebra.FormallySmooth S P[1]),
            inferInstanceAs (Algebra.FinitePresentation S P[1])⟩
          map := AlgHom.id S P[1]
          etale := RingHom.Etale.of_bijective Function.bijective_id }
      lift := fun i _ ↦ MvPolynomial.X 0 - (i.val : P[1])
      lift_spec := fun i k ↦ by
        show tw_shift i.val (MvPolynomial.X 0 - (i.val : P[1])) = MvPolynomial.X k
        rw [map_sub, map_natCast, tw_shift, MvPolynomial.aeval_X, add_sub_cancel_right,
          Subsingleton.elim k 0] }
  let sel : F.Selectors :=
    { value := fun _ ↦ 1
      spec := fun {i j} _ ↦ by
        refine ⟨map_one _, ?_, fun b c hbc ↦ ?_⟩
        · rw [mul_one, sub_self]
          exact zero_mem _
        · rw [one_mul]
          exact Ideal.mem_sup_right (tw_selector_mem i.val j.val b c hbc) }
  refine ⟨F, sel, rfl, fun _ ↦ ⟨AlgEquiv.refl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun i _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
    fun _ ↦ rfl, ?_, ?_, ?_⟩
  · have huniv : (Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin (2+1)))}) =
        [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩].toFinset := by
      decide
    have hsort : (Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin (2+1)))}).sort
        (· ≤ ·) = [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩] := by
      rw [huniv]
      exact (List.toFinset_sort _ (by decide)).2 (by decide)
    simp only [equations, hsort]
    rfl
  · exact tw_inclusion_injective F _
  · refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    rw [block, MvPolynomial.rename_X]
    exact MvPolynomial.X_ne_zero _

end PresentationFlag
end Masullo.ADI
