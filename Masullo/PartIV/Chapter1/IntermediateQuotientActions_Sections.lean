module

public import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Orbit
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Sections_Imports

/-! Complete IV.1.8.3, p. 399. Recover an isomorphism of finite étale
section algebras from a family on the fibres, using uniqueness of germs. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonSections

open Filter Topology
open scoped TensorProduct

variable {B X : Type} [CommRing B] [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [ZeroDimensionalSpace X] {W : UniformTateTest B}

section Fibres

variable {P Q : CommAlgCat.FiniteEtale.{0} C(X,W.carrier)} {A : Type} [CommRing A] [Algebra W.carrier A]

/-- The base change criterion for these evaluations will also be used for the
action pullback, composed with a given isomorphism on the fibre. -/
@[expose] def Fibres (W : UniformTateTest B) (P : CommAlgCat.FiniteEtale.{0} C(X,W.carrier))
    {A : Type} [CommRing A] [Algebra W.carrier A] (p : X → P.obj →+* A) : Prop :=
  ∀ x : X,
    letI := (sectionEval W x).toAlgebra
    ∃ e : W.carrier ⊗[C(X,W.carrier)] P.obj ≃ₐ[W.carrier] A,
      ∀ b, e (1 ⊗ₜ b) = p x b

private theorem fibre_quotient {p : X → P.obj →+* A} (hp : Fibres W P p) (x : X) :
    letI := ((algebraMap W.carrier A).comp (functionsEval (R := W.carrier) x)).toAlgebra
    ∃ e : (P.obj ⧸ (RingHom.ker (functionsEval (R := W.carrier) x)).map (algebraMap C(X,W.carrier) P.obj))
      ≃ₐ[C(X,W.carrier)] A, ∀ b, e (Ideal.Quotient.mk _ b) = p x b :=
  cartesian_quotient (R := C(X,W.carrier)) (S := W.carrier) (A := P.obj) (B := A)
    (functionsEval x) (fun b ↦ ⟨ContinuousMap.const X b, rfl⟩) (p x) (hp x)

/-- The fibre maps take scalar sections to their values at the parameter. -/
theorem Fibres.over {p : X → P.obj →+* A} (hp : Fibres W P p) (x : X) (r : C(X,W.carrier)) :
    p x (algebraMap C(X,W.carrier) P.obj r) = algebraMap W.carrier A (r x) := by
  let := ((algebraMap W.carrier A).comp (functionsEval (R := W.carrier) x)).toAlgebra
  obtain ⟨e, he⟩ := fibre_quotient hp x
  exact (he _).symm.trans (e.commutes r)

private theorem linear_mem {S M : Type} [CommRing S] [CommRing M] [Algebra S M]
    (I : Ideal S) (f : M →ₗ[S] S) {b : M} (h : b ∈ I.map (algebraMap S M)) : f b ∈ I := by
  have hb : b ∈ I • (⊤ : Submodule S M) := by rw [Ideal.smul_top_eq_map]; exact h
  have hf : f b ∈ I • (⊤ : Submodule S S) := Submodule.smul_top_le_comap_smul_top I f hb
  simpa only [show (⊤ : Submodule S S) = (⊤ : Ideal S) from rfl, Ideal.smul_eq_mul,
    Ideal.mul_top] using hf

/-- Evaluations of a finite étale algebra of continuous sections are jointly injective. -/
theorem Fibres.ext {p : X → P.obj →+* A} (hp : Fibres W P p) {b c : P.obj}
    (h : ∀ x, p x b = p x c) : b = c := by
  have : Module.FinitePresentation C(X,W.carrier) P.obj :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective C(X,W.carrier) P.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, _, incl, _, hi, _⟩ := Module.Finite.exists_comp_eq_id_of_projective C(X,W.carrier) P.obj
  apply sub_eq_zero.mp
  apply hi
  rw [map_zero]
  funext i
  apply ContinuousMap.ext
  intro x
  let := ((algebraMap W.carrier A).comp (functionsEval (R := W.carrier) x)).toAlgebra
  obtain ⟨e, he⟩ := fibre_quotient hp x
  let I := RingHom.ker (functionsEval (R := W.carrier) x)
  have hb : b - c ∈ I.map (algebraMap C(X,W.carrier) P.obj) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [he, map_sub, h, sub_self, map_zero]
  exact linear_mem I ((LinearMap.proj i).comp incl) hb

private theorem glue {p : X → P.obj →+* A} (hp : Fibres W P p) (y : X → A)
    (h : ∀ x : X, ∃ b : P.obj, ∀ᶠ u in 𝓝 x, p u b = y u) : ∃ b : P.obj, ∀ u, p u b = y u := by
  classical
  choose b hb using h
  choose V hc hx hv using fun x ↦ isTopologicalBasis_isClopen.mem_nhds_iff.mp (hb x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V (fun i ↦ (hc i).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  suffices ∀ s : Finset X, ∃ z : P.obj, ∀ i ∈ s, ∀ x ∈ V i, p x z = y x by
    obtain ⟨z, hz⟩ := this t
    refine ⟨z,fun u ↦ ?_⟩
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ u))
    exact hz i hi u hu
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨z,hz⟩ := ih
    let r : C(X,W.carrier) := ⟨(V i).indicator (fun _ ↦ 1), (hc i).continuous_indicator continuous_const⟩
    refine ⟨algebraMap C(X,W.carrier) P.obj r * b i + (1 - algebraMap C(X,W.carrier) P.obj r) * z, fun j hj u hu ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_sub, map_one, hp.over]
    by_cases h : u ∈ V i
    · rw [show r u = 1 from Set.indicator_of_mem h (fun _ ↦ (1 : W.carrier)), map_one, one_mul, sub_self, zero_mul, add_zero]
      exact hv i h
    · rw [show r u = 0 from Set.indicator_of_notMem h (fun _ ↦ (1 : W.carrier)), map_zero, zero_mul, sub_zero, one_mul, zero_add]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (h hu).elim
      · exact hz j hj' u hu

private theorem match_sections {p : X → P.obj →+* A} {q : X → Q.obj →+* A}
    (hp : Fibres W P p) (hq : Fibres W Q q)
    (h : ∀ b : P.obj, ∃ c : Q.obj, ∀ u, q u c = p u b)
    (k : ∀ c : Q.obj, ∃ b : P.obj, ∀ u, p u b = q u c) :
    ∃ e : P.obj ≃ₐ[C(X,W.carrier)] Q.obj, ∀ u b, q u (e b) = p u b := by
  choose f hf using h
  let g : P.obj →ₐ[C(X,W.carrier)] Q.obj :=
    { toFun := f
      map_zero' := hq.ext (fun x ↦ (hf _ x).trans ((map_zero _).trans (map_zero _).symm))
      map_one' := hq.ext (fun x ↦ (hf _ x).trans ((map_one _).trans (map_one _).symm))
      map_add' := fun b c ↦ hq.ext fun x ↦ by rw [hf, map_add, map_add, hf, hf]
      map_mul' := fun b c ↦ hq.ext fun x ↦ by rw [hf, map_mul, map_mul, hf, hf]
      commutes' := fun r ↦ hq.ext fun x ↦ (hf _ x).trans ((hp.over x r).trans (hq.over x r).symm) }
  have hg : Function.Bijective g := by
    constructor
    · exact fun b c he ↦ hp.ext fun u ↦ (hf b u).symm.trans
        ((congrArg (q u) he).trans (hf c u))
    · intro c
      obtain ⟨b,hb⟩ := k c
      exact ⟨b,hq.ext fun u ↦ (hf _ u).trans (hb u)⟩
  exact ⟨AlgEquiv.ofBijective g hg, fun u b ↦ hf b u⟩

variable [FirstCountableTopology X]

private theorem basis (x : X) :
    ∃ V : ℕ → Set X, (∀ n, IsClopen (V n) ∧ x ∈ V n) ∧
      ∀ s ∈ 𝓝 x, ∀ᶠ n in atTop, V n ⊆ s := by
  obtain ⟨U, _, hU⟩ := (𝓝 x).basis_sets.exists_antitone_subbasis
  choose V hc hx hv using fun n ↦ isTopologicalBasis_isClopen.mem_nhds_iff.mp (hU.mem n)
  refine ⟨V,fun n ↦ ⟨hc n,hx n⟩,fun s hs ↦ ?_⟩
  obtain ⟨n,hn⟩ := hU.mem_iff.mp hs
  exact eventually_atTop.mpr ⟨n,fun m hm ↦ (hv m).trans ((hU.antitone hm).trans hn)⟩

private def vanish (W : UniformTateTest B) (V : Set X) : Ideal C(X,W.carrier) :=
  RingHom.ker (ContinuousMap.compRightAlgHom W.carrier W.carrier
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V,X))).toRingHom

private theorem mem_vanish (V : Set X) (r : C(X,W.carrier)) :
    r ∈ vanish W V ↔ ∀ u : V, r u = 0 := by
  rw [vanish, RingHom.mem_ker]
  exact ⟨fun h u ↦ DFunLike.congr_fun h u, fun h ↦ ContinuousMap.ext h⟩

private theorem local_quotient {p : X → P.obj →+* A} {q : X → Q.obj →+* A}
    (hp : Fibres W P p) (hq : Fibres W Q q) (x : X) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧
      ∃ d : (P.obj ⧸ (vanish W V).map (algebraMap C(X,W.carrier) P.obj)) ≃ₐ[C(X,W.carrier)]
        (Q.obj ⧸ (vanish W V).map (algebraMap C(X,W.carrier) Q.obj)),
      ∀ b c, d (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ c → p x b = q x c := by
  let r := functionsEval (R := W.carrier) x
  let := ((algebraMap W.carrier A).comp r).toAlgebra
  obtain ⟨e,he⟩ := fibre_quotient hp x
  obtain ⟨f,hf⟩ := fibre_quotient hq x
  obtain ⟨V,hV,h⟩ := basis x
  let I (n : ℕ) := vanish W (V n)
  have hI (n : ℕ) (b : C(X,W.carrier)) (hb : b ∈ I n) : ∀ᶠ y in 𝓝 x, b y = 0 := by
    filter_upwards [(hV n).1.isOpen.mem_nhds (hV n).2] with y hy
    exact (mem_vanish _ _).mp hb ⟨y,hy⟩
  have hJ (b : C(X,W.carrier)) (hb : ∀ᶠ y in 𝓝 x, b y = 0) : ∀ᶠ n in atTop, b ∈ I n :=
    (h _ hb).mono fun n hn ↦ (mem_vanish _ _).mpr fun u ↦ hn u.prop
  have hK (n) : I n ≤ RingHom.ker r := fun _ hb ↦ (hI n _ hb).self_of_nhds
  obtain ⟨n,d,hd⟩ := affine_quotient_iso_near W x P Q I hI hJ hK (e.trans f.symm)
  refine ⟨V n, (hV n).1, (hV n).2, d, fun b c hbc ↦ ?_⟩
  have hc := hd b
  rw [hbc, Ideal.Quotient.factor_mk, AlgEquiv.trans_apply] at hc
  exact (he b).symm.trans (((f.apply_symm_apply _).symm.trans (congrArg f hc.symm)).trans (hf c))

-- Evaluating the comparison on a clopen subset gives a locally representable
-- family and also supplies local representatives in the reverse direction.
private theorem local_family {p : X → P.obj →+* A} {q : X → Q.obj →+* A}
    (hp : Fibres W P p) (hq : Fibres W Q q) (x : X) :
    ∃ (V : Set X) (_ : IsClopen V) (hx : x ∈ V) (k : V → P.obj →+* A),
      (∀ u : V, ∀ r : C(X,W.carrier), k u (algebraMap _ _ r) = algebraMap _ _ (r u)) ∧
      (∀ b, ∃ c, ∀ u : V, k u b = q u c) ∧
      (∀ c, ∃ b, ∀ u : V, k u b = q u c) ∧ ∀ b, k ⟨x,hx⟩ b = p x b := by
  obtain ⟨V,hV,hx,d,hd⟩ := local_quotient hp hq x
  let I := vanish W V
  let J := I.map (algebraMap C(X,W.carrier) Q.obj)
  let L := I.map (algebraMap C(X,W.carrier) P.obj)
  have hj (u : V) : J ≤ RingHom.ker (q u) := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, hq.over, (mem_vanish V r).mp hr u, map_zero]
  let k (u : V) := (Ideal.Quotient.lift J (q u) (hj u)).comp
    (d.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk L))
  have hk (b c) (h : d (Ideal.Quotient.mk L b) = Ideal.Quotient.mk J c) (u : V) :
      k u b = q u c := congrArg (Ideal.Quotient.lift J (q u) (hj u)) h
  refine ⟨V,hV,hx,k,?_,?_,?_,?_⟩
  · intro u r
    exact (hk _ _ (d.commutes r) u).trans (hq.over u r)
  · intro b
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (d (Ideal.Quotient.mk L b))
    exact ⟨c,hk _ _ hc.symm⟩
  · intro c
    obtain ⟨b,hb⟩ := d.surjective (Ideal.Quotient.mk J c)
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b,hk _ _ hb⟩
  · intro b
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (d (Ideal.Quotient.mk L b))
    exact (hk _ _ hc.symm ⟨x,hx⟩).trans (hd _ _ hc.symm).symm

/-- If every locally represented family agreeing with the prescribed one
at a point agrees on a neighbourhood, the prescribed fibre identifications
come from a single isomorphism over the continuous-function ring. -/
theorem of_unique_germs {p : X → P.obj →+* A} {q : X → Q.obj →+* A}
    (hp : Fibres W P p) (hq : Fibres W Q q)
    (hu : ∀ (V : Set X) (_ : IsClopen V) (x : V) (k : V → P.obj →+* A),
      (∀ u : V, ∀ r : C(X,W.carrier), k u (algebraMap _ _ r) = algebraMap _ _ (r u)) →
      (∀ b, ∃ c, ∀ u : V, k u b = q u c) → (∀ b, k x b = p x b) →
        ∀ᶠ u in 𝓝 x, ∀ b, k u b = p u b) :
    ∃ e : P.obj ≃ₐ[C(X,W.carrier)] Q.obj, ∀ u b, q u (e b) = p u b := by
  have aux (x : X) :
      (∀ b, ∃ c, ∀ᶠ u in 𝓝 x, q u c = p u b) ∧ (∀ c, ∃ b, ∀ᶠ u in 𝓝 x, p u b = q u c) := by
    obtain ⟨V,hV,hx,k,hr,hs,ht,he⟩ := local_family hp hq x
    let x' : V := ⟨x,hx⟩
    have hn := hu V hV x' k hr hs he
    have hm : Filter.map (Subtype.val : V → X) (𝓝 x') = 𝓝 x :=
      hV.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x'
    constructor
    · intro b
      obtain ⟨c,hc⟩ := hs b
      refine ⟨c, ?_⟩
      rw [← hm, eventually_map]
      exact hn.mono fun u h ↦ (hc u).symm.trans (h b)
    · intro c
      obtain ⟨b,hb⟩ := ht c
      refine ⟨b, ?_⟩
      rw [← hm, eventually_map]
      exact hn.mono fun u h ↦ (h b).symm.trans (hb u)
  exact match_sections hp hq (fun b ↦ glue hq _ fun x ↦ (aux x).1 b)
    (fun c ↦ glue hp _ fun x ↦ (aux x).2 c)

end Fibres

end Masullo.PartIV.Chapter1.IntermediateQuotient.ComparisonSections
