module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.Matrix.Mul
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Projective
import StacksFrontier.Homology.Tor.Presentation
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Idempotent
import TauCeti.RingTheory.Ideal.Operations

/-!
# Lifting finite projectives from the special fibre

Complete, proof of Lemma I.3.5.6.2, p. 111. Lift a presenting projector by Newton
iteration and use derived Nakayama on the two cohomology modules of the cone.
Only the first Tor group of the target with the residue ring is needed.
-/

public section

namespace Masullo

universe u

/-- Paper: Complete, proof of Lemma I.3.5.6.2, p. 111. A matrix idempotent over the
special fibre lifts to an idempotent over the complete ring. TauCeti's Newton
iteration applies to the finite free matrix algebra, even without finite
generation of the ideal. -/
theorem exists_idempotent_matrix_lift {S : Type*} [CommRing S] (I : Ideal S)
    [IsAdicComplete I S] {n : ℕ} (e₀ : Matrix (Fin n) (Fin n) (S ⧸ I))
    (he₀ : IsIdempotentElem e₀) :
    ∃ e : Matrix (Fin n) (Fin n) S, IsIdempotentElem e ∧ e.map (Ideal.Quotient.mk I) = e₀ := by
  have := IsAdicComplete.of_finite_projective I (Matrix (Fin n) (Fin n) S)
  refine IsAdicComplete.exists_isIdempotentElem_eq I (Ideal.Quotient.mk I).mapMatrix ?_ ?_ he₀
  · intro x
    simp only [RingHom.mapMatrix_apply, ← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, Matrix.mem_ideal_smul_top_iff]
  · choose a ha using fun i j => Ideal.Quotient.mk_surjective (e₀ i j)
    exact ⟨Matrix.of a, Matrix.ext ha⟩

open CategoryTheory CategoryTheory.Limits
open TauCeti (IsDerivedComplete)

section Nakayama

variable {S : Type u} [CommRing S] {I : Ideal S} {P : Type u} [AddCommGroup P] [Module S P]

/-- Derived Nakayama on the cokernel. -/
private theorem surjective_of_surjective_mod {M : Type*} [AddCommGroup M] [Module S M] (hI : I.FG)
    (hP : IsDerivedComplete I P) (hM : IsDerivedComplete I M)
    (f : P →ₗ[S] M) (hs : Function.Surjective ((I • ⊤ : Submodule S M).mkQ ∘ₗ f)) :
    Function.Surjective f := by
  have hQ := hP.quotient_range hM f
  have : Subsingleton (M ⧸ f.range) := by
    apply hQ.subsingleton_of_smul_top_eq_top hI
    refine top_unique fun z _ => ?_
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective z
    obtain ⟨x, hx⟩ := hs ((I • ⊤ : Submodule S M).mkQ y)
    have hd : y - f x ∈ I • (⊤ : Submodule S M) := (Submodule.Quotient.eq _).mp hx.symm
    have hm := Submodule.smul_top_le_comap_smul_top I f.range.mkQ hd
    have hz : f.range.mkQ (f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (f.mem_range_self x)
    rwa [Submodule.mem_comap, map_sub, hz, sub_zero] at hm
  intro y
  exact (Submodule.Quotient.mk_eq_zero f.range).mp (Subsingleton.elim _ _)

/-- For a finite free presentation, vanishing of Tor₁ makes the inclusion of
relations injective after reduction. Thus `ker f ∩ I F = I (ker f)` for the
free module `F`. -/
private theorem mem_smul_ker_of_isZero_Tor_one {M : Type u} [AddCommGroup M] [Module S M]
    (ht : IsZero (((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S M)).obj
      (ModuleCat.of S (S ⧸ I))))
    {n : ℕ} (f : (Fin n → S) →ₗ[S] M) (hs : Function.Surjective f)
    (x : f.ker) (hx : x.val ∈ I • (⊤ : Submodule S (Fin n → S))) :
    x ∈ I • (⊤ : Submodule S f.ker) := by
  have hz := ht.of_iso (torOneIsoKerApp (ModuleCat.of S M) f hs (ModuleCat.of S (S ⧸ I))).symm
  have hinj : Function.Injective (f.ker.subtype.rTensor (S ⧸ I)) :=
    (ModuleCat.mono_iff_injective _).mp ((Preadditive.mono_iff_isZero_kernel _).mpr hz)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (TensorProduct.tensorQuotEquivQuotSMul f.ker I).symm.injective
  rw [TensorProduct.tensorQuotEquivQuotSMul_symm_mk, map_zero]
  apply hinj
  rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, map_zero,
    ← TensorProduct.tensorQuotEquivQuotSMul_symm_mk,
    (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]

/-- Lift each element of the kernel in `I • P` to a relation in a finite free
cover of `P`, then map the resulting relation back to the kernel. -/
private theorem smul_ker_of_isZero_Tor_one {M : Type u} [AddCommGroup M] [Module S M]
    [Module.Finite S P]
    (ht : IsZero (((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S M)).obj
      (ModuleCat.of S (S ⧸ I))))
    (f : P →ₗ[S] M) (hs : Function.Surjective f) (hk : f.ker ≤ I • (⊤ : Submodule S P)) :
    I • (⊤ : Submodule S f.ker) = ⊤ := by
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin' S P
  have hmap : (I • (⊤ : Submodule S (Fin n → S))).map a = I • (⊤ : Submodule S P) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr ha]
  let g := f ∘ₗ a
  let π : g.ker →ₗ[S] f.ker := a.restrict fun _ hy => hy
  refine top_unique fun x _ => ?_
  have hx := hk x.property
  rw [← hmap] at hx
  obtain ⟨v, hv, hax⟩ := Submodule.mem_map.mp hx
  let y : g.ker := ⟨v, show a v ∈ f.ker from hax.symm ▸ x.property⟩
  have hy := mem_smul_ker_of_isZero_Tor_one ht g (hs.comp ha) y hv
  rw [← show π y = x from Subtype.ext hax]
  exact Submodule.smul_top_le_comap_smul_top I π hy

end Nakayama

section Presentation

variable {S : Type u} [CommRing S] (I : Ideal S) {n : ℕ}

/-- Lift a projector, retaining the compatibility of its action on column vectors. -/
private theorem lift_projector [IsAdicComplete I S]
    (e : (Fin n → S ⧸ I) →ₗ[S ⧸ I] (Fin n → S ⧸ I)) (he : e ∘ₗ e = e) :
    ∃ E : (Fin n → S) →ₗ[S] (Fin n → S), E ∘ₗ E = E ∧
      ∀ v, Ideal.Quotient.mk I ∘ E v = e (Ideal.Quotient.mk I ∘ v) := by
  have h : IsIdempotentElem (LinearMap.toMatrix' e) := by
    rw [IsIdempotentElem, ← LinearMap.toMatrix'_comp, he]
  obtain ⟨A, hA, hred⟩ := exists_idempotent_matrix_lift I _ h
  refine ⟨A.mulVecLin, ?_, fun v => ?_⟩
  · rw [← Matrix.mulVecLin_mul, hA.eq]
  · rw [← LinearMap.toMatrix'_mulVec e, ← hred]
    exact funext ((Ideal.Quotient.mk I).map_mulVec A v)

/-- The projector restricts to the identity on its image. -/
private theorem projector_fixes_range {P : Type*} [AddCommGroup P] [Module S P]
    (E : P →ₗ[S] P) (hE : E ∘ₗ E = E) (x : E.range) : E.rangeRestrict x.val = x := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := x.property
  change E x.val = x.val
  rw [← hv]
  exact LinearMap.congr_fun hE v

/-- Reduction of the image of the lifted projector gives the prescribed module. -/
private theorem exists_projective_presentation [IsAdicComplete I S]
    (N : Type*) [AddCommGroup N] [Module S N] [Module (S ⧸ I) N] [IsScalarTower S (S ⧸ I) N]
    [Module.Finite (S ⧸ I) N] [Module.Projective (S ⧸ I) N] :
    ∃ (m : ℕ) (P : Submodule S (Fin m → S)) (g : P →ₗ[S] N),
      Module.Finite S P ∧ Module.Projective S P ∧ Function.Surjective g ∧
      g.ker ≤ I • (⊤ : Submodule S P) := by
  obtain ⟨m, a, b, ha, _, hab⟩ := Module.Finite.exists_comp_eq_id_of_projective (S ⧸ I) N
  have he : (b ∘ₗ a) ∘ₗ (b ∘ₗ a) = b ∘ₗ a := by
    apply LinearMap.ext
    intro v
    exact congrArg b (LinearMap.congr_fun hab (a v))
  obtain ⟨E, hE, hred⟩ := lift_projector I _ he
  let ρ := (Ideal.Quotient.mkₐ S I).toLinearMap.compLeft (Fin m)
  let g := a.restrictScalars S ∘ₗ ρ ∘ₗ E.range.subtype
  have hfix := projector_fixes_range E hE
  refine ⟨m, E.range, g, Module.Finite.of_surjective _ E.surjective_rangeRestrict,
    Module.Projective.of_split E.range.subtype E.rangeRestrict (LinearMap.ext hfix), ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := ha y
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    refine ⟨E.rangeRestrict v, ?_⟩
    change a (Ideal.Quotient.mk I ∘ E v) = y
    rw [hred, show Ideal.Quotient.mk I ∘ v = w from funext hv, LinearMap.comp_apply]
    exact (LinearMap.congr_fun hab (a w)).trans hw
  · intro x hx
    have hz : Ideal.Quotient.mk I ∘ x.val = 0 := by
      calc
        _ = Ideal.Quotient.mk I ∘ E x.val := congrArg (fun z : E.range =>
          Ideal.Quotient.mk I ∘ z.val) (hfix x).symm
        _ = b (g x) := hred _
        _ = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
    have hm : x.val ∈ I • (⊤ : Submodule S (Fin m → S)) := by
      refine (I.mem_smul_top_pi_iff (N := fun _ => S)).mpr fun i => ?_
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i)
    rw [← hfix x]
    exact Submodule.smul_top_le_comap_smul_top I E.rangeRestrict hm

end Presentation

section Lifting

variable {S : Type u} [CommRing S] {I : Ideal S} {M : Type*} [AddCommGroup M] [Module S M]

/-- Lift the map from the projective summand, then kill the cokernel and kernel
by derived Nakayama. The kernel condition is supplied by Tor vanishing, or by
cancellation in the principal case. -/
private theorem finite_projective_of_smul_ker [IsAdicComplete I S] (hI : I.FG)
    (hM : IsDerivedComplete I M)
    [Module.Finite (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))]
    [Module.Projective (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))]
    (hk : ∀ {P : Type u} [AddCommGroup P] [Module S P] [Module.Finite S P] (f : P →ₗ[S] M),
      Function.Surjective f → f.ker ≤ I • (⊤ : Submodule S P) →
      I • (⊤ : Submodule S f.ker) = ⊤) :
    Module.Finite S M ∧ Module.Projective S M := by
  let J := I • (⊤ : Submodule S M)
  obtain ⟨n, P, g, hfin, hproj, hg, hker⟩ := exists_projective_presentation I (M ⧸ J)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property J.mkQ g J.mkQ_surjective
  have := IsAdicComplete.of_finite_projective I P
  have hP : IsDerivedComplete I P := .of_isAdicComplete
  have hs := surjective_of_surjective_mod hI hP hM f (hf.symm ▸ hg)
  have hle : f.ker ≤ I • (⊤ : Submodule S P) := by
    intro x hx
    apply hker
    rw [LinearMap.mem_ker, ← hf, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hzero := (hP.ker hM f).subsingleton_of_smul_top_eq_top hI (hk f hs hle)
  have hinj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hzero)
  exact ⟨Module.Finite.of_surjective f hs,
    Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hinj, hs⟩)⟩

/-- For a principal ideal, injectivity of multiplication by the generator on
the complete module suffices to lift finite projectivity. -/
theorem finite_projective_of_isAdicComplete_of_isSMulRegular {r : S}
    [IsAdicComplete (Ideal.span {r}) S] [IsAdicComplete (Ideal.span {r}) M]
    (hr : IsSMulRegular M r)
    [Module.Finite (S ⧸ Ideal.span {r}) (M ⧸ (Ideal.span {r} • ⊤ : Submodule S M))]
    [Module.Projective (S ⧸ Ideal.span {r}) (M ⧸ (Ideal.span {r} • ⊤ : Submodule S M))] :
    Module.Finite S M ∧ Module.Projective S M := by
  refine finite_projective_of_smul_ker (I := Ideal.span {r}) (Submodule.fg_span_singleton r)
    .of_isAdicComplete fun f _ hk => top_unique fun x _ => ?_
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton_smul_top_iff.mp (hk x.property)
  have hfy : f y = 0 := by
    apply hr
    simp only [← map_smul, hy, LinearMap.mem_ker.mp x.property, smul_zero]
  exact Submodule.mem_span_singleton_smul_top_iff.mpr
    ⟨⟨y, LinearMap.mem_ker.mpr hfy⟩, Subtype.ext hy⟩

end Lifting

section Tor

variable {S : Type u} [CommRing S] {I : Ideal S} {M : Type u} [AddCommGroup M] [Module S M]

/-- Paper: Complete, proof of Lemma I.3.5.6.2, p. 111. Over a complete ring, a derived
complete module with finite projective special fibre is finite projective if
`Tor₁(M, S/I)` vanishes. -/
theorem finite_projective_of_isDerivedComplete_of_isZero_Tor_one [IsAdicComplete I S]
    (hI : I.FG) (hM : IsDerivedComplete I M)
    (ht : IsZero (((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S M)).obj
      (ModuleCat.of S (S ⧸ I))))
    [Module.Finite (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))]
    [Module.Projective (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))] :
    Module.Finite S M ∧ Module.Projective S M :=
  finite_projective_of_smul_ker hI hM fun f hs hk => smul_ker_of_isZero_Tor_one ht f hs hk

/-- Paper: Complete, proof of Lemma I.3.5.6.2, p. 111. A derived complete and
completely flat module with finite projective special fibre over a complete
base is finite projective. Since the special fibre is already projective,
only vanishing of positive Tor remains to express complete flatness. -/
theorem finite_projective_of_isCompletelyFlatModule [IsAdicComplete I S]
    (hI : I.FG) (hM : IsDerivedComplete I M)
    (hflat : ∀ n ≥ 1, IsZero (((Tor (ModuleCat.{u} S) n).obj (ModuleCat.of S M)).obj
      (ModuleCat.of S (S ⧸ I))))
    [Module.Finite (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))]
    [Module.Projective (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))] :
    Module.Finite S M ∧ Module.Projective S M :=
  finite_projective_of_isDerivedComplete_of_isZero_Tor_one hI hM (hflat 1 le_rfl)

/-- Classical completeness of the module suffices in the first Tor criterion. -/
theorem finite_projective_of_isAdicComplete_of_isZero_Tor_one [IsAdicComplete I S]
    [IsAdicComplete I M] (hI : I.FG)
    (ht : IsZero (((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S M)).obj
      (ModuleCat.of S (S ⧸ I))))
    [Module.Finite (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))]
    [Module.Projective (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))] :
    Module.Finite S M ∧ Module.Projective S M :=
  finite_projective_of_isDerivedComplete_of_isZero_Tor_one hI .of_isAdicComplete ht

end Tor

end Masullo
