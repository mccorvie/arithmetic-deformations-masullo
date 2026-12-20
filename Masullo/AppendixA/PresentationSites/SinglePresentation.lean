module

public import Masullo.AppendixA.PresentationSites.WordComplexes
public import Masullo.AppendixA.CoordinateChange.FlagFaceMaps
import Masullo.AppendixA.PresentationSites.SinglePresentation_Imports

/-! Complete, Appendix A.

ADI v1, §5.4, pp. 59–61 (TeX lines 4058–4134): the single-presentation site, the passage from
finite precision, and the local `q`-Čech–Alexander comparison.

Definition 5.4.1 (`def:i46-tensor-ambient`), Definition 5.4.2 (`def:i46-single-site`),
Lemma 5.4.3 (`lem:i46-single-limit`) and Proposition 5.4.4 (`prop:localqalexander`).
Proposition 5.4.5 is in `Sec5g`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

universe u

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definitions 5.4.1–5.4.2: the single-presentation site -/

section Sec5fZ

private theorem sec5f_z_ofFn {α : Type*} {n m : ℕ} {f : Fin n → α} {g : Fin m → α}
    (hfg : List.ofFn f = List.ofFn g) : ∃ hnm : n = m, ∀ i, f i = g (Fin.cast hnm i) := by
  have hnm : n = m := by
    have := congrArg List.length hfg
    rwa [List.length_ofFn, List.length_ofFn] at this
  subst hnm
  exact ⟨rfl, fun i ↦ congrFun (List.ofFn_injective hfg) i⟩

private def sec5f_z_secMap {A M M' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M') (K : ℕ → Submodule A M)
    (K' : ℕ → Submodule A M') (hK : Antitone K) (hK' : Antitone K')
    (hle : ∀ n, K n ≤ (K' n).comap f) :
    Masullo.System.sections K hK →ₗ[A] Masullo.System.sections K' hK' :=
  LinearMap.codRestrict _
    ((LinearMap.pi fun n ↦ (Submodule.mapQ (K n) (K' n) f (hle n)) ∘ₗ LinearMap.proj n) ∘ₗ
      (Masullo.System.sections K hK).subtype)
    (fun x n ↦ by
      have hx := x.2 n
      show Submodule.factor _ (Submodule.mapQ (K (n + 1)) (K' (n + 1)) f (hle (n + 1))
          (x.1 (n + 1))) = Submodule.mapQ (K n) (K' n) f (hle n) (x.1 n)
      rw [← hx]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + 1))
      rw [← hy]
      rfl)

private theorem sec5f_z_sections_equiv {A M M' : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M') (K : ℕ → Submodule A M)
    (K' : ℕ → Submodule A M') (hK : Antitone K) (hK' : Antitone K')
    (he : ∀ n, (K n).map e.toLinearMap = K' n) :
    Nonempty (Masullo.System.sections K hK ≃ₗ[A] Masullo.System.sections K' hK') := by
  have hle : ∀ n, K n ≤ (K' n).comap e.toLinearMap :=
    fun n ↦ Submodule.map_le_iff_le_comap.mp (he n).le
  have hle' : ∀ n, K' n ≤ (K n).comap e.symm.toLinearMap := by
    intro n y hy
    rw [← he n] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    show e.symm (e x) ∈ K n
    rw [e.symm_apply_apply]
    exact hx
  refine ⟨LinearEquiv.ofLinearMap (sec5f_z_secMap e.toLinearMap K K' hK hK' hle)
    (sec5f_z_secMap e.symm.toLinearMap K' K hK' hK hle') ?_ ?_⟩
  · refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    show Submodule.mapQ _ _ e.toLinearMap (hle n)
      (Submodule.mapQ _ _ e.symm.toLinearMap (hle' n) (x.1 n)) = x.1 n
    rw [← hy]
    show Submodule.Quotient.mk (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  · refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    show Submodule.mapQ _ _ e.symm.toLinearMap (hle' n)
      (Submodule.mapQ _ _ e.toLinearMap (hle n) (x.1 n)) = x.1 n
    rw [← hy]
    show Submodule.Quotient.mk (e.symm (e y)) = _
    rw [e.symm_apply_apply]

private theorem sec5f_z_single_bij {A : Fin 1 → Type} [∀ i, CommRing (A i)]
    [∀ i, Algebra S (A i)] :
    Function.Bijective (PiTensorProduct.singleAlgHom (R := S) (A := A) 0) := by
  constructor
  · let m : MultilinearMap (RingHom.id S) A (A 0) :=
      { toFun := fun f ↦ f 0
        map_update_add' := by
          intro _ f i x y
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simp only [Function.update_self]
        map_update_smul' := by
          intro _ f i c x
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simp only [Function.update_self, RingHom.id_apply] }
    refine Function.LeftInverse.injective (g := PiTensorProduct.lift m) fun a ↦ ?_
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.lift.tprod]
    exact Pi.mulSingle_eq_same 0 a
  · intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      refine ⟨r • f 0, ?_⟩
      rw [map_smul, PiTensorProduct.singleAlgHom_apply]
      congr 2
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show Pi.mulSingle (0 : Fin 1) (f 0) 0 = f 0
      exact Pi.mulSingle_eq_same _ _
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

variable {R : Type} [CommRing R] [Algebra S R]

local notation "w0" => (⟨0, fun _ ↦ ()⟩ : Word Unit)

private theorem sec5f_z_pairs_empty : IsEmpty (Pairs 0) :=
  ⟨fun p ↦ absurd p.2 (by
    have h1 := p.1.1.2
    have h2 := p.1.2.2
    rw [Fin.lt_def]
    omega)⟩

private theorem sec5f_z_factor_bij (D : FlagData R Unit) :
    Function.Bijective (D.factorIncl w0 0) := by
  have := sec5f_z_pairs_empty
  have hC : Function.Bijective
      (IsScalarTower.toAlgHom S (⨂[S] b, (D.fam ((w0).letter b)).A)
        (MvPolynomial (Pairs (w0).len) (⨂[S] b, (D.fam ((w0).letter b)).A))) := by
    constructor
    · exact MvPolynomial.C_injective _ _
    · intro x
      obtain ⟨b, rfl⟩ := MvPolynomial.C_surjective (Pairs 0) x
      exact ⟨b, rfl⟩
  exact hC.comp sec5f_z_single_bij

private theorem sec5f_z_iso (D : FlagData R Unit) :
    Nonempty (D.fam () ≅ D.wordObj w0) := by
  classical
  obtain ⟨hlist, hε, -, hlam, -⟩ := D.wordPres_spec w0
  have hbij := sec5f_z_factor_bij D
  have hwl : D.wordList w0 =
      List.ofFn fun e ↦ D.factorIncl w0 0 ((D.fam ()).U.equation e) := by
    simp [FlagData.wordList, List.finRange_succ]
  obtain ⟨hn, heq⟩ := sec5f_z_ofFn (hlist.trans hwl)
  have hρ : IsAdmissible (D.fam ()).U (D.wordPres w0) (D.factorIncl w0 0) :=
    isAdmissible_of_disjoint (fun n x ↦ (hlam 0 n x).symm) (AlgHom.ext fun x ↦ hε 0 x)
      (fun i ↦ {Fin.cast hn.symm i})
      (fun i j hij ↦ Finset.disjoint_singleton.mpr fun he ↦ hij (Fin.cast_injective _ he))
      (fun i ↦ by rw [Finset.sum_singleton, heq]; rfl)
  let e := AlgEquiv.ofBijective (D.factorIncl w0 0) hbij
  have hσρ : ∀ x, e.symm (D.factorIncl w0 0 x) = x := e.symm_apply_apply
  have hρσ : ∀ y, D.factorIncl w0 0 (e.symm y) = y := e.apply_symm_apply
  have hσ : IsAdmissible (D.wordPres w0) (D.fam ()).U e.symm.toAlgHom :=
    isAdmissible_of_disjoint
      (fun n y ↦ by
        obtain ⟨x, rfl⟩ := hbij.2 y
        show e.symm _ = (D.fam ()).U.lambda.lambda n (e.symm _)
        rw [hσρ, hlam 0 n x, hσρ])
      (AlgHom.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hbij.2 y
        show (D.fam ()).U.ε (e.symm _) = _
        rw [hσρ, hε 0 x])
      (fun i ↦ {Fin.cast hn i})
      (fun i j hij ↦ Finset.disjoint_singleton.mpr fun he ↦ hij (Fin.cast_injective _ he))
      (fun i ↦ by
        show e.symm _ = _
        rw [Finset.sum_singleton, heq i, hσρ])
  exact ⟨{ hom := ⟨D.factorIncl w0 0, hρ⟩
           inv := ⟨e.symm.toAlgHom, hσ⟩
           hom_inv_id := Subtype.ext (AlgHom.ext hσρ)
           inv_hom_id := Subtype.ext (AlgHom.ext hρσ) }⟩

end Sec5fZ

section Single

variable {R : Type} [CommRing R] [Algebra S R] {dg : ℕ} (g : Chart S R dg)

/-- Paper: Complete Definition A.5.4.1, p. 534. An augmented toric polynomial presentation for the chart `g`,
as an object of `𝒯_R`. -/
@[expose] def framedObj (f : FramedPresentation g) : MarkedObj R :=
  ⟨CommAlgCat.of S P[f.vars], f.data.toSite f.regular⟩

/-- Paper: Complete Definition A.5.4.1, p. 534, `def:i46-tensor-ambient`. The data for the tensor powers of
a presentation with étale coordinates: the presentation `f : P ↠ R` for `g` with regular kernel
list, an auxiliary étale coordinate map `C = S[c₁, …, c_d] → R` (possibly `g`), lifts `a_k ∈ P` of
its parameters (the same at every position), and `s ∈ P ⊗_S P` above the diagonal idempotent of
`R ⊗_C R`. -/
structure SingleData where
  /-- The presentation `f : P ↠ R` with étale coordinates `g`. -/
  f : FramedPresentation g
  /-- The number of auxiliary parameters. -/
  dim : ℕ
  /-- The auxiliary étale coordinate map `C → R`. -/
  aux : Chart S R dim
  /-- The lifts `a_k ∈ P`. -/
  lift : Fin dim → P[f.vars]
  /-- They lift the parameters. -/
  lift_spec : ∀ k, f.data.ε (lift k) = aux.map (MvPolynomial.X k)
  /-- The selector `s ∈ P ⊗_S P`. -/
  sel : P[f.vars] ⊗[S] P[f.vars]
  /-- It lies above the diagonal idempotent. -/
  sel_spec : IsPairSelector (f.data.toSite f.regular) (f.data.toSite f.regular) lift lift sel

variable {g}

/-- Paper: Complete Definition A.5.4.1, p. 534. The one-letter family determined by the single presentation. -/
@[expose] def SingleData.toFlag (T : SingleData g) : FlagData R Unit where
  fam _ := framedObj g T.f
  dim := T.dim
  aux := T.aux
  lift _ := T.lift
  lift_spec _ := T.lift_spec
  sel _ _ := T.sel
  sel_spec _ _ := T.sel_spec

/-- Paper: Complete Definition A.5.4.1, p. 534, `eq:i46-tensor-ambient` (display (A.5.4.1), p. 60). The diagram `[n] ↦ (A_n ↠ R, I_n)`
on `Δ_inj` with `A_n = P^{⊗_S(n+1)}[U_{ij}]` and the regular list of factor lists, consecutive
differences `a_k^{(i+1)} − a_k^{(i)}` and `U_{ij}s_{ij} − 1`; increasing maps act by the factor
inclusions. This is the functor `j : Δ_inj → 𝒯_R` of §5.5.1. -/
@[expose] def tensorDiagram (T : SingleData g) : DeltaInj ⥤ MarkedObj R :=
  T.toFlag.wordDiagram

/-- Paper: Complete Definition A.5.4.2, p. 535, `def:i46-single-site`. The site `𝒫_f = Δ_injᵒᵖ` with the
indiscrete Grothendieck topology (only maximal sieves cover); all presheaves are sheaves. -/
@[expose] def singleTopology : GrothendieckTopology DeltaInjᵒᵖ := ⊥

/-- Paper: Complete Definition A.5.4.2, p. 535 ("on this site all presheaves are sheaves"). -/
theorem singleTopology_isSheaf (F : DeltaInjᵒᵖᵒᵖ ⥤ ModuleCat.{0} S) :
    Presheaf.IsSheaf singleTopology F :=
  Presheaf.isSheaf_bot F

/-- Paper: Complete Definition A.5.4.2, p. 535, `eq:i46-single-coefficients`. The coefficient sheaf
`𝒟_{m,N}([n]) = D_n/(hᵐ D_n + [N]_q! J_{q,n}^{⟨N⟩})`, a covariant diagram on `Δ_inj`. -/
@[expose] def singleCoeff (T : SingleData g) (m N : ℕ) : DeltaInj ⥤ ModuleCat.{0} S :=
  tensorDiagram T ⋙ structureFunctor R m N

/-- Paper: Complete Definition A.5.4.2, p. 535. The completed coefficient sheaf `𝒟 = lim_{m,N} 𝒟_{m,N}`. -/
@[expose] def singleCoeffHat (T : SingleData g) : DeltaInj ⥤ ModuleCat.{0} S :=
  tensorDiagram T ⋙ completedStructure R

/-- Paper: Complete Definition A.5.4.2, p. 535. At `[0]` the coefficient is the completed coefficient module of
`f` itself (the list of `A_0 = P[U_∅] = P` is the list of `f`). -/
theorem singleCoeffHat_zero (T : SingleData g) :
    Nonempty ((singleCoeffHat T).obj (DeltaInj.mk 0) ≅
      ModuleCat.of S (Presentation.completedModule T.f.data)) := by
  obtain ⟨i⟩ := sec5f_z_iso T.toFlag
  obtain ⟨e, -⟩ := completedStructure_obj R (framedObj g T.f)
  have hl : Nonempty (Presentation.completedModule T.f.data ≃ₗ[P[T.f.vars]]
      (T.f.data.toSite T.f.regular).completedModule) :=
    sec5f_z_sections_equiv (LinearEquiv.ofEq _ _ (T.f.data.toSite_mixedSpan T.f.regular).symm)
      _ _ _ _ (fun n ↦ T.f.data.toSite_level T.f.regular (n + 1) (n + 1))
  obtain ⟨l⟩ := hl
  exact ⟨((completedStructure R).mapIso i).symm ≪≫ e ≪≫
    (l.symm.restrictScalars S).toModuleIso⟩

/-- Paper: Complete Definition A.5.4.2, p. 535 (with Definition 5.3.3 and `scalarComparisons`). The completed
coefficient sheaf `𝒟` as a diagram of `Ŝ`-modules. -/
@[expose] def singleCoeffSh (T : SingleData g) : DeltaInj ⥤ ModuleCat.{0} Sh :=
  tensorDiagram T ⋙ completedStructureSh R

section Sec5fWitness

private def sec5f_w_pres : Presentation P[1] P[1] where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private theorem sec5f_w_isEmptyArity : IsEmpty (Fin sec5f_w_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private theorem sec5f_w_isEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

private def sec5f_w_frame : FramedPresentation (Graph.identityChart 1) where
  toPolynomialPresentation := ⟨1, sec5f_w_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ sec5f_w_isEmptyArity sec5f_w_isEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    have := sec5f_w_isEmptyArity
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private theorem sec5f_w_diag (J : Ideal (P[1] ⊗[S] P[1]))
    (hJ : (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) -
      (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) ∈ J)
    (y : P[1]) :
    (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) y -
      (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) y ∈ J := by
  induction y using MvPolynomial.induction_on with
  | C s =>
    have h1 : (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.C s) =
        (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.C s) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    rw [h1, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [map_mul, map_mul]
    have he : (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) p *
          (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) -
        (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) p *
          (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) =
        (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) *
          ((Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) p -
            (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) p) -
        (Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) p *
          ((Algebra.TensorProduct.includeRight : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0) -
            (Algebra.TensorProduct.includeLeft : P[1] →ₐ[S] P[1] ⊗[S] P[1]) (MvPolynomial.X 0)) := by
      ring
    rw [he]
    exact J.sub_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hJ)

private theorem sec5f_w_sel (U : SitePresentation P[1] P[1]) (hU : U.ε = AlgHom.id S P[1]) :
    IsPairSelector U U (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : P[1]))
      (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : P[1])) (1 : P[1] ⊗[S] P[1]) := by
  refine ⟨map_one _, ?_, ?_⟩
  · rw [mul_one, sub_self]
    exact Ideal.zero_mem _
  · intro x y hxy
    rw [hU] at hxy
    have hxy' : x = y := hxy
    subst hxy'
    rw [one_mul]
    refine sec5f_w_diag _ ?_ x
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)

private def sec5f_w_single : SingleData (Graph.identityChart 1) where
  f := sec5f_w_frame
  dim := 1
  aux := Graph.identityChart 1
  lift := fun _ ↦ (MvPolynomial.X 0 : P[1])
  lift_spec := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [Graph.identityChart_map]
    rfl
  sel := (1 : P[1] ⊗[S] P[1])
  sel_spec := sec5f_w_sel _ rfl

/-- The evaluation `q ↦ 1`, `X ↦ 0` on the line. -/
private def sec5f_w_ev : P[1] →+* ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0)

private theorem sec5f_w_ev_h : sec5f_w_ev (algebraMap S P[1] h) = 0 := by
  rw [sec5f_w_ev, MvPolynomial.algebraMap_eq]
  change MvPolynomial.eval₂ (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0) (MvPolynomial.C h) = 0
  rw [MvPolynomial.eval₂_C]
  change h.eval 1 = 0
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem sec5f_w_length :
    (sec5f_w_single.toFlag.wordList ⟨1, fun _ ↦ ()⟩).length = 2 := by
  rw [FlagData.wordList, List.length_append, List.length_append, List.length_flatMap,
    List.length_flatMap, List.length_flatMap]
  simp only [List.length_ofFn]
  have h0 : ∀ b : Fin 2, ((sec5f_w_single.toFlag.fam
      ((⟨1, fun _ ↦ ()⟩ : Word Unit).letter b)).U.arity) = 0 := fun _ ↦ rfl
  have h1 : sec5f_w_single.toFlag.dim = 1 := rfl
  simp only [h0, h1]
  decide

end Sec5fWitness

section Sec5fCone

/-- The canonical map `D_v → 𝒪_q(A, v)` exists and is unique: the evaluation at `X` of the limit
cone of the tower of structure sheaves is a limit cone of `S`-modules. -/
private theorem sec5f_toCompleted_existsUnique {R : Type} [CommRing R] [Algebra S R]
    (X : MarkedObj R) :
    ∃! φ : X.U.mixedSpan →ₗ[S] (completedStructure R).obj X, ∀ n y,
      ((limit.π (structureTower R) (Opposite.op n)).app X).hom (φ y) =
        structureMk X.U (n + 1) (n + 1) y := by
  let E := (evaluation (MarkedObj R) (ModuleCat.{0} S)).obj X
  have hl : IsLimit (E.mapCone (limit.cone (structureTower R))) :=
    isLimitOfPreserves E (limit.isLimit _)
  let s : Cone (structureTower R ⋙ E) :=
    { pt := ModuleCat.of S X.U.mixedSpan
      π := NatTrans.ofOpSequence
        (fun n ↦ ModuleCat.ofHom ((structureMk X.U (n + 1) (n + 1)).restrictScalars S))
        (fun n ↦ by
          have h1 : (structureTower R).map (homOfLE (n.le_add_right 1)).op = structureStep R n :=
            Functor.ofOpSequence_map_homOfLE_succ _ n
          rw [Functor.comp_map, h1]
          rfl) }
  refine ⟨(hl.lift s).hom, fun n y ↦ ?_, fun φ hφ ↦ ?_⟩
  · exact congrArg (fun f ↦ f.hom y) (hl.fac s (Opposite.op n))
  · have hu : ModuleCat.ofHom φ = hl.lift s := by
      refine hl.uniq s (ModuleCat.ofHom φ) fun j ↦ ?_
      obtain ⟨n⟩ := j
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun y ↦ hφ n y
    exact congrArg ModuleCat.Hom.hom hu

end Sec5fCone

section Sec5fNontrivial

/-- Specializing `q` to one sends a `q`-integer to the usual integer. -/
private theorem sec5f_n_qInt {K : Type} [CommRing K] (f : S →+* K) (hf : f h = 0) (m : ℕ) :
    f (qInt m) = (m : K) := by
  have hx : f Polynomial.X = 1 := by
    rw [h, map_sub, map_one] at hf
    exact sub_eq_zero.mp hf
  rw [Masullo.ADII.qInt_eq_sum, map_sum]
  simp only [map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- A character of `R` killing `h` extends to the scalar localization of the ambient. -/
private theorem sec5f_n_rho {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    ∃ ρ : Localization (scalarDenoms A) →+* ℚ,
      ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b) := by
  let ev : A →+* ℚ := χ.comp U.ε.toRingHom
  have hS : ∀ s : S, ev (algebraMap S A s) = (χ.comp (algebraMap S R)) s := fun s ↦
    congrArg χ (U.ε.commutes s)
  have hle : scalarDenoms A ≤ (IsUnit.submonoid ℚ).comap ev := by
    rw [scalarDenoms, Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    change IsUnit (ev (algebraMap S A (qInt (n + 1))))
    rw [hS, sec5f_n_qInt (χ.comp (algebraMap S R)) hχ, isUnit_iff_ne_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have hunit : ∀ y : scalarDenoms A, IsUnit (ev y) := fun y ↦ hle y.2
  exact ⟨IsLocalization.lift hunit, fun b ↦ IsLocalization.lift_eq hunit b⟩

/-- Such an extension kills the positive corrected powers of kernel elements. -/
private theorem sec5f_n_power {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0)
    (ρ : Localization (scalarDenoms A) →+* ℚ)
    (hρ : ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b)) (v : A) (hv : U.ε v = 0)
    (n : ℕ) (hn : 0 < n) : ρ (U.power n v) = 0 := by
  have hrec := congrArg ρ ((U.power_spec v).2 n hn)
  rw [map_mul, hρ, U.ε.commutes, map_sum] at hrec
  have hq : χ (algebraMap S R (qInt n)) = (n : ℚ) :=
    sec5f_n_qInt (χ.comp (algebraMap S R)) hχ n
  rw [hq] at hrec
  have hz : ∀ j ∈ Finset.Icc 1 n,
      ρ (algebraMap A (Localization (scalarDenoms A))
        ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j v) * U.power (n - j) v) = 0 := by
    intro j hj
    rw [map_mul, hρ, map_mul, map_mul, map_pow, map_pow, U.ε.commutes, hχ]
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
    · rw [U.lambda.lambda_one, hv, map_zero, mul_zero, zero_mul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hj2), zero_mul, zero_mul]
  rw [Finset.sum_eq_zero hz] at hrec
  rcases mul_eq_zero.mp hrec with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.mpr hn.ne')
  · exact h0

/-- The class of `1` at precision `(1, 1)` is nonzero when `R` has a character to `ℚ` killing
`h`. -/
private theorem sec5f_n_one_ne_zero {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    structureMk U 1 1 (U.generator fun _ ↦ 0) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := sec5f_n_rho U χ hχ
  have hpow := sec5f_n_power U χ hχ ρ hρ
  have hsm : ∀ (c : A) (y : U.mixedSpan),
      ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) =
        χ (U.ε c) * ρ (y : Localization (scalarDenoms A)) := by
    intro c y
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hρ]
  let K : Submodule A U.mixedSpan :=
    { carrier := {y | ρ (y : Localization (scalarDenoms A)) = 0}
      add_mem' := fun {y z} hy hz ↦ by
        change ρ ((y + z : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [Submodule.coe_add, map_add, hy, hz, add_zero]
      zero_mem' := map_zero ρ
      smul_mem' := fun c y hy ↦ by
        change ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [hsm, hy, mul_zero] }
  have htail : U.tail 1 ≤ K := by
    rw [SitePresentation.tail, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    change ρ (U.mixed ν) = 0
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      have h1 : 1 ≤ ∑ i, ν i := hν
      rw [Finset.sum_eq_zero fun i _ ↦ hz i] at h1
      exact Nat.not_succ_le_zero 0 h1
    rw [SitePresentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact hpow _ (RingHom.mem_ker.mp hmem) _ (Nat.pos_of_ne_zero hi)
  have hlevel : U.level 1 1 ≤ K := by
    rw [SitePresentation.level]
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      change ρ ((algebraMap S A h ^ 1 • w : U.mixedSpan) : Localization (scalarDenoms A)) = 0
      rw [hsm, pow_one, U.ε.commutes, hχ, zero_mul]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact K.smul_mem _ (htail hw)
  intro h0
  have hmem : U.generator (fun _ ↦ 0) ∈ U.level 1 1 :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  have h1 : ρ (U.mixed fun _ ↦ 0) = 0 := hlevel hmem
  rw [SitePresentation.mixed, map_prod,
    Finset.prod_congr rfl fun i _ ↦ congrArg ρ (U.power_spec (U.equation i)).1] at h1
  simp only [map_one, Finset.prod_const_one] at h1
  exact one_ne_zero h1

/-- The completed structure sheaf has a nonzero value at every object when `R` has a character to
`ℚ` killing `h`. -/
private theorem sec5f_n_completed_nontrivial {R : Type} [CommRing R] [Algebra S R] (X : MarkedObj R)
    (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) : Nontrivial ((completedStructure R).obj X) := by
  obtain ⟨φ, hφ, -⟩ := sec5f_toCompleted_existsUnique X
  refine ⟨φ (X.U.generator fun _ ↦ 0), 0, fun h0 ↦ sec5f_n_one_ne_zero X.U χ hχ ?_⟩
  rw [← hφ 0, h0]
  exact map_zero ((limit.π (structureTower R) (Opposite.op 0)).app X).hom

end Sec5fNontrivial

/-- Paper: Complete Definitions A.5.4.1–A.5.4.2, pp. 534, 535, with Example 5.5.1, p. 63. Joint non-vacuity with all
hypotheses of `twoPositions`: for the identity chart of the line `R = S[t]` there are
single-presentation data with empty list, one auxiliary parameter, selector `s = 1`, and lift mapping
to `t` (so the auxiliary chart is the identity, `C = g`); the tensor ambient at `[1]` has list
`(t^{(1)} − t^{(0)}, U₀₁ s − 1)` of length two, and the completed coefficient sheaf is nonzero at
`[1]`. -/
theorem repeatedWitness :
    ∃ T : SingleData (Graph.identityChart 1), T.f.data.arity = 0 ∧ T.dim = 1 ∧ T.sel = 1 ∧
      (∀ k, T.f.data.ε (T.lift k) = MvPolynomial.X 0) ∧
      (T.toFlag.wordList ⟨1, fun _ ↦ ()⟩).length = 2 ∧
      Nontrivial ((singleCoeffHat T).obj (DeltaInj.mk 1)) := by
  refine ⟨sec5f_w_single, rfl, rfl, rfl, fun _ ↦ rfl, sec5f_w_length, ?_⟩
  refine sec5f_n_completed_nontrivial ((tensorDiagram sec5f_w_single).obj (DeltaInj.mk 1))
    ((Int.castRingHom ℚ).comp sec5f_w_ev) ?_
  rw [RingHom.comp_apply, sec5f_w_ev_h, map_zero]

end Single

/-! ### Lemma 5.4.3: passage from finite precision to derived sections -/

section CountableTower

universe v

open Opposite CountableMilnorTower
open Masullo.ADII.Higher.IAlgebra

-- The Milnor fibers of the eventually constant prefixes give a resolution of the
-- whole diagram. Their augmentations are quasi-isomorphisms because each prefix
-- has a split difference map and limit equal to its last term.
private def sw340_r29_prefix (n : ℕᵒᵖ) : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj k := op (min n.unop k.unop)
  map f := (homOfLE (min_le_min_left _ (leOfHom f.unop))).op

private def sw340_r29_prefixMap {n m : ℕᵒᵖ} (f : n ⟶ m) :
    sw340_r29_prefix n ⟶ sw340_r29_prefix m where
  app k := (homOfLE (min_le_min_right _ (leOfHom f.unop))).op

private def sw340_r29_prefixFrom (n : ℕᵒᵖ) : (Functor.const ℕᵒᵖ).obj n ⟶
    sw340_r29_prefix n where
  app k := (homOfLE (min_le_left n.unop k.unop)).op

private def sw340_r29_prefixTo (n : ℕᵒᵖ) : 𝟭 ℕᵒᵖ ⟶ sw340_r29_prefix n where
  app k := (homOfLE (min_le_right n.unop k.unop)).op

variable {A : Type} [CommRing A]

private def sw340_r29_resolve : (Tower.{0, v} (A := A)) ⥤ (ℕᵒᵖ ⥤ (Tower.{0, v} (A := A))) where
  obj F :=
    { obj := fun n ↦ sw340_r29_prefix n ⋙ F
      map := fun f ↦ Functor.whiskerRight (sw340_r29_prefixMap f) F
      map_id := fun n ↦ NatTrans.ext (funext fun k ↦ by
        exact (congrArg F.map (Subsingleton.elim _ (𝟙 _))).trans (F.map_id _))
      map_comp := fun f g ↦ NatTrans.ext (funext fun k ↦ by
        exact (congrArg F.map (Subsingleton.elim _ (_ ≫ _))).trans (F.map_comp _ _)) }
  map φ :=
    { app := fun n ↦ Functor.whiskerLeft (sw340_r29_prefix n) φ
      naturality := fun _ _ f ↦ NatTrans.ext (funext fun k ↦
        φ.naturality ((sw340_r29_prefixMap f).app k)) }
  map_id _ := rfl
  map_comp _ _ := rfl

private def sw340_r29_constCone (B : CochainComplex (ModuleCat.{v} A) ℤ) :
    Cone ((Functor.const ℕᵒᵖ).obj B) :=
  ⟨B, 𝟙 _⟩

private def sw340_r29_comparison :
    𝟭 (CochainComplex (ModuleCat.{v} A) ℤ) ⟶ Functor.const ℕᵒᵖ ⋙
      countableMilnorFunctor.{0, v} (A := A) :=
  augmentationNatTrans _ _ (fun _ ↦ 𝟙 _) (fun _ _ ↦ Category.comp_id _)

private def sw340_r29_restrict :
    countableMilnorFunctor.{0, v} (A := A) ⋙ Functor.const ℕᵒᵖ ⟶
      sw340_r29_resolve ⋙ (Functor.whiskeringRight _ _ _).obj
        (countableMilnorFunctor.{0, v} (A := A)) where
  app F :=
    { app := fun n ↦ (countableMilnorFunctor.{0, v} (A := A)).map (Functor.whiskerRight (sw340_r29_prefixTo n) F)
      naturality := fun n m f ↦ by
        let M := countableMilnorFunctor.{0, v} (A := A)
        change 𝟙 _ ≫ M.map (Functor.whiskerRight (sw340_r29_prefixTo m) F) =
          M.map (Functor.whiskerRight (sw340_r29_prefixTo n) F) ≫
            M.map (Functor.whiskerRight (sw340_r29_prefixMap f) F)
        rw [Category.id_comp, ← M.map_comp]
        apply congrArg M.map
        apply NatTrans.ext
        funext k
        exact (congrArg F.map (Subsingleton.elim _ _)).trans
          (F.map_comp ((sw340_r29_prefixTo n).app k) ((sw340_r29_prefixMap f).app k)) }
  naturality F G φ := NatTrans.ext (funext fun n ↦ by
    let M := countableMilnorFunctor.{0, v} (A := A)
    change M.map φ ≫ M.map (Functor.whiskerRight (sw340_r29_prefixTo n) G) =
      M.map (Functor.whiskerRight (sw340_r29_prefixTo n) F) ≫
        M.map (Functor.whiskerLeft (sw340_r29_prefix n) φ)
    rw [← M.map_comp, ← M.map_comp]
    apply congrArg M.map
    exact NatTrans.ext (funext fun k ↦ (φ.naturality ((sw340_r29_prefixTo n).app k)).symm))

private def sw340_r29_prefixCone (F : Tower.{0, v} (A := A)) (n : ℕᵒᵖ) :
    Cone (sw340_r29_prefix n ⋙ F) :=
  { pt := F.obj n
    π :=
      { app := fun k ↦ F.map ((sw340_r29_prefixFrom n).app k)
        naturality := fun _ _ _ ↦ (Category.id_comp _).trans
          ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)) } }

private def sw340_r29_prefixLimit (F : Tower.{0, v} (A := A)) (n : ℕᵒᵖ) :
    IsLimit (sw340_r29_prefixCone F n) := by
  let e : (sw340_r29_prefix n).obj n = n := congrArg op (min_self n.unop)
  refine
    { lift := fun s ↦ s.π.app n ≫ F.map (eqToHom e)
      fac := ?_
      uniq := ?_ }
  · intro s k
    let j := op (max n.unop k.unop)
    let f : j ⟶ n := (homOfLE (le_max_left _ _)).op
    let g : j ⟶ k := (homOfLE (le_max_right _ _)).op
    calc
      (s.π.app n ≫ F.map (eqToHom e)) ≫ (sw340_r29_prefixCone F n).π.app k =
          s.π.app j ≫ F.map
            ((sw340_r29_prefix n).map f ≫ eqToHom e ≫ (sw340_r29_prefixFrom n).app k) := by
        rw [← s.w f, Functor.comp_map]
        simp only [sw340_r29_prefixCone, Functor.map_comp,
          Category.assoc]
      _ = s.π.app j ≫ (sw340_r29_prefix n ⋙ F).map g :=
        congrArg (s.π.app j ≫ ·) (congrArg F.map (Subsingleton.elim _ _))
      _ = s.π.app k := s.w g
  · intro s
    change ∀ m : s.pt ⟶ F.obj n, _ → m = s.π.app n ≫ F.map (eqToHom e)
    intro m hm
    have h := congrArg (· ≫ F.map (eqToHom e)) (hm n)
    have h' : F.map ((sw340_r29_prefixFrom n).app n) ≫ F.map (eqToHom e) = 𝟙 (F.obj n) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))
    exact ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) h').trans (Category.comp_id _))).symm.trans h

private def sw340_r29_unitApp (F : Tower.{0, v} (A := A)) (n : ℕᵒᵖ) :
    F.obj n ⟶ (countableMilnorFunctor.{0, v} (A := A)).obj (sw340_r29_prefix n ⋙ F) :=
  (TowerAugmentation.ofCone (sw340_r29_prefixCone F n)).augmentationMap

private def sw340_r29_unit :
    𝟭 (Tower.{0, v} (A := A)) ⟶
      sw340_r29_resolve ⋙ (Functor.whiskeringRight _ _ _).obj
        (countableMilnorFunctor.{0, v} (A := A)) where
  app F :=
    { app := sw340_r29_unitApp F
      naturality := fun n m f ↦
        TowerAugmentation.augmentationMap_naturality
          (TowerAugmentation.ofCone (sw340_r29_prefixCone F n))
          (TowerAugmentation.ofCone (sw340_r29_prefixCone F m)) (F.map f)
          (Functor.whiskerRight (sw340_r29_prefixMap f) F) (fun _ ↦
            (F.map_comp _ _).symm.trans ((congrArg F.map (Subsingleton.elim _ _)).trans
              (F.map_comp _ _))) }
  naturality F G φ := NatTrans.ext (funext fun n ↦
    TowerAugmentation.augmentationMap_naturality
      (TowerAugmentation.ofCone (sw340_r29_prefixCone F n))
      (TowerAugmentation.ofCone (sw340_r29_prefixCone G n))
      (φ.app n) (Functor.whiskerLeft (sw340_r29_prefix n) φ) (fun k ↦
        (φ.naturality ((sw340_r29_prefixFrom n).app (op k))).symm))

private theorem sw340_r29_unit_quasiIso (F : Tower.{0, v} (A := A)) (n : ℕᵒᵖ) :
    QuasiIso (sw340_r29_unitApp F n) := by
  let s := sw340_r29_prefixCone F n
  have he : Epi (oneMinusShift (sw340_r29_prefix n ⋙ F)) :=
    (Stacks.InverseSystem.isSplitEpi_milnorDifference_functor _ n.unop (fun k hk ↦ by
      let f := (homOfLE (Nat.le_succ k)).op
      have h : (sw340_r29_prefix n).obj (op (k + 1)) =
          (sw340_r29_prefix n).obj (op k) := congrArg op
        ((min_eq_left (hk.trans (Nat.le_succ k))).trans (min_eq_left hk).symm)
      have : IsIso ((sw340_r29_prefix n).map f) := by
        rw [show (sw340_r29_prefix n).map f = eqToHom h from Subsingleton.elim _ _]
        infer_instance
      exact F.map_isIso _)).epi
  have hl := sw340_r29_prefixLimit F n
  have hker := isLimitKernelForkOfCone s hl
  let B := ShortComplex.mk (TowerAugmentation.ofCone s).productLift
    (oneMinusShift (sw340_r29_prefix n ⋙ F)) (TowerAugmentation.productLift_oneMinusShift _)
  have hB : B.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel B hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := he }
  have h := CochainComplex.mappingCocone.quasiIso_lift_of_shortExact hB
  unfold CochainComplex.mappingCocone.liftShortComplex at h
  unfold sw340_r29_unitApp TowerAugmentation.augmentationMap
  exact h

private theorem sw340_r29_epiTower_homotopyLimit {F : Tower.{0, v} (A := A)}
    (s : Cone F) (hs : IsLimit s)
    (he : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsHomotopyLimitCone (HomologicalComplex.quasiIso (ModuleCat.{v} A) (.up ℤ)) s.π := by
  apply Precision.criterion _ (countableMilnorFunctor.{0, v} (A := A))
    (sw340_r29_resolve ⋙ (Functor.whiskeringRight _ _ _).obj (countableMilnorFunctor.{0, v} (A := A)))
    sw340_r29_comparison sw340_r29_restrict sw340_r29_unit s.π
  · intro D E φ hφ
    exact map_quasiIso_and_milnor_triangle.1 φ (fun n ↦ hφ (op n))
  · intro D E φ hφ n
    exact map_quasiIso_and_milnor_triangle.1
      (Functor.whiskerLeft (sw340_r29_prefix n) φ) (fun k ↦ hφ _)
  · intro B
    apply NatTrans.ext
    funext n
    let D := (Functor.const ℕᵒᵖ).obj B
    let a := TowerAugmentation.ofCone (sw340_r29_constCone B)
    let b := TowerAugmentation.ofCone (sw340_r29_prefixCone D n)
    let f := Functor.whiskerRight (sw340_r29_prefixTo n) D
    have h := TowerAugmentation.augmentationMap_naturality a b (𝟙 B) f
      (fun k ↦ (Category.comp_id (𝟙 B)).trans (Category.id_comp (𝟙 B)).symm)
    exact h.symm.trans (Category.id_comp b.augmentationMap)
  · intro n
    change QuasiIso (sw340_r29_unitApp F n)
    exact sw340_r29_unit_quasiIso F n
  · let a := TowerAugmentation.ofCone (sw340_r29_constCone s.pt)
    let b := TowerAugmentation.ofCone s
    have h := TowerAugmentation.augmentationMap_naturality a b (𝟙 s.pt) s.π
      (fun k ↦ (Category.id_comp (s.π.app (op k))).trans
        (Category.id_comp (s.π.app (op k))).symm)
    change QuasiIso (a.augmentationMap ≫ (countableMilnorFunctor.{0, v} (A := A)).map s.π)
    rw [h.symm.trans (Category.id_comp b.augmentationMap)]
    exact @quasiIso_augmentationMap_ofCone _ _ _ he s hs

end CountableTower

section ExtendTower

variable {A : Type} [CommRing A]

private theorem sw340_r29_extend_preservesLimits :
    PreservesLimitsOfShape ℕᵒᵖ
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)) := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso (ModuleCat.{u} A) hi).symm
  · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
    rw [Functor.isZero_iff]
    exact fun K ↦ K.isZero_extend_X e j (fun i hi ↦ hj ⟨i, hi⟩)

private theorem sw340_r29_extend_epi {C D : CochainComplex (ModuleCat.{u} A) ℕ}
    (f : C ⟶ D) (hf : ∀ k, Epi (f.f k)) :
    Epi ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).map f) := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.epi_of_epi_f
  intro j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [e.extendFunctor_map, HomologicalComplex.extendMap_f f e hi]
    have := hf i
    infer_instance
  · exact (D.isZero_extend_X e j (fun i hi ↦ hj ⟨i, hi⟩)).epi _

end ExtendTower

section SingleLimit

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u} (G : Word I ⥤ MarkedObj R)

/-- Paper: Complete Lemma A.5.4.3, p. 535. The tower `n ↦ C^•(𝒟_{n+1,n+1})` of alternating complexes of the
coefficient sheaves along the cofinal diagonal, with the quotient maps. -/
@[expose] def altTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} S) ℕ :=
  Functor.ofOpSequence (X := fun n ↦ altComplex (G ⋙ structureFunctor R (n + 1) (n + 1)))
    (fun n ↦ altMap (Functor.whiskerLeft G (structureStep R n)))

section Sec5fSingleLimit

private theorem sec5f_l_transition_surj (X : MarkedObj R) {a b a' b' : ℕ} (ha : a ≤ a')
    (hb : b ≤ b') : Function.Surjective (transition X.U ha hb) := by
  intro y
  obtain ⟨z, rfl⟩ := structureMk_surjective X.U a b y
  exact ⟨structureMk X.U a' b' z, transition_mk X.U ha hb z⟩

private theorem sec5f_l_step_surj (n k : ℕ) : Function.Surjective
    ((altMap (Functor.whiskerLeft G (structureStep R n))).f k).hom := by
  intro y
  have hc : ∀ w : Fin (k + 1) → I, ∃ x : structureModule (G.obj ⟨k, w⟩).U (n + 2) (n + 2),
      transition (G.obj ⟨k, w⟩).U (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1)) x = y w :=
    fun w ↦ sec5f_l_transition_surj _ _ _ _
  choose x hx using hc
  exact ⟨x, funext hx⟩

private theorem sec5f_l_altMap_id (F : MarkedObj R ⥤ ModuleCat.{0} S) :
    altMap (Functor.whiskerLeft G (𝟙 F)) = 𝟙 (altComplex (G ⋙ F)) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  rfl

private theorem sec5f_l_altMap_comp {F₁ F₂ F₃ : MarkedObj R ⥤ ModuleCat.{0} S} (α : F₁ ⟶ F₂)
    (β : F₂ ⟶ F₃) : altMap (Functor.whiskerLeft G (α ≫ β)) =
      altMap (Functor.whiskerLeft G α) ≫ altMap (Functor.whiskerLeft G β) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  rfl

private def sec5f_l_Phi :
    (MarkedObj R ⥤ ModuleCat.{0} S) ⥤ CochainComplex (ModuleCat.{u} S) ℕ where
  obj F := altComplex (G ⋙ F)
  map α := altMap (Functor.whiskerLeft G α)
  map_id F := sec5f_l_altMap_id G F
  map_comp α β := sec5f_l_altMap_comp G α β

private theorem sec5f_l_tower_map {j j' : ℕᵒᵖ} (f : j ⟶ j') :
    (altTower G).map f = altMap (Functor.whiskerLeft G ((structureTower R).map f)) := by
  let τ : altTower G ⟶ structureTower R ⋙ sec5f_l_Phi G :=
    NatTrans.ofOpSequence (fun n ↦ 𝟙 _) (fun n ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (Functor.ofOpSequence_map_homOfLE_succ _ n).trans
        (congrArg (fun α ↦ altMap (Functor.whiskerLeft G α))
          (show structureStep R n = (structureTower R).map (homOfLE (Nat.le_add_right n 1)).op from
            (Functor.ofOpSequence_map_homOfLE_succ
              (X := fun n ↦ structureFunctor R (n + 1) (n + 1)) (structureStep R) n).symm)))
  have h1 := τ.naturality f
  exact (Category.comp_id _).symm.trans (h1.trans (Category.id_comp _))

private def sec5f_l_cone : Cone (altTower G) where
  pt := altComplex (G ⋙ completedStructure R)
  π :=
    { app := fun j ↦ altMap (Functor.whiskerLeft G (limit.π (structureTower R) j))
      naturality := fun j j' f ↦ by
        refine (Category.id_comp _).trans ?_
        refine Eq.trans ?_ (congrArg (fun φ ↦
          altMap (Functor.whiskerLeft G (limit.π (structureTower R) j)) ≫ φ)
            (sec5f_l_tower_map G f).symm)
        exact (congrArg (fun α ↦ altMap (Functor.whiskerLeft G α))
          (limit.w (structureTower R) f)).symm.trans (sec5f_l_altMap_comp G _ _) }

private theorem sec5f_l_pointwise (X : MarkedObj R)
    (t : ∀ j : ℕᵒᵖ, ((structureTower R).obj j).obj X)
    (ht : ∀ {j j' : ℕᵒᵖ} (f : j ⟶ j'), (((structureTower R).map f).app X).hom (t j) = t j') :
    ∃! x : (completedStructure R).obj X,
      ∀ j, ((limit.π (structureTower R) j).app X).hom x = t j :=
  (Types.isLimit_iff _).mp
    ⟨isLimitOfPreserves ((evaluation _ _).obj X ⋙ forget (ModuleCat.{0} S))
      (limit.isLimit (structureTower R))⟩ t (fun f ↦ ht f)

private theorem sec5f_l_degree (k : ℕ) :
    Nonempty (IsLimit ((HomologicalComplex.eval _ _ k).mapCone (sec5f_l_cone G))) := by
  refine ⟨isLimitOfReflects (forget (ModuleCat.{u} S)) (Classical.choice ?_)⟩
  rw [Types.isLimit_iff]
  intro s hs
  have hs' : ∀ (w : Fin (k + 1) → I) {j j' : ℕᵒᵖ} (f : j ⟶ j'),
      (((structureTower R).map f).app (G.obj ⟨k, w⟩)).hom (s j w) = s j' w := by
    intro w j j' f
    have h1 := hs f
    have h2 : ((altMap (Functor.whiskerLeft G ((structureTower R).map f))).f k).hom (s j) =
        s j' := by
      rw [← sec5f_l_tower_map]
      exact h1
    exact congrFun h2 w
  have hx := fun w ↦ sec5f_l_pointwise (G.obj ⟨k, w⟩) (fun j ↦ s j w) (hs' w)
  choose x hx huniq using hx
  refine ⟨x, fun j ↦ funext fun w ↦ hx w j, fun y hy ↦ funext fun w ↦ ?_⟩
  exact huniq w (y w) (fun j ↦ congrFun (hy j) w)

private def sec5f_l_isLimit : IsLimit (sec5f_l_cone G) :=
  HomologicalComplex.isLimitOfEval _ _ fun k ↦ Classical.choice (sec5f_l_degree G k)

end Sec5fSingleLimit

/-- Paper: Complete Lemma A.5.4.3, p. 535, `lem:i46-single-limit`, display `eq:i46-single-limit`, TeX lines
4078–4093 (stated for an arbitrary diagram of presentations on sequences; Definition 5.4.2 is the
case `G = tensorDiagram T`, `I = Unit`). The transitions of the coefficient sheaves are surjective
at each object, so the ordinary inverse limit computes the derived one: the alternating complex of
the completed coefficients is the limit of the tower of alternating complexes at finite precision
(compatibly with the projections), and this tower has surjective transitions in every degree. Hence
`RΓ(𝒫, 𝒟) ≃ R lim_{m,N} RΓ(𝒫, 𝒟_{m,N})` (the two homotopy limits are `derivedTower` and
`pointwiseTower`). -/
theorem singleLimit :
    (∀ (X : MarkedObj R) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b'),
        Function.Surjective (transition X.U ha hb)) ∧
      (∀ n k, Function.Surjective
        ((altMap (Functor.whiskerLeft G (structureStep R n))).f k).hom) ∧
      ∃ e : altComplex (G ⋙ completedStructure R) ≅ limit (altTower G),
        ∀ n, e.hom ≫ limit.π (altTower G) (Opposite.op n) =
          altMap (Functor.whiskerLeft G (limit.π (structureTower R) (Opposite.op n))) := by
  refine ⟨fun X _ _ _ _ ha hb ↦ sec5f_l_transition_surj X ha hb, sec5f_l_step_surj G,
    (sec5f_l_isLimit G).conePointUniqueUpToIso (limit.isLimit _), fun n ↦ ?_⟩
  exact IsLimit.conePointUniqueUpToIso_hom_comp (sec5f_l_isLimit G) (limit.isLimit _)
    (Opposite.op n)

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone) in
/-- Paper: Complete Lemma A.5.4.3, p. 535, `eq:i46-single-limit` ("the ordinary and derived inverse limits
agree"), and (5.5.7), p. 64. The cone from the alternating complex of the completed coefficients to
the tower of alternating complexes at the finite precisions `(n + 1, n + 1)`, given by the limit
projections, is a homotopy limit cone in the complexes of `S`-modules with the quasi-isomorphisms:
`RΓ(𝒫, 𝒟) ≃ R lim_n RΓ(𝒫, 𝒟_{n+1,n+1})`. -/
theorem derivedTower :
    let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} S)
    let C := altComplex (G ⋙ completedStructure R)
    ∃ c : (Functor.const ℕᵒᵖ).obj (E.obj C) ⟶ altTower G ⋙ E,
      (∀ n, c.app (Opposite.op n) =
        E.map (altMap (Functor.whiskerLeft G (limit.π (structureTower R) (Opposite.op n))))) ∧
      IsHomotopyLimitCone (qisU.{u} S) c := by
  dsimp only
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} S)
  have := @sw340_r29_extend_preservesLimits.{u} S _
  let s := E.mapCone (sec5f_l_cone G)
  refine ⟨s.π, fun _ ↦ rfl, sw340_r29_epiTower_homotopyLimit s
    (isLimitOfPreserves E (sec5f_l_isLimit G)) ?_⟩
  intro n
  change Epi (E.map ((altTower G).map (homOfLE (Nat.le_succ n)).op))
  rw [show (altTower G).map (homOfLE (Nat.le_succ n)).op =
      altMap (Functor.whiskerLeft G (structureStep R n)) from
    Functor.ofOpSequence_map_homOfLE_succ _ n]
  exact sw340_r29_extend_epi _ (fun k ↦
    (ModuleCat.epi_iff_surjective _).mpr (sec5f_l_step_surj G n k))

variable {G} in
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone) in
/-- Paper: Complete Lemma A.5.4.3, p. 535, proof ("the ordinary inverse limit computes the derived inverse limit
objectwise"). At each object the completed structure module, in degree zero, is the homotopy limit
of the tower of finite-precision structure modules along the limit projections (the transitions are
surjective, so `lim¹` vanishes). -/
theorem pointwiseTower (X : MarkedObj R) :
    let Z := HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℤ) 0
    let D := structureTower R ⋙ (evaluation _ _).obj X ⋙ Z
    ∃ c : (Functor.const ℕᵒᵖ).obj (Z.obj ((completedStructure R).obj X)) ⟶ D,
      (∀ n, c.app n = Z.map ((limit.π (structureTower R) n).app X)) ∧
      IsHomotopyLimitCone (qis S) c := by
  dsimp only
  let Z := HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℤ) 0
  let F := (evaluation _ _).obj X ⋙ Z
  let s := F.mapCone (limit.cone (structureTower R))
  refine ⟨s.π, fun _ ↦ rfl, sw340_r29_epiTower_homotopyLimit s
    (isLimitOfPreserves F (limit.isLimit (structureTower R))) ?_⟩
  intro n
  change Epi (Z.map (((structureTower R).map (homOfLE (Nat.le_succ n)).op).app X))
  rw [show (structureTower R).map (homOfLE (Nat.le_succ n)).op = structureStep R n from
    Functor.ofOpSequence_map_homOfLE_succ _ n]
  let f := (structureStep R n).app X
  have hf : Epi f :=
    (ModuleCat.epi_iff_surjective _).mpr
      (sec5f_l_transition_surj X (Nat.le_succ (n + 1)) (Nat.le_succ (n + 1)))
  change Epi (Z.map f)
  apply HomologicalComplex.epi_of_epi_f
  intro k
  by_cases hk : k = 0
  · subst k
    rw [HomologicalComplex.single_map_f_self]
    exact epi_comp' inferInstance (epi_comp' hf inferInstance)
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ k hk).epi _

end SingleLimit

/-! ### Proposition 5.4.4: the local `q`-Čech–Alexander comparison -/

section Reduction

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u} (D : FlagData R I)

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535 ("evaluation at `z = dz = 0`", `z_{ij} = U_{ij} − 1`). The
substitution `U_{bc} ↦ 1` from the sequence ambient `A_w` to the tensor product of its factors. -/
@[expose] def FlagData.selEval (w : Word I) :
    D.wordRing w →ₐ[S] ⨂[S] b, (D.fam (w.letter b)).A :=
  (MvPolynomial.aeval (R := ⨂[S] b, (D.fam (w.letter b)).A)
    (fun _ : Pairs w.len ↦ (1 : ⨂[S] b, (D.fam (w.letter b)).A))).restrictScalars S

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535. The augmentation of the tensor product of the factors
(the restriction of the augmentation of `A_w`; it multiplies the images of the factors). -/
@[expose] def FlagData.tensorAug (w : Word I) : (⨂[S] b, (D.fam (w.letter b)).A) →ₐ[S] R :=
  (D.wordPres w).ε.comp (show (⨂[S] b, (D.fam (w.letter b)).A) →ₐ[S] D.wordRing w from
    IsScalarTower.toAlgHom S (⨂[S] b, (D.fam (w.letter b)).A)
      (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)))

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535. The ordinary divided power envelope `B_p` of
`V_p = (A_{i₀} ⊗ ⋯ ⊗ A_{iₙ})/h ↠ R/hR` over the zero PD ideal (for a single presentation,
`V_p = P₀^{⊗(p+1)}`). -/
@[expose] def FlagData.tensorEnvelope (w : Word I) :=
  ordinaryEnvelope (Crystalline.botDPRing ((⨂[S] b, (D.fam (w.letter b)).A) ⧸
      hIdeal (⨂[S] b, (D.fam (w.letter b)).A)))
    (RingHom.id _)
    ((RingHom.ker (D.tensorAug w).toRingHom).map
      (Ideal.Quotient.mk (hIdeal (⨂[S] b, (D.fam (w.letter b)).A))))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

variable {D} in
/-- Paper: Complete Definition A.5.3.3, p. 534. The canonical map `D_v → 𝒪_q(A, v)` into the completed structure
sheaf: it is characterized by its projections, the classes in `𝒪_{q;n+1,n+1}(A, v)`. -/
theorem exists_toCompletedStructure (X : MarkedObj R) :
    ∃! φ : X.U.mixedSpan →ₗ[S] (completedStructure R).obj X, ∀ n y,
      ((limit.π (structureTower R) (Opposite.op n)).app X).hom (φ y) =
        structureMk X.U (n + 1) (n + 1) y :=
  sec5f_toCompleted_existsUnique X

/-- Paper: Complete Definition A.5.3.3, p. 534. The canonical map `D_v → 𝒪_q(A, v)`. -/
def toCompletedStructure (X : MarkedObj R) : X.U.mixedSpan →ₗ[S] (completedStructure R).obj X :=
  (exists_toCompletedStructure X).exists.choose

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535. The substitution `U_{bc} ↦ 1` sends every pair variable
to `1`. -/
theorem FlagData.selEval_pairVar (w : Word I) (p : Pairs w.len) : D.selEval w (D.pairVar w p) = 1 :=
  MvPolynomial.aeval_X _ p

section Sec5fEnvelope

private theorem sec5f_w_envelope_nontrivial {R : Type} [CommRing R] [Algebra S R] {I : Type u}
    (D : FlagData R I) (w : Word I) (χ : R →+* ℤ) (hχ : χ (algebraMap S R h) = 0) :
    Nontrivial (D.tensorEnvelope w).object := by
  let B := ⨂[S] b, (D.fam (w.letter b)).A
  let J := (RingHom.ker (D.tensorAug w).toRingHom).map (Ideal.Quotient.mk (hIdeal B))
  let ev : B →+* ℤ := χ.comp (D.tensorAug w).toRingHom
  have hk : hIdeal B ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change χ (D.tensorAug w (algebraMap S B h)) = 0
    rw [AlgHom.commutes, hχ]
  let hq : ∀ b ∈ hIdeal B, ev b = 0 := fun b hb ↦ RingHom.mem_ker.mp (hk hb)
  let q := Ideal.Quotient.lift (hIdeal B) ev hq
  have hJ : J ≤ RingHom.ker q := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    show q (Ideal.Quotient.mk (hIdeal B) b) = 0
    rw [show q (Ideal.Quotient.mk (hIdeal B) b) = ev b from Ideal.Quotient.lift_mk _ _ hq]
    change χ (D.tensorAug w b) = 0
    have hb' : D.tensorAug w b = 0 := RingHom.mem_ker.mp hb
    rw [hb', map_zero]
  obtain ⟨p, _, _, _, _, _⟩ :=
    (Crystalline.dividedPowerEnvelope_factorization _ _ _ _ (D.tensorEnvelope w)).2
  exact ((Ideal.Quotient.lift J q fun _ hb ↦ RingHom.mem_ker.mp (hJ hb)).comp p).domain_nontrivial

private theorem sec5f_w_selEval_surjective {R : Type} [CommRing R] [Algebra S R] {I : Type u}
    (D : FlagData R I) (w : Word I) : Function.Surjective (D.selEval w) := by
  intro x
  refine ⟨(MvPolynomial.C x : MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)), ?_⟩
  change MvPolynomial.aeval (R := ⨂[S] b, (D.fam (w.letter b)).A)
    (fun _ : Pairs w.len ↦ (1 : ⨂[S] b, (D.fam (w.letter b)).A)) (MvPolynomial.C x) = x
  rw [MvPolynomial.aeval_C]
  rfl

end Sec5fEnvelope

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535 (non-vacuity). For single-presentation data of the line
`R = S[t]` the ordinary divided power envelope `B_1` of `V_1 = (S[t] ⊗ S[t])/h ↠ R/hR` is nonzero, and
the selector evaluation on `A_1` is surjective. -/
theorem tensorEnvelope_witness :
    ∃ T : SingleData (Graph.identityChart 1),
      Nontrivial (T.toFlag.tensorEnvelope (DeltaInj.mk 1)).object ∧
      Function.Surjective (T.toFlag.selEval (DeltaInj.mk 1)) :=
  ⟨sec5f_w_single,
    sec5f_w_envelope_nontrivial sec5f_w_single.toFlag (DeltaInj.mk 1) sec5f_w_ev sec5f_w_ev_h,
    sec5f_w_selEval_surjective sec5f_w_single.toFlag (DeltaInj.mk 1)⟩

end Reduction

section LocalQAlexander

attribute [local instance] Masullo.ADII.ToricPresentation.affineTensorSigns

variable {R : Type} [CommRing R] [Algebra S R] {dg : ℕ} {g : Chart S R dg}

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535. The alternating coface map `Σ_{j=0}^{p+1} (−1)ʲ K(δʲ)`
from column `p` to column `p + 1` of a cosimplicial (coface) diagram of complexes on `Δ_inj`. -/
@[expose] def horizontal (K : DeltaInj ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (p : ℕ) :
    K.obj (DeltaInj.mk p) ⟶ K.obj (DeltaInj.mk (p + 1)) :=
  ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.val) • K.map (faceHom (fun _ ↦ ()) j)

open scoped Classical in
/-- Paper: Complete Proposition A.5.4.4, p. 535, last sentence before the proof ("On reduction modulo `h`, `pr`
is the classical Čech–Alexander edge comparison after the selector variables have been removed"),
TeX line 4104, with the proof, p. 61. After extension of scalars to `S/(h) = ℤ`, the edge projection
`pr` fits into a commuting square `pr̄ ≫ v_edge = v_tot ≫ pr_PD` with a quasi-isomorphism `v_tot`, a
quasi-isomorphism `pr_PD` to the classical edge complex `E`, and the edge evaluation
`v_edge : 𝒟/h → E`, a quasi-isomorphism. The terms of `E` are the completed ordinary divided power
envelopes `B_p^∧` of `V_p = P₀^{⊗(p+1)} ↠ R₀` (for the neighborhoods `N! J^{[N]}`), and `v_edge`
evaluates `z_{ij} = U_{ij} − 1` at zero: it sends the reduction of the class of `b · E_ν(v_p)` to the
class of `σ(b) ∏ᵢ γ_{νᵢ}(σ(vᵢ))`, where `σ` is the substitution `U_{ij} ↦ 1` (`FlagData.selEval`).

Deviation: the classical total complex (the completed divided power forms `Ω_{B_p,δ}` of
[M, Theorem 4.1.1]) is not available in the library, so `Tot₀`, `v_tot` and `pr_PD` are only
characterized by the square and the quasi-isomorphisms; the action of `v_tot` on forms is not
recorded.
-- TODO(later): needs the classical Čech–Alexander double complex of completed divided power forms
-- of [M, Theorem 4.1.1] to pin `Tot₀`, `v_tot` (evaluation on forms) and `pr_PD`. -/
@[expose] def reductionSquare (T : SingleData g) {Tot : CochainComplex (ModuleCat.{0} S) ℕ}
    (pr : Tot ⟶ altComplex (singleCoeffHat T)) : Prop :=
  ∃ (E : CochainComplex (ModuleCat.{0} (Sm 1)) ℕ)
    (eE : ∀ p, E.X p ≃+
      (pdSystem (T.toFlag.tensorEnvelope (DeltaInj.mk p)).object.dividedPowers).limit)
    (vEdge : (toSmC 1).obj (altComplex (singleCoeffHat T)) ⟶ E)
    (Tot₀ : CochainComplex (ModuleCat.{0} (Sm 1)) ℕ) (vTot : (toSmC 1).obj Tot ⟶ Tot₀)
    (prPD : Tot₀ ⟶ E),
    QuasiIso vEdge ∧ QuasiIso vTot ∧ QuasiIso prPD ∧
    (toSmC 1).map pr ≫ vEdge = vTot ≫ prPD ∧
    ∀ (p : ℕ) (b : ((tensorDiagram T).obj (DeltaInj.mk p)).A)
      (ν : Fin ((tensorDiagram T).obj (DeltaInj.mk p)).U.arity → ℕ),
      eE p ((vEdge.f p).hom ((1 : Sm 1) ⊗ₜ[S, algebraMap S (Sm 1)]
          (Pi.single (fun _ ↦ ()) (toCompletedStructure ((tensorDiagram T).obj (DeltaInj.mk p))
            (b • ((tensorDiagram T).obj (DeltaInj.mk p)).U.generator ν)) :
              (altComplex (singleCoeffHat T)).X p))) =
        (pdSystem (T.toFlag.tensorEnvelope (DeltaInj.mk p)).object.dividedPowers).of
          ((T.toFlag.tensorEnvelope (DeltaInj.mk p)).algebraMap.toRingHom
            (Ideal.Quotient.mk (hIdeal _) (T.toFlag.selEval (DeltaInj.mk p) b)) *
          ∏ i, (T.toFlag.tensorEnvelope (DeltaInj.mk p)).object.dividedPowers.dpow (ν i)
            ((T.toFlag.tensorEnvelope (DeltaInj.mk p)).algebraMap.toRingHom
              (Ideal.Quotient.mk (hIdeal _) (T.toFlag.selEval (DeltaInj.mk p)
                (((tensorDiagram T).obj (DeltaInj.mk p)).U.equation i)))))

/-- Paper: Complete Proposition A.5.4.4, p. 535, with its proof. The specification of the two projections out of
the alternating total complex `RΓ(𝒫_f, 𝒦) = Tot(B)` of a coface diagram `K` of complexes on `Δ_inj`
(column `p` is `K([p])`, horizontal differential the alternating cofaces, vertical sign as in
`ToricPresentation.ofColumns`): `ev₀` (projection in cosimplicial degree zero) is the given
identification `K([0]) ≅ K_f` on column zero and vanishes on the positive columns; `pr` (projection
in form degree zero) sends the degree-zero term of column `n` to the component of the alternating
complex of `𝒟` by the given identification `c₀` and vanishes in positive form degrees; both are
quasi-isomorphisms, and `pr` satisfies the reduction square modulo `h`. This pins both maps on every
summand, including their signs. -/
@[expose] def edgeSpec (T : SingleData g) (K : DeltaInj ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
    (sq : ∀ p, horizontal K p ≫ horizontal K (p + 1) = 0)
    (e₀ : K.obj (DeltaInj.mk 0) ≅ T.f.complex)
    (c₀ : ∀ n, (K.obj n).X 0 ≅ (singleCoeffHat T).obj n) : Prop :=
  let B := Masullo.ADII.ToricPresentation.ofColumns (fun n ↦ K.obj (DeltaInj.mk n)) (horizontal K) sq
  ∃ (ev : B.total (.up ℕ) ⟶ T.f.complex) (pr : B.total (.up ℕ) ⟶ altComplex (singleCoeffHat T)),
    QuasiIso ev ∧ QuasiIso pr ∧
    (∀ n, B.ιTotal (.up ℕ) 0 n n (Nat.zero_add n) ≫ ev.f n = e₀.hom.f n) ∧
    (∀ p r, 0 < p → B.ιTotal (.up ℕ) p r (p + r) rfl ≫ ev.f (p + r) = 0) ∧
    (∀ n x, pr.f n (B.ιTotal (.up ℕ) n 0 n rfl x) (fun _ ↦ ()) =
      (c₀ (DeltaInj.mk n)).hom x) ∧
    (∀ p r, 0 < r → B.ιTotal (.up ℕ) p r (p + r) rfl ≫ pr.f (p + r) = 0) ∧
    reductionSquare T pr

/-- Paper: Complete Proposition A.5.4.4, proof, p. 535. A toric polynomial presentation with regular list as an
object of `𝒯_R`. -/
@[expose] def sitePoly (P : PolynomialPresentation R) (hP : P.data.RegularEquations) : MarkedObj R :=
  ⟨CommAlgCat.of S P[P.vars], P.data.toSite hP⟩

/-- Paper: Complete Definition A.5.4.2, p. 535 ("the complex of sheaves whose value at `[n]` is the completed
envelope complex of `A_n ↠ R`. Its form symbols are the differentials of the parameters of `A_n`, and
its degree-zero term is `𝒟([n])`"), with Proposition 3.3.18 (`prop:largerfaces`). The coface diagram
`K` is the diagram of completed envelope complexes of the tensor ambients: each `A_n` is identified
(as an object of `𝒯_R`) with a toric polynomial presentation `P n` whose variables are the factor
variables `x^{(i)}_j` and the pair variables `U_{ij}`, `K([n])` is the complex of `P n` (Definition
3.3.7), the identification at `[0]` is an inclusion of `f` (`IsInclusion`, `Sec3l`), the degree-zero
identification `c₀` is compatible with the limit projections, the lists correspond, and every coface
acts by a variable renaming whose induced map of complexes is an inclusion. -/
@[expose] def tensorModel (T : SingleData g) (K : DeltaInj ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
    (e₀ : K.obj (DeltaInj.mk 0) ≅ T.f.complex)
    (c₀ : ∀ n, (K.obj n).X 0 ≅ (singleCoeffHat T).obj n) : Prop :=
  ∃ (P : DeltaInj → PolynomialPresentation R) (reg : ∀ n, (P n).data.RegularEquations)
    (a : ∀ n, sitePoly (P n) (reg n) ≅ (tensorDiagram T).obj n)
    (b : ∀ n, K.obj n ≅ (P n).complex)
    (idx : ∀ n : DeltaInj, ((Fin (Word.len (I := Unit) n + 1) × Fin T.f.vars) ⊕
      Pairs (Word.len (I := Unit) n)) ≃ Fin (P n).vars),
    (∀ n i j, MarkedObj.ring (a n).hom (MvPolynomial.X (idx n (.inl (i, j)))) =
      T.toFlag.factorIncl n i (MvPolynomial.X j)) ∧
    (∀ n ij, MarkedObj.ring (a n).hom (MvPolynomial.X (idx n (.inr ij))) =
      T.toFlag.pairVar n ij) ∧
    T.f.toPolynomialPresentation.IsInclusion (P (DeltaInj.mk 0))
      (fun j ↦ idx (DeltaInj.mk 0) (.inl (0, j))) (e₀.inv ≫ (b (DeltaInj.mk 0)).hom) ∧
    (∀ n x k, ((limit.π (structureTower R) (Opposite.op k)).app ((tensorDiagram T).obj n)).hom
        ((c₀ n).hom x) =
      (structureFunctor R (k + 1) (k + 1)).map (a n).hom
        ((P n).data.toSiteStructure (reg n) (k + 1) (k + 1)
          (((b n).hom.f 0 x (Fin.castLEOrderEmb (Nat.zero_le _))).val k))) ∧
    (∀ n, List.ofFn (T.toFlag.wordPres n).equation =
      (List.ofFn (P n).data.equation).map (MarkedObj.ring (a n).hom)) ∧
    ∀ {n n'} (i : n ⟶ n'), ∃ v : Fin (P n).vars → Fin (P n').vars,
      MarkedObj.ring ((a n).hom ≫ (tensorDiagram T).map i ≫ (a n').inv) = MvPolynomial.rename v ∧
      (P n).IsInclusion (P n') v ((b n).inv ≫ K.map i ≫ (b n').hom)

/-- Paper: Complete Proposition A.5.4.4, p. 535, `prop:localqalexander`, ADI TeX lines 4095–4134. For the polynomial
presentation `f` of `R` with étale coordinates `g` and the site `𝒫_f = Δ_injᵒᵖ`, there are
quasi-isomorphisms of complexes `L_g →(j_f) K_f ←(ev₀) RΓ(𝒫_f, 𝒦) →(pr) RΓ(𝒫_f, 𝒟)`: the coface diagram
`𝒦` of completed envelope complexes of the tensor ambients (`tensorModel`; all cofaces
quasi-isomorphisms, value `K_f` at `[0]`, degree-zero term `𝒟` naturally in `[n]`), `RΓ(𝒫_f, 𝒦)` is
its alternating total complex, and `ev₀`, `pr` are its two edge projections (`edgeSpec`, which also
records the reduction modulo `h` of `pr`). `RΓ(𝒫_f, 𝒟)` is the alternating complex of `𝒟`, which
computes derived sections (`altComplex_computes`). -/
theorem localEdges (T : SingleData g) :
    ∃ (K : DeltaInj ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (sq : ∀ p, horizontal K p ≫ horizontal K (p + 1) = 0)
      (e₀ : K.obj (DeltaInj.mk 0) ≅ T.f.complex)
      (c₀ : ∀ n, (K.obj n).X 0 ≅ (singleCoeffHat T).obj n),
      tensorModel T K e₀ c₀ ∧ QuasiIso T.f.j ∧
      (∀ {n n'} (ι : n ⟶ n'), QuasiIso (K.map ι)) ∧
      (∀ {n n'} (ι : n ⟶ n'), (K.map ι).f 0 ≫ (c₀ n').hom =
        (c₀ n).hom ≫ (singleCoeffHat T).map ι) ∧
      edgeSpec T K sq e₀ c₀ := by
  sorry

end LocalQAlexander

end Masullo.ADI.Globalization
