module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Alternate
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_PD_OrdinaryCartier_Imports

/-! Complete Theorem II.3.1.3.1, p. 175. The ordinary de Rham
calculation used in the special fibre of the PD comparison. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory HomologicalComplex KaehlerDifferential exteriorPower
open scoped TensorProduct ChangeOfRings

section

variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
    (p : ℕ) (f : B →+* B ⧸ Ideal.span {(p : B)})
local notation "k" => B ⧸ Ideal.span {(p : B)}
local notation "q" => Ideal.Quotient.mk (Ideal.span {(p : B)})
local notation "DC" => deRhamComplex B Q
local notation "Y" => Functor.obj (Functor.mapHomologicalComplex (ModuleCat.extendScalars q)
  (ComplexShape.up ℕ)) DC
local notation:max "Src" i:arg => ModuleCat.carrier (Functor.obj (ModuleCat.extendScalars f) (HomologicalComplex.X DC i))

private def ordinarySource (i : ℕ) (w : Q × (Fin i → Q)) : Src i :=
  (1 : k) ⊗ₜ[B,f] (w.1 • ιMulti Q i (fun j => D B Q (w.2 j)))

private def ordinaryWord (i : ℕ) (w : Q × (Fin i → Q)) : (Y).X i :=
  (1 : k) ⊗ₜ[B,q] (w.1^p • ιMulti Q i (fun j => w.2 j^(p-1) • D B Q (w.2 j)))

private def ordinaryLinearSource (i : ℕ) : (Q × (Fin i → Q) →₀ k) →ₗ[k] Src i :=
  Finsupp.linearCombination _ (ordinarySource p f i)

private def ordinaryLinearTarget (i : ℕ) : (Q × (Fin i → Q) →₀ k) →ₗ[k] (Y).opcycles i :=
  ((Y).pOpcycles i).hom.comp (Finsupp.linearCombination _ (ordinaryWord p i))

private theorem extendScalars_span {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) {M : ModuleCat.{0} R} {W : Type} (v : W → M)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    let v' : W → ModuleCat.carrier ((ModuleCat.extendScalars g).obj M) :=
      fun w => (1 : S) ⊗ₜ[R,g] v w
    Submodule.span S (Set.range v') = ⊤ := by
  let N := (ModuleCat.extendScalars g).obj M
  let v' : W → N := fun w => (1 : S) ⊗ₜ[R,g] v w
  let P : Submodule S N := Submodule.span S (Set.range v')
  let A := ModuleCat.of S (N ⧸ P)
  let qM : N ⟶ A := ConcreteCategory.ofHom (C := ModuleCat S) (X := N) («Y» := A) P.mkQ
  let adj := ModuleCat.extendRestrictScalarsAdj g
  have hq : qM = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    have h : (adj.homEquiv M A qM).hom = 0 := by
      apply LinearMap.ext_on hv
      rintro _ ⟨w,rfl⟩
      rw [LinearMap.zero_apply]
      have hzero : P.mkQ (v' w) = 0 :=
        (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span ⟨w,rfl⟩)
      exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply qM (v w)).trans hzero
    exact DFunLike.congr_fun h m
  apply top_unique
  intro z _
  exact (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom hq z)

private theorem ordinarySource_surjective (i : ℕ) :
    Function.Surjective (ordinaryLinearSource (Q := Q) p f i) := by
  rw [ordinaryLinearSource, ← span_range_eq_top_iff_surjective_finsuppLinearCombination]
  let v : Q × (Fin i → Q) → (DC).X i :=
    fun w => w.1 • ιMulti Q i (fun j => D B Q (w.2 j))
  have h : Set.range v = Set.range (fun w : Fin (i+1) → Q =>
      w 0 • ιMulti Q i (fun j => D B Q (w j.succ))) := by
    ext w
    constructor
    · rintro ⟨⟨b,w⟩,rfl⟩
      exact ⟨Fin.cons b w, by simp only [v, Fin.cons_zero, Fin.cons_succ]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨(w 0, Fin.tail w), rfl⟩
  have hv : Submodule.span B (Set.range v) = ⊤ := by
    rw [h]
    exact Crystalline.span_range_smul_ιMulti_eq_top
      (R := B) (D B Q) (span_range_derivation B Q) i
  exact extendScalars_span f v hv

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "T" => k ⊗[B] Q
local notation:max "Ψ" i:arg => mapTower (S := T) i (KaehlerDifferential.map B k Q T)

private theorem ordinary_change_spec :
    (∀ i, IsBaseChange k ((Ψ i).restrictScalars B)) ∧
    ∀ (i : ℕ) (ω : ⋀[Q]^i Ω[Q⁄B]), Ψ (i+1) (deRhamDifferential i ω) =
      deRhamDifferential (A := k) i (Ψ i ω) :=
  isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := B) (A' := k) (B := Q) (B' := T) (fun i => Ψ i) (fun i => mapTower_ιMulti i _)

private def ordinaryChange (i : ℕ) : (Y).X i ≃ₗ[k] ⋀[T]^i Ω[T⁄k] :=
  ((ordinary_change_spec (Q := Q) (B := B) p).1 i).equiv

private theorem ordinaryChange_mk (i : ℕ) (w : (DC).X i) :
    ordinaryChange p i ((1 : k) ⊗ₜ[B,q] w) = Ψ i w := by
  exact (IsBaseChange.equiv_tmul ((ordinary_change_spec (Q := Q) (B := B) p).1 i) 1 w).trans
    (one_smul _ _)

private theorem ordinaryChange_d (i : ℕ) (w : (Y).X i) :
    ordinaryChange p (i+1) ((Y).d i (i+1) w) =
      deRhamDifferential (A := k) i (ordinaryChange p i w) := by
  let e (i : ℕ) := ordinaryChange (Q := Q) (B := B) p i
  have he : ModuleCat.ofHom ((e (i+1)).toLinearMap.comp ((Y).d i (i+1)).hom) =
      ModuleCat.ofHom ((deRhamDifferential (A := k) i).comp (e i).toLinearMap) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change e (i+1) (((ModuleCat.extendScalars q).map ((DC).d i (i+1))) ((1 : k) ⊗ₜ[B,q] x)) =
      deRhamDifferential (A := k) i (e i ((1 : k) ⊗ₜ[B,q] x))
    refine (congrArg (e (i+1)) (ModuleCat.ExtendScalars.map_tmul q ((DC).d i (i+1)) 1 x)).trans ?_
    refine (ordinaryChange_mk p (i+1) _).trans ?_
    refine (congrArg (Ψ (i+1)) (ConcreteCategory.congr_hom
      (deRhamComplex_d (A := B) (B := Q) i) x)).trans ?_
    refine ((ordinary_change_spec (Q := Q) (B := B) p).2 i x).trans ?_
    exact congrArg (deRhamDifferential (A := k) i) (ordinaryChange_mk p i x).symm
  exact ConcreteCategory.congr_hom he w

private theorem ordinaryChange_word (i : ℕ) (w : Q × (Fin i → Q)) :
    ordinaryChange p i (ordinaryWord p i w) =
      (algebraMap Q T w.1)^p • ιMulti T i
        (fun j => (algebraMap Q T (w.2 j))^(p-1) • D k T (algebraMap Q T (w.2 j))) := by
  refine (ordinaryChange_mk p i _).trans ?_
  rw [map_smul, mapTower_ιMulti, ← algebraMap_smul T, map_pow]
  apply congrArg (_ • ·)
  apply congrArg (ιMulti T i)
  funext j
  rw [map_smul, map_D, ← algebraMap_smul T, map_pow]

private theorem ordinaryQuotient_surjective : Function.Surjective (algebraMap Q T) :=
  Algebra.TensorProduct.includeRight_surjective Q Ideal.Quotient.mk_surjective

private theorem ordinary_p_zero : (p : k) = 0 :=
  (map_natCast q p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

open Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier
open Masullo.ADIV.PrimeComparison.HodgeTateCartier

private theorem ordinaryWord_closed (i : ℕ) (w : Q × (Fin i → Q)) :
    (Y).d i (i+1) (ordinaryWord p i w) = 0 := by
  apply (ordinaryChange p (i+1)).injective
  rw [ordinaryChange_d, map_zero, ordinaryChange_word]
  have h := cartierSymbol_closed k p (algebraMap Q T) (ordinary_p_zero (B := B) p) i
    (1, [w.1], w.2)
  simpa only [cartierSymbol, map_one, List.map_singleton, List.prod_singleton, one_mul] using h

private theorem ordinaryChange_boundary (i : ℕ) (w : (Y).X (i-1)) :
    ordinaryChange p i ((Y).d (i-1) i w) =
      (deRhamComplex k T).d (i-1) i (ordinaryChange p (i-1) w) := by
  cases i with
  | zero =>
    rw [(Y).shape 0 0 (by simp), (deRhamComplex k T).shape 0 0 (by simp)]
    change ordinaryChange p 0 (0 : (Y).X 0) = 0
    exact map_zero _
  | succ i =>
    change ordinaryChange p (i+1) ((Y).d i (i+1) w) =
      (deRhamComplex k T).d i (i+1) (ordinaryChange p i w)
    exact (ordinaryChange_d p i w).trans
      (ConcreteCategory.congr_hom (deRhamComplex_d (A := k) (B := T) i)
        (ordinaryChange p i w)).symm

private theorem ordinary_symbol_lift {W : Type} (x : W → T) (u : W → Q)
    (hu : ∀ w, algebraMap Q T (u w) = x w) (i : ℕ) (s : k × List W × (Fin i → W)) :
    cartierSymbol k p x i s =
      s.1 • ordinaryChange p i (ordinaryWord p i ((s.2.1.map u).prod, u ∘ s.2.2)) := by
  rw [ordinaryChange_word, cartierSymbol, ← algebraMap_smul T s.1, smul_smul]
  change (algebraMap k T s.1 * _ : T) • _ =
    (algebraMap k T s.1 * (algebraMap Q T (s.2.1.map u).prod)^p) • _
  have h₁ : algebraMap Q T (s.2.1.map u).prod = (s.2.1.map x).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun v => s.2.1.map v) (funext hu))
  have h₂ : (s.2.1.map (fun w => x w ^ p)).prod = (s.2.1.map x).prod ^ p := by
    induction s.2.1 with
    | nil => simp only [List.map_nil, List.prod_nil, one_pow]
    | cons w l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow, ih]
  rw [h₁, h₂]
  congr 1
  congr 1
  funext j
  change x (s.2.2 j) ^ (p-1) • D k T (x (s.2.2 j)) =
    (algebraMap Q T (u (s.2.2 j)))^(p-1) • D k T (algebraMap Q T (u (s.2.2 j)))
  rw [hu]

/-- After reduction, the smooth algebra is a retract of a root algebra.
The ordinary Cartier integration on that root algebra gives a finite
sum of the displayed ordered words modulo a boundary. -/
private theorem ordinary_closed_span [Algebra.Smooth B Q] [Fact p.Prime]
    (i : ℕ) (z : (Y).X i) (hz : (Y).d i (i+1) z = 0) :
    ∃ a : (Q × (Fin i → Q) →₀ k), ∃ b : (Y).X (i-1),
      z = Finsupp.linearCombination k (ordinaryWord p i) a + (Y).d (i-1) i b := by
  have : Algebra.Smooth k T := inferInstance
  have hn : Algebra.FiniteType k T := inferInstance
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hn
  let x : Fin n → T := fun j => g (MvPolynomial.X j)
  have hx : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    have h : MvPolynomial.aeval x = g := MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X x j
    rw [h]
    exact hg
  obtain ⟨Z, _, _, y, ⟨P⟩⟩ := exists_root_retract k p x (ordinary_p_zero (B := B) p) hx
  have hclosed : deRhamDifferential (A := k) i (ordinaryChange p i z) = 0 := by
    rw [← ordinaryChange_d, hz, map_zero]
  obtain ⟨l, b, h⟩ := spans_of_root_retract p x y (ordinary_p_zero (B := B) p) P.generate
    P.r P.s P.r_s P.r_X i (ordinaryChange p i z) hclosed
  choose u hu using fun j => ordinaryQuotient_surjective (B := B) (Q := Q) p (x j)
  let a (s : k × List (Fin n) × (Fin i → Fin n)) :=
    Finsupp.single ((s.2.1.map u).prod, u ∘ s.2.2) s.1
  refine ⟨(l.map a).sum, (ordinaryChange p (i-1)).symm b, ?_⟩
  apply (ordinaryChange p i).injective
  rw [map_add, ordinaryChange_boundary, LinearEquiv.apply_symm_apply, h]
  congr 1
  clear h
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, map_zero]
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add, ← ih]
    simp only [a, Finsupp.linearCombination_single, map_smul]
    exact congrArg (· + (l.map (cartierSymbol k p x i)).sum)
      (ordinary_symbol_lift p x u hu i s)

open CategoryTheory.Limits

private theorem ordinaryTarget_closed (i : ℕ) :
    ModuleCat.ofHom (ordinaryLinearTarget (Q := Q) (B := B) p i) ≫
      (Y).fromOpcycles i (i+1) = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro w c
  change (Y).fromOpcycles i (i+1)
    ((Y).pOpcycles i (Finsupp.linearCombination k (ordinaryWord p i) (Finsupp.single w c))) = 0
  rw [Finsupp.linearCombination_single, map_smul, map_smul]
  have h := ConcreteCategory.congr_hom ((Y).p_fromOpcycles i (i+1)) (ordinaryWord p i w)
  rw [ordinaryWord_closed p i w] at h
  have he : (Y).fromOpcycles i (i+1) ((Y).pOpcycles i (ordinaryWord p i w)) = 0 := h
  rw [he, smul_zero]

/-- The ordered Cartier words give a surjection onto ordinary de Rham
cohomology. The class map is constructed from their closed representatives. -/
private theorem ordinaryTarget_classes [Algebra.Smooth B Q] [Fact p.Prime] (i : ℕ) :
    ∃ g : (Q × (Fin i → Q) →₀ k) →ₗ[k] (Y).homology i,
      Function.Surjective g ∧
      ∀ a, (Y).homologyι i (g a) = ordinaryLinearTarget p i a := by
  obtain ⟨g,hg⟩ := KernelFork.IsLimit.lift' ((Y).homologyIsKernel i (i+1)
    ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel i (i+1))))
    (ModuleCat.ofHom (ordinaryLinearTarget (Q := Q) (B := B) p i)) (ordinaryTarget_closed p i)
  have h (a : Q × (Fin i → Q) →₀ k) : (Y).homologyι i (g a) = ordinaryLinearTarget p i a :=
    ConcreteCategory.congr_hom hg a
  refine ⟨g.hom, ?_, h⟩
  intro c
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((Y).homologyπ i)).mp inferInstance c
  have hz : (Y).d i (i+1) ((Y).iCycles i z) = 0 :=
    ConcreteCategory.congr_hom ((Y).iCycles_d i (i+1)) z
  obtain ⟨a,b,ha⟩ := ordinary_closed_span p i ((Y).iCycles i z) hz
  refine ⟨a, (ModuleCat.mono_iff_injective ((Y).homologyι i)).mp inferInstance ?_⟩
  refine (h a).trans ?_
  have hb : (Y).pOpcycles i ((Y).d (i-1) i b) = 0 :=
    ConcreteCategory.congr_hom ((Y).d_pOpcycles (i-1) i) b
  have he := congrArg ((Y).pOpcycles i) ha
  rw [map_add, hb, add_zero] at he
  exact he.symm.trans (ConcreteCategory.congr_hom ((Y).homology_π_ι i) z).symm

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
For ordinary smooth forms, the linear relations between the Frobenius
scalar extensions of the ordered words are exactly the cochain boundary
relations between their Cartier representatives modulo p. -/
private theorem ordinary_cartier_relations [Algebra.Smooth B Q] [Fact p.Prime]
    (hf : ∀ b, f b = q b ^ p) (i : ℕ) :
    LinearMap.ker (ordinaryLinearSource (Q := Q) p f i) =
      LinearMap.ker (ordinaryLinearTarget (Q := Q) (B := B) p i) := by
  sorry

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
The ordinary de Rham calculation for a smooth algebra over a ring, after
reducing the complex modulo p and extending the forms along Frobenius.
The comparison takes the function-weighted ordered wedges to the
classical inverse Cartier classes. -/
private theorem ordinary_cartier_from_relations [Algebra.Smooth B Q] [Fact p.Prime]
    (hf : ∀ b, f b = q b ^ p) (i : ℕ) :
    ∃ c : Src i ≃ₗ[k] (Y).homology i,
      ∀ (b : Q) (v : Fin i → Q),
        Represented Y i (ordinaryWord p i (b,v)) (c (ordinarySource (Q := Q) p f i (b,v))) := by
  let a := ordinaryLinearSource (Q := Q) p f i
  obtain ⟨g,hg,hg'⟩ := ordinaryTarget_classes (Q := Q) (B := B) p i
  have hker : LinearMap.ker a = LinearMap.ker g := by
    rw [ordinary_cartier_relations (Q := Q) p f hf i]
    ext x
    simp only [LinearMap.mem_ker, ← hg']
    constructor
    · intro h
      apply (ModuleCat.mono_iff_injective ((Y).homologyι i)).mp inferInstance
      exact h.trans (map_zero _).symm
    · intro h
      rw [h, map_zero]
  let e₁ := a.quotKerEquivOfSurjective (ordinarySource_surjective (Q := Q) p f i)
  let e₂ := g.quotKerEquivOfSurjective hg
  let e := e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e₂)
  refine ⟨e, fun b v => ?_⟩
  let w := (b,v)
  let x := Finsupp.single w (1 : k)
  have hx : a x = ordinarySource (Q := Q) p f i w := by
    rw [show a x = Finsupp.linearCombination k (ordinarySource (Q := Q) p f i) x from rfl,
      show x = Finsupp.single w (1 : k) from rfl, Finsupp.linearCombination_single, one_smul]
  have he : e (a x) = g x := by
    change e₂ ((Submodule.quotEquivOfEq _ _ hker) (e₁.symm (a x))) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  change (Y).homologyι i (e (ordinarySource (Q := Q) p f i w)) = (Y).pOpcycles i (ordinaryWord p i w)
  rw [← hx, he, hg']
  change (Y).pOpcycles i (Finsupp.linearCombination k (ordinaryWord p i) x) = _
  rw [show x = Finsupp.single w (1 : k) from rfl, Finsupp.linearCombination_single, one_smul]


end

/-- Paper: Complete Theorem II.3.1.3.1, p. 175, equation (II.3.1.3.2).
The ordinary inverse Cartier comparison, stated over the integral lift
and transported along reduction modulo p. -/
theorem ordinaryCartierOrdered {B Q : Type} [CommRing B] [CommRing Q]
    [Algebra B Q] [Algebra.Smooth B Q] (l : Nat.Primes)
    (f : B →+* B ⧸ Ideal.span {(l.val : B)})
    (hf : ∀ b, f b = Ideal.Quotient.mk (Ideal.span {(l.val : B)}) b ^ l.val)
    (i : ℕ) :
    let Y := (Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {(l.val : B)})))
      (.up ℕ)).obj (deRhamComplex B Q)
    ∃ c : (ModuleCat.extendScalars f).obj ((deRhamComplex B Q).X i) ≅ Y.homology i,
      ∀ (b : Q) (v : Fin i → Q),
        Represented Y i ((1 : B ⧸ Ideal.span {(l.val : B)}) ⊗ₜ[B,Ideal.Quotient.mk _]
          (b^l.val • exteriorPower.ιMulti Q i (fun k =>
            v k ^ (l.val-1) • KaehlerDifferential.D B Q (v k))))
          (c.hom ((1 : B ⧸ Ideal.span {(l.val : B)}) ⊗ₜ[B,f]
            (b • exteriorPower.ιMulti Q i (fun k => KaehlerDifferential.D B Q (v k))))) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  obtain ⟨e,he⟩ := ordinary_cartier_from_relations (Q := Q) l.val f hf i
  exact ⟨e.toModuleIso, he⟩

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
