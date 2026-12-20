module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeHodgeTate
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange

/-! Complete I.3.1.3.1, pp. 76–78. Named maps for the original envelope at prime powers. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "En[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) upN)
local notation "DR[" T "," A "]" => (deRhamComplexOver T A)
local notation "N" => (ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem p28pr_of_iso {k : Type} [CommRing k] {X Y : CochainComplex (ModuleCat.{0} k) ℤ}
    (a : X ⟶ Y) (h : IsIso a) : QuasiIso a := by infer_instance

/-- Paper: Complete Theorem I.3.1.3.1 (proof), pp. 76–78. At a prime power `m`, the inclusion of
fractions `Original.extended ν : E_ℋ(A) → E_ν(A)` induces an isomorphism of rationalized Bockstein
complexes `(H^•(E_ℋ(A)/t_m), β_{t_m}) ⊗_ℋ k_m ≅ (H^•(E_ν(A)/t_m), β_{t_m}) ⊗_ℋ k_m`, namely
`bocksteinIsoOfQuasiIso` applied to the quasi-isomorphism `prime_fibre`. It sends `a ⊗ [x]` to
`a ⊗ [u x]` (`primeBocksteinIso_hom_tmul`), and transports the printed generator formula of
`BetaOnGenerators` from the enlarged nerve to the original one. -/
def primeBocksteinIso (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) :
    G[m].obj (bockstein t[cycl m] E[A] (habiro_nerve_regular A hm.one_lt (Or.inl rfl))) ≅
      G[m].obj (bockstein t[cycl m] En[ν,A] (nerve_regular ν A hm.one_lt (Or.inl rfl))) :=
  bocksteinIsoOfQuasiIso t[cycl m] (habiro_nerve_regular A hm.one_lt (Or.inl rfl))
    (nerve_regular ν A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt)
    ((extended ν).app A) (p28pr_of_iso _ (prime_fibre ν A hm))



private theorem p28pr_iso_of_reduction {K C : DerivedCategory (ModuleCat.{0} Habiro)}
    (η : K ⟶ C) {m : ℕ} [NeZero m] (hm : 1 < m)
    (h : IsIso ((derivedReduction (algebraMap S Habiro (cycl m ^ 1))).map η)) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map η) := by
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [pow_one] at h
  rw [← he]
  exact isIso_baseChange_of_quotient _ g hg _ h

private theorem p28pr_unit_iso (A : SmoothZ) {m : ℕ} [NeZero m] (hm : 1 < m) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (habiroCohomologyUnit.app A)) := by
  have h := isIso_habiroCohomologyUnit_reduction (t := cycl m) (Or.inr ⟨m, hm, rfl⟩)
    (s := 1) le_rfl
  have h1 := NatIso.isIso_app_of_isIso (Functor.whiskerRight habiroCohomologyUnit
    (derivedReduction (algebraMap S Habiro (cycl m ^ 1)))) A
  exact p28pr_iso_of_reduction _ hm h1

private theorem p28pr_comparison_iso {m : ℕ} [NeZero m] (hm : 1 < m) (A : SmoothZ) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[A]) := by
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht E[A]
    (habiro_nerve_regular A hm (Or.inl rfl))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The raw fibre `E_ℋ(A) ⊗_ℋ k_m` of the original nerve
computes the derived fibre of the completed complex `C_ℋ(A) = habiroCohomology.obj A`, through the
completion unit `habiroCohomologyUnit`: it is the composite of the inverse of the
base-change comparison `L(E_ℋ(A)) → E_ℋ(A) ⊗_ℋ k_m` (an isomorphism since `t_m` is regular on the
nerve and `k_m` is flat over `ℋ/t_m`) and of `L(habiroCohomologyUnit.app A)` (an isomorphism since
the unit is an isomorphism modulo `t_m`). Characterized by `primeCompletionIso_unit`; natural in `A`
(`primeCompletionIso_natural`, `primeCompletionNatIso`). -/
def primeCompletionIso {m : ℕ} [NeZero m] (hm : 1 < m) (A : SmoothZ) :
    DerivedCategory.Q.obj (G[m].obj E[A]) ≅
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.obj
        (habiroCohomology.obj A) :=
  (@asIso _ _ _ _ _ (p28pr_comparison_iso hm A)).symm ≪≫
    @asIso _ _ _ _ _ (p28pr_unit_iso A hm)


/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Characterization of `primeCompletionIso`: composed with
the base-change comparison it is the derived base change of the completion unit
`habiroCohomologyUnit`. -/
theorem primeCompletionIso_unit {m : ℕ} [NeZero m] (hm : 1 < m) (A : SmoothZ) :
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[A] ≫
        (primeCompletionIso hm A).hom =
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
        (habiroCohomologyUnit.app A) := by
  have := p28pr_comparison_iso hm A
  exact IsIso.hom_inv_id_assoc _ _

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Naturality in `A : SmoothZ` of `primeCompletionIso`,
for the functor `habiroCohomology ⋙ derivedBaseChange (zetaHom m)` and the ordinary nerve
functor `Original.ordinary` followed by termwise specialization and localization. It follows from
the naturality of the completion unit `habiroCohomologyUnit` and of the base-change comparison. -/
theorem primeCompletionIso_natural {m : ℕ} [NeZero m] (hm : 1 < m) {A B : SmoothZ} (f : A ⟶ B) :
    DerivedCategory.Q.map (G[m].map ((N).map f)) ≫ (primeCompletionIso hm B).hom =
      (primeCompletionIso hm A).hom ≫
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (habiroCohomology.map f) := by
  have := p28pr_comparison_iso hm A
  refine (cancel_epi ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app
    E[A])).mp ?_
  have h1 := (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.naturality
    ((N).map f)
  have h2 := habiroCohomologyUnit.naturality f
  have h3 : (derivedTotalFunctor habiroData).map f = DerivedCategory.Q.map ((N).map f) := rfl
  have h4 := primeCompletionIso_unit hm A
  have h5 := primeCompletionIso_unit hm B
  have h1' : (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[A] ≫
      DerivedCategory.Q.map (G[m].map ((N).map f)) =
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
        (DerivedCategory.Q.map ((N).map f)) ≫
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[B] := h1.symm
  erw [← Category.assoc, h1', Category.assoc, h5, ← Category.assoc, h4, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 1


/-- Paper: Complete Theorem I.3.1.3.1, p. 76. `primeCompletionIso` as a natural isomorphism of functors
`SmoothZ ⥤ D(k_m)` from the specialized ordinary nerve `Original.ordinary ⋙ (− ⊗_ℋ k_m) ⋙ Q`
to the derived base change `habiroCohomology ⋙ derivedBaseChange (zetaHom m)` of the completed
affine functor `C_ℋ`. -/
def primeCompletionNatIso {m : ℕ} [NeZero m] (hm : 1 < m) :
    N ⋙ G[m] ⋙ DerivedCategory.Q ≅
      habiroCohomology ⋙ (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor :=
  NatIso.ofComponents (fun A => primeCompletionIso hm A) (fun f => primeCompletionIso_natural hm f)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The printed generator formula for the original
envelope at a prime power `m`: `θ : Ω^•_{(A ⊗ k_m)/k_m} ≅ (H^•(E_ℋ(A)/t_m), β_{t_m}) ⊗_ℋ k_m`
sends `a₀ da₁ ∧ … ∧ daₙ` to the Bockstein class of the divided-difference cochain
`X^m_{0,a₀} ∏ uᵢ` of the enlarged nerve `E_ν(A)`, `t_m uᵢ = X^m_{i,aᵢ} − X^m_{i−1,aᵢ}`, after
transport along the prime-power comparison `Original.extended ν` (`primeBocksteinIso`). That is,
`BetaOnGenerators ν A θ'` for `θ' = θ ≫ primeBocksteinIso ν A hm`.
Deviation: the manuscript states the formula on the original complex; the divided differences
only exist on the enlargement `E_ν(A)`, so the formula is transported along the isomorphism
`primeBocksteinIso`, which at `m = p^a` is the content of the first sentence of Theorem I.3.1.3.1. -/
@[expose] def OrigBetaOnGenerators (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m)
    (θ : (DR[kₘ[m], A]).extend upN ≅
      G[m].obj (bockstein t[cycl m] E[A] (habiro_nerve_regular A hm.one_lt (Or.inl rfl)))) :
    Prop :=
  BetaOnGenerators ν A hm.one_lt (θ ≪≫ primeBocksteinIso ν A hm)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. At `m = p^a`, `β_{t_m}` is the de Rham differential
for the original complex: there is an isomorphism of complexes `θ` from `Ω^•_{(A ⊗ k_m)/k_m}` to the
rationalized Bockstein complex `(H^•(E_ℋ(A)/t_m), β_{t_m}) ⊗_ℋ k_m` of the original nerve (so the
Bockstein differential corresponds to the de Rham differential under `θ⁻¹`), and `θ` is given on
generators by the printed formula (`OrigBetaOnGenerators`, i.e. `BetaOnGenerators` after transport
along `Original.extended ν`). Refines `Original.prime_bockstein`. Since forms are generated by the
`a₀ da₁ ∧ … ∧ daₙ`, this pins `θ`.
Deviation: see `OrigBetaOnGenerators`. -/
theorem prime_bockstein_eq_deRham_named (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) :
    ∃ θ : (DR[kₘ[m], A]).extend upN ≅
      G[m].obj (bockstein t[cycl m] E[A] (habiro_nerve_regular A hm.one_lt (Or.inl rfl))),
      OrigBetaOnGenerators ν A hm θ := by
  obtain ⟨θ, h⟩ := exists_betaOnGenerators ν A hm.one_lt
  refine ⟨θ ≪≫ (primeBocksteinIso ν A hm).symm, ?_⟩
  unfold OrigBetaOnGenerators
  rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  exact h


section Pointwise

private theorem p28pr_cycle_transport {k : Type} [CommRing k]
    {X Y : CochainComplex (ModuleCat.{0} k) ℤ} (φ : X ⟶ Y) [IsIso φ] (i : ℤ)
    (zν : Y.cycles i) :
    ∃ z : X.cycles i, (φ.f i) (X.iCycles i z) = Y.iCycles i zν ∧
      (homologyMap φ i) (X.homologyπ i z) = Y.homologyπ i zν := by
  have : IsIso (cyclesMap φ i) := inferInstance
  have hz : (cyclesMap φ i) ((inv (cyclesMap φ i)) zν) = zν := IsIso.inv_hom_id_apply _ _
  refine ⟨(inv (cyclesMap φ i)) zν, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (cyclesMap_i φ i) ((inv (cyclesMap φ i)) zν)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at h
    exact h.symm
  · have h := ConcreteCategory.congr_hom (homologyπ_naturality φ i) ((inv (cyclesMap φ i)) zν)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at h
    exact h

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. For `m = p^a` and every cyclotomic completion `C` of
the original `C_ℋ(A)`, the cohomology `H^i(C ⊗ᴸ_ℋ k_m)` is `Ω^i_{(A ⊗ k_m)/k_m}` by the printed map:
there are an isomorphism `e : E_ℋ(A) ⊗_ℋ k_m ≅ C ⊗ᴸ_ℋ k_m` in `D(k_m)` and an isomorphism `Ψ` such
that for `α = a₀ da₁ ∧ … ∧ daᵢ` (labels of a generating set `V`) `Ψ⁻¹ α` is the image under `e` of
the homology class of a cycle `z` of the original raw fibre, where `z` is the unique cycle that
the isomorphism `Original.extended ν` carries to `1 ⊗ x` for the explicit divided-difference
cochain `x = X^m_{0,a₀} ∏ uⱼ`, `t_m uⱼ = X^m_{j,aⱼ} − X^m_{j−1,aⱼ}` of the enlargement `E_ν(A)`.
Refines `Original.prime_raw_homology`.
Deviation: the paper says "canonically"; `e` records one isomorphism for each choice of `C`, and the
divided differences live on the enlargement (see `OrigBetaOnGenerators`). -/
theorem prime_rawFibre_homology_named (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (i : ℕ) :
    let k := kₘ[m]
    let t := t[cycl m]
    let R := G[m].obj E[A]
    ∃ (e : DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C)
      (Ψ : (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).obj
        (derivedBaseChange (zetaHom m) C) ≅ (DR[k,A]).X i),
      ∀ (V : generatingSets A.obj) (j : Fin (i+1) → Fin V.val.card),
        let a := fun l => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j l)).val
        let α : (DR[k,A]).X i := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) i
          (fun l => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (a l.succ))
        let Y := labelPower ν A V i m
        let U := (stage A V).blocks i
        ∃ (u : Fin i → (U.GνSystem ν).limit) (x : decalageCycles t En[ν,A] i)
          (z : R.cycles i),
          (∀ l, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u l =
            Y l.succ (j l.succ) - Y l.castSucc (j l.succ)) ∧
          x.val = stageClass ν A V i (Y 0 (j 0) * ∏ l, u l) ∧
          (G[m].map ((extended ν).app A)).f i (R.iCycles i z) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
          Ψ.inv α = (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).map e.hom
            (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (i : ℤ)).inv.app R)
              (R.homologyπ i z)) := by
  intro k t R
  obtain ⟨θ, -, h2, h3⟩ := beta_normalization ν A hm.one_lt
  obtain ⟨e₀⟩ := habiro_beta_normalization_raw A hm.one_lt C hC
  obtain ⟨ρ, hρ⟩ := h2 (i : ℤ)
  have hu : IsIso (G[m].map ((extended ν).app A)) := prime_fibre ν A hm
  let Hu := @asIso _ _ _ _ (homologyMap (G[m].map ((extended ν).app A)) (i : ℤ))
    ((HomologicalComplex.homologyFunctor _ _ (i : ℤ)).map_isIso (G[m].map ((extended ν).app A)))
  let Ψ := (DerivedCategory.homologyFunctor (ModuleCat.{0} k) (i : ℤ)).mapIso e₀.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (i : ℤ)).app R ≪≫
    Hu ≪≫ ρ.symm ≪≫
    ((HomologicalComplex.eval _ _ (i : ℤ)).mapIso θ).symm ≪≫
    (DR[k,A]).extendXIso upN (i := i) (i' := (i : ℤ)) rfl
  have key : ∀ α' : (DR[k,A]).X i, Ψ.inv α' =
      (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).map e₀.hom
        (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (i : ℤ)).inv.app R)
          (Hu.inv
            (ρ.hom (θ.hom.f (i : ℤ) (((DR[k,A]).extendXIso upN
              (i := i) (i' := (i : ℤ)) rfl).inv α'))))) := fun _ => rfl
  refine ⟨e₀, Ψ, fun V j => ?_⟩
  obtain ⟨u', x, hu1, hx, hθ⟩ := h3 V i j m (Or.inl ⟨rfl, Or.inl hm⟩)
  obtain ⟨zν, hz1, hz2⟩ := hρ x
  obtain ⟨z, hz3, hz4⟩ := p28pr_cycle_transport (G[m].map ((extended ν).app A)) (i : ℤ) zν
  refine ⟨u', x, z, hu1, hx, hz3.trans hz1, ?_⟩
  refine (key _).trans ?_
  rw [hθ]
  refine congrArg _ (congrArg _ ((congrArg Hu.inv hz2).trans ?_))
  exact (congrArg Hu.inv hz4.symm).trans (Iso.hom_inv_id_apply Hu _)

end Pointwise


section Stand

private theorem p28pr_unit_iso_gen (K : DerivedCategory (ModuleCat.{0} Habiro)) {m : ℕ}
    [NeZero m] (hm : 1 < m) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (cyclotomicCompletionUnit.app K)) := by
  have h := (isCyclotomicCompletion_obj K).unit_reduction (Or.inr ⟨m, hm, rfl⟩) (s := 1) le_rfl
  rw [← cyclotomicCompletionUnit_app] at h
  exact p28pr_iso_of_reduction _ hm h

private theorem p28pr_comparison_iso_nerve (ν : Enlargement) {m : ℕ} [NeZero m]
    (hm : 1 < m) (A : SmoothZ) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app
      ((NaturalEta.nerve ν).obj A)) := by
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht
    ((NaturalEta.nerve ν).obj A) (nerve_regular ν A hm (Or.inl rfl))

private def p28pr_isoOf {m : ℕ} [NeZero m] (hm : 1 < m) (X : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hX : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app X)) :
    DerivedCategory.Q.obj (G[m].obj X) ≅
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.obj
        (cyclotomicCompletionFunctor.obj (DerivedCategory.Q.obj X)) :=
  (@asIso _ _ _ _ _ hX).symm ≪≫
    @asIso _ _ _ _ _ (p28pr_unit_iso_gen (DerivedCategory.Q.obj X) hm)

private theorem p28pr_isoOf_tie {m : ℕ} [NeZero m] (hm : 1 < m)
    (X : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hX : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app X)) :
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app X ≫
        (p28pr_isoOf hm X hX).hom =
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
        (cyclotomicCompletionUnit.app (DerivedCategory.Q.obj X)) :=
  IsIso.hom_inv_id_assoc _ _

private theorem p28pr_isIso_of_sq {C : Type*} [Category* C] {a b c d : C}
    (i : a ≅ c) (j : b ≅ d) (g : a ⟶ b) (h : c ⟶ d) (hg : IsIso g)
    (H : g ≫ j.hom = i.hom ≫ h) : IsIso h := by
  have : h = i.inv ≫ g ≫ j.hom := by rw [H]; simp
  rw [this]
  have := hg
  infer_instance

private theorem p28pr_sq_abstract {C : Type*} [Category* C] {a b c d e g : C}
    (qf : a ⟶ b) (lq : c ⟶ d) (cx : c ⟶ a) (cy : d ⟶ b) (hcx : IsIso cx) (hcy : IsIso cy)
    (ux : c ⟶ e) (uy : d ⟶ g) (lc : e ⟶ g)
    (h₁ : lq ≫ cy = cx ≫ qf) (h₂ : lq ≫ uy = ux ≫ lc) :
    qf ≫ (inv cy ≫ uy) = (inv cx ≫ ux) ≫ lc := by
  have := hcx
  have := hcy
  have hq : qf = inv cx ≫ lq ≫ cy := (IsIso.eq_inv_comp cx).mpr h₁.symm
  rw [hq]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, h₂]

private theorem p28pr_isoOf_natural {m : ℕ} [NeZero m] (hm : 1 < m)
    {X Y : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hX : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app X))
    (hY : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app Y))
    (f : X ⟶ Y) :
    DerivedCategory.Q.map (G[m].map f) ≫ (p28pr_isoOf hm Y hY).hom =
      (p28pr_isoOf hm X hX).hom ≫
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (cyclotomicCompletionFunctor.map (DerivedCategory.Q.map f)) := by
  exact p28pr_sq_abstract (DerivedCategory.Q.map (G[m].map f))
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (DerivedCategory.Q.map f))
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app X)
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app Y) hX hY
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (cyclotomicCompletionUnit.app (DerivedCategory.Q.obj X)))
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (cyclotomicCompletionUnit.app (DerivedCategory.Q.obj Y)))
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
      (cyclotomicCompletionFunctor.map (DerivedCategory.Q.map f)))
    ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.naturality f)
    (by rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (cyclotomicCompletionUnit.naturality (DerivedCategory.Q.map f)))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The same isomorphism as `primeCompletionIso`, with the
completion unit written as `cyclotomicCompletionUnit.app (derivedTotal habiroData A)`. (The
non-exposed definition `habiroCohomologyUnit` is by construction the whiskering of
`cyclotomicCompletionUnit`; the two presentations are used to compare with the enlarged nerve.) -/
def primeCompletionIsoCanon {m : ℕ} [NeZero m] (hm : 1 < m) (A : SmoothZ) :
    DerivedCategory.Q.obj (G[m].obj E[A]) ≅
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.obj
        (habiroCohomology.obj A) :=
  p28pr_isoOf hm E[A] (p28pr_comparison_iso hm A)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The stand-in `NaturalEta.nerve ν` of the enlarged nerve
computes the derived fibre of its cyclotomic completion `C_ν(A)` through the completion unit
`cyclotomicCompletionUnit` of `derivedTotalFunctor (enlargedData ν)`. -/
def primeEnlargedCompletionIso (ν : Enlargement) {m : ℕ} [NeZero m] (hm : 1 < m)
    (A : SmoothZ) :
    DerivedCategory.Q.obj (G[m].obj ((NaturalEta.nerve ν).obj A)) ≅
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.obj
        (cyclotomicCompletionFunctor.obj (derivedTotal (enlargedData ν) A)) :=
  p28pr_isoOf hm ((NaturalEta.nerve ν).obj A) (p28pr_comparison_iso_nerve ν hm A)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The tie of the ordinary nerve `Original.ordinary` and of
the stand-in nerve `NaturalEta.nerve ν` through their completion units: both isomorphisms
`primeCompletionIsoCanon` and `primeEnlargedCompletionIso` are the base-change comparison followed by
the derived base change of the completion unit; both are natural (the first for `habiroCohomology`,
the second for `derivedTotalFunctor (enlargedData ν) ⋙ cyclotomicCompletionFunctor`); and they
are compatible with the inclusion `Original.extended ν` and the induced map of completions, which is
therefore an isomorphism after `⊗ᴸ_ℋ k_m`. -/
@[expose] def CompletionUnitsTie (ν : Enlargement) {m : ℕ} [NeZero m] (hm : IsPrimePow m) : Prop :=
    (∀ A : SmoothZ,
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[A] ≫
          (primeCompletionIsoCanon hm.one_lt A).hom =
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (cyclotomicCompletionUnit.app (derivedTotal habiroData A))) ∧
    (∀ A : SmoothZ,
      (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app
          ((NaturalEta.nerve ν).obj A) ≫ (primeEnlargedCompletionIso ν hm.one_lt A).hom =
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))) ∧
    (∀ {A B : SmoothZ} (f : A ⟶ B),
      DerivedCategory.Q.map (G[m].map ((N).map f)) ≫ (primeCompletionIsoCanon hm.one_lt B).hom =
        (primeCompletionIsoCanon hm.one_lt A).hom ≫
          (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
            (habiroCohomology.map f)) ∧
    (∀ {A B : SmoothZ} (f : A ⟶ B),
      DerivedCategory.Q.map (G[m].map ((NaturalEta.nerve ν).map f)) ≫
          (primeEnlargedCompletionIso ν hm.one_lt B).hom =
        (primeEnlargedCompletionIso ν hm.one_lt A).hom ≫
          (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
            (cyclotomicCompletionFunctor.map ((derivedTotalFunctor (enlargedData ν)).map f))) ∧
    (∀ A : SmoothZ,
      DerivedCategory.Q.map (G[m].map ((extended ν).app A)) ≫
          (primeEnlargedCompletionIso ν hm.one_lt A).hom =
        (primeCompletionIsoCanon hm.one_lt A).hom ≫
          (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
            (cyclotomicCompletionFunctor.map (DerivedCategory.Q.map ((extended ν).app A)))) ∧
    (∀ A : SmoothZ, IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
        (cyclotomicCompletionFunctor.map (DerivedCategory.Q.map ((extended ν).app A)))))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. At a prime power the ordinary nerve and the stand-in
`NaturalEta.nerve ν` are tied through their completion units (`CompletionUnitsTie`). -/
theorem prime_completion_units_named (ν : Enlargement) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) : CompletionUnitsTie ν hm := by
  unfold CompletionUnitsTie
  have key : ∀ A : SmoothZ,
      DerivedCategory.Q.map (G[m].map ((extended ν).app A)) ≫
          (primeEnlargedCompletionIso ν hm.one_lt A).hom =
        (primeCompletionIsoCanon hm.one_lt A).hom ≫
          (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
            (cyclotomicCompletionFunctor.map (DerivedCategory.Q.map ((extended ν).app A))) :=
    fun A => p28pr_isoOf_natural hm.one_lt (p28pr_comparison_iso hm.one_lt A)
      (p28pr_comparison_iso_nerve ν hm.one_lt A) ((extended ν).app A)
  refine ⟨fun A => p28pr_isoOf_tie hm.one_lt E[A] (p28pr_comparison_iso hm.one_lt A),
    fun A => p28pr_isoOf_tie hm.one_lt ((NaturalEta.nerve ν).obj A)
      (p28pr_comparison_iso_nerve ν hm.one_lt A), fun {A B} f =>
      p28pr_isoOf_natural hm.one_lt (p28pr_comparison_iso hm.one_lt A)
        (p28pr_comparison_iso hm.one_lt B) ((N).map f),
    fun {A B} f => p28pr_isoOf_natural hm.one_lt (p28pr_comparison_iso_nerve ν hm.one_lt A)
      (p28pr_comparison_iso_nerve ν hm.one_lt B) ((NaturalEta.nerve ν).map f), key, ?_⟩
  intro A
  have hu : IsIso (DerivedCategory.Q.map (G[m].map ((extended ν).app A))) := by
    have := prime_fibre ν A hm
    infer_instance
  exact p28pr_isIso_of_sq (primeCompletionIsoCanon hm.one_lt A)
    (primeEnlargedCompletionIso ν hm.one_lt A) _ _ hu (key A)

end Stand

section Natural

private theorem p28pr_lift_square {R : Type} [CommRing R] (t : R)
    {X Y Z T : CochainComplex (ModuleCat.{0} R) ℤ}
    (x : ∀ i, IsSMulRegular (X.X i) t) (y : ∀ i, IsSMulRegular (Y.X i) t)
    (z : ∀ i, IsSMulRegular (Z.X i) t) (w : ∀ i, IsSMulRegular (T.X i) t)
    (f : X ⟶ Y) (g : Z ⟶ T) (u : X ⟶ Z) (v : Y ⟶ T)
    (hf : f ≫ v = u ≫ g)
    (p : decalage t Z z ⟶ decalage t T w)
    (hp : ∀ i (a : decalageCycles t Z i),
       ((p.f i).hom a : decalageCycles t T i).val = (g.f i).hom a.val) :
    NaturalEta.lift t x y f ≫ NaturalEta.lift t y w v =
      NaturalEta.lift t x z u ≫ p := by
  ext i a
  apply Subtype.ext
  change (((NaturalEta.lift t y w v).f i).hom
    (((NaturalEta.lift t x y f).f i).hom a) : decalageCycles t T i).val =
    ((p.f i).hom (((NaturalEta.lift t x z u).f i).hom a) : decalageCycles t T i).val
  refine (NaturalEta.lift_val t y w v i _).trans (Eq.trans ?_ (hp i _).symm)
  refine (congrArg (v.f i).hom (NaturalEta.lift_val t x y f i a)).trans ?_
  refine Eq.trans ?_ (congrArg (g.f i).hom (NaturalEta.lift_val t x z u i a)).symm
  exact congrArg (fun q : X ⟶ T => (q.f i).hom a.val) hf

private theorem p28pr_restrict_cycles {R : Type} [CommRing R] {s t a : R} (h : t = s * a)
    {X : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ} (x : decalageCycles t X i) :
    ∃ y : decalageCycles s X i, y.val = x.val := by
  obtain ⟨z, hz⟩ := (mem_decalageCycles_iff t X i _).mp x.property
  refine ⟨⟨x.val, (mem_decalageCycles_iff s X i _).mpr ⟨a • z, ?_⟩⟩, rfl⟩
  rw [← mul_smul, ← h, hz]

private theorem p28pr_across {C : Type*} [Category* C]
    {X Y V W A B : C} (f : X ⟶ Y) (g : V ⟶ W) (u : X ⟶ V) (v : Y ⟶ W)
    (i : A ≅ V) (j : B ≅ W) (p : A ⟶ B)
    (h : f ≫ v = u ≫ g) (e : p ≫ j.hom = i.hom ≫ g) :
    f ≫ (v ≫ j.inv) = (u ≫ i.inv) ≫ p := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e, Iso.inv_hom_id_assoc, h]



local notation "reg[" A "," hm "," hc "]" =>
  (habiro_nerve_regular A (IsPrimePow.one_lt hm) hc)

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. The prime-power comparison for the original complex
`C_ℋ(A)` with its maps named, for `c = [m]_q` or `c = t_m`; it refines `Original.prime_natural` just
as `rational_natural_named` refines `rational_natural`:
* for every cyclotomic completion `C` of `C_ℋ(A)` and every derived décalage `L = Lη_c C` there are an
  isomorphism `e : K(A) ≅ L ⊗ᴸ_ℋ k_m` and an isomorphism `Φ : L ⊗ᴸ_ℋ k_m ≅ Ω^•_{(A ⊗ k_m)/k_m}` with
  `Q(l_A) = e ≫ Φ ≫ Q(ω_A⁻¹) ≫ Q(r_A)`;
* naturality of `K` and `D` as in `Original.prime_natural`;
* for the right leg the isomorphism `θ : Ω^•_{(A ⊗ k_m)/k_m} ≅ (H^•(E_ℋ(A)/t_m), β) ⊗_ℋ k_m`
  satisfies `OrigBetaOnGenerators` (the printed generator formula, transported along
  `Original.extended ν`), `r ≫ γ = ω ≫ θ`, and the left leg sends `x` to `a^n` times its Bockstein
  class;
* the ordinary and the enlarged nerves are tied through the completion units
  (`CompletionUnitsTie`, `prime_completion_units_named`).
Deviation: `C_ℋ(A)` and `Lη` are only recorded by the relations `IsCyclotomicCompletion` and
`IsLEta`, so `e` is existentially quantified; `Φ` is pinned given `e`. -/
theorem prime_natural_named (ν : Enlargement) {m : ℕ} [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : IsCyclOrQInt m c) :
    let k := kₘ[m]
    let t := t[c]
    let G := G[m]
    ∃ (K D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (φ : ∀ A, G.obj (decalage t E[A] reg[A,hm,hc]) ⟶ (K.obj A).extend upN)
      (ω : ∀ A, D.obj A ≅ DR[k,A]) (l : K ⟶ W) (r : D ⟶ W),
      (∀ A, QuasiIso (φ A)) ∧
      (∀ (A : SmoothZ) C L, IsCyclotomicCompletion (derivedTotal habiroData A) C →
        IsLEta t C L →
          ∃ (e : DerivedCategory.Q.obj ((K.obj A).extend upN) ≅
              derivedBaseChange (zetaHom m) L)
            (Φ : derivedBaseChange (zetaHom m) L ≅ DerivedCategory.Q.obj ((DR[k,A]).extend upN)),
            DerivedCategory.Q.map (extendMap (l.app A) upN) =
              e.hom ≫ Φ.hom ≫ DerivedCategory.Q.map (extendMap (ω A).inv upN) ≫
                DerivedCategory.Q.map (extendMap (r.app A) upN)) ∧
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        G.map (NaturalEta.lift t reg[A,hm,hc] reg[B,hm,hc] ((N).map f)) ≫ φ B =
          φ A ≫ extendMap (K.map f) upN ∧
        ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
          v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
            (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
            g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) ∧
      (∃ a : S, c = cycl m * a ∧ evalZeta m a ≠ 0 ∧
        ∀ A : SmoothZ,
          let t₀ := t[cycl m]
          let Z := bockstein t₀ E[A] reg[A,hm,Or.inl rfl]
          ∃ (γ : (W.obj A).extend upN ≅ G.obj Z)
            (β : (DR[k,A]).extend upN ≅ G.obj Z),
            OrigBetaOnGenerators ν A hm β ∧
            extendMap (r.app A) upN ≫ γ.hom = extendMap (ω A).hom upN ≫ β.hom ∧
            let π := φ A ≫ extendMap (l.app A) upN ≫ γ.hom
            ∀ (n : ℕ) (x : decalageCycles t E[A] n),
              ∃ y : decalageCycles t₀ E[A] n, y.val = x.val ∧
                π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
                  (evalZeta m a ^ n) ⊗ₜ[Habiro,zetaHom m]
                    (Submodule.Quotient.mk (p := bocksteinRel t₀ E[A] n) y)) ∧
      (∀ Y : Descent.smoothSchemes.FullSubcategory,
        Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y D)) ∧
      CompletionUnitsTie ν hm := by
  intro k t G
  have hc' : c = qInt m ∨ 1 < m ∧ c = cycl m :=
    hc.elim (fun h => Or.inr ⟨hm.one_lt, h⟩) Or.inl
  obtain ⟨reg, K, D, W, κ, ω, l, r, -, h₂, h₃, h₄, h₅⟩ := rational_natural ν m hc'
  let b (A : SmoothZ) := NaturalEta.lift t reg[A,hm,hc] (reg A) ((extended ν).app A)
  let φ (A : SmoothZ) := G.map (b A) ≫ (κ A).inv
  have q (A : SmoothZ) : QuasiIso (φ A) := by
    have : QuasiIso (G.map (b A)) := prime_eta ν A hm hc
    unfold φ
    infer_instance
  refine ⟨K, D, W, φ, ω, l, r, q, ?_, ?_, h₃, ?_, h₅, prime_completion_units_named ν hm⟩
  · intro A C L hC hL
    obtain ⟨e⟩ := habiro_rational_natural_derived A hm.one_lt hc C L hC hL
    have h : IsIso (DerivedCategory.Q.map (φ A)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (q A)
    have : IsIso (DerivedCategory.Q.map (extendMap (l.app A) upN)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (by have := (h₃ A).1; infer_instance)
    have : IsIso (DerivedCategory.Q.map (extendMap (r.app A) upN)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (by have := (h₃ A).2; infer_instance)
    have : IsIso (DerivedCategory.Q.map (extendMap (ω A).hom upN)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    refine ⟨(asIso (DerivedCategory.Q.map (φ A))).symm ≪≫ e,
      e.symm ≪≫ asIso (DerivedCategory.Q.map (φ A)) ≪≫
        asIso (DerivedCategory.Q.map (extendMap (l.app A) upN)) ≪≫
        (asIso (DerivedCategory.Q.map (extendMap (r.app A) upN))).symm ≪≫
        asIso (DerivedCategory.Q.map (extendMap (ω A).hom upN)), ?_⟩
    have hh : DerivedCategory.Q.map (extendMap (ω A).hom upN) ≫
        DerivedCategory.Q.map (extendMap (ω A).inv upN) = 𝟙 _ := by
      rw [← Functor.map_comp, ← extendMap_comp, Iso.hom_inv_id, extendMap_id,
        CategoryTheory.Functor.map_id]
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc (DerivedCategory.Q.map (extendMap (ω A).hom upN)), hh,
      Category.id_comp, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc]
  · intro A B f
    obtain ⟨u, hu, hκ, hv⟩ := h₂ f
    refine ⟨?_, hv⟩
    apply p28pr_across _ (G.map u) (G.map (b A)) (G.map (b B)) (κ A) (κ B) _ _ hκ
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (p28pr_lift_square t reg[A,hm,hc] reg[B,hm,hc] (reg A) (reg B)
      ((N).map f) (nerveArrow ν f) ((extended ν).app A) ((extended ν).app B)
      ((extended ν).naturality f) u hu)
  · obtain ⟨a, ha, ha', hγ⟩ := h₄ hm.one_lt
    refine ⟨a, ha, ha', ?_⟩
    intro A
    obtain ⟨γ, hr, hπ⟩ := hγ A
    let u := (extended ν).app A
    have hu : QuasiIso (G.map u) := p28pr_of_iso _ (prime_fibre ν A hm)
    let e := bocksteinIsoOfQuasiIso t[cycl m] reg[A,hm,Or.inl rfl]
      (nerve_regular ν A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt) u hu
    refine ⟨γ ≪≫ e.symm, (beta_normalization ν A hm.one_lt).choose ≪≫ e.symm, ?_, ?_, ?_⟩
    · have he : primeBocksteinIso ν A hm = e := rfl
      unfold OrigBetaOnGenerators
      rw [he, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
      exact (beta_normalization ν A hm.one_lt).choose_spec.2.2
    · simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hr]
    · intro π n x
      have hta : t = t[cycl m] * t[a] := by
        change t[c] = _
        rw [ha, map_mul]
      obtain ⟨y, hy⟩ := p28pr_restrict_cycles hta x
      refine ⟨y, hy, ?_⟩
      obtain ⟨z, hz, ez⟩ := hπ n (((b A).f n).hom x)
      have hzy : z.val = u.f n y.val := by
        rw [hy]
        exact hz.trans (NaturalEta.lift_val t reg[A,hm,hc] (reg A) u n x)
      have he := bocksteinIsoOfQuasiIso_hom_tmul t[cycl m] reg[A,hm,Or.inl rfl]
        (nerve_regular ν A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt)
        u hu n (evalZeta m a ^ n) y z hzy
      have eq := congrArg (e.inv.f n).hom (ez.trans he.symm)
      have can := HomologicalComplex.congr_hom e.hom_inv_id (n : ℤ)
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at can
      refine Eq.trans ?_ (ConcreteCategory.congr_hom can _)
      exact eq



end Natural

section Compat

variable {R k : Type} [CommRing R] [CommRing k] (t : R) (f : R →+* k)
local notation "F" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
  (ComplexShape.up ℤ))

/-- The comparison between Bockstein complexes and the two Bockstein-to-cohomology
isomorphisms are compatible with the induced map on cohomology. -/
private theorem p28pr_rho_compat {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (hX : ∀ i, IsSMulRegular (X.X i) t) (hY : ∀ i, IsSMulRegular (Y.X i) t)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (u : X ⟶ Y) (hu : QuasiIso ((F).map u)) (n : ℤ)
    (ρx : ((F).obj (bockstein t X hX)).X n ≅ ((F).obj X).homology n)
    (hρx : ∀ x : decalageCycles t X n, ∃ z : ((F).obj X).cycles n,
      ((F).obj X).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
      ρx.hom ((1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t X n) x)) =
        ((F).obj X).homologyπ n z)
    (ρy : ((F).obj (bockstein t Y hY)).X n ≅ ((F).obj Y).homology n)
    (hρy : ∀ x : decalageCycles t Y n, ∃ z : ((F).obj Y).cycles n,
      ((F).obj Y).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
      ρy.hom ((1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t Y n) x)) =
        ((F).obj Y).homologyπ n z) :
    (bocksteinIsoOfQuasiIso t hX hY f hf u hu).hom.f n ≫ ρy.hom =
      ρx.hom ≫ homologyMap ((F).map u) n := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t X n) q
  obtain ⟨z, hz, hπ⟩ := hρx x
  obtain ⟨w, hw, hπ'⟩ := hρy ⟨(u.f n).hom x.val, map_mem_decalageCycles t u n x⟩
  change ρy.hom ((bocksteinIsoOfQuasiIso t hX hY f hf u hu).hom.f n
    ((1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t X n) x))) =
    (homologyMap ((F).map u) n) (ρx.hom
      ((1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t X n) x)))
  rw [bocksteinIsoOfQuasiIso_hom_tmul t hX hY f hf u hu n 1 x
      ⟨(u.f n).hom x.val, map_mem_decalageCycles t u n x⟩ rfl, hπ]
  refine hπ'.trans ?_
  let r := (F).map u
  have he : cyclesMap r n z = w := by
    apply (ModuleCat.mono_iff_injective (((F).obj Y).iCycles n)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i r n) z).trans ?_
    rw [ModuleCat.comp_apply, hz, hw]
    exact ModuleCat.ExtendScalars.map_tmul f (u.f n) 1 x.val
  have hh' := ConcreteCategory.congr_hom (homologyπ_naturality r n) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he] at hh'
  exact hh'.symm

end Compat

section HodgeTate

variable {R k : Type} [CommRing R] [CommRing k] (t : R) (f : R →+* k)
local notation "F" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
  (ComplexShape.up ℤ))

private theorem p28pr_epi {X : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : ∀ i, IsSMulRegular (X.X i) t)
    {W : CochainComplex (ModuleCat.{0} k) ℤ}
    (p : (F).obj (decalage t X h) ⟶ W)
    (γ : W ≅ (F).obj (bockstein t X h)) (n : ℤ)
    (hp : ∀ x : decalageCycles t X n,
      (p ≫ γ.hom).f n ((1 : k) ⊗ₜ[R,f] x) =
        (1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t X n) x)) :
    Epi (p.f n) := by
  have hep : Epi ((p ≫ γ.hom).f n) := by
    constructor
    intro Z a b he
    apply ModuleCat.ExtendScalars.hom_ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t X n) q
    refine (congrArg a (hp x).symm).trans ?_
    exact (ConcreteCategory.congr_hom he _).trans (congrArg b (hp x))
  exact (epi_comp_iff_of_isIso (p.f n) (γ.hom.f n)).mp hep

private theorem p28pr_commute {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : ∀ i, IsSMulRegular (X.X i) t) (j : ∀ i, IsSMulRegular (Y.X i) t)
    (u : X ⟶ Y) {W V : CochainComplex (ModuleCat.{0} k) ℤ} (v : W ⟶ V)
    (p : (F).obj (decalage t X h) ⟶ W) (q : (F).obj (decalage t Y j) ⟶ V)
    (hpq : (F).map (NaturalEta.lift t h j u) ≫ q = p ≫ v)
    (n : ℤ) (ep : Epi (p.f n)) (a : W.X n ≅ ((F).obj X).homology n)
    (b : V.X n ≅ ((F).obj Y).homology n)
    (ha : ∀ x : decalageCycles t X n, ∃ z : ((F).obj X).cycles n,
        ((F).obj X).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
        (p.f n ≫ a.hom) ((1 : k) ⊗ₜ[R,f] x) = ((F).obj X).homologyπ n z)
    (hb : ∀ x : decalageCycles t Y n, ∃ z : ((F).obj Y).cycles n,
        ((F).obj Y).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
        (q.f n ≫ b.hom) ((1 : k) ⊗ₜ[R,f] x) = ((F).obj Y).homologyπ n z) :
    v.f n ≫ b.hom = a.hom ≫ homologyMap ((F).map u) n := by
  apply (cancel_epi (p.f n)).mp
  have hh := HomologicalComplex.congr_hom hpq n
  rw [comp_f, comp_f] at hh
  rw [← Category.assoc, ← hh, Category.assoc, ← Category.assoc (p.f n)]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let y := ((NaturalEta.lift t h j u).f n).hom x
  obtain ⟨z, hz, hπ⟩ := ha x
  obtain ⟨w, hw, hπ'⟩ := hb y
  let r := (F).map u
  have he : cyclesMap r n z = w := by
    apply (ModuleCat.mono_iff_injective (((F).obj Y).iCycles n)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i r n) z).trans ?_
    rw [ModuleCat.comp_apply, hz, hw]
    exact (ModuleCat.ExtendScalars.map_tmul f (u.f n) 1 x.val).trans
      (congrArg (fun a => (1 : k) ⊗ₜ[R,f] a) (NaturalEta.lift_val t h j u n x).symm)
  have hh' := ConcreteCategory.congr_hom (homologyπ_naturality r n) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he] at hh'
  exact hπ'.trans (hh'.symm.trans (congrArg (homologyMap r n) hπ.symm))

end HodgeTate

private theorem p28pr_move_degree {k : Type} [CommRing k]
    {D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (r : D ⟶ W)
    (hr : ∀ A, IsIso (extendMap (r.app A) upN))
    (n : ℕ) (H : SmoothZ ⥤ ModuleCat.{0} k)
    (e : ∀ A, ((W.obj A).extend upN).X (n : ℤ) ≅ H.obj A)
    (he : ∀ {A B : SmoothZ} (f : A ⟶ B),
      (extendMap (W.map f) upN).f n ≫ (e B).hom = (e A).hom ≫ H.map f) :
    ∃ a : ∀ A, (D.obj A).X n ≅ H.obj A,
      (∀ A, (a A).hom = ((D.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv ≫
        (extendMap (r.app A) upN).f n ≫ (e A).hom) ∧
      ∀ {A B : SmoothZ} (f : A ⟶ B),
        (D.map f).f n ≫ (a B).hom = (a A).hom ≫ H.map f := by
  let j (A : SmoothZ) := (D.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl
  let r' (A : SmoothZ) := extendMap (r.app A) upN
  have hi (A : SmoothZ) : IsIso (r' A) := hr A
  refine ⟨fun A => (j A).symm ≪≫ asIso ((r' A).f n) ≪≫ e A, fun A => rfl, ?_⟩
  intro A B f
  have h : extendMap (D.map f) upN ≫ r' B = r' A ≫ extendMap (W.map f) upN := by
    unfold r'
    rw [← extendMap_comp, ← extendMap_comp, r.naturality]
  have he' := HomologicalComplex.congr_hom h n
  rw [comp_f, comp_f] at he'
  have hj : (D.map f).f n ≫ (j B).inv =
      (j A).inv ≫ (extendMap (D.map f) upN).f n := by
    rw [extendMap_f _ upN (i := n) (i' := (n : ℤ)) rfl]
    exact (Iso.inv_hom_id_assoc (j A) _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [← Category.assoc, hj, Category.assoc, ← Category.assoc _ ((r' B).f n), he']
  simp only [Category.assoc, he f]


section Abstract

private theorem p28pr_inv_square {C : Type*} [Category* C] {a b c d : C}
    (εA : a ≅ c) (εB : b ≅ d) (g : a ⟶ b) (h : c ⟶ d) (H : g ≫ εB.hom = εA.hom ≫ h) :
    εA.inv ≫ g = h ≫ εB.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← H]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem p28pr_chain {C : Type*} [Category* C]
    {P₁ P₂ Q₁ Q₂ R₁ R₂ S₁ S₂ T₁ T₂ : C}
    {pf : P₁ ⟶ P₂} {e₁ : P₁ ⟶ Q₁} {e₂ : P₂ ⟶ Q₂} {qg : Q₁ ⟶ Q₂} {hmap : R₁ ⟶ R₂}
    {fac₁ : Q₁ ⟶ R₁} {fac₂ : Q₂ ⟶ R₂} {a₁ : R₁ ⟶ S₁} {a₂ : R₂ ⟶ S₂} {df : S₁ ⟶ S₂}
    {w₁ : S₁ ⟶ T₁} {w₂ : S₂ ⟶ T₂} {w₁' : T₁ ⟶ S₁}
    (h₁ : pf ≫ e₂ = e₁ ≫ qg) (h₂ : qg ≫ fac₂ = fac₁ ≫ hmap) (h₃ : hmap ≫ a₂ = a₁ ≫ df)
    (hω : w₁ ≫ w₁' = 𝟙 _) :
    pf ≫ (e₂ ≫ fac₂ ≫ a₂ ≫ w₂) = (e₁ ≫ fac₁ ≫ a₁ ≫ w₁) ≫ (w₁' ≫ df ≫ w₂) := by
  rw [← Category.assoc pf e₂, h₁]
  simp only [Category.assoc]
  rw [← Category.assoc qg fac₂, h₂]
  simp only [Category.assoc]
  rw [← Category.assoc hmap a₂, h₃]
  simp only [Category.assoc]
  rw [← Category.assoc w₁ w₁', hω]
  simp only [Category.id_comp]

end Abstract

section Main

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. Natural Hodge–Tate isomorphism for the original
complex at `m = p^a`, in every degree `n`, defined directly on the functor
`habiroCohomology ⋙ derivedBaseChange (zetaHom m)` (the completed affine functor `C_ℋ`):
`Ψ_A : H^n(C_ℋ(A) ⊗ᴸ_ℋ k_m) ≅ Ω^n_{(A ⊗ k_m)/k_m}`, with
* naturality: for every `f : A → B` there is a cochain map `v` of de Rham complexes, given on
  generators by pullback of forms `b da₁ ∧ … ∧ daₙ ↦ f(b) df(a₁) ∧ … ∧ df(aₙ)`, with
  `H^n(C_ℋ(f) ⊗ᴸ k_m) ≫ Ψ_B = Ψ_A ≫ v`;
* the specialized ordinary nerve is tied to `habiroCohomology` through the completion unit
  `habiroCohomologyUnit` (the identification `H^n(C_ℋ(A) ⊗ᴸ k_m) ≅ H^n(E_ℋ(A) ⊗_ℋ k_m)` is
  `primeCompletionIso`);
* the printed generator pin: for `α = a₀ da₁ ∧ … ∧ daₙ` (labels of a generating set `V`),
  `Ψ_A⁻¹ α` is the class of a cycle `z` of `E_ℋ(A) ⊗_ℋ k_m` which `Original.extended ν` carries to
  `1 ⊗ x`, for the explicit divided-difference cochain `x` of the enlargement.
Refines `Original.prime_hodge_tate_natural`.
Deviation: see `OrigBetaOnGenerators`; the map `v` is given by an existential statement, it is
unique because forms are generated by the elements `b da₁ ∧ … ∧ daₙ`. -/
theorem prime_hodgeTate_natural_named (ν : Enlargement) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) (n : ℕ) :
    let k := kₘ[m]
    let t := t[cycl m]
    let L := (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor
    let F := habiroCohomology ⋙ L
    ∃ Ψ : ∀ A : SmoothZ,
        (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).obj (F.obj A) ≅ (DR[k,A]).X n,
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        ∃ v : DR[k,A] ⟶ DR[k,B],
          (∀ (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
                (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
          (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map (F.map f) ≫ (Ψ B).hom =
            (Ψ A).hom ≫ v.f n) ∧
      ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : Fin (n+1) → Fin V.val.card),
        let a := fun l => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j l)).val
        let α : (DR[k,A]).X n := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
          (fun l => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (a l.succ))
        let Y := labelPower ν A V n m
        let U := (stage A V).blocks n
        ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t En[ν,A] n)
          (z : (G[m].obj E[A]).cycles n),
          (∀ l, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u l =
            Y l.succ (j l.succ) - Y l.castSucc (j l.succ)) ∧
          x.val = stageClass ν A V n (Y 0 (j 0) * ∏ l, u l) ∧
          (G[m].map ((extended ν).app A)).f n ((G[m].obj E[A]).iCycles n z) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
          (Ψ A).inv α = (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map
            (primeCompletionIso hm.one_lt A).hom
            (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (n : ℤ)).inv.app
              (G[m].obj E[A])) ((G[m].obj E[A]).homologyπ n z)) := by
  intro k t L F
  have hc : IsCyclOrQInt m (cycl m) := Or.inl rfl
  obtain ⟨K, D, W, φ, ω, l, r, hφ, -, hf, hqi, ⟨a, ha, -, hγ⟩, -, -⟩ :=
    prime_natural_named ν hm hc
  have ha1 : a = 1 :=
    mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero m ℤ) (ha.symm.trans (mul_one _).symm)
  subst ha1
  choose γ β hβpin hβ hp using hγ
  have hr (A : SmoothZ) : IsIso (extendMap (r.app A) upN) := by
    have hi : IsIso (extendMap (ω A).hom upN) :=
      inferInstanceAs (IsIso ((ComplexShape.embeddingUpNat.extendFunctor _).map (ω A).hom))
    exact IsIso.of_isIso_fac_right (hβ A)
  let p (A : SmoothZ) := φ A ≫ extendMap (l.app A) upN
  let reg (A : SmoothZ) := habiro_nerve_regular A hm.one_lt hc
  have proj (A : SmoothZ) (x : decalageCycles t E[A] n) :
      (p A ≫ (γ A).hom).f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
        (1 : k) ⊗ₜ[Habiro,zetaHom m] (Submodule.Quotient.mk (p := bocksteinRel t E[A] n) x) := by
    obtain ⟨y, hy, ey⟩ := hp A n x
    have he : y = x := Subtype.ext hy
    subst y
    rw [map_one, one_pow] at ey
    unfold p
    rw [Category.assoc]
    exact ey
  have ep (A : SmoothZ) : Epi ((p A).f n) :=
    p28pr_epi t (zetaHom m) (reg A) (p A) (γ A) n (proj A)
  have hρ := fun A : SmoothZ => bockstein_flat_specialization t E[A] (reg A) (zetaHom m)
    (zetaHom_flat_factor hm.one_lt) n
  choose ρ hρ' using hρ
  let e (A : SmoothZ) := (HomologicalComplex.eval _ _ (n : ℤ)).mapIso (γ A) ≪≫ ρ A
  have he (A : SmoothZ) (x : decalageCycles t E[A] n) : ∃ z : ((G[m]).obj E[A]).cycles n,
      ((G[m]).obj E[A]).iCycles n z = (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
      ((p A).f n ≫ (e A).hom) ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
        ((G[m]).obj E[A]).homologyπ n z := by
    obtain ⟨z, hz, hπ⟩ := hρ' A x
    exact ⟨z, hz, (congrArg (ρ A).hom (proj A x)).trans hπ⟩
  let X := N ⋙ G[m]
  let H := X ⋙ homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) (n : ℤ)
  have hnat : ∀ {A B : SmoothZ} (f : A ⟶ B),
      (extendMap (W.map f) upN).f n ≫ (e B).hom = (e A).hom ≫ H.map f := by
    intro A B f
    have hh : G[m].map (NaturalEta.lift t (reg A) (reg B) ((N).map f)) ≫ p B =
        p A ≫ extendMap (W.map f) upN := by
      unfold p
      rw [← Category.assoc, (hf f).1, Category.assoc, Category.assoc,
        ← extendMap_comp, ← extendMap_comp, l.naturality]
    exact p28pr_commute t (zetaHom m) (reg A) (reg B) ((N).map f) (extendMap (W.map f) upN)
      (p A) (p B) hh n (ep A) (e A) (e B) (he A) (he B)
  obtain ⟨aa, haa, hnat'⟩ := p28pr_move_degree r hr n H e hnat
  let Ψ (A : SmoothZ) : (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).obj (F.obj A) ≅
      (DR[k,A]).X n :=
    (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).mapIso
        (primeCompletionIso hm.one_lt A).symm ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (n : ℤ)).app
        (G[m].obj E[A]) ≪≫
      (aa A).symm ≪≫ (HomologicalComplex.eval _ _ n).mapIso (ω A)
  refine ⟨Ψ, fun {A B} f => ⟨(ω A).inv ≫ D.map f ≫ (ω B).hom, fun b x => (hf f).2 n b x, ?nat⟩,
    ?pin⟩
  case nat =>
    have h1 := p28pr_inv_square (primeCompletionIso hm.one_lt A) (primeCompletionIso hm.one_lt B)
      (DerivedCategory.Q.map (G[m].map ((N).map f))) (F.map f)
      (primeCompletionIso_natural hm.one_lt f)
    have h2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (n : ℤ)).hom.naturality
      (G[m].map ((N).map f))
    have h3 := p28pr_inv_square (aa A) (aa B) ((D.map f).f n) (H.map f) (hnat' f)
    have hω : (ω A).hom.f n ≫ (ω A).inv.f n = 𝟙 _ := by rw [← comp_f, Iso.hom_inv_id, id_f]
    have h1' : (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map (F.map f) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map
          (primeCompletionIso hm.one_lt B).inv =
        (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map
          (primeCompletionIso hm.one_lt A).inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map
          (DerivedCategory.Q.map (G[m].map ((N).map f))) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ h1.symm
    exact p28pr_chain h1' h2 h3.symm hω

  case pin =>
    intro A V j
    have hu : IsIso (G[m].map ((extended ν).app A)) := prime_fibre ν A hm
    obtain ⟨θν, -, h2, -⟩ := beta_normalization ν A hm.one_lt
    obtain ⟨ρν, hρν⟩ := h2 (n : ℤ)
    have hquasi : QuasiIso (G[m].map ((extended ν).app A)) := p28pr_of_iso _ hu
    have hcompat := p28pr_rho_compat t[cycl m] (zetaHom m) (reg A)
      (nerve_regular ν A hm.one_lt (Or.inl rfl)) (zetaHom_flat_factor hm.one_lt)
      ((extended ν).app A) hquasi (n : ℤ) (ρ A) (hρ' A) ρν hρν
    obtain ⟨u', x, hu1, hx, hθ⟩ := hβpin A V n j m (Or.inl ⟨rfl, Or.inl hm⟩)
    obtain ⟨zν, hz1, hz2⟩ := hρν x
    obtain ⟨z, hz3, hz4⟩ := p28pr_cycle_transport (G[m].map ((extended ν).app A)) (n : ℤ) zν
    refine ⟨u', x, z, hu1, hx, hz3.trans hz1, ?_⟩
    have key : ∀ α' : (DR[k,A]).X n, (Ψ A).inv α' =
        (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).map
          (primeCompletionIso hm.one_lt A).hom
          (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) (n : ℤ)).inv.app
            (G[m].obj E[A])) ((aa A).hom ((ω A).inv.f n α'))) := fun _ => rfl
    refine (key _).trans (congrArg _ (congrArg _ ?_))
    have e1 : ∀ α' : (DR[k,A]).X n, (aa A).hom ((ω A).inv.f n α') =
        (ρ A).hom ((β A).hom.f n
          (((DR[k,A]).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv α')) := by
      intro α'
      have hβ' := ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (hβ A) (n : ℤ))
        (((D.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv ((ω A).inv.f n α'))
      rw [comp_f, comp_f, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hβ'
      have e2 : (extendMap (ω A).hom upN).f n
          (((D.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv ((ω A).inv.f n α')) =
          ((DR[k,A]).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv α' := by
        have hωi : ∀ y, (ω A).hom.f n ((ω A).inv.f n y) = y := fun y =>
          ConcreteCategory.congr_hom (by rw [← comp_f, Iso.inv_hom_id, id_f] :
            (ω A).inv.f n ≫ (ω A).hom.f n = 𝟙 _) y
        rw [extendMap_f _ upN (i := n) (i' := (n : ℤ)) rfl, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, hωi]
      rw [haa A]
      exact congrArg (ρ A).hom (hβ'.trans (congrArg _ e2))
    have fin : ∀ α' : (DR[k,A]).X n,
        (primeBocksteinIso ν A hm).hom.f n ((β A).hom.f n
          (((DR[k,A]).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv α')) =
          (1 : k) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel t En[ν,A] n) x) →
        (ρ A).hom ((β A).hom.f n
          (((DR[k,A]).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv α')) =
          (G[m].obj E[A]).homologyπ n z := by
      intro α' hα'
      have h5 := ConcreteCategory.congr_hom hcompat ((β A).hom.f n
        (((DR[k,A]).extendXIso upN (i := n) (i' := (n : ℤ)) rfl).inv α'))
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h5
      have h6 := (h5.symm.trans (congrArg ρν.hom hα')).trans hz2
      have h7 := h6.trans hz4.symm
      have : IsIso (homologyMap (G[m].map ((extended ν).app A)) (n : ℤ)) :=
        (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).map_isIso _
      exact (ModuleCat.mono_iff_injective (homologyMap (G[m].map ((extended ν).app A))
        (n : ℤ))).mp inferInstance h7
    exact (e1 _).trans (fin _ hθ)

end Main

section Characterizations

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 77. Characterization of `primeBocksteinIso` on
generators: `a ⊗ [x] ↦ a ⊗ [u x]`, for `u = Original.extended ν`, whenever `y` is a decalage
cycle of the enlargement with `y = u x`. -/
theorem primeBocksteinIso_hom_tmul (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) (i : ℤ) (a : kₘ[m])
    (x : decalageCycles t[cycl m] E[A] i) (y : decalageCycles t[cycl m] En[ν,A] i)
    (hy : y.val = ((extended ν).app A).f i x.val) :
    (primeBocksteinIso ν A hm).hom.f i
        (a ⊗ₜ[Habiro, zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] E[A] i) x)) =
      a ⊗ₜ[Habiro, zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel t[cycl m] En[ν,A] i) y) :=
  bocksteinIsoOfQuasiIso_hom_tmul t[cycl m] (habiro_nerve_regular A hm.one_lt (Or.inl rfl))
    (nerve_regular ν A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt)
    ((extended ν).app A) (p28pr_of_iso _ (prime_fibre ν A hm)) i a x y hy

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The components of `primeCompletionNatIso` are
`primeCompletionIso`. -/
theorem primeCompletionNatIso_hom_app {m : ℕ} [NeZero m] (hm : 1 < m) (A : SmoothZ) :
    (primeCompletionNatIso hm).hom.app A = (primeCompletionIso hm A).hom := by rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. `primeCompletionIsoCanon` is characterized by the
completion unit `cyclotomicCompletionUnit`. -/
theorem primeCompletionIsoCanon_unit (ν : Enlargement) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) (A : SmoothZ) :
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app E[A] ≫
          (primeCompletionIsoCanon hm.one_lt A).hom =
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (cyclotomicCompletionUnit.app (derivedTotal habiroData A)) :=
  (prime_completion_units_named ν hm).1 A

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. `primeEnlargedCompletionIso` is characterized by the
completion unit `cyclotomicCompletionUnit`. -/
theorem primeEnlargedCompletionIso_unit (ν : Enlargement) {m : ℕ} [NeZero m]
    (hm : IsPrimePow m) (A : SmoothZ) :
    (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app
          ((NaturalEta.nerve ν).obj A) ≫ (primeEnlargedCompletionIso ν hm.one_lt A).hom =
        (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).functor.map
          (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A)) :=
  (prime_completion_units_named ν hm).2.1 A

end Characterizations

section Witness

/-- Paper: Complete Theorem I.3.1.3.1, pp. 76–78. Non-vacuity at `m = 2`, `A = ℤ`: the hypotheses
of the named statements are satisfiable (`2` is a prime power, `ℤ` is smooth over `ℤ` with the
generating set `{1}`, the completed complex `habiroCohomology.obj ℤ` is a cyclotomic completion of
`C_ℋ(ℤ)`), the label quantifiers of the generator pins range over a nonempty type, and the
generator isomorphism of c5 exists. -/
theorem prime_named_witness (ν : Enlargement) :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* ℤ) (hm : IsPrimePow 2) (V : generatingSets A.obj),
      0 < V.val.card ∧ Nonempty (Fin 1 → Fin V.val.card) ∧
      IsCyclotomicCompletion (derivedTotal habiroData A) (habiroCohomology.obj A) ∧
      (∃ θ, OrigBetaOnGenerators ν A hm θ) := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, (inferInstance : Algebra.Smooth ℤ ℤ)⟩
  have hm : IsPrimePow 2 := Nat.prime_two.isPrimePow
  let V : generatingSets A.obj := ⟨{1}, by
    change Algebra.adjoin ℤ (({1} : Finset ℤ) : Set ℤ) = ⊤
    simp⟩
  refine ⟨A, RingEquiv.refl _, hm, V, ?_, ?_, habiroCohomology_isCyclotomicCompletion A,
    prime_bockstein_eq_deRham_named ν A hm⟩
  · change 0 < ({1} : Finset ℤ).card
    simp
  · exact ⟨fun _ => ⟨0, by change 0 < ({1} : Finset ℤ).card; simp⟩⟩

end Witness

end Masullo.ADII.Hab.Original
