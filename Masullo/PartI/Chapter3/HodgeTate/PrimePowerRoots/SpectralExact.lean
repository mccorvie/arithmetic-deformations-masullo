module

public import Masullo.PartI.Chapter2.CrystallineSite.Cohomology
public import Masullo.PartI.Chapter2.CrystallineSite.Example
public import Masullo.PartI.Chapter2.Globalisation.Topologies
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralExact_Imports

/-! # The Hodge–Tate spectral sequence of the `q`-crystalline site (Complete §I.3.1.4, p. 81)

Proposition I.3.1.4.2 has two sentences. The first is the spectral sequence (I.3.1.4.7) for the étale
hypercohomology `C^et_ℋ(X)`; it is `hodgeTate_spectralSequence` in `Spectral.lean`. This file states
the second sentence (clause c3): "The same assertion holds with the hypercohomology of `𝒪_{q,X}` on
`Cris_q(X)`."

* `hodgeTateSiteTarget` is the abutment `H^d(RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O)`. The cohomology is
  `CrystallineSite.cohomology X`, the derived global sections over `ℋ` of the structure sheaf on the
  site `CrisQ X` of Definition I.2.1.1.1. No completion enters.
* `isIso_localFibre_siteToZariski` and `isIso_localFibre_zariskiToEtale` are the first sentence of the
  printed proof: by Theorem I.2.3.3.1 with `c = t_p` the maps of (I.2.3.1.3) are isomorphisms after
  `⊗ᴸ_ℋ O`.
* `hodgeTate_spectralSequence_site_etale`: one spectral sequence converges to both abutments, and the
  two filtrations correspond under the map induced by (I.2.3.1.3).
* `hodgeTate_spectralSequence_site` is the clause.
* `hodgeTateSiteTarget_affine` and `hodgeTateSiteTarget_line` compute the abutment on affine schemes
  and show that it is nonzero in degrees `0` and `1` for `X = Spec(ℤ[x])`.

The naturality in `X` of either spectral sequence (clause c2 for the first sentence) is not stated
here: it needs the pullbacks of the groups `H^i(X_O, Ω^j_{X_O/O})` for arbitrary maps of schemes.
`isIso_localFibre_naturalValues` compares the pullbacks on the two abutments. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits AlgebraicGeometry Masullo.ADII.Affine Masullo.Complete
  Masullo.Complete.Globalisation
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "t[" c "]" => algebraMap S Habiro c
local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) i

/-! ### The abutment -/

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, second sentence (clause c3). The abutment group
`H^d(RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O)`: the hypercohomology of the structure sheaf `𝒪_{q,X}` on the
`q`-crystalline site `Cris_q(X)` of Definition I.2.1.1.1, in the derived category of `ℋ`-modules,
followed by derived base change along the point `q ↦ ζ_p` of `ℋ` with values in
`O = ℤ_(p)[ζ_p]`. -/
@[expose] def hodgeTateSiteTarget (p : Nat.Primes) (n : ℕ) [NeZero n] (X : SmSch) (d : ℕ) :
    ModuleCat.{0} (localCycl p n) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
    (localFibre p n (DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X)))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, second sentence (clause c3). The abutment is the
homology of `RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O`, where `RΓ` is the right derived functor of global sections
of sheaves of `ℋ`-modules on `Cris_q(X)`, applied to the structure sheaf in degree zero. -/
theorem hodgeTateSiteTarget_def (p : Nat.Primes) (n : ℕ) [NeZero n] (X : SmSch) (d : ℕ) :
    hodgeTateSiteTarget p n X d =
      (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
        (localFibre p n (DerivedCategory.Plus.ι.obj
          ((Foundations.ChartSite.derivedGlobalSections Habiro (CrystallineSite.topology X)).obj
            (DerivedCategory.Plus.Q.obj
              (Foundations.ChartSite.inDegreeZero (CrystallineSite.structureSheaf X)))))) := by rfl

/-! ### The comparison of the two abutments -/

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. The localized fibre `K ↦ K ⊗ᴸ_ℋ O` as a functor. -/
@[expose] def localFibreFunctor (p : Nat.Primes) (n : ℕ) [NeZero n] :
    D ⥤ DerivedCategory (ModuleCat.{0} (localCycl p n)) :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} (localPoint p n)).functor

/-- Paper: Complete Equation (I.3.1.4.2), p. 79. On objects `localFibreFunctor` is `localFibre`. -/
theorem localFibreFunctor_obj (p : Nat.Primes) (n : ℕ) [NeZero n] (K : D) :
    (localFibreFunctor p n).obj K = localFibre p n K := by rfl

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81. A map of `D(ℋ)` which is an isomorphism after
derived reduction modulo `t = Φ_n(q)`, `n > 1`, is an isomorphism after `⊗ᴸ_ℋ O`, since the point
`q ↦ ζ_n` kills `t`. -/
theorem isIso_localFibre_map (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) {K L : D} (u : K ⟶ L)
    (hu : IsIso ((derivedReduction t[cycl n]).map u)) : IsIso ((localFibreFunctor p n).map u) :=
  TaylorBaseChange.isIso_extend_of_reduction (localPoint p n) t[cycl n]
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)).left
    ((localPoint_algebraMap p n (cycl n)).trans (evalLocal_cycl p n)) u hu

section Comparison

variable {X : SmSch} (T : ThreeValues X)

private theorem sw327_34_cycl_mem {p : Nat.Primes} {n : ℕ} (hn : n = p.val) :
    cycl n ∈ primePowerScalars := by
  have h := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
  rwa [pow_one, ← hn] at h

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81, first sentence, from Theorem I.2.3.3.1 with
`c = t_p`. The map `RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X)` of (I.2.3.1.3) is an isomorphism after `⊗ᴸ_ℋ O`. -/
theorem isIso_localFibre_siteToZariski (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    IsIso ((localFibreFunctor p n).map T.siteToZariski) :=
  isIso_localFibre_map p n (hn ▸ p.property.one_lt) _
    (siteToZariski_reduction T (sw327_34_cycl_mem hn))

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81, first sentence, from Theorem I.2.3.3.1 with
`c = t_p`. The map `C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` of (I.2.3.1.3) is an isomorphism after `⊗ᴸ_ℋ O`. -/
theorem isIso_localFibre_zariskiToEtale (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    IsIso ((localFibreFunctor p n).map T.zariskiToEtale) :=
  isIso_localFibre_map p n (hn ▸ p.property.one_lt) _
    (zariskiToEtale_reduction T (sw327_34_cycl_mem hn))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The map of abutments
`H^d(RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O) ⟶ H^d(C^et_ℋ(X) ⊗ᴸ_ℋ O)` induced by the composite
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` of (I.2.3.1.3). The models `T` compute the three values,
`a` identifies the first with the cohomology of the site (Theorem I.2.1.2.1) and `b` identifies the
third with the étale sections used in `hodgeTateTarget`. -/
@[expose] def hodgeTateTargetMap (p : Nat.Primes) (n : ℕ) [NeZero n]
    (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X) ≅ T.site.sections)
    (b : T.et.sections ≅ (Descent.etaleSections X habiroCohomologyShifted)⟦(1 : ℤ)⟧) (d : ℕ) :
    hodgeTateSiteTarget p n X d ⟶ hodgeTateTarget p n X d :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).map
    ((localFibreFunctor p n).map (a.hom ≫ (T.siteToZariski ≫ T.zariskiToEtale) ≫ b.hom))

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81, first sentence. The two abutments agree: the
map of `hodgeTateTargetMap` is an isomorphism in every degree. -/
theorem isIso_hodgeTateTargetMap (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X) ≅ T.site.sections)
    (b : T.et.sections ≅ (Descent.etaleSections X habiroCohomologyShifted)⟦(1 : ℤ)⟧) (d : ℕ) :
    IsIso (hodgeTateTargetMap T p n a b d) := by
  have h₁ := isIso_localFibre_siteToZariski T p n hn
  have h₂ := isIso_localFibre_zariskiToEtale T p n hn
  let G := localFibreFunctor p n
  let e := G.mapIso a ≪≫ (@asIso _ _ _ _ (G.map T.siteToZariski) h₁ ≪≫
    @asIso _ _ _ _ (G.map T.zariskiToEtale) h₂) ≪≫ G.mapIso b
  have h : e.hom = G.map (a.hom ≫ (T.siteToZariski ≫ T.zariskiToEtale) ≫ b.hom) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    rfl
  have hi : IsIso (G.map (a.hom ≫ (T.siteToZariski ≫ T.zariskiToEtale) ≫ b.hom)) :=
    h ▸ e.isIso_hom
  exact @Functor.map_isIso _ _ _ _ _ _ (DerivedCategory.homologyFunctor _ (d : ℤ)) _ hi

/-- Paper: Complete Proposition I.3.1.4.2 (proof), p. 81, first sentence, for functors of `X`. Let `N` be
the three values of (I.2.3.1.3) as functors of the smooth scheme `X`, with their pullback maps. The
natural map from the value of the site to the étale value is an isomorphism of functors after
`⊗ᴸ_ℋ O`. So the two abutments agree compatibly with pullbacks, and a natural form of the spectral
sequence for either of them gives one for the other. -/
theorem isIso_localFibre_naturalValues (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (N : UncompletedCrystalline.NaturalValues) :
    IsIso (Functor.whiskerRight (N.u ≫ N.v) (localFibreFunctor p n)) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro Y
  obtain ⟨T⟩ := exists_threeValues Y.unop
  have h : N.u.app Y ≫ N.v.app Y =
      (N.i Y.unop T).hom ≫ T.siteToZariski ≫ T.zariskiToEtale ≫ (N.k Y.unop T).inv := by
    rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    refine (congrArg (N.u.app Y ≫ ·) (N.v_comm Y.unop T)).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ T.zariskiToEtale) (N.u_comm Y.unop T)
  have := isIso_localFibre_siteToZariski T p n hn
  have := isIso_localFibre_zariskiToEtale T p n hn
  change IsIso ((localFibreFunctor p n).map (N.u.app Y ≫ N.v.app Y))
  rw [h, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

end Comparison

/-! ### Proposition I.3.1.4.2 for the `q`-crystalline site -/

section Transport

variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (φ : M ⟶ N)

/-- The graded pieces of a filtration are unchanged under an isomorphism of modules. -/
private theorem sw327_34_graded (hφ : IsIso φ) (P Q : Submodule R N) :
    Nonempty (ModuleCat.of R (P ⧸ Q.comap P.subtype) ≅
      ModuleCat.of R (P.comap φ.hom ⧸ (Q.comap φ.hom).comap (P.comap φ.hom).subtype)) := by
  let e : M ≃ₗ[R] N := (asIso φ).toLinearEquiv
  let f : P.comap φ.hom ≃ₗ[R] P := e.ofSubmodule' P
  refine ⟨(LinearEquiv.toModuleIso (Submodule.Quotient.equiv _ _ f ?_)).symm⟩
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    have h : φ.hom (f.symm y).val = y.val := congrArg Subtype.val (f.apply_symm_apply y)
    change φ.hom (f.symm y).val ∈ Q
    rw [h]
    exact hy

end Transport

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, both sentences: "The same assertion holds with the
hypercohomology of `𝒪_{q,X}` on `Cris_q(X)`." One spectral sequence `E` with
`E_2^{i,j} = H^i(X_O, Ω^j_{X_O/O}) ⊗_O L^{⊗(−j)}` converges to the cohomology of
`C^et_ℋ(X) ⊗ᴸ_ℋ O` and to that of `RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O`. For every choice `T` of models of the three values of
(I.2.3.1.3), the map of abutments `hodgeTateTargetMap` induced by
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` is an isomorphism, and the finite filtration of the abutment
of the site is the inverse image of that of the étale abutment. The associated graded modules of both
are the stable page.

The identifications `a` of `T.site.sections` with the cohomology of the site and `b` of
`T.et.sections` with the étale sections are those of `threeValues_site_iso` and
`et_iso_etaleSections`. -/
theorem hodgeTate_spectralSequence_site_etale (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (X : SmSch) (hX : QuasiCompact (specZIsTerminal.from X.obj)) (T : ThreeValues X) :
    let O := localCycl p n
    ∃ (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X) ≅ T.site.sections)
      (b : T.et.sections ≅ (Descent.etaleSections X habiroCohomologyShifted)⟦(1 : ℤ)⟧)
      (E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ hodgeTateTerm p n X.obj i j)) ∧
      ∀ d : ℕ, IsIso (hodgeTateTargetMap T p n a b d) ∧
        ∃ F : ℕ → Submodule O (hodgeTateTarget p n X d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
          let F' := fun i => (F i).comap (hodgeTateTargetMap T p n a b d).hom
          Antitone F' ∧ F' 0 = ⊤ ∧ F' (d+1) = ⊥ ∧
          ∀ i j : ℕ, i + j = d →
            Nonempty ((E.page (d+2)).X (i, j) ≅
              ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) ∧
            Nonempty ((E.page (d+2)).X (i, j) ≅
              ModuleCat.of O (F' i ⧸ (F' (i+1)).comap (F' i).subtype)) := by
  intro O
  obtain ⟨a⟩ := CrystallineSite.threeValues_site_iso X T
  obtain ⟨b⟩ := T.et_iso_etaleSections
  obtain ⟨E, hE, hF⟩ := hodgeTate_spectralSequence p n hn X hX
  refine ⟨a.symm, b, E, hE, fun d => ?_⟩
  have hi := isIso_hodgeTateTargetMap T p n hn a.symm b d
  refine ⟨hi, ?_⟩
  obtain ⟨F, hanti, h0, h1, hgr⟩ := hF d
  refine ⟨F, hanti, h0, h1, fun i j hij => Submodule.comap_mono (hanti hij), ?_, ?_, ?_⟩
  · change (F 0).comap _ = ⊤
    rw [h0, Submodule.comap_top]
  · change (F (d+1)).comap _ = ⊥
    rw [h1, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  · intro i j hij
    obtain ⟨g⟩ := hgr i j hij
    obtain ⟨g'⟩ := sw327_34_graded (hodgeTateTargetMap T p n a.symm b d) hi (F i) (F (i+1))
    exact ⟨⟨g⟩, ⟨g ≪≫ g'⟩⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, second sentence (clause c3): "The same assertion
holds with the hypercohomology of `𝒪_{q,X}` on `Cris_q(X)`." For `X` smooth of finite type over `ℤ`,
`O = ℤ_(p)[ζ_p]`, `L = (t)/(t²) ⊗_{O_p} O` and `X_O = X ×_{Spec ℤ} Spec O` there is a first-quadrant
spectral sequence

`E_2^{i,j} = H^i(X_O, Ω^j_{X_O/O}) ⊗_O L^{⊗(−j)} ⟹ H^{i+j}(RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O)`.

The cohomology is that of the structure sheaf of `ℋ`-modules on the site `Cris_q(X)` of Definition
I.2.1.1.1, and the base change to `O` is taken after the derived global sections
(`hodgeTateSiteTarget`). Convergence means that each abutment has a finite filtration whose associated
graded is the stable page. The `E₂`-term and the form of the statement are those of
`hodgeTate_spectralSequence` for the first sentence. Finite type is the printed hypothesis: `X` is
smooth and quasi-compact over `ℤ`.

The spectral sequence is that of the first sentence, with the filtrations corresponding under the maps
of (I.2.3.1.3); see `hodgeTate_spectralSequence_site_etale`. Its naturality in `X` is not asserted. -/
theorem hodgeTate_spectralSequence_site (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (X : SmSch) (hX : QuasiCompact (specZIsTerminal.from X.obj)) :
    let O := localCycl p n
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ hodgeTateTerm p n X.obj i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (hodgeTateSiteTarget p n X d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  intro O
  obtain ⟨T⟩ := exists_threeValues X
  obtain ⟨a, b, E, hE, hF⟩ := hodgeTate_spectralSequence_site_etale p n hn X hX T
  refine ⟨E, hE, fun d => ?_⟩
  obtain ⟨-, F, -, -, -, hanti, h0, h1, hgr⟩ := hF d
  exact ⟨_, hanti, h0, h1, fun i j hij => (hgr i j hij).2⟩

/-! ### The abutment on affine schemes -/

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, with Theorems I.2.1.2.1 and I.3.1.4.1. For `X` affine,
`X ≅ Spec(A)`, the abutment for the `q`-crystalline site in degree `i` is the module of twisted forms
`Ω^i_{A_O/O} ⊗_O L^{⊗(−i)}`, as it must be since `X_O` has no higher quasi-coherent cohomology. -/
theorem hodgeTateSiteTarget_affine (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (X : SmSch) (A : SmoothZ) (e : X.obj ≅ Spec A.obj) (i : ℕ) :
    Nonempty (hodgeTateSiteTarget p n X i ≅ ModuleCat.of (localCycl p n)
      ((deRhamComplexOver (localCycl p n) A).X i ⊗[localCycl p n] L[p,n,-(i : ℤ)])) := by
  obtain ⟨c⟩ := CrystallineSite.cohomology_affine A e
  obtain ⟨g⟩ := local_hodgeTate_homology p n hn A
    (habiroCohomologyComplex_isCyclotomicCompletion A) i
  exact ⟨(DerivedCategory.homologyFunctor _ (i : ℤ)).mapIso ((localFibreFunctor p n).mapIso c) ≪≫ g⟩

section Witness

private theorem sw327_34_tensor_nontrivial {R : Type} [CommRing R] (M N : Type) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (hM : Nontrivial M) (f : N →ₗ[R] R)
    (hf : Function.Surjective f) : Nontrivial (M ⊗[R] N) :=
  ((TensorProduct.rid R M).surjective.comp (LinearMap.lTensor_surjective M hf)).nontrivial

/-- The line `L^{⊗(−1)}` has a surjective linear form: evaluation at the class of `t`. -/
private theorem sw327_34_dual_surjective (p : Nat.Primes) (n : ℕ) [NeZero n] :
    ∃ f : (L[p,n,-((1 : ℕ) : ℤ)] : Type) →ₗ[localCycl p n] localCycl p n, Function.Surjective f := by
  let O := localCycl p n
  let V := Module.Dual O (conormalLine p n)
  let f : TensorPower O 1 V →ₗ[O] O :=
    (Module.Dual.eval O (conormalLine p n) (conormalClass p n)).comp
      (PiTensorProduct.subsingletonEquiv (R := O) (s := fun _ : Fin 1 => V) 0).toLinearMap
  refine ⟨f, fun r => ⟨r • PiTensorProduct.tprod O (fun _ : Fin 1 => conormalDual p n), ?_⟩⟩
  have h : f (PiTensorProduct.tprod O (fun _ : Fin 1 => conormalDual p n)) = 1 := by
    change (PiTensorProduct.subsingletonEquiv (R := O) (s := fun _ : Fin 1 => V) 0
      (PiTensorProduct.tprod O fun _ : Fin 1 => conormalDual p n)) (conormalClass p n) = 1
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact conormalDual_apply p n
  exact (map_smul f r _).trans ((congrArg (r • ·) h).trans (mul_one r))

private theorem sw327_34_forms_one (R : Type) [CommRing R] [Nontrivial R] :
    Nontrivial (KaehlerDifferential R (TensorProduct ℤ R (Polynomial ℤ))) := by
  by_contra hc
  have hs := not_nontrivial_iff_subsingleton.mp hc
  have hu : Algebra.FormallyUnramified R (TensorProduct ℤ R (Polynomial ℤ)) := ⟨hs⟩
  have hv : Algebra.FormallyUnramified R (Polynomial R) :=
    Algebra.FormallyUnramified.of_equiv (polyEquivTensor' ℤ R).symm
  have : Subsingleton (KaehlerDifferential R (Polynomial R)) := hv.subsingleton_kaehlerDifferential
  exact not_subsingleton (Polynomial R)
    (KaehlerDifferential.polynomialEquiv R).symm.toEquiv.subsingleton

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Joint non-vacuity witness for
`hodgeTate_spectralSequence_site` on the affine line `X = Spec(ℤ[x])`: it is quasi-compact over `ℤ`,
and the abutment `H^d(RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ O)` is nonzero for `d = 0` and for `d = 1`. By
`hodgeTateSiteTarget_affine` these are the functions on `X_O` and the one-forms twisted by
`L^{⊗(−1)}`. -/
theorem hodgeTateSiteTarget_line (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    QuasiCompact (specZIsTerminal.from CrystallineSite.line.obj) ∧
      Nontrivial (hodgeTateSiteTarget p n CrystallineSite.line 0) ∧
      Nontrivial (hodgeTateSiteTarget p n CrystallineSite.line 1) := by
  let O := localCycl p n
  let B := TensorProduct ℤ O (Polynomial ℤ)
  have e : CrystallineSite.line.obj ≅ Spec lineZ.obj := Iso.refl _
  have hO : Nontrivial O := localCycl_nontrivial p n
  have hB : Nontrivial B := (polyEquivTensor' ℤ O).symm.surjective.nontrivial
  refine ⟨?_, ?_, ?_⟩
  · have : IsAffine CrystallineSite.line.obj :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial ℤ))))
    infer_instance
  · obtain ⟨g⟩ := hodgeTateSiteTarget_affine p n hn _ lineZ e 0
    have h0 : Nontrivial (⋀[B]^0 (KaehlerDifferential O B)) :=
      (exteriorPower.zeroEquiv B (KaehlerDifferential O B)).surjective.nontrivial
    have h := sw327_34_tensor_nontrivial (R := O) (⋀[B]^0 (KaehlerDifferential O B))
      (L[p,n,-((0 : ℕ) : ℤ)] : Type) h0 (LinearMap.id (R := O) (M := O)) Function.surjective_id
    exact (g.toLinearEquiv.symm.toEquiv.nontrivial_congr).mp h
  · obtain ⟨g⟩ := hodgeTateSiteTarget_affine p n hn _ lineZ e 1
    have hΩ := sw327_34_forms_one O
    have h1 : Nontrivial (⋀[B]^1 (KaehlerDifferential O B)) :=
      (exteriorPower.oneEquiv B (KaehlerDifferential O B)).surjective.nontrivial
    obtain ⟨f, hf⟩ := sw327_34_dual_surjective p n
    have h := sw327_34_tensor_nontrivial (R := O) (⋀[B]^1 (KaehlerDifferential O B))
      (L[p,n,-((1 : ℕ) : ℤ)] : Type) h1 f hf
    exact (g.toLinearEquiv.symm.toEquiv.nontrivial_congr).mp h

end Witness

end Masullo.ADII.Hab.PrimePower
