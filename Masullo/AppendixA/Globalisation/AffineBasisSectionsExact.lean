module

public import Masullo.AppendixA.Globalisation.AffineBasisSections

/-! Complete, Appendix A, Lemma A.5.8.17, p. 555, (A.5.8.19),
`A:lem:i46-augmented-special`, TeX lines 47934–47941.

The two comparisons use a single affine diagram and its restriction along each étale map.
The completion map takes values in the Milnor limit of the cofibres of multiplication by powers
of `h` over `A = Ŝ`. The tower index `n : ℕ` corresponds to the printed precision `m = n + 1`.
-/

public section
noncomputable section

namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex
open Masullo.ADII (h)
open Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences derivedConst)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "C" => CochainComplex (ModuleCat Sh) ℤ

section Completion

/-- Paper: Complete Lemma A.5.8.17, p. 555. The quotient of `A` by `hᵐ` has the two-term free
resolution used for the cofibres in (A.5.8.19), with quotient map `shToSm`. -/
theorem hReduction_freeResolution (m : ℕ+) :
    Function.Injective (fun x : Sh ↦ hSh ^ (m : ℕ) * x) ∧
      Function.Exact (fun x : Sh ↦ hSh ^ (m : ℕ) * x) (shToSm m) ∧
      Function.Surjective (shToSm m) := by
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  let e' : Sh ≃+* PowerSeries ℤ := e
  have hvar : e' hSh = PowerSeries.X := he
  obtain ⟨hsurj, hker⟩ := shToSm_witness m
  have hpow : e' (hSh ^ (m : ℕ)) ≠ 0 := by
    rw [map_pow, hvar]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨?_, ?_, hsurj⟩
  · intro x y hxy
    apply e'.injective
    apply mul_left_cancel₀ hpow
    simpa only [map_mul] using congrArg e' hxy
  · intro x
    change x ∈ RingHom.ker (shToSm m) ↔ ∃ y, hSh ^ (m : ℕ) * y = x
    rw [hker, Ideal.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm

private theorem sw331_90_step_square (n : ℕ) (M : C) :
    (hSh ^ (n + 2) • 𝟙 M) ≫ 𝟙 M = (hSh • 𝟙 M) ≫ (hSh ^ (n + 1) • 𝟙 M) := by
  rw [Category.comp_id, Linear.comp_smul, Category.comp_id, smul_smul, ← pow_succ]

/-- Paper: Complete Lemma A.5.8.17, p. 555. The transition between successive derived reductions
uses multiplication by `h` in degree `−1` and the identity in degree zero on the free resolutions. -/
@[expose] def hReductionStep (n : ℕ) : derivedRedFunctor (Nat.succPNat (n + 1)) ⟶
    derivedRedFunctor n.succPNat where
  app M := mappingCone.map _ _ (hSh • 𝟙 M) (𝟙 M) (by exact sw331_90_step_square n M)
  naturality _ _ g := by
    dsimp only [derivedRedFunctor, derivedRedMap, derivedRed]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Paper: Complete Lemma A.5.8.17, p. 555. The functor sending a complex to the tower of all its
positive-precision derived reductions, with transitions induced by the quotient maps. -/
@[expose] def hReductionTower : C ⥤ ℕᵒᵖ ⥤ C :=
  (Functor.ofOpSequence (X := fun n ↦ derivedRedFunctor n.succPNat) hReductionStep).flip

/-- Paper: Complete Lemma A.5.8.17, p. 555. Derived `h`-completion over `A`, computed by the Milnor
limit of the tower of derived reductions. -/
@[expose] def hCompletionComplex : C ⥤ C := hReductionTower ⋙ milnorFunctor

/-- Paper: Complete Lemma A.5.8.17, p. 555. The product of the quotient maps from a complex to each
stage of its derived reduction tower. -/
@[expose] def hCompletionAugment (M : C) : M ⟶ towerProd (hReductionTower.obj M) :=
  Pi.lift fun n ↦ mappingCone.inr (hSh ^ (n + 1) • 𝟙 M)

private theorem sw331_90_augment_proj (M : C) (n : ℕ) :
    hCompletionAugment M ≫ Pi.π (fun i : ℕ ↦ (hReductionTower.obj M).obj (op i)) n =
      mappingCone.inr (hSh ^ (n + 1) • 𝟙 M) := by
  exact Limits.Pi.lift_comp_π _ _

private theorem sw331_90_augment_comp (M : C) :
    hCompletionAugment M ≫ towerShift (hReductionTower.obj M) = 0 := by
  let T := hReductionTower.obj M
  let p (n : ℕ) : towerProd T ⟶ T.obj (op n) := Pi.π (fun i : ℕ ↦ T.obj (op i)) n
  let red (n : ℕ) : M ⟶ T.obj (op n) := mappingCone.inr (hSh ^ (n + 1) • 𝟙 M)
  have shift_proj (n : ℕ) :
      towerShift T ≫ p n = p n - p (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op :=
    Limits.Pi.lift_comp_π _ _
  apply Limits.Pi.hom_ext
  intro n
  change (hCompletionAugment M ≫ towerShift T) ≫ p n = 0 ≫ p n
  rw [Category.assoc, shift_proj, Preadditive.comp_sub, ← Category.assoc, Limits.zero_comp, sub_eq_zero]
  have hstep : T.map (homOfLE (Nat.le_succ n)).op = (hReductionStep n).app M :=
    congrArg (fun u ↦ u.app M) (Functor.ofOpSequence_map_homOfLE_succ
      (X := fun n ↦ derivedRedFunctor n.succPNat) hReductionStep n)
  rw [hstep]
  have comm := (mappingCone.triangleMap _ _ (hSh • 𝟙 M) (𝟙 M)
    (sw331_90_step_square n M)).comm₂
  have hred : red n = red (n + 1) ≫ (hReductionStep n).app M :=
    (Category.id_comp (red n)).symm.trans comm.symm
  have hproj (i : ℕ) : hCompletionAugment M ≫ p i = red i := sw331_90_augment_proj M i
  exact (hproj n).trans (hred.trans
    (congrArg (fun g : M ⟶ T.obj (op (n + 1)) ↦ g ≫ (hReductionStep n).app M) (hproj (n + 1))).symm)

/-- Paper: Complete Lemma A.5.8.17, p. 555. The canonical completion map is induced by the maps
`M → M/hᵐ` and their strict compatibility, using the zero homotopy in the Milnor fibre. -/
@[expose] def hCompletionMap (M : C) : M ⟶ hCompletionComplex.obj M :=
  mappingCocone.lift _ (hCompletionAugment M) 0 (by
    simp only [sw331_90_augment_comp, HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero, add_zero])

/-- Paper: Complete Lemma A.5.8.17, p. 555. At every precision, the canonical completion map
projects to the reduction map from the complex into the cofibre of multiplication by `hᵐ`. -/
theorem hCompletionMap_proj (M : C) (n : ℕ) :
    hCompletionMap M ≫ milnorProj (hReductionTower.obj M) n =
      mappingCone.inr (hSh ^ (n + 1) • 𝟙 M) := by
  exact (mappingCocone.lift_fst_assoc _ _ _ _ _).trans (sw331_90_augment_proj M n)

/-- Paper: Complete Lemma A.5.8.17, p. 555. The derived limit of the reduction tower sends
quasi-isomorphisms to isomorphisms in the localization. -/
theorem hCompletionComplex_inverts : (qis Sh).IsInvertedBy (hCompletionComplex ⋙ (qis Sh).Q) := by
  intro M N g hg
  let α := hReductionTower.map g
  let X := hReductionTower.obj M
  let Y := hReductionTower.obj N
  let p := Limits.Pi.map (fun n : ℕ ↦ α.app (op n))
  let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} Sh) (I := ℕ)
  have hp : QuasiIso p := by
    let τ : Discrete.functor (fun n : ℕ ↦ X.obj (op n)) ⟶
        Discrete.functor (fun n : ℕ ↦ Y.obj (op n)) :=
      Discrete.natTrans (fun n ↦ α.app (op n.as))
    apply (HomologicalComplex.mem_quasiIso_iff p).mp
    exact MorphismProperty.limMap τ fun n ↦
      (HomologicalComplex.mem_quasiIso_iff _).mpr (derivedRedMap_quasiIso n.as.succPNat g hg)
  let := HasDerivedCategory.standard (ModuleCat.{0} Sh)
  let u := mappingCone.triangleMap (towerShift X) (towerShift Y) p p (towerShift_naturality α)
  have hqp : IsIso (DerivedCategory.Q.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).mpr hp
  have hcone : IsIso (DerivedCategory.Q.map u.hom₃) :=
    Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map u)
      (DerivedCategory.mappingCone_triangle_distinguished _)
      (DerivedCategory.mappingCone_triangle_distinguished _) hqp hqp
  exact (qis Sh).Q_inverts _ ((quasiIso_shift_iff u.hom₃ (-1)).mpr
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hcone))

/-- Paper: Complete Lemma A.5.8.17, p. 555. The derived limit map induced by a morphism in the
localized category, via its induced morphism of towers of derived reductions. -/
@[expose] def hCompletionHom {M N : C} (ρ : (qis Sh).Q.obj M ⟶ (qis Sh).Q.obj N) :
    (qis Sh).Q.obj (hCompletionComplex.obj M) ⟶ (qis Sh).Q.obj (hCompletionComplex.obj N) :=
  let F := Localization.Construction.lift _ hCompletionComplex_inverts
  let fac : (qis Sh).Q ⋙ F = hCompletionComplex ⋙ (qis Sh).Q := Localization.Construction.fac _ _
  eqToHom (Functor.congr_obj fac M).symm ≫ F.map ρ ≫ eqToHom (Functor.congr_obj fac N)

end Completion

section EtaleNaturality

variable {V : Scheme.{0}} (f : V ⟶ Spec (CommRingCat.of S))

local notation "BasisCone[" f ", " K ", " Q "]" =>
  Functor.obj (derivedConst (qis Sh) (Basis f)ᵒᵖ) (Functor.obj (MorphismProperty.Q (qis Sh)) Q) ⟶
    Functor.obj (MorphismProperty.Q (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ)) (basisDiagram f K)

/-- Paper: Complete Lemma A.5.8.17, p. 555. Both equivalences in (A.5.8.19) are natural in the
smooth `S`-scheme for every étale pullback. The completion square uses the limit of the maps on the
full tower. The special-fibre square uses the comparisons induced by the two universal cones and
the same affine reduction roof, restricted to `𝓑(W)` on the source of the étale map. The right edge
of the latter square is restriction of the sections of the resolution of ordinary forms. -/
theorem augmented_special_etale_natural (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch)
    (_H : Coherent K) (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J) (_hι : QuasiIso ι)
    (_hJ : J.IsKInjective) :
    let G := secFunctor Sh J
    ∃ (Z : (Basis f)ᵒᵖ ⥤ C) (l : Z ⟶ basisDiagram f K ⋙ derivedRedFunctor 1)
      (r : Z ⟶ (basisFibre f).op ⋙ G) (hl : ∀ c, QuasiIso (l.app c))
      (_hr : ∀ c, QuasiIso (r.app c)),
      ∀ (Q : C) (π : BasisCone[f, K, Q]), IsUniversalCone π →
        IsIso ((qis Sh).Q.map (hCompletionMap Q)) ∧
        ∃ ε : (qis Sh).Q.obj (derivedRed 1 Q) ≅ (qis Sh).Q.obj (G.obj (op (topEtale _))),
          (∀ δ, IsInducedReduction 1 π
            ((Functor.constComp _ _ G).inv ≫ Functor.whiskerRight (basisAug f) G) l hl r δ ↔
              δ = ε.hom) ∧
          ∀ {W : Scheme.{0}} (a : W ⟶ V) [Etale a] (Q' : C) (π' : BasisCone[a ≫ f, K, Q']),
            IsUniversalCone π' →
            IsIso ((qis Sh).Q.map (hCompletionMap Q')) ∧
            ∃ ε' : (qis Sh).Q.obj (derivedRed 1 Q') ≅ (qis Sh).Q.obj (G.obj (op (fibreOver f a))),
              (∀ δ, IsInducedReduction 1 π' (basisSectionsOver f Sh J a)
                (Functor.whiskerLeft (basisCompose f a).op l)
                (fun c ↦ hl ((basisCompose f a).op.obj c))
                (Functor.whiskerLeft (basisCompose f a).op r) δ ↔ δ = ε'.hom) ∧
              ∀ ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q', IsBasisPullback f a K π π' ρ →
                (ρ ≫ (qis Sh).Q.map (hCompletionMap Q') =
                  (qis Sh).Q.map (hCompletionMap Q) ≫ hCompletionHom ρ) ∧
                (redHom 1 ρ ≫ ε'.hom = ε.hom ≫ (qis Sh).Q.map (G.map (toTop (fibreOver f a)).op)) := by
  sorry

/-- Paper: Complete Lemma A.5.8.17, p. 555. Joint non-vacuity on the principal open `D(x)` of the
affine line over `S`. The inclusion is étale with nonempty complement. The degree-zero cohomology of
every derived reduction is nonzero on both schemes. The same resolution of ordinary forms supplies
the nonzero derived sections on the two special fibres. -/
theorem augmented_special_etale_natural_witness :
    let B := MvPolynomial (Fin 1) S
    let B' := Localization.Away (MvPolynomial.X (0 : Fin 1) : B)
    let f := Spec.map (CommRingCat.ofHom (algebraMap S B))
    let a := Spec.map (CommRingCat.ofHom (algebraMap B B'))
    Smooth f ∧ ¬ IsIso a ∧
    ∃ ha : Etale a,
      letI : Etale a := ha
      ∃ (Ch : Choices) (K : KanModel Ch) (_H : Coherent K)
        (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
        (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
        (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J)
        (Q Q' : C) (π : BasisCone[f, K, Q]) (π' : BasisCone[a ≫ f, K, Q'])
        (ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q'),
        QuasiIso ι ∧ J.IsKInjective ∧ IsUniversalCone π ∧ IsUniversalCone π' ∧
          IsBasisPullback f a K π π' ρ ∧
          (∀ n : ℕ, Nontrivial ((derivedRed n.succPNat Q).homology 0) ∧
            Nontrivial ((derivedRed n.succPNat Q').homology 0)) ∧
          Nontrivial (((secFunctor Sh J).obj (op (topEtale (EtaleSite.thickening f 0)))).homology 0) ∧
          Nontrivial (((secFunctor Sh J).obj (op (fibreOver f a))).homology 0) := by
  sorry

end EtaleNaturality

end Masullo.ADI.Globalization
