module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor_Imports

/-! Complete, Part I, Chapter 3.

Complete, Definition I.1.6.4.1 and Theorem I.1.6.4.3, pp. 45–46 (ADII v1, Theorem 7.2.1).
The commutative ℐ-chain algebra of the common cosimplicial algebra `E^•(A)` over the
Habiro ring itself, its homotopy limit property, and the comparison with the strictly
functorial normalized cochains `E(A)`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open _root_.Masullo.ADII.Affine Masullo.ADII.Higher Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The functor `A ↦ lim_[a] E^a(A)` on smooth
`ℤ`-algebras with all their homomorphisms, with values in commutative ℐ-chain algebras
over the Habiro ring. -/
@[expose] def habiroAlgebraFunctor : SmoothZ ⥤ CA :=
  commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The strictly functorial normalized
cochains `E(A) = N E^•(A)`. -/
@[expose] def habiroNormalized : SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  commonFunctor habiroData ⋙ RelativeAlgebra.cochains Habiro

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The algebra functor is the homotopy limit
over `[a] ∈ Δ` of the discrete `ℋ`-algebras `E^a(A)`, coherently in `A`. -/
theorem habiroAlgebraFunctor_limit :
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences Habiro) SmoothZ)
      (commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete Habiro).embed).flip
      habiroAlgebraFunctor :=
  RelativeAlgebra.limit_family Habiro (commonFunctor habiroData)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The same limit for each smooth algebra. -/
theorem habiroAlgebraFunctor_limit_app (A : SmoothZ) :
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences Habiro) (Discrete PUnit))
      (Functor.fromPUnit (common habiroData A) ⋙
        (Functor.whiskeringRight SimplexCategory _ _).obj
          (RelativeAlgebra.discrete Habiro).embed).flip
      (Functor.fromPUnit (common habiroData A) ⋙ RelativeAlgebra.functor Habiro) :=
  RelativeAlgebra.limit_family Habiro _

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The strict natural map from the complex
underlying the algebra to the normalized cochains `E(A)`. -/
@[expose] def habiroAlgebraToNormalized :
    habiroAlgebraFunctor ⋙ Ev ⟶ habiroNormalized ⋙ extZ :=
  Functor.whiskerLeft (commonFunctor habiroData) (RelativeAlgebra.κ Habiro)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The normalized cochains represent the
underlying complex of the algebra. -/
theorem quasiIso_habiroAlgebraToNormalized (A : SmoothZ) :
    QuasiIso (habiroAlgebraToNormalized.app A) :=
  RelativeAlgebra.quasiIso_κ_app Habiro _

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The comparison of the underlying complex
with the alternating cochains of `E^•(A)`. -/
@[expose] def habiroAlgebraToAlternating :
    habiroAlgebraFunctor ⋙ Ev ⟶ totalComplexFunctor habiroData ⋙ extZ :=
  Functor.whiskerLeft (commonFunctor habiroData) (RelativeAlgebra.toAlternating Habiro)

/-- The comparison with the alternating cochains is a quasi-isomorphism. -/
theorem quasiIso_habiroAlgebraToAlternating (A : SmoothZ) :
    QuasiIso (habiroAlgebraToAlternating.app A) :=
  RelativeAlgebra.quasiIso_toAlternating_app Habiro _

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The strict projection of the alternating
cochains onto the normalized cochains `E(A)`. -/
@[expose] def habiroTotalToNormalized : totalComplexFunctor habiroData ⟶ habiroNormalized :=
  Functor.whiskerLeft (commonFunctor habiroData ⋙ RelativeAlgebra.modules Habiro)
    (RelativeTotal.projection Habiro)

/-- The projection onto the normalized cochains is a quasi-isomorphism. -/
theorem quasiIso_habiroTotalToNormalized (A : SmoothZ) :
    QuasiIso (habiroTotalToNormalized.app A) :=
  RelativeTotal.projection_quasiIso _

/-- The map to `E(A)` factors through the alternating cochains. -/
theorem habiroAlgebraToNormalized_fac :
    habiroAlgebraToNormalized =
      habiroAlgebraToAlternating ≫ Functor.whiskerRight habiroTotalToNormalized extZ := by
  rfl

private theorem p28ha_isIso_localized {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (u : F ⟶ G) (hu : ∀ A, QuasiIso (u.app A)) :
    IsIso (Functor.whiskerRight u DerivedCategory.Q) := by
  have (A : SmoothZ) : IsIso ((Functor.whiskerRight u DerivedCategory.Q).app A) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (u.app A)).mpr (hu A)
  exact NatIso.isIso_of_isIso_app _

/-- The localized comparison with the alternating cochains is invertible. -/
theorem isIso_habiroAlgebraToAlternating :
    IsIso (Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q) :=
  p28ha_isIso_localized _ quasiIso_habiroAlgebraToAlternating

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The natural isomorphism in `D(ℋ)` between
the underlying complex of the algebra and the uncompleted common complex. -/
@[expose] def habiroAlgebraToTotal :
    habiroAlgebraFunctor ⋙ Ev ⋙ DerivedCategory.Q ≅ derivedTotalFunctor habiroData :=
  @asIso _ _ _ _ (Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q)
    isIso_habiroAlgebraToAlternating

/-- Paper: Complete Theorem I.1.6.4.3 (proof), p. 46. The natural map from the underlying
complex of the algebra to `C_ℋ(A)`, through the unit of the cyclotomic completion. -/
@[expose] def habiroAlgebraToCohomology :
    habiroAlgebraFunctor ⋙ Ev ⋙ DerivedCategory.Q ⟶ habiroCohomology :=
  habiroAlgebraToTotal.hom ≫ habiroCohomologyUnit

/-! ### Comparison with the printed `C_ℋ(A)`

Lemma `I.1.6.4.2` (p. 45) asserts that the normalized cochains of any one finite
presentation already compute both `E(A)` and `C_ℋ(A)`, so that the cyclotomic completion
unit `habiroCohomologyUnit` is an isomorphism. Its proof quotes Theorem `I.1.6.3.1`
(independence of the polynomial presentation, pp. 44–45), which is not available in this
library, so the statements below take that conclusion as an explicit hypothesis.
-- TODO(later): needs §I.1.6.3, Theorem I.1.6.3.1 (independence of the presentation);
-- the open form is `Masullo.ADIV.CompletedSupplements.AdamsAlgebra.isIso_habiroCohomologyUnit`. -/

/-- Paper: Complete Lemma I.1.6.4.2, p. 45, and Theorem I.1.6.4.3, p. 46. Granting the
lemma, the underlying complex of the algebra functor is naturally isomorphic to the
printed `C_ℋ(A)`, compatibly with the completion unit. -/
theorem isIso_habiroAlgebraToCohomology (hL : IsIso habiroCohomologyUnit) :
    IsIso habiroAlgebraToCohomology := by
  have := hL
  unfold habiroAlgebraToCohomology
  infer_instance

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Granting Lemma I.1.6.4.2, the explicit
natural isomorphism `A ↦ C_ℋ(A)` of (I.1.6.4.1) for the algebra functor. -/
@[expose] def habiroAlgebraCohomologyIso (hL : IsIso habiroCohomologyUnit) :
    habiroAlgebraFunctor ⋙ Ev ⋙ DerivedCategory.Q ≅ habiroCohomology :=
  @asIso _ _ _ _ habiroAlgebraToCohomology (isIso_habiroAlgebraToCohomology hL)

/-- The comparison with `C_ℋ(A)` factors through the alternating cochains of `E^•(A)`
and the cyclotomic completion unit. -/
theorem habiroAlgebraCohomologyIso_hom (hL : IsIso habiroCohomologyUnit) :
    (habiroAlgebraCohomologyIso hL).hom =
      Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q ≫
        habiroCohomologyUnit := by
  rfl

/-! ### Non-degeneracy -/

section Witness

/-- A nonzero `0`-cocycle forces nonzero degree-zero cohomology. -/
private theorem p28ha_homology_ne_of_cycle (K : CochainComplex (ModuleCat.{0} Habiro) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hcycle : K.d 0 1 x = 0) : ¬ IsZero (K.homology 0) := by
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton Habiro (K.X 0) x)
  have ha : a ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa only [a, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hcycle
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  let z := K.liftCycles a 1 hnext ha
  intro hz
  have hz' : IsZero (K.cycles 0) := hz.of_iso (asIso (K.homologyπ 0))
  have hza : z ≫ K.iCycles 0 = a := K.liftCycles_i a 1 hnext ha
  have : a = 0 := by rw [← hza, hz'.eq_of_tgt z 0, zero_comp]
  exact hx (by simpa only [a, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
    ModuleCat.hom_zero, LinearMap.zero_apply] using ConcreteCategory.congr_hom this (1 : Habiro))

/-- The unit is a degree-zero cocycle of the alternating complex, nonzero as soon as the
degree-zero term of the cosimplicial algebra is nontrivial. -/
private theorem p28ha_alt_homology_ne (Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro)
    (hD : Nontrivial (Y.obj ⦋0⦌)) :
    ¬ IsZero (((Alt).obj ((RelativeAlgebra.modules Habiro).obj Y)).homology 0) := by
  have := hD
  refine p28ha_homology_ne_of_cycle _ (show ((Alt).obj ((RelativeAlgebra.modules Habiro).obj Y)).X 0
    from (1 : Y.obj ⦋0⦌)) (fun hz => one_ne_zero (α := Y.obj ⦋0⦌) hz) ?_
  change ∑ i : Fin 2, (-1 : ℤ) ^ i.val • Y.map (SimplexCategory.δ i) (1 : Y.obj ⦋0⦌) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    map_one, neg_one_zsmul, add_neg_cancel]

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The commutative `ℐ`-chain algebra of a
cosimplicial `ℋ`-algebra with nontrivial degree-zero term has nonzero `H⁰`: the
construction does not collapse. -/
theorem habiroAlgebra_homology_zero_ne (Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro)
    (hD : Nontrivial (Y.obj ⦋0⦌)) :
    ¬ IsZero (((Ev).obj ((RelativeAlgebra.functor Habiro).obj Y)).homology 0) := by
  have hq := RelativeAlgebra.quasiIso_toAlternating_app Habiro Y
  intro hz
  have h1 := hz.of_iso
    (asIso (HomologicalComplex.homologyMap ((RelativeAlgebra.toAlternating Habiro).app Y) 0)).symm
  exact p28ha_alt_homology_ne Y hD (h1.of_iso
    (((Alt).obj ((RelativeAlgebra.modules Habiro).obj Y)).extendHomologyIso
      ComplexShape.embeddingUpNat (j := (0 : ℕ)) (j' := (0 : ℤ)) rfl).symm)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Non-degeneracy witness. For the plane
presentation over the origin of Proposition I.1.7.1.4 the factorial envelopes of the
successive diagonals are nontrivial `ℋ`-algebras, and the commutative `ℐ`-chain algebra
of its Čech–Alexander nerve `E^•` over `ℋ` has nonzero degree-zero cohomology.
Deviation: the witness is stated for the nerve of one finite toric presentation rather
than for `commonFunctor habiroData A`; nontriviality of the filtered colimit over the
generating sets of a smooth `ℤ`-algebra is not available in this library. -/
theorem habiroAlgebra_witness :
    ∃ U : ToricPresentation 2 (Polynomial ℤ),
      Nontrivial ((cech habiroData U).obj ⦋0⦌) ∧
      Nontrivial ((cech habiroData U).obj ⦋1⦌) ∧
      ¬ IsZero (((Ev).obj ((RelativeAlgebra.functor Habiro).obj (cech habiroData U))).homology 0) := by
  let U : ToricPresentation 2 (Polynomial ℤ) :=
    ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
  obtain ⟨-, -, -, h1⟩ := ToricPresentation.localizedColumn_witness
  have hn : Nontrivial ((cech habiroData U).obj ⦋1⦌) := nontrivial_of_ne 1 0 h1
  have h0 : Nontrivial ((cech habiroData U).obj ⦋0⦌) :=
    ((cech habiroData U).map (SimplexCategory.δ (0 : Fin 2))).hom.toRingHom.domain_nontrivial
  exact ⟨U, h0, hn, habiroAlgebra_homology_zero_ne _ h0⟩

end Witness

/-! ### The bundled statement of Theorem I.1.6.4.3 -/

/-- Paper: Complete Theorem I.1.6.4.3, p. 46 (AD-II Theorem 7.2.1, pp. 14–15).
All three clauses at once, over the Habiro ring `ℋ` itself.

Granting Lemma `I.1.6.4.2` (`hL`, the printed assertion that the cyclotomic completion
unit `E(A) → C_ℋ(A)` is an equivalence, proved in print from Theorem `I.1.6.3.1`):

* (c1) `A ↦ lim_{[a] ∈ Δ} E^a(A)` is a functor on smooth `ℤ`-algebras with all their
  homomorphisms, with values in commutative `ℐ`-chain algebras over `ℋ`, and its
  underlying complex is naturally isomorphic to the printed `C_ℋ(A)`, compatibly with
  the completion unit and with the comparison to the alternating cochains of `E^•(A)`;
* (c2) it is the homotopy limit of the discrete cosimplicial `ℋ`-algebras `E^a(A)`
  over `[a] ∈ Δ`, coherently in `A`;
* (c3) the normalized cochains `E(A)` form a strictly functorial representative of the
  underlying complexes, through an explicit objectwise quasi-isomorphism.

The last clause records the non-degeneracy witness `habiroAlgebra_witness`. -/
theorem habiroAlgebra_spec (hL : IsIso habiroCohomologyUnit) :
    (∃ e : habiroAlgebraFunctor ⋙ Ev ⋙ DerivedCategory.Q ≅ habiroCohomology,
      e.hom = Functor.whiskerRight habiroAlgebraToAlternating DerivedCategory.Q ≫
        habiroCohomologyUnit) ∧
    IAlgebra.IsHomotopyLimit
      (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences Habiro) SmoothZ)
      (commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete Habiro).embed).flip
      habiroAlgebraFunctor ∧
    (∀ A : SmoothZ, QuasiIso (habiroAlgebraToNormalized.app A)) ∧
    (∃ U : ToricPresentation 2 (Polynomial ℤ),
      ¬ IsZero (((Ev).obj ((RelativeAlgebra.functor Habiro).obj (cech habiroData U))).homology 0)) :=
  ⟨⟨habiroAlgebraCohomologyIso hL, habiroAlgebraCohomologyIso_hom hL⟩,
    habiroAlgebraFunctor_limit, quasiIso_habiroAlgebraToNormalized,
    by obtain ⟨U, -, -, h⟩ := habiroAlgebra_witness; exact ⟨U, h⟩⟩

end Masullo.ADII.Hab
