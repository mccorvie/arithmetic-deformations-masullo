module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralNaturality_Forms
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralWaveExact_Imports

/-! # Naturality of the Hodge–Tate spectral sequence of the uncompleted crystalline site

Complete Proposition I.3.1.4.2, p. 81, second sentence. The pullback on the second page is
induced by pullback of differential forms. The abutment uses the chart-substitution pullback
of Theorem I.2.1.2.1 on the cohomology of `Cris_q(X)`.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Complete Masullo.Complete.Globalisation
open Masullo.ADIV.Interpolation
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "L[" p "," n "," j "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ))
local notation "baseZ[" O "]" => Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
local notation "strZ[" X "]" => specZIsTerminal.from X
local notation "strO[" X "," O "]" => pullback.snd strZ[X] baseZ[O]

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, second sentence (clause c4).
On smooth finite-type schemes over `ℤ` the first-quadrant Hodge–Tate spectral sequence with
crystalline abutment is natural. Its second page carries pullback of differential forms
tensored with the identity of `L^{⊗(−j)}`. Its abutment carries the pullback of
`RΓ(Cris_q(X), 𝒪_{q,X})` after derived base change to
`O = ℤ_(p)[ζ_p]` and cohomology. On the common site of the two families of affine étale charts,
the pullback carries the target restriction to the source restriction. The target restriction
is invertible after derived base change. The isomorphism with the second page, the finite
filtration of the abutment, and the isomorphisms with its associated graded are natural
transformations on all smooth finite-type schemes. -/
theorem hodgeTate_spectralSequence_site_natural (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    let O := localCycl p n
    let G := localFibreFunctor p n
    ∃ (A : SchFTᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} O))
      (e : ∀ X : SchFT, A.obj (op X) ≅
        G.obj (DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology X.obj)))
      (P : ℕ → ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O))
      (a : ∀ (i j : ℕ) (X : SchFT), (P i j).obj (op X) ≅ hodgeTateTerm p n X.obj.obj i j),
      (∀ (X Y : SchFT) (f : Y ⟶ X),
        let r := G.map (DerivedCategory.Plus.ι.map
          (CrystallineSite.PairedSite.targetRestrictionO f.hom))
        let s := G.map (DerivedCategory.Plus.ι.map
          (CrystallineSite.PairedSite.sourceRestrictionO f.hom))
        IsIso r ∧ r ≫ (e X).inv ≫ A.map f.op ≫ (e Y).hom = s) ∧
      (∀ (X Y : SchFT) (f : Y ⟶ X) (j : ℕ),
        let s := strO[X.obj.obj,O]
        let t := strO[Y.obj.obj,O]
        let fO := pullback.map strZ[Y.obj.obj] baseZ[O] strZ[X.obj.obj] baseZ[O]
          f.hom.hom (𝟙 _) (𝟙 _) (by simp only [Category.comp_id]; exact specZIsTerminal.hom_ext _ _)
          (by simp only [Category.comp_id, Category.id_comp])
        ∃ (w : fO ≫ s = t ≫ 𝟙 _)
          (v : hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j),
          IsFormsResolutionPullback fO s t w j v ∧
          ∀ i : ℕ,
            let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)
            (P i j).map f.op ≫ (a i j Y).hom =
              (a i j X).hom ≫ ModuleCat.ofHom (TensorProduct.map
                (H.map (DerivedCategory.Q.map v)).hom
                (LinearMap.id : L[p,n,j] →ₗ[O] L[p,n,j]))) ∧
      NaturalHT O P (fun d =>
        A ⋙ DerivedCategory.homologyFunctor (ModuleCat.{0} O) (d : ℤ)) := by
  intro O G
  let M := SpectralConstruction.LocalizationModel.exists_model.some
  let T := fun X : SchFT => (exists_threeValues X.obj).some
  obtain ⟨N⟩ := CrystallineSite.PairedSite.nonempty_naturalComparison
  obtain ⟨B⟩ := CrystallineSite.PairedSite.nonempty_habiroModel
  obtain ⟨a, _, h⟩ := SpectralConstruction.sitePull_clause p n N B T hn
  exact ⟨M.openDiagram p n hn, fun X => SpectralConstruction.openSiteFibreIso p n hn (T X) ≪≫
    G.mapIso (a X).symm, SpectralConstruction.rows p n, rowIso p n hn, h,
    formsPull_clause p n hn, SpectralConstruction.htOpenNatural M p n hn⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Joint witness for the schemes and the
resolution-pullback condition, using the inclusion of the origin in the integral affine line.
The second page at the origin and the degree-one crystalline abutment on the line are nonzero. -/
theorem hodgeTate_spectralSequence_site_natural_origin (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) :
    let O := localCycl p n
    ∃ (X Y : SchFT) (f : Y ⟶ X),
      ¬ IsIso f.hom.hom ∧ Nontrivial (hodgeTateTerm p n Y.obj.obj 0 0) ∧
      Nontrivial (hodgeTateSiteTarget p n X.obj 1) ∧
      let s := strO[X.obj.obj,O]
      let t := strO[Y.obj.obj,O]
      ∃ (fO : pullback strZ[Y.obj.obj] baseZ[O] ⟶ pullback strZ[X.obj.obj] baseZ[O])
        (w : fO ≫ s = t ≫ 𝟙 _)
        (v : hodgeTateFormsResolutionSections s 0 ⟶ hodgeTateFormsResolutionSections t 0),
        fO ≫ pullback.fst strZ[X.obj.obj] baseZ[O] =
          pullback.fst strZ[Y.obj.obj] baseZ[O] ≫ f.hom.hom ∧
        IsFormsResolutionPullback fO s t w 0 v := by
  obtain ⟨hX, _, h₁⟩ := hodgeTateSiteTarget_line p n hn
  have hY : QuasiCompact (strZ[CrystallineSite.specZ.obj]) := by
    have : IsAffine CrystallineSite.specZ.obj :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of ℤ)))
    infer_instance
  let X : SchFT := ⟨CrystallineSite.line, hX⟩
  let Y : SchFT := ⟨CrystallineSite.specZ, hY⟩
  let g : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℤ :=
    CommRingCat.ofHom (Polynomial.evalRingHom 0)
  let f : Y ⟶ X := ObjectProperty.homMk (ObjectProperty.homMk (Spec.map g))
  obtain ⟨e⟩ := hodgeTateTerm_point p n
  have hO : Nontrivial (localCycl p n) := localCycl_nontrivial p n
  refine ⟨X, Y, f, ?_, e.toLinearEquiv.surjective.nontrivial, h₁, ?_⟩
  · intro h
    have : IsIso (Scheme.Spec.map g.op) := h
    have : IsIso g.op := isIso_of_reflects_iso g.op Scheme.Spec
    have : IsIso g := isIso_of_op _
    have hi := (ConcreteCategory.bijective_of_isIso g).1
    have hzero : g Polynomial.X = g 0 := by
      change Polynomial.eval 0 (Polynomial.X : Polynomial ℤ) = Polynomial.eval 0 0
      simp only [Polynomial.eval_X, Polynomial.eval_zero]
    exact Polynomial.X_ne_zero (hi hzero)
  · obtain ⟨_, _, _, _, _, hforms, _⟩ := hodgeTate_spectralSequence_site_natural p n hn
    obtain ⟨w, v, hv, _⟩ := hforms X Y f 0
    exact ⟨_, w, v, by simp only [pullback.map, pullback.lift_fst], hv⟩

end Masullo.ADII.Hab.PrimePower
