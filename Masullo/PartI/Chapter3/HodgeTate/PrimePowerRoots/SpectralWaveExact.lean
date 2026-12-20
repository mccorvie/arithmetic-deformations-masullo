module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralExact
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
public import StacksFrontier.AlgebraicGeometry.DeRham.Functoriality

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
local notation "upN" => ComplexShape.embeddingUpNat
local notation "L[" p "," n "," j "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) (-(j : ℤ))
local notation "baseZ[" O "]" => Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
local notation "strZ[" X "]" => specZIsTerminal.from X
local notation "strO[" X "," O "]" => pullback.snd strZ[X] baseZ[O]

section Forms

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The sheaf of relative forms in cochain degree
zero used in `hodgeTateTerm`. -/
@[expose] def hodgeTateFormsInDegreeZero (j : ℕ) :
    CochainComplex (_root_.SheafOfModules.{0} (formBaseRing s)) ℕ :=
  (CochainComplex.single₀ _).obj ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j)

end Forms

local notation "res[" s "," j "]" => Exists.choose (formResolution s (hodgeTateFormsInDegreeZero s j))
local notation "aug[" s "," j "]" =>
  Exists.choose (And.right (Exists.choose_spec (formResolution s (hodgeTateFormsInDegreeZero s j))))
section Forms

variable {O : Type} [CommRing O] {Y X : Scheme.{0}}
  (f : Y ⟶ X) (s : X ⟶ Spec (CommRingCat.of O)) (t : Y ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The complex of `O`-linear global sections of
the chosen resolution before passing to the derived category in `hodgeTateTerm`. -/
@[expose] def hodgeTateFormsResolutionSections (j : ℕ) : CochainComplex (ModuleCat.{0} O) ℤ :=
  let F := _root_.SheafOfModules.evaluation (formBaseRing s) (op ⊤) ⋙
    ModuleCat.restrictScalars (HodgeTateSpectral.globalAction s)
  letI : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  (F.mapHomologicalComplex (.up ℤ)).obj (res[s,j].extend upN)

/-- Passing the section complex to the derived category gives the hypercohomology used in the
printed second page. Both use the same injective resolution. -/
theorem hodgeTateFormsResolutionSections_derived (j : ℕ) :
    DerivedCategory.Q.obj (hodgeTateFormsResolutionSections s j) =
      HodgeTateSpectral.resolvedHypercohomology s (hodgeTateFormsInDegreeZero s j) := by
  rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. A map of the cohomology of the chosen injective
resolutions of the sheaves of forms is induced by geometric pullback if it lifts the canonical
map on forms to a chain map into the direct image of the target resolution. The map on forms is
`Scheme.Hom.deRhamFormsPushforwardHom`. The second equation reads the lift on global sections
with its `O`-linear structure. -/
@[expose] def IsFormsResolutionPullback (w : f ≫ s = t ≫ 𝟙 _) (j : ℕ)
    (v : hodgeTateFormsResolutionSections s j ⟶ hodgeTateFormsResolutionSections t j) : Prop :=
  let u := (RingedSpaceModuleAdjunction.opensMap f.toLRSHom.toShHom).op
  let F := (_root_.SheafOfModules.forget.{0} (formBaseRing s) ⋙
    PresheafOfModules.toPresheaf (formBaseRing s).obj).mapHomologicalComplex (.up ℕ)
  let G := (_root_.SheafOfModules.forget.{0} (formBaseRing t) ⋙
    PresheafOfModules.toPresheaf (formBaseRing t).obj ⋙
    (Functor.whiskeringLeft _ _ _).obj u).mapHomologicalComplex (.up ℕ)
  ∃ b : F.obj res[s,j] ⟶ G.obj res[t,j],
    (∀ (U : X.Opensᵒᵖ) (x : ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j).val.obj U),
      let a := HomologicalComplex.singleObjXSelf (.up ℕ) 0
        ((_root_.Masullo.ADIV.relativeDeRhamComplex s).X j)
      let a' := HomologicalComplex.singleObjXSelf (.up ℕ) 0
        ((_root_.Masullo.ADIV.relativeDeRhamComplex t).X j)
      let x' := ((f.deRhamFormsPushforwardHom s t (𝟙 _) w).app (j : ℤ)).val.app U x
      ((b.f 0).app U) ((aug[s,j].f 0).val.app U (a.inv.val.app U x)) =
        (aug[t,j].f 0).val.app (u.obj U) (a'.inv.val.app (u.obj U) x')) ∧
    ∀ (k : ℕ) (x : (res[s,j].X k).val.obj (op ⊤)),
      let a := res[s,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
      let a' := res[t,j].extendXIso upN (i := k) (i' := (k : ℤ)) rfl
      ((b.f k).app (op ⊤)) x =
        (res[t,j].X k).val.map (homOfLE (show (u.obj (op ⊤)).unop ≤ ⊤ from le_top)).op
          (a'.hom.val.app (op ⊤) (v.f (k : ℤ) (a.inv.val.app (op ⊤) x)))

end Forms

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
  sorry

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
