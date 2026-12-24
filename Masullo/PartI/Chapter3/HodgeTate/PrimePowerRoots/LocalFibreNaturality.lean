module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralExact
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FunctorialDecalageEtale
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalFibreNaturality_Imports

/-! # Naturality of the localized Hodge–Tate comparison

Complete, Theorem I.3.1.4.1, pp. 79–80. First compare the specialization of
the alternating complex with the derived fibre along the completion unit.
Then transport the arithmetic symbols of `local_hodgeTate_natural` along
this comparison. The source uses relative de Rham pullback after scalar
extension and the constant dual power of the conormal line.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory HomologicalComplex Masullo.ADII.Affine
open CochainComplex.DerivedExtensionScalars MonoidalCategory Scholze
open scoped TensorProduct ChangeOfRings

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "GO[" p "," n "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℤ))
local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) i
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro)
local notation "X[" p "," n "]" => ((Original.ordinary ⋙ extZ) ⋙ GO[p,n])
local notation "H[" p "," n "," i "]" =>
  DerivedCategory.homologyFunctor (ModuleCat (localCycl p n)) (i : ℤ)

section Nerve

/-- The local cyclotomic point factors through the divisor by a flat map. -/
theorem localPoint_flat_factor (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∃ g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localPoint p n := by
  obtain ⟨hs, hk⟩ := Masullo.Complete.Globalisation.primitive_quotient n hn
  rw [← hk]
  let e := RingHom.quotientKerEquivOfSurjective hs
  let u := algebraMap (Om n) (localCycl p n)
  have hu : u.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Algebra.algebraMapSubmonoid (Om n) (pComplement p)))
  refine ⟨u.comp e.toRingHom, (RingHom.Flat.of_bijective e.bijective).comp hu, ?_⟩
  apply RingHom.ext
  intro x
  change u (zetaOHom n x) = localPoint p n x
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (proj n x)
  rw [zetaOHom, localPoint, habiroPoint, habiroPoint, RingHom.comp_apply,
    RingHom.comp_apply, ← hf, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
  rfl

/-- The derived extension comparison is invertible on the alternating nerve. -/
theorem isIso_localComparison (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (A : SmoothZ) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.app E[A]) := by
  obtain ⟨g, hg, he⟩ := localPoint_flat_factor p n hn
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)) E[A]
    (habiro_nerve_regular A hn (isCyclOrQInt_cycl n))

end Nerve

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, (I.3.1.4.2). The specialized
alternating nerve computes the derived localized fibre, naturally on smooth ℤ-algebras. -/
def localNerveIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Original.ordinary ⋙ extZ ⋙ GO[p,n] ⋙ DerivedCategory.Q) ≅
      habiroCohomology ⋙ localFibreFunctor p n :=
  let e : derivedTotalFunctor habiroData ⋙ localFibreFunctor p n ≅
      Original.ordinary ⋙ extZ ⋙ GO[p,n] ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun A => @asIso _ _ _ _ _ (isIso_localComparison p n hn A))
      (fun f => (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.naturality
        ((Original.ordinary ⋙ extZ).map f))
  e.symm ≪≫ Functor.isoWhiskerRight (@asIso _ _ _ _ _ isIso_habiroCohomologyUnit)
    (localFibreFunctor p n)

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The comparison carries the derived
extension map to the image of the cyclotomic completion unit. -/
theorem localNerveIso_comparison (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n)
    (A : SmoothZ) :
    (derivedExtensionScalarsGeneral.{0,0,0} (localPoint p n)).comparison.app E[A] ≫
      (localNerveIso p n hn).hom.app A =
        (localFibreFunctor p n).map (habiroCohomologyUnit.app A) :=
  (@asIso _ _ _ _ _ (isIso_localComparison p n hn A)).hom_inv_id_assoc
    ((localFibreFunctor p n).map (habiroCohomologyUnit.app A))

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. Transport a class of the
specialized nerve to the cohomology of the derived fibre. -/
@[expose] def localNerveHomologyIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) (i : ℤ) :
    X[p,n] ⋙ homologyFunctor _ _ i ≅
      habiroCohomology ⋙ localFibreFunctor p n ⋙ H[p,n,i] :=
  Functor.isoWhiskerLeft X[p,n] (DerivedCategory.homologyFunctorFactors _ i).symm ≪≫
    Functor.isoWhiskerRight (localNerveIso p n hn) H[p,n,i]

/-- Paper: Complete Theorem I.3.1.4.1, p. 79, (I.3.1.4.3). Relative forms on
`O ⊗ A`, with pullback on forms and the constant inverse conormal power. -/
@[expose] def twistedForms (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℕ) :
    SmoothZ ⥤ ModuleCat.{0} (localCycl p n) :=
  FunctorialDecalage.scalarExtension (localCycl p n) ⋙ relDeRham (localCycl p n) ⋙
    HomologicalComplex.eval _ _ i ⋙ tensorRight L[p,n,-(i : ℤ)]

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. Pullback substitutes in each
factor of an elementary form and leaves the conormal twist fixed. -/
theorem twistedForms_map (p : Nat.Primes) (n : ℕ) [NeZero n] (i : ℕ) {A B : SmoothZ}
    (f : A ⟶ B) (b : localCycl p n ⊗[ℤ] A.obj) (x : Fin i → localCycl p n ⊗[ℤ] A.obj)
    (v : L[p,n,-(i : ℤ)]) :
    let O := localCycl p n
    let g := Algebra.TensorProduct.map (AlgHom.id O O) f.hom.hom.toIntAlgHom
    (twistedForms p n i).map f
      ((b • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) i
        (fun j => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (x j))) ⊗ₜ[O] v) =
      (g b • exteriorPower.ιMulti (O ⊗[ℤ] B.obj) i
        (fun j => KaehlerDifferential.D O (O ⊗[ℤ] B.obj) (g (x j)))) ⊗ₜ[O] v := by
  intro O g
  let u := (FunctorialDecalage.scalarExtension O).map f
  have h := (exists_relDeRhamMap u).exists.choose_spec i b x
  rw [← relDeRhamMap_choice] at h
  exact congrArg (fun y : (deRhamComplexOver O B).X i => y ⊗ₜ[O] v) h

section Symbols

variable {p : Nat.Primes} {n : ℕ} [NeZero n]

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. The class of the ordered symbol
`X₀ᵖ ∏ uₖ` in the localized fibre. The equations for the divided differences
hold in the original algebra of fractions before completion. -/
@[expose] def IsLocalSymbol (hn : n = p.val) (i : ℕ) (A : SmoothZ)
    (V : generatingSets A.obj) (j : Fin (i + 1) → Fin V.val.card)
    (y : (H[p,n,i]).obj (localFibre p n (habiroCohomology.obj A))) : Prop :=
  let U := (stage A V).blocks i
  let Y := habiroLabelPower A V i p.val
  let K := GO[p,n].obj E[A]
  ∃ (u : Fin i → U.toAmbient.Bf U.J) (z : K.cycles i),
    (∀ k, U.scalar (cycl n) * u k = ofPoly U
      (MvPolynomial.X (finProdFinEquiv (k.succ, j k.succ)) ^ p.val -
        MvPolynomial.X (finProdFinEquiv (k.castSucc, j k.succ)) ^ p.val)) ∧
    K.iCycles i z = (1 : localCycl p n) ⊗ₜ[Habiro, localPoint p n]
      habiroStageClass A V i (Y 0 (j 0) * ∏ k, U.toHabiroEnvelope (u k)) ∧
    y = (localNerveHomologyIso p n (hn ▸ p.property.one_lt) i).hom.app A (K.homologyπ i z)

section Construction

-- Uniqueness on elementary wedges identifies the auxiliary diagram D with
-- relative de Rham pullback. Keep the label formula when choosing the isomorphism.
private theorem exists_htNat (hn : n = p.val) (i : ℕ) :
    ∃ e : twistedForms p n i ≅ habiroCohomology ⋙ localFibreFunctor p n ⋙ H[p,n,i],
      ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : Fin (i + 1) → Fin V.val.card),
        let O := localCycl p n
        let a := fun k => (1 : O) ⊗ₜ[ℤ] (V.val.equivFin.symm (j k)).val
        let α : (deRhamComplexOver O A).X i := a 0 • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) i
          (fun k => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (a k.succ))
        IsLocalSymbol hn i A V j (e.hom.app A (α ⊗ₜ[O] twistGenerator p n i)) := by
  let O := localCycl p n
  obtain ⟨D, ω, θ, ρ, hD, hρ, hforms, _, hlabels, _⟩ := local_hodgeTate_natural p n hn
  obtain ⟨e, he, hnat⟩ := hforms i
  let d : FunctorialDecalage.scalarExtension O ⋙ relDeRham O ≅ D :=
    NatIso.ofComponents (fun A => (ω A).symm) (by
      intro A B f
      let u := (FunctorialDecalage.scalarExtension O).map f
      have h : relDeRhamMap u = (ω A).inv ≫ D.map f ≫ (ω B).hom :=
        (relDeRhamMap_choice u).trans
          ((exists_relDeRhamMap u).unique (exists_relDeRhamMap u).exists.choose_spec (hD f))
      exact (ω B).comp_inv_eq.mpr (h.trans (Category.assoc _ _ _).symm))
  let F := HomologicalComplex.eval (ModuleCat.{0} O) (.up ℕ) i ⋙ tensorRight L[p,n,-(i : ℤ)]
  let σ : D ⋙ F ≅ X[p,n] ⋙ homologyFunctor _ _ (i : ℤ) :=
    NatIso.ofComponents e (fun f => hnat f)
  let τ := localNerveHomologyIso p n (hn ▸ p.property.one_lt) i
  refine ⟨Functor.isoWhiskerRight d F ≪≫ σ ≪≫ τ, ?_⟩
  intro A V j _ a α
  obtain ⟨u, x, hu, hx, hθ⟩ := hlabels A V i j
  obtain ⟨z, hz, hclass⟩ := hρ A i x
  refine ⟨u, z, hu, ?_, ?_⟩
  · rw [hz, hx]
  · change τ.hom.app A ((e A).hom ((ω A).inv.f i α ⊗ₜ[O] twistGenerator p n i)) =
      τ.hom.app A _
    apply congrArg (τ.hom.app A)
    exact (he A _).trans ((congrArg (ρ A i).hom hθ).trans hclass)

end Construction

/-- Paper: Complete Theorem I.3.1.4.1, p. 79, (I.3.1.4.3). The natural
Hodge–Tate isomorphism with the cohomology of the localized derived fibre. -/
def htNat (hn : n = p.val) (i : ℕ) :
    twistedForms p n i ≅ habiroCohomology ⋙ localFibreFunctor p n ⋙ H[p,n,i] :=
  (exists_htNat hn i).choose

/-- Paper: Complete Theorem I.3.1.4.1, p. 79. The square for a smooth-algebra
homomorphism uses relative pullback tensored with the identity on the twist,
and the map induced by Habiro cohomology on the derived fibre. -/
theorem htNat_naturality (hn : n = p.val) (i : ℕ) {A B : SmoothZ} (f : A ⟶ B) :
    let u := (FunctorialDecalage.scalarExtension (localCycl p n)).map f
    ModuleCat.ofHom (TensorProduct.map ((relDeRhamMap u).f i).hom
      (LinearMap.id (M := (L[p,n,-(i : ℤ)] : Type)) (R := localCycl p n))) ≫
        (htNat hn i).hom.app B =
      (htNat hn i).hom.app A ≫
        (H[p,n,i]).map ((localFibreFunctor p n).map (habiroCohomology.map f)) :=
  (htNat hn i).hom.naturality f

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. In the dual basis of the conormal
twist, the comparison sends a labelled elementary form to the ordered product
of the power and divided differences. -/
theorem htNat_labels (hn : n = p.val) (i : ℕ) (A : SmoothZ) (V : generatingSets A.obj)
    (j : Fin (i + 1) → Fin V.val.card) :
    let O := localCycl p n
    let a := fun k => (1 : O) ⊗ₜ[ℤ] (V.val.equivFin.symm (j k)).val
    let α : (deRhamComplexOver O A).X i := a 0 • exteriorPower.ιMulti (O ⊗[ℤ] A.obj) i
      (fun k => KaehlerDifferential.D O (O ⊗[ℤ] A.obj) (a k.succ))
    IsLocalSymbol hn i A V j ((htNat hn i).hom.app A (α ⊗ₜ[O] twistGenerator p n i)) :=
  (exists_htNat hn i).choose_spec A V j

end Symbols

end Masullo.ADII.Hab.PrimePower
