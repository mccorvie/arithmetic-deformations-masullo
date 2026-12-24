module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Naturality
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Normalized
public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete I.3.5.3.1, p. 102. View the completed prime factors as
Taylor modules by the actual map from the h-adic base to D_p. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory TauCeti ModuleCat
open PeriodEnvelope hiding complete
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

private theorem scalar_ext {A : Type} [CommRing A] (t : A) (p : ℕ)
    (f g : Sh →+* AdicCompletion (Ideal.span {(p : A), t}) A)
    (hf : f (algebraMap S Sh h) = algebraMap A _ t)
    (hg : g (algebraMap S Sh h) = algebraMap A _ t) : f = g := by
  let I := Ideal.span {(p : A), t}
  let J := I.map (algebraMap A (AdicCompletion I A))
  have : IsAdicComplete J (AdicCompletion I A) :=
    AdicCompletion.isAdicComplete_self I (Submodule.fg_span (Set.toFinite _))
  have ht : algebraMap A (AdicCompletion I A) t ∈ J :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine AdicCompletion.ringHom_ext (J := J) (Submodule.fg_span_singleton h) ?_ ?_ ?_
  · erw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      RingHom.comp_apply, hf]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  · erw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      RingHom.comp_apply, hg]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  · apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · have hq : (Polynomial.X : S) = h + 1 := (sub_add_cancel _ _).symm
      erw [hq, map_add, map_add, map_one, map_one, RingHom.comp_apply, RingHom.comp_apply, hf, hg]

variable (p : Nat.Primes)
local instance factScalars : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "T(" D ")" => Affine.coefficient (Chart.pres D)
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "H(" D ")" => primeCompletion p T(D)
local notation "j(" D ")" => algebraMap T(D) (AdicCompletion (primeIdeal p T(D)) T(D))

/-- The comparison carries the D_p action restricted to the Taylor ring
to the original Taylor scalar action. -/
theorem taylorEquiv_scalar (D : Chart) :
    (taylorEquiv p D).toRingHom.comp ((factorBase p D.setup).comp (toPadicTaylor p.val)) =
      algebraMap Sh H(D) := by
  refine scalar_ext (parameter T(D)) p.val _ _ ?_ ?_
  · erw [RingHom.comp_apply, RingHom.comp_apply, toPadicTaylor_h, factorBase_X]
    exact (taylorEquiv_of p D (parameter Env(D))).trans
      (congrArg j(D) (taylorEval_scalar p D h))
  · exact IsScalarTower.algebraMap_apply Sh T(D)
      (AdicCompletion (primeIdeal p T(D)) T(D)) _

local notation "G" => (prime p ⋙ modules Dp ⋙ restrictScalars (toPadicTaylor p.val))
local notation "H" => (primeCompletionFunctor p ⋙ Affine.Comparison.underlying)

/-- Module isomorphism using the actual Taylor scalars on both sides. -/
def taylorModule (D : Chart) : (G).obj D ≅ (H).obj T(D) := by
  let := (factorBase p D.setup).toAlgebra
  let e : (G).obj D ≃ₗ[Sh] (H).obj T(D) :=
    { (taylorEquiv p D).toAddEquiv with
      map_smul' := fun a x => by
        have hx := RingHom.congr_fun (taylorEquiv_scalar p D) a
        exact (map_mul (taylorEquiv p D) (factorBase p D.setup (toPadicTaylor p.val a)) x).trans
          ((congrArg (· * taylorEquiv p D x) hx).trans (Algebra.smul_def _ _).symm) }
  exact e.toModuleIso


private theorem taylorModule_natural {D E : Chart} (f : D ⟶ E) (a : T(D) ⟶ T(E))
    (ha : a.hom.toRingHom = D.pres.localCompletedMap E.pres.toPresentation
      ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ f) :
    (G).map f ≫ (taylorModule p E).hom = (taylorModule p D).hom ≫ (H).map a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact RingHom.congr_fun (taylorEquiv_natural p f a ha) x

local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R'}

/-- The cosimplicial prime factors restricted along the Taylor ring
are the existing coefficientwise completed Taylor nerve. -/
def taylorNerve (q : Equations U) :
    cech q ⋙ (G) ≅ Affine.finiteCech U ⋙ (H) :=
  NatIso.ofComponents (fun a => taylorModule p ((cech q).obj a))
    (fun f => taylorModule_natural p ((cech q).map f) ((Affine.finiteCech U).map f)
      (simplex_taylor q f))

/-- Naturality on the original (p,h)-completed Taylor nerves under
substitution of labels along maps of the special fibres. -/
theorem taylorNerve_substitution (q : Equations U) (s : Equations V)
    (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    Functor.whiskerRight (substitution q s f v hv) (G) ≫ (taylorNerve p s).hom =
      (taylorNerve p q).hom ≫ Functor.whiskerRight (Affine.substitution U V f v hv) (H) := by
  apply NatTrans.ext
  funext a
  exact taylorModule_natural p (onBlock q s f v hv a) ((Affine.substitution U V f v hv).app a)
    (onBlock_taylor q s f v hv a)

open Hab.PeriodNormalization

/-- The original normalized Taylor complex after termwise joint completion,
identified with the restriction of the normalized D_p prime factors.
Thus the left side of normalizedComparison uses these same cochains. -/
def taylorCochainIso (q : Equations U) :
    ((restrictScalars (toPadicTaylor p.val)).mapHomologicalComplex (.up ℕ)).obj
        ((primeCochains p).obj (cech q)) ≅
      Affine.normalize (Affine.finiteCech U ⋙ primeCompletionFunctor p) :=
  (moduleNormalizationIso (restrictScalars (toPadicTaylor p.val))).app
      (cech q ⋙ prime p ⋙ modules Dp) ≪≫
    (moduleNormalization Sh).mapIso (taylorNerve p q) ≪≫
    ((affineNormalizationIso (𝟭 (ModuleCat.{0} Sh))).app
      (Affine.finiteCech U ⋙ primeCompletionFunctor p)).symm

/-- Normalizing the cosimplicial comparison respects every compatible
substitution on the special fibres. -/
theorem taylorCochainIso_natural (q : Equations U) (s : Equations V)
    (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    ((restrictScalars (toPadicTaylor p.val)).mapHomologicalComplex (.up ℕ)).map
      ((primeCochains p).map (substitution q s f v hv)) ≫ (taylorCochainIso p s).hom =
      (taylorCochainIso p q).hom ≫ Affine.normalizeMap
        (Functor.whiskerRight (Affine.substitution U V f v hv) (primeCompletionFunctor p)) := by
  let r := Functor.whiskerRight (substitution q s f v hv) (prime p ⋙ modules Dp)
  let a := Functor.whiskerRight (Affine.substitution U V f v hv) (primeCompletionFunctor p)
  have h₁ := (moduleNormalizationIso (restrictScalars (toPadicTaylor p.val))).hom.naturality r
  have h₂ := taylorNerve_substitution p q s f v hv
  have h₃ := (affineNormalizationIso (𝟭 (ModuleCat.{0} Sh))).inv.naturality a
  exact ((CommSq.mk h₁).vert_comp
    (((moduleNormalization Sh).map_commSq (CommSq.mk h₂)).vert_comp (CommSq.mk h₃))).w

/-- The scalar-restricted prime module isomorphism acts by `taylorEquiv`. -/
theorem taylorModule_hom_apply (D : Chart)
    (x : (prime p ⋙ modules Dp ⋙ restrictScalars (toPadicTaylor p.val)).obj D) :
    (taylorModule p D).hom x = taylorEquiv p D x := by
  rfl

/-- On ambient terms, `taylorCochainIso` intertwines the normalized inclusion with
`taylorModule`. -/
theorem taylorCochainIso_inclusion (q : Equations U) (n : ℕ) :
    ((taylorCochainIso p q).hom.f n) ≫
        ModuleCat.ofHom
          (X := (Affine.normalize (Affine.finiteCech U ⋙ primeCompletionFunctor p)).X n)
          (Y := ((Affine.finiteCech U ⋙ primeCompletionFunctor p) ⋙
            Affine.Comparison.underlying).obj (SimplexCategory.mk n))
          (Affine.normalizedTerm (Affine.finiteCech U ⋙ primeCompletionFunctor p) n).subtype =
      (restrictScalars (toPadicTaylor p.val)).map
          (Hab.PeriodNormalization.inclusion (cech q ⋙ prime p ⋙ modules Dp) n) ≫
        (taylorModule p ((cech q).obj (SimplexCategory.mk n))).hom := by
  let D := Affine.finiteCech U ⋙ primeCompletionFunctor p
  let a := (affineNormalizationIso (𝟭 (ModuleCat.{0} Sh))).app D
  let m := (moduleNormalizationIso (restrictScalars (toPadicTaylor p.val))).hom.app
    (cech q ⋙ prime p ⋙ modules Dp)
  let t := (moduleNormalization Sh).map (taylorNerve p q).hom
  have ha := affineNormalizationIso_inclusion D (𝟭 (ModuleCat.{0} Sh)) n
  have hinv : a.inv.f n ≫ a.hom.f n = 𝟙 _ := HomologicalComplex.congr_hom a.inv_hom_id n
  have h1 : (m.f n ≫ t.f n ≫ a.inv.f n) ≫
      (a.hom.f n ≫ Hab.PeriodNormalization.inclusion ((D ⋙ Affine.Comparison.underlying) ⋙
        𝟭 (ModuleCat.{0} Sh)) n) =
      m.f n ≫ t.f n ≫ Hab.PeriodNormalization.inclusion (D ⋙ Affine.Comparison.underlying) n :=
    (Category.assoc _ _ _).trans (congrArg (m.f n ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (t.f n ≫ ·) (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) hinv)).trans (Category.id_comp _)))))
  have h2 : m.f n ≫ t.f n ≫ Hab.PeriodNormalization.inclusion (D ⋙ Affine.Comparison.underlying) n =
      (restrictScalars (toPadicTaylor p.val)).map
          (Hab.PeriodNormalization.inclusion (cech q ⋙ prime p ⋙ modules Dp) n) ≫
        (taylorModule p ((cech q).obj (SimplexCategory.mk n))).hom :=
    (congrArg (m.f n ≫ ·) (normalizedMap_inclusion (taylorNerve p q).hom n)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (taylorModule p ((cech q).obj (SimplexCategory.mk n))).hom)
          (moduleNormalizationIso_inclusion (restrictScalars (toPadicTaylor p.val))
            (cech q ⋙ prime p ⋙ modules Dp) n)))
  exact (congrArg (((taylorCochainIso p q).hom.f n) ≫ ·) ha.symm).trans (h1.trans h2)

/-- Inverse form of `taylorCochainIso_inclusion` on ambient terms. -/
theorem taylorCochainIso_inv_inclusion (q : Equations U) (n : ℕ) :
    ((taylorCochainIso p q).inv.f n) ≫
        (restrictScalars (toPadicTaylor p.val)).map
          (Hab.PeriodNormalization.inclusion (cech q ⋙ prime p ⋙ modules Dp) n) =
      ModuleCat.ofHom
          (X := (Affine.normalize (Affine.finiteCech U ⋙ primeCompletionFunctor p)).X n)
          (Y := ((Affine.finiteCech U ⋙ primeCompletionFunctor p) ⋙
            Affine.Comparison.underlying).obj (SimplexCategory.mk n))
          (Affine.normalizedTerm (Affine.finiteCech U ⋙ primeCompletionFunctor p) n).subtype ≫
        (taylorModule p ((cech q).obj (SimplexCategory.mk n))).inv := by
  let fi := ((taylorCochainIso p q).inv.f n)
  let fh := ((taylorCochainIso p q).hom.f n)
  let ti := (taylorModule p ((cech q).obj (SimplexCategory.mk n))).inv
  let th := (taylorModule p ((cech q).obj (SimplexCategory.mk n))).hom
  let inc := (restrictScalars (toPadicTaylor p.val)).map
    (Hab.PeriodNormalization.inclusion (cech q ⋙ prime p ⋙ modules Dp) n)
  let sub := ModuleCat.ofHom
    (X := (Affine.normalize (Affine.finiteCech U ⋙ primeCompletionFunctor p)).X n)
    (Y := ((Affine.finiteCech U ⋙ primeCompletionFunctor p) ⋙
      Affine.Comparison.underlying).obj (SimplexCategory.mk n))
    (Affine.normalizedTerm (Affine.finiteCech U ⋙ primeCompletionFunctor p) n).subtype
  have hinv : fi ≫ fh = 𝟙 _ := HomologicalComplex.congr_hom (taylorCochainIso p q).inv_hom_id n
  have h1 : fi ≫ (fh ≫ sub) ≫ ti = sub ≫ ti :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ti)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sub) hinv)).trans (Category.id_comp sub)))
  have h2 : fi ≫ (inc ≫ th) ≫ ti = fi ≫ inc :=
    congrArg (fi ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (inc ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id inc)))
  exact h2.symm.trans ((congrArg (fun f => fi ≫ f ≫ ti) (taylorCochainIso_inclusion p q n)).symm.trans h1)

end Masullo.ADII.Scholze.ToricNerve
