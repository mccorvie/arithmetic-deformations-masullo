module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion
public import Masullo.PartI.Chapter3.PrimeComparison.CompletedPrimeComplex.Envelopes
public import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre
import Masullo.PartI.Chapter3.PrimeComparison.CompletedPrimeComplex_Imports

/-!
# Completion of the complex at (p,h)

Complete, Corollary I.3.3.2.1, p. 90. The cosimplicial algebra of `(p,h)`-completed q-PD
envelopes of a polynomial presentation is constructed in `CompletedPrimeComplex.Envelopes`.

* `Scholze.toPrimeCech_isDerivedCompletion` is the first sentence of the corollary.
* `Scholze.toPrimeFrame_isDerivedCompletion` is the second one, in étale coordinates.
* `Scholze.primeCechFrameIso` compares the two completed complexes.

All complexes are objects of ordinary derived categories. The identifications with
q-crystalline and relative prismatic cohomology quoted in the printed proof are not part
of the corollary and are not stated here.
-/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory Limits
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

namespace Scholze

open Masullo.ADII.Affine DerivedCompletion
open Masullo.ADII.Hab (Habiro habiroCohomology taylor)
open Masullo.ADII.Hab.TaylorBaseChange (restrictionIso toTaylor)
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. A map exhibits its target as the derived
completion of its source along `I` if the target is derived `I`-complete and the map is
universal among maps to derived `I`-complete objects. -/
@[expose] def IsDerivedCompletionMap {B : Type} [CommRing B] (I : Ideal B)
    {K L : DerivedCategory (ModuleCat.{0} B)} (u : K ⟶ L) : Prop :=
  IsDerivedComplete I L ∧ ∀ T : DerivedCategory (ModuleCat.{0} B), IsDerivedComplete I T →
    Function.Bijective (fun g : L ⟶ T => u ≫ g)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Non-vacuity: the unit of the derived
completion functor for a finite family satisfies the property. -/
theorem derivedCompletionUnit_isDerivedCompletion {B : Type} [CommRing B] {r : ℕ} (b : Fin r → B)
    (K : DerivedCategory (ModuleCat.{0} B)) :
    IsDerivedCompletionMap (Ideal.span (Set.range b)) ((derivedCompletionUnit B b).app K) :=
  ⟨(derivedCompletion_isReflection B b).1 K, (derivedCompletion_isReflection B b).2 K⟩

private theorem completion_precomp {B : Type} [CommRing B] (I : Ideal B)
    {K L L' : DerivedCategory (ModuleCat.{0} B)} {u : K ⟶ L} (i : L ≅ L')
    (hu : IsDerivedCompletionMap I u) : IsDerivedCompletionMap I (u ≫ i.hom) := by
  refine ⟨fun r hr => (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso i r).mp (hu.1 r hr), fun T hT => ?_⟩
  have he : (fun g : L' ⟶ T => (u ≫ i.hom) ≫ g) = (fun g => u ≫ g) ∘ fun g => i.hom ≫ g :=
    funext fun g => Category.assoc _ _ _
  rw [he]
  exact (hu.2 T hT).comp i.symm.homFromEquiv.bijective

private theorem completion_iso_comp {B : Type} [CommRing B] (I : Ideal B)
    {K K' L : DerivedCategory (ModuleCat.{0} B)} (i : K' ≅ K) {u : K ⟶ L}
    (hu : IsDerivedCompletionMap I u) : IsDerivedCompletionMap I (i.hom ≫ u) := by
  refine ⟨hu.1, fun T hT => ?_⟩
  have he : (fun g : L ⟶ T => (i.hom ≫ u) ≫ g) = (fun g => i.hom ≫ g) ∘ fun g => u ≫ g :=
    funext fun g => Category.assoc _ _ _
  rw [he]
  exact i.symm.homFromEquiv.bijective.comp (hu.2 T hT)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The ideal `(p,h)` of the Habiro ring. -/
@[expose] def habiroPrimeIdeal (p : Nat.Primes) : Ideal Habiro :=
  Ideal.span {(p.val : Habiro), algebraMap S Habiro h}

section TaylorCompletion

open Pretriangulated DerivedCompleteRecurrence
local notation "DSh" => DerivedCategory (ModuleCat Sh)
local notation "DHab" => DerivedCategory (ModuleCat Habiro)

private theorem sw341_09_complete_span {B : Type} [CommRing B]
    {K : DerivedCategory (ModuleCat.{0} B)} {s : Set B}
    (hK : ∀ b ∈ s, IsDerivedCompleteAt K b) : IsDerivedComplete (Ideal.span s) K := by
  have hle : Ideal.span s ≤ derivedCompleteIdeal K :=
    Ideal.span_le.mpr fun b hb => mem_derivedCompleteIdeal_iff.mpr (hK b hb)
  exact fun _ hb => mem_derivedCompleteIdeal_iff.mp (hle hb)

private theorem sw341_09_cone_orthogonal {K L W : DSh} {r : Sh} {u : K ⟶ L}
    (hu : IsDerivedCompletionMap (Ideal.span {r}) u)
    {v : L ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk u v w ∈ distTriang DSh)
    {T : DSh} (hT : IsDerivedComplete (Ideal.span {r}) T) (g : W ⟶ T) : g = 0 := by
  have h₁ : u ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have h₃ : w ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  have h₂ : v ≫ g = 0 := (hu.2 T hT).injective (by
    show u ≫ v ≫ g = u ≫ 0
    rw [← Category.assoc, h₁, zero_comp, comp_zero])
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₃ _ hd g h₂
  let a := (shiftEquiv DSh (1 : ℤ)).toAdjunction
  obtain ⟨c, hc⟩ := (hu.2 _ (isDerivedComplete_shift _ hT (-1))).surjective (a.homEquiv K T b)
  have hc' : u⟦(1 : ℤ)⟧' ≫ (a.homEquiv L T).symm c = b := by
    rw [← Adjunction.homEquiv_naturality_left_symm]
    exact (congrArg _ hc).trans ((a.homEquiv K T).symm_apply_apply b)
  have hb' : g = w ≫ b := hb
  rw [hb', ← hc', ← Category.assoc, h₃, zero_comp]

-- A cone of multiplication by r is annihilated by r².
private theorem sw341_09_scalar_cone_complete (r : Sh) {W V : DSh}
    {b : W ⟶ V} {c : V ⟶ W⟦(1 : ℤ)⟧}
    (hV : Triangle.mk (r • 𝟙 W) b c ∈ distTriang DSh) :
    IsDerivedComplete (Ideal.span {r}) V := by
  apply sw341_09_complete_span
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  have hb : (r • 𝟙 W) ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hV
  have hc : c ≫ (r • 𝟙 W)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hV
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hc
  rw [Linear.smul_comp, Category.id_comp] at hb
  obtain ⟨d, hd⟩ := Triangle.yoneda_exact₃ _ hV (r • 𝟙 V) (by
    show b ≫ (r • 𝟙 V) = 0
    rw [Linear.comp_smul, Category.comp_id, hb])
  have hd' : r • 𝟙 V = c ≫ d := hd
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom, pow_two, mul_smul]
  conv_lhs => rw [hd']
  rw [← Linear.smul_comp, hc, zero_comp]

private theorem sw341_09_prime_cone_invertible {K L W : DSh} {r : Sh} {u : K ⟶ L}
    (hu : IsDerivedCompletionMap (Ideal.span {r}) u)
    {v : L ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk u v w ∈ distTriang DSh) :
    IsIso (r • 𝟙 W) := by
  obtain ⟨V, b, c, hV⟩ := distinguished_cocone_triangle (r • 𝟙 W)
  have hc := sw341_09_scalar_cone_complete r hV
  have hb : b = 0 := sw341_09_cone_orthogonal hu hd hc b
  obtain ⟨d, hd'⟩ := Triangle.yoneda_exact₃ _ hV (𝟙 V) (by
    change b ≫ 𝟙 V = 0
    rw [Category.comp_id, hb])
  let a := (shiftEquiv DSh (1 : ℤ)).toAdjunction
  have hd₀ : d = 0 := (a.homEquiv W V).injective
    ((sw341_09_cone_orthogonal hu hd (isDerivedComplete_shift _ hc (-1)) (a.homEquiv W V d)).trans
      (by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]))
  have hz : IsZero V := (IsZero.iff_id_eq_zero _).mpr (hd'.trans (by rw [hd₀, comp_zero]))
  exact (Triangle.isZero₃_iff_isIso₁ _ hV).mp hz

-- Restriction preserves invertibility of the natural-number scalar on the cone.
private theorem sw341_09_restrict_prime_precomp (p : Nat.Primes) {K L : DSh} {u : K ⟶ L}
    (hu : IsDerivedCompletionMap (Ideal.span {(p.val : Sh)}) u)
    {T : DHab} (hT : IsDerivedCompleteAt T (p.val : Habiro)) :
    Function.Bijective (fun g : (resD).obj L ⟶ T => (resD).map u ≫ g) := by
  obtain ⟨W, v, w, hW⟩ := distinguished_cocone_triangle u
  have hW' := sw341_09_prime_cone_invertible hu hW
  have hmap : IsIso ((resD).map ((p.val : Sh) • 𝟙 W)) := Functor.map_isIso _ _
  have hs : IsIso ((p.val : Habiro) • 𝟙 ((resD).obj W)) := by
    rw [Nat.cast_smul_eq_nsmul]
    change IsIso ((p.val : ℕ) • 𝟙 ((resD).obj W))
    rw [Nat.cast_smul_eq_nsmul, Functor.map_nsmul, (resD).map_id] at hmap
    exact hmap
  have orthogonal {Z : DHab} (hZ : IsIso ((p.val : Habiro) • 𝟙 Z)) (g : Z ⟶ T) : g = 0 :=
    DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hT
      ⟨fun _ _ e => (cancel_epi _).mp e,
        fun f => ⟨inv ((p.val : Habiro) • 𝟙 Z) ≫ f, IsIso.hom_inv_id_assoc _ _⟩⟩ g
  have hshift : IsIso ((p.val : Habiro) • 𝟙 (((resD).obj W)⟦(-1 : ℤ)⟧)) := by
    rw [← (shiftFunctor DHab (-1 : ℤ)).map_id, ← Functor.map_smul]
    infer_instance
  have hd := (resD).map_distinguished _ hW
  let Tr := (resD).mapTriangle.obj (Triangle.mk u v w)
  have hd' : Tr ∈ distTriang DHab := hd
  refine ⟨fun g g' he => ?_, fun g => ?_⟩
  · have hz : Tr.mor₁ ≫ (g - g') = 0 :=
      (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr he)
    obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ Tr hd' (g - g') hz
    exact sub_eq_zero.mp (hb.trans (by rw [orthogonal hs b, comp_zero]))
  · obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang Tr hd') g (orthogonal hshift _)
    exact ⟨b, hb.symm⟩

private theorem sw341_09_taylor_then_prime (p : Nat.Primes) (A : SmoothZ)
    {L : DSh} {u : (Qh).obj (cochains.obj A) ⟶ L}
    (hu : IsDerivedCompletionMap (Ideal.span {(p.val : Sh)}) u)
    (hL : IsDerivedCompleteAt L (algebraMap S Sh h)) :
    IsDerivedCompletionMap (habiroPrimeIdeal p)
      (toTaylor.app A ≫ restrictionIso.inv.app A ≫ (resD).map u) := by
  let K := (Qh).obj (cochains.obj A)
  let v : habiroCohomology.obj A ⟶ (resD).obj K :=
    toTaylor.app A ≫ restrictionIso.inv.app A
  rw [← Category.assoc (toTaylor.app A)]
  change IsDerivedCompletionMap (habiroPrimeIdeal p) (v ≫ (resD).map (X := K) u)
  refine ⟨sw341_09_complete_span ?_, fun T hT => ?_⟩
  · intro a ha
    apply (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro Sh taylor _ a).mpr
    rcases Set.mem_insert_iff.mp ha with hp | hh
    · rw [hp, map_natCast]
      exact hu.1 _ (Ideal.mem_span_singleton_self _)
    · rw [Set.mem_singleton_iff.mp hh, Hab.taylor_algebraMap]
      exact hL
  · have hTp := hT (p.val : Habiro) (Ideal.subset_span (Set.mem_insert _ _))
    have hTh := hT (algebraMap S Habiro h)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let e := (Hab.TaylorNatural.completedComparison.app A) ≪≫ (restrictionIso.app A).symm
    let η := Hab.taylorCompletionUnit.app (habiroCohomology.obj A)
    have he : v = η ≫ e.hom := Category.assoc _ _ _
    rw [he]
    let c := (resD).map (X := K) u
    have hb := (Hab.taylorCompletionUnit_bijective _ hTh).comp
      (e.symm.homFromEquiv.bijective.comp (sw341_09_restrict_prime_precomp p hu hTp))
    change Function.Bijective (fun g : (resD).obj L ⟶ T => η ≫ e.hom ≫ c ≫ g) at hb
    change Function.Bijective (fun g : (resD).obj L ⟶ T => ((η ≫ e.hom) ≫ c) ≫ g)
    have hassoc (g : (resD).obj L ⟶ T) :
        ((η ≫ e.hom) ≫ c) ≫ g = η ≫ e.hom ≫ c ≫ g :=
      (Category.assoc (η ≫ e.hom) c g).trans (Category.assoc η e.hom (c ≫ g))
    rw [funext hassoc]
    exact hb

end TaylorCompletion

section Cech

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (p : Nat.Primes)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The comparison of the Čech–Alexander complex
of one presentation with the completed cochains on all generating sets. -/
def primeCechToCommon (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    U.primeCechAlexander p ⟶ normalize (completedCommon p A) :=
  normalizeMap ((U.primeEnvelopeNerveIso p).hom ≫
    Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p))

/-- The comparison is induced by the identification of the completed envelopes and the lift
map of the presentation. -/
theorem primeCechToCommon_def (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    primeCechToCommon p U A φ = normalizeMap ((U.primeEnvelopeNerveIso p).hom ≫
      Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)) := by rfl

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Any one finite polynomial presentation
computes the completed cochains. -/
theorem quasiIso_primeCechToCommon (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) : QuasiIso (primeCechToCommon p U A φ) := by
  have := quasiIso_completed_liftMap p U A φ
  have hi : IsIso (normalizeMap (U.primeEnvelopeNerveIso p).hom) :=
    ⟨normalizeMap (U.primeEnvelopeNerveIso p).inv, by
      rw [← normalizeMap_comp, Iso.hom_inv_id, normalizeMap_id], by
      rw [← normalizeMap_comp, Iso.inv_hom_id, normalizeMap_id]⟩
  rw [primeCechToCommon_def, normalizeMap_comp]
  exact (quasiIso_iff_comp_left (normalizeMap (U.primeEnvelopeNerveIso p).hom) _).mpr this

/-- The comparison with the completed cochains is inverted in the derived category. -/
theorem isIso_primeCechToCommon (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) : IsIso ((Qh).map (primeCechToCommon p U A φ)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (quasiIso_primeCechToCommon p U A φ))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The map in `D(Ŝ)` from the common Taylor
complex to the Čech–Alexander complex of the completed envelopes. -/
def commonToPrimeCech (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (Qh).obj (cochains.obj A) ⟶ (Qh).obj (U.primeCechAlexander p) :=
  have := isIso_primeCechToCommon p U A φ
  (Qh).map (normalizeMap (toCompletedCommon p A)) ≫ inv ((Qh).map (primeCechToCommon p U A φ))

/-- The map is determined by the termwise completion of the common cochains. -/
theorem commonToPrimeCech_fac (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    commonToPrimeCech p U A φ ≫ (Qh).map (primeCechToCommon p U A φ) =
      (Qh).map (normalizeMap (toCompletedCommon p A)) := by
  have := isIso_primeCechToCommon p U A φ
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Over the completed base the Čech–Alexander
complex of the completed envelopes is the derived p-completion of the common complex. -/
theorem commonToPrimeCech_isDerivedCompletion (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    IsDerivedCompletionMap (Ideal.span {((p : ℕ) : Sh)}) (commonToPrimeCech p U A φ) := by
  have := isIso_primeCechToCommon p U A φ
  exact completion_precomp _ (asIso ((Qh).map (primeCechToCommon p U A φ))).symm
    (completedCommon_derivedCompletion p A)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The comparison map from `C_ℋ(A)` to the
Čech–Alexander complex of the `(p,h)`-completed q-PD envelopes, with scalars restricted
along the Taylor map `ℋ → Ŝ`. -/
def toPrimeCech (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    habiroCohomology.obj A ⟶ (resD).obj ((Qh).obj (U.primeCechAlexander p)) :=
  toTaylor.app A ≫ restrictionIso.inv.app A ≫ (resD).map (commonToPrimeCech p U A φ)

/-- The comparison map is the Taylor comparison followed by completion at `p`. -/
theorem toPrimeCech_def (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    toPrimeCech p U A φ = toTaylor.app A ≫ restrictionIso.inv.app A ≫
      (resD).map (commonToPrimeCech p U A φ) := by rfl

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The derived `(p,h)`-completion of `C_ℋ(A)` is
computed by the Čech–Alexander complex of the `(p,h)`-completed q-PD envelopes of a
polynomial presentation. The presentation is any finite one of any smooth lift of `A`.

Deviation: derived completion is expressed by its universal property in `D(ℋ)`. -/
theorem toPrimeCech_isDerivedCompletion (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    IsDerivedCompletionMap (habiroPrimeIdeal p) (toPrimeCech p U A φ) := by
  rw [toPrimeCech_def]
  apply sw341_09_taylor_then_prime p A (commonToPrimeCech_isDerivedCompletion p U A φ)
  have := isIso_primeCechToCommon p U A φ
  apply (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    (asIso ((Qh).map (primeCechToCommon p U A φ))) _).mpr
  exact PrimeAction.normalize_complete p (common A) (primeCompletionFunctor p) (fun _ => rfl) _
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The derived completion functor of `D(ℋ)` at the
pair `(p,h)`, applied to `C_ℋ(A)`, is uniquely isomorphic under `C_ℋ(A)` to the
Čech–Alexander complex. -/
theorem existsUnique_primeCechIso (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    ∃! i : (derivedCompletionFunctor Habiro ![(p.val : Habiro), algebraMap S Habiro h]).obj
          (habiroCohomology.obj A) ≅ (resD).obj ((Qh).obj (U.primeCechAlexander p)),
      (derivedCompletionUnit Habiro ![(p.val : Habiro), algebraMap S Habiro h]).app
        (habiroCohomology.obj A) ≫ i.hom = toPrimeCech p U A φ := by
  have hI : Ideal.span (Set.range ![(p.val : Habiro), algebraMap S Habiro h]) =
      habiroPrimeIdeal p := by
    rw [Matrix.range_cons_cons_empty, habiroPrimeIdeal]
  have hu := derivedCompletionUnit_isDerivedCompletion
    ![(p.val : Habiro), algebraMap S Habiro h] (habiroCohomology.obj A)
  rw [hI] at hu
  obtain ⟨i, hi, hun⟩ := FramedCompletion.existsUnique_iso (IsDerivedComplete (habiroPrimeIdeal p))
    (Iso.refl (habiroCohomology.obj A)) _ _ hu (toPrimeCech_isDerivedCompletion p U A φ)
  exact ⟨i, hi.trans (Category.id_comp _), fun j hj => hun j (hj.trans (Category.id_comp _).symm)⟩

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Every smooth algebra has a finite polynomial
presentation of a lift, so the corollary applies to every `A`. -/
theorem exists_primePresentation (A : SmoothZ) :
    ∃ (e : ℕ) (R : Type) (_ : CommRing R) (_ : Algebra S R) (_ : ToricPresentation e R),
      Nonempty (red(R) ≃+* A.obj) := by
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  exact ⟨_, _, _, _, stage A V, ⟨fiberEquiv A⟩⟩

end Cech

section IteratedCompletion

open RingTheory.Sequence

private theorem sw341_09_completion_end_eq_id {B M : Type} [CommRing B] [AddCommGroup M]
    [Module B M] (I : Ideal B) (hI : I.FG)
    (f : AdicCompletion I M →ₗ[B] AdicCompletion I M)
    (hf : ∀ x, f (AdicCompletion.of I M x) = AdicCompletion.of I M x)
    (z : AdicCompletion I M) : f z = z := by
  refine AdicCompletion.ext fun n => ?_
  let π := AdicCompletion.eval I M n
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (I ^ n • (⊤ : Submodule B M)) (π z)
  have hx' : π (AdicCompletion.of I M x) = π z := (AdicCompletion.eval_of I M n x).trans hx
  have hz : z - AdicCompletion.of I M x ∈
      I ^ n • (⊤ : Submodule B (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, hx', sub_self]
  have hfz : π (f (z - AdicCompletion.of I M x)) = 0 :=
    AdicCompletion.pow_smul_top_le_ker_eval (M := M) I n
      (Submodule.smul_top_le_comap_smul_top (I ^ n) f hz)
  rw [map_sub, map_sub, hf, hx', sub_eq_zero] at hfz
  exact hfz

private theorem sw341_09_iterated_completion {M : Type} [AddCommGroup M] [Module S M]
    (a : S) (J : Ideal Sh) (hJ : (Ideal.span {a}).map (algebraMap S Sh) = J)
    (hr : IsWeaklyRegular M [h, a]) :
    ∃! i : AdicCompletion (Ideal.span {a, h}) M ≃+ AdicCompletion J (AdicCompletion Ih M),
      (∀ (s : S) z, i (s • z) = algebraMap S Sh s • i z) ∧
        ∀ x : M, i (AdicCompletion.of _ M x) =
          AdicCompletion.of J (AdicCompletion Ih M) (AdicCompletion.of Ih M x) := by
  subst J
  rw [Ideal.span_insert]
  let I : Ideal S := Ideal.span {a}
  have ha (n : ℕ) : IsSMulRegular (M ⧸ (Ih ^ n • ⊤ : Submodule S M)) a := by
    change IsSMulRegular (M ⧸ (Ideal.span {h} ^ n • ⊤ : Submodule S M)) a
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1
  let u := AdicCompletion.iteratedEquivSup M ha
  let e := u.symm.trans (AdicCompletion.mapAlgebraMapLinearEquiv I Sh (AdicCompletion Ih M))
  have he (x : M) : e (AdicCompletion.of (I ⊔ Ih) M x) =
      AdicCompletion.of (I.map (algebraMap S Sh)) (AdicCompletion Ih M) (AdicCompletion.of Ih M x) := by
    have hu : u (AdicCompletion.of I (AdicCompletion Ih M) (AdicCompletion.of Ih M x)) =
        AdicCompletion.of (I ⊔ Ih) M x := by
      rw [AdicCompletion.iteratedEquivSup_apply, AdicCompletion.iteratedToSup_of_of]
    rw [← hu, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      AdicCompletion.mapAlgebraMapLinearEquiv_of]
  refine ⟨e.toAddEquiv, ⟨fun s z => (e.map_smul s z).trans (algebraMap_smul Sh s _).symm, he⟩,
    fun j hj => ?_⟩
  let f : AdicCompletion (I ⊔ Ih) M →ₗ[S] AdicCompletion (I.map (algebraMap S Sh))
      (AdicCompletion Ih M) :=
    { j.toAddMonoidHom with map_smul' := fun s z => (hj.1 s z).trans (algebraMap_smul Sh s _) }
  apply AddEquiv.ext
  intro z
  apply e.symm.injective
  have hf (x : M) : (e.symm.toLinearMap.comp f) (AdicCompletion.of (I ⊔ Ih) M x) =
      AdicCompletion.of (I ⊔ Ih) M x := by
    have hj' : f (AdicCompletion.of (I ⊔ Ih) M x) = e (AdicCompletion.of (I ⊔ Ih) M x) :=
      (hj.2 x).trans (he x).symm
    rw [LinearMap.comp_apply, hj', LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hz := sw341_09_completion_end_eq_id (I ⊔ Ih)
    ((Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton h)) _ hf z
  exact hz.trans (e.symm_apply_apply z).symm

end IteratedCompletion

section Coordinates

variable {d e : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  (p : Nat.Primes)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The `(p,h)`-completed Aomoto–Jackson complex
of an étale framing.

Deviation: the terms are completed first at `h` and then at `p`. The theorem
`primeJackson_term` identifies them with the completions at the ideal `(p,h)`. -/
@[expose] def primeJackson (E : EtaleFrame d R) : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj E.L)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Each term of the completed complex is the
`(p,h)`-adic completion of the corresponding term of the Aomoto–Jackson complex. The
identification is linear over `S → Ŝ` and fixes the original elements. -/
theorem primeJackson_term (E : EtaleFrame d R) (n : ℕ) :
    ∃! i : AdicCompletion (Ideal.span {(p.val : S), h}) (E.L.X n) ≃+ (primeJackson p E).X n,
      (∀ (s : S) (z : AdicCompletion (Ideal.span {(p.val : S), h}) (E.L.X n)),
        i (s • z) = algebraMap S Sh s • i z) ∧
      ∀ x : E.L.X n, i (AdicCompletion.of (Ideal.span {(p.val : S), h}) (E.L.X n) x) =
        AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)}) (((Hh).obj E.L).X n)
          (AdicCompletion.of Ih (E.L.X n) x) := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  let M := F.L.X n
  let e := LinearEquiv.ofBijective (AdicCompletion.of Ih M) (F.etale_terms_complete n)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (AdicCompletion Ih M)
      [algebraMap S Sh h, (p.val : Sh)] := (FramedCompletion.framed_terms_regular p F n).2
  have hreg' : RingTheory.Sequence.IsWeaklyRegular (AdicCompletion Ih M) [h, (p.val : S)] := by
    apply (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff Sh (AdicCompletion Ih M) _).mp
    simpa only [List.map_cons, List.map_nil, map_natCast] using hreg
  have hp : RingTheory.Sequence.IsWeaklyRegular M [h, (p.val : S)] :=
    (e.isWeaklyRegular_congr _).mpr hreg'
  exact sw341_09_iterated_completion (p.val : S) (Ideal.span {(p.val : Sh)})
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast]) hp

/-- The termwise completion map at `p` on the h-completed Aomoto–Jackson complex. -/
def primeJacksonMap (E : EtaleFrame d R) : (Hh).obj E.L ⟶ primeJackson p E :=
  ((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj E.L)

/-- In each degree the map is the completion map of the term. -/
theorem primeJacksonMap_apply (E : EtaleFrame d R) (n : ℕ) (x : ((Hh).obj E.L).X n) :
    (primeJacksonMap p E).f n x =
      AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)}) (((Hh).obj E.L).X n) x := by rfl

/-- The termwise completion at `p` of the h-completed Aomoto–Jackson complex, in `D(Ŝ)`. -/
@[expose] def primeJacksonUnit (E : EtaleFrame d R) :
    (Qh).obj ((Hh).obj E.L) ⟶ (Qh).obj (primeJackson p E) :=
  (Qh).map (primeJacksonMap p E)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Termwise completion at `p` computes the
derived p-completion of the framed complex over `Ŝ`. -/
theorem primeJacksonUnit_isDerivedCompletion (E : EtaleFrame d R) :
    IsDerivedCompletionMap (Ideal.span {((p : ℕ) : Sh)}) (primeJacksonUnit p E) := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  rw [IsDerivedCompletionMap, primeJacksonUnit, primeJacksonMap]
  exact framed_derivedCompletion p F

/-- The map in `D(Ŝ)` from the common Taylor complex to the completed Aomoto–Jackson complex:
the inverse of the framed comparison of Corollary I.3.2.4.2, completed at `p`. -/
def commonToPrimeFrame (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (Qh).obj (cochains.obj A) ⟶ (Qh).obj (primeJackson p E) :=
  (frameEquiv E A φ).inv ≫ primeJacksonUnit p E

/-- The framed comparison followed by this map is the termwise completion at `p`. -/
theorem commonToPrimeFrame_fac (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (frameEquiv E A φ).hom ≫ commonToPrimeFrame p E A φ = primeJacksonUnit p E := by
  rw [commonToPrimeFrame, Iso.hom_inv_id_assoc]

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Over the completed base the completed
Aomoto–Jackson complex is the derived p-completion of the common complex. -/
theorem commonToPrimeFrame_isDerivedCompletion (E : EtaleFrame d R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    IsDerivedCompletionMap (Ideal.span {((p : ℕ) : Sh)}) (commonToPrimeFrame p E A φ) :=
  completion_iso_comp _ (frameEquiv E A φ).symm (primeJacksonUnit_isDerivedCompletion p E)

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The comparison map from `C_ℋ(A)` to the
completed Aomoto–Jackson complex of étale coordinates on a smooth lift. -/
def toPrimeFrame (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    habiroCohomology.obj A ⟶ (resD).obj ((Qh).obj (primeJackson p E)) :=
  toTaylor.app A ≫ restrictionIso.inv.app A ≫ (resD).map (commonToPrimeFrame p E A φ)

/-- The comparison map is the Taylor comparison followed by the framed one and completion. -/
theorem toPrimeFrame_def (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    toPrimeFrame p E A φ = toTaylor.app A ≫ restrictionIso.inv.app A ≫
      (resD).map (commonToPrimeFrame p E A φ) := by rfl

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. In étale coordinates on a smooth lift the
derived `(p,h)`-completion of `C_ℋ(A)` is the `(p,h)`-completed Aomoto–Jackson complex. -/
theorem toPrimeFrame_isDerivedCompletion (E : EtaleFrame d R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    IsDerivedCompletionMap (habiroPrimeIdeal p) (toPrimeFrame p E A φ) := by
  rw [toPrimeFrame_def]
  apply sw341_09_taylor_then_prime p A (commonToPrimeFrame_isDerivedCompletion p E A φ)
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  have hc (n : ℕ) : IsAdicComplete (Ideal.span {algebraMap S Sh h}) (((Hh).obj F.L).X n) := by
    change IsAdicComplete (Ideal.span {algebraMap S Sh h}) (AdicCompletion Ih (F.L.X n))
    rw [IsAdicComplete.span_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hle : Ideal.span {algebraMap S Sh h} ≤
      Ideal.span {(p.val : Sh)} ⊔ Ideal.span {algebraMap S Sh h} := le_sup_right
  exact (FramedCompletion.completion_unit p ((Hh).obj F.L) hc
    (FramedCompletion.framed_terms_regular p F)).1 _ (hle (Ideal.mem_span_singleton_self _))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The Čech–Alexander complex of a presentation
and the completed Aomoto–Jackson complex of a framing are uniquely isomorphic over the
completed base under the common Taylor complex. The two lifts of `A` may be different. -/
theorem existsUnique_primeCechFrameIso (U : ToricPresentation e R') (E : EtaleFrame d R)
    (A : SmoothZ) (φ' : red(R') ≃+* A.obj) (φ : red(R) ≃+* A.obj) :
    ∃! i : (Qh).obj (U.primeCechAlexander p) ≅ (Qh).obj (primeJackson p E),
      commonToPrimeCech p U A φ' ≫ i.hom = commonToPrimeFrame p E A φ := by
  obtain ⟨i, hi, hun⟩ := FramedCompletion.existsUnique_iso
    (IsDerivedComplete (Ideal.span {((p : ℕ) : Sh)})) (Iso.refl ((Qh).obj (cochains.obj A))) _ _
    (commonToPrimeCech_isDerivedCompletion p U A φ')
    (commonToPrimeFrame_isDerivedCompletion p E A φ)
  exact ⟨i, hi.trans (Category.id_comp _), fun j hj => hun j (hj.trans (Category.id_comp _).symm)⟩

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The comparison in étale coordinates. -/
def primeCechFrameIso (U : ToricPresentation e R') (E : EtaleFrame d R)
    (A : SmoothZ) (φ' : red(R') ≃+* A.obj) (φ : red(R) ≃+* A.obj) :
    (Qh).obj (U.primeCechAlexander p) ≅ (Qh).obj (primeJackson p E) :=
  (existsUnique_primeCechFrameIso p U E A φ' φ).exists.choose

/-- The comparison in étale coordinates is the unique isomorphism under the common Taylor
complex. -/
theorem primeCechFrameIso_fac (U : ToricPresentation e R') (E : EtaleFrame d R)
    (A : SmoothZ) (φ' : red(R') ≃+* A.obj) (φ : red(R) ≃+* A.obj) :
    commonToPrimeCech p U A φ' ≫ (primeCechFrameIso p U E A φ' φ).hom =
      commonToPrimeFrame p E A φ :=
  (existsUnique_primeCechFrameIso p U E A φ' φ).exists.choose_spec

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. The comparison in étale coordinates is
compatible with the two maps from `C_ℋ(A)`. -/
theorem toPrimeCech_frame (U : ToricPresentation e R') (E : EtaleFrame d R)
    (A : SmoothZ) (φ' : red(R') ≃+* A.obj) (φ : red(R) ≃+* A.obj) :
    toPrimeCech p U A φ' ≫ (resD).map (primeCechFrameIso p U E A φ' φ).hom =
      toPrimeFrame p E A φ := by
  rw [toPrimeCech_def, toPrimeFrame_def, ← primeCechFrameIso_fac p U E A φ' φ]
  exact (Category.assoc _ _ _).trans (congrArg (toTaylor.app A ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (restrictionIso.inv.app A ≫ ·)
      ((resD).map_comp _ _).symm)))

end Coordinates

section AffineLine

open SimplexCategory
open scoped Simplicial

-- The constant 1 is a cocycle in degree zero, where there are no boundaries.
private theorem sw341_09_normalize_homology_zero_nonzero
    (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) [Nontrivial (D.obj ⦋0⦌)] :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat Sh) 0).obj ((Qh).obj (normalize D))) := by
  intro hz
  let C := normalize D
  let c : C.X 0 := ⟨1, Submodule.mem_top⟩
  have hd : C.d 0 1 c = 0 := by
    apply Subtype.ext
    change (Affine.differential D 0 c).val = 0
    simp only [Affine.differential, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      c, map_one]
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • (1 : D.obj ⦋1⦌)) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_zsmul, neg_one_zsmul, add_neg_cancel]
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat Sh) 0).app
    (C.extend ComplexShape.embeddingUpNat) ≪≫
      C.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
  have hx : C.ExactAt 0 := (HomologicalComplex.exactAt_iff_isZero_homology C 0).mpr
    (hz.of_iso e.symm)
  rw [HomologicalComplex.exactAt_iff' C 0 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hx
  obtain ⟨x, hc⟩ := hx c hd
  have hf : (C.sc' 0 0 1).f = 0 := C.shape 0 0 (by simp)
  rw [hf] at hc
  change (0 : C.X 0) = c at hc
  exact one_ne_zero (congrArg (fun x : normalizedTerm D 0 => x.val) hc.symm)

private def sw341_09_line_mod_two : red(P[1]) →+* ZMod 2 := by
  let v := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) (1 : ZMod 2)
  let f : P[1] →+* ZMod 2 := MvPolynomial.eval₂Hom v (fun _ => 0)
  have hh : f (algebraMap S P[1] h) = 0 := by
    change MvPolynomial.eval₂Hom v (fun _ : Fin 1 => 0) (algebraMap S P[1] h) = 0
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, h, map_sub, map_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]
  have hker : Ideal.span {algebraMap S P[1] h} ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hh))
  exact Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (hker hx))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90. Joint witness at `p = 2`. The affine line has a
framed presentation whose ideal is nonzero, whose completed envelope is a nonzero ring,
and whose completed complexes do not vanish over `Ŝ` or over ℋ. -/
theorem completedPrimeComplex_witness :
    ∃ (F : FramedPresentation 1 1 P[1]) (A : SmoothZ) (_ : red(P[1]) ≃+* A.obj),
      let p : Nat.Primes := ⟨2, Nat.prime_two⟩
      F.presentation.J ≠ ⊥ ∧ Nontrivial (F.presentation.primeEnvelope p) ∧
        F.partialOp 0 (F.t 0) ≠ 0 ∧
        ¬ IsZero ((Qh).obj (F.presentation.primeCechAlexander p)) ∧
        ¬ IsZero ((Qh).obj (primeJackson p F.toEtaleFrame)) ∧
        ¬ IsZero ((derivedCompletionFunctor Habiro
          ![(p.val : Habiro), algebraMap S Habiro h]).obj (habiroCohomology.obj A)) := by
  let F := Translation.frame
  let U := F.presentation
  let A : SmoothZ := ⟨CommRingCat.of (red(P[1])),
    smooth_specialFiber (CommAlgCat.of S P[1]) inferInstance⟩
  let φ : red(P[1]) ≃+* A.obj := RingEquiv.refl _
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let I : Ideal (red(P[1])) := Ideal.span {(p.val : red(P[1]))}
  let f := sw341_09_line_mod_two
  have hp : f (p.val : red(P[1])) = 0 := (map_natCast f _).trans (ZMod.natCast_self 2)
  have hker : I ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hp))
  let g := (Ideal.Quotient.lift I f (fun _ hx => RingHom.mem_ker.mp (hker hx))).comp
    (AdicCompletion.evalOneₐ I).toRingHom
  have : Nontrivial (AdicCompletion I (red(P[1]))) := g.domain_nontrivial
  have hU : Nontrivial (U.primeEnvelope p) := (U.primeEnvelopeAug p).domain_nontrivial
  have : Nontrivial ((U.primeEnvelopeNerve p).obj ⦋0⦌) :=
    ((U.blocks 0).primeEnvelopeAug p).domain_nontrivial
  have : Nontrivial (AdicCompletion (Ideal.span {algebraMap S P[1] h}) P[1]) :=
    (f.comp (AdicCompletion.evalOneₐ _).toRingHom).domain_nontrivial
  have hpartial : F.partialOp 0 (F.t 0) = 1 := Translation.frame_witness.2.2.2.2.1
  have hJ : U.J ≠ ⊥ := by
    intro hbot
    have hz : (MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P[2]) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Translation.graph_mem)
    have hconst := congrArg (MvPolynomial.constantCoeff : P[2] →+* S) hz
    simp only [map_sub, MvPolynomial.constantCoeff_X, map_one, map_zero,
      sub_self, zero_sub, neg_eq_zero] at hconst
    exact one_ne_zero hconst
  let K := (Qh).obj (U.primeCechAlexander p)
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat Sh) 0
  have h₀ : ¬ IsZero (H₀.obj K) := sw341_09_normalize_homology_zero_nonzero _
  have hK : ¬ IsZero K := fun hz => h₀ (H₀.map_isZero hz)
  refine ⟨F, A, φ, hJ, hU, fun h0 => one_ne_zero (hpartial.symm.trans h0), hK, ?_, ?_⟩
  · intro hz
    exact hK (hz.of_iso (primeCechFrameIso p U F.toEtaleFrame A φ φ))
  · obtain ⟨i, -, -⟩ := existsUnique_primeCechIso p U A φ
    intro hz
    let B := ModuleCat.restrictScalars taylor
    have hz' : IsZero ((resD).obj K) := hz.of_iso i.symm
    have hz'' := (DerivedCategory.homologyFunctor (ModuleCat Habiro) 0).map_isZero hz'
    let e := StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso B 0
    have hr : IsZero (B.obj (H₀.obj K)) := hz''.of_iso (e.app K).symm
    apply h₀
    apply (IsZero.iff_id_eq_zero _).mpr
    apply B.map_injective
    rw [B.map_id, B.map_zero]
    exact hr.eq_of_src _ _

end AffineLine

end Scholze

end Masullo.ADII
