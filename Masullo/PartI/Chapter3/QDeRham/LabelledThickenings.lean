module

public import Masullo.PartI.Chapter3.PointAndAffineLine
import Masullo.PartI.Chapter3.QDeRham.LabelledThickenings_Imports

/-! The finite coefficients of the labelled thickenings of ADII §8.1. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Masullo.ADII.Affine
open scoped Pointwise

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section AugHelpers
variable {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R] [Algebra S R]
  (U : Presentation P R) (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))

private theorem localB_rho_coeff (x : P) :
    (OrderRing.localB U poly).rho (algebraMap P (U.toAmbient.Bf U.J) x) = algebraMap P U.C x := by
  obtain ⟨e, he⟩ := U.localRho_factors poly
  change U.localRho poly (toCompletion _ (algebraMap P _ x)) = _
  rw [(toCompletion _).commutes, he]
  exact e.commutes x

private theorem localB_rho_eq_zero_iff (x : U.toAmbient.Bf U.J) :
    (OrderRing.localB U poly).rho x = 0 ↔ x ∈ level (parameter (U.toAmbient.Bf U.J)) 1 := by
  obtain ⟨e, he⟩ := U.localRho_factors poly
  have hb := local_completion_trunc U poly 0
  change U.localRho poly (toCompletion _ x) = 0 ↔ _
  rw [he, RingHom.comp_apply]
  change e _ = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  have hmk : reduction (completed (U.toAmbient.Bf U.J)) 1 (toCompletion _ x) =
      truncMap (toCompletion (U.toAmbient.Bf U.J)) 1 (reduction _ 1 x) := rfl
  rw [hmk]
  constructor
  · intro h0
    have h1 : reduction (U.toAmbient.Bf U.J) 1 x = 0 :=
      hb.injective (h0.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro hx
    have h1 : reduction (U.toAmbient.Bf U.J) 1 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [h1, map_zero]

private theorem localB_rho_parameter :
    (OrderRing.localB U poly).rho (parameter (U.toAmbient.Bf U.J)) = 0 :=
  (localB_rho_eq_zero_iff U poly _).mpr (by
    rw [level, pow_one]; exact Ideal.subset_span rfl)

private theorem localB_H_one (x : U.toAmbient.Bf U.J) (hx : x ∈ (OrderRing.localB U poly).H 1) :
    U.specialAug ((OrderRing.localB U poly).rho x) = 0 := by
  have hp : (OrderRing.localB U poly).rho x ∈
      (pdSystem U.specialEnvelope.object.dividedPowers).level 1 := hx.2
  change (OrderRing.localB U poly).rho x ∈ ((Nat.factorial 1 : U.specialEnvelope.object) •
    U.specialEnvelope.object.dividedPowers.pdFiltration 1 : Ideal U.specialEnvelope.object) at hp
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hp
  exact U.specialAug_spec.2 hp

private theorem localB_mem_sup_iff (n : ℕ) (x : U.toAmbient.Bf U.J) :
    x ∈ level (parameter (U.toAmbient.Bf U.J)) 1 ⊔ (OrderRing.localB U poly).H n ↔
      (OrderRing.localB U poly).rho x ∈
        ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level n : Set U.C) := by
  have himg := (OrderRing.localB U poly).rho_image_H n
  constructor
  · intro hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (localB_rho_eq_zero_iff U poly a).mpr ha, zero_add, ← himg]
    exact Set.mem_image_of_mem _ hy
  · intro hx
    rw [← himg] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hd : x - y ∈ level (parameter (U.toAmbient.Bf U.J)) 1 :=
      (localB_rho_eq_zero_iff U poly _).mp (by rw [map_sub, hyx, sub_self])
    have hs := Ideal.add_mem _ (Ideal.mem_sup_left hd) (Ideal.mem_sup_right hy)
    rwa [sub_add_cancel] at hs

private theorem localB_rho_surjective : Function.Surjective (OrderRing.localB U poly).rho := by
  intro c
  obtain ⟨e, he⟩ := U.localRho_factors poly
  obtain ⟨w, hw⟩ := (local_completion_trunc U poly 0).surjective (e.symm c)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨x, ?_⟩
  change U.localRho poly (toCompletion _ x) = c
  rw [he, RingHom.comp_apply]
  have hmk : reduction (completed (U.toAmbient.Bf U.J)) 1 (toCompletion _ x) =
      truncMap (toCompletion (U.toAmbient.Bf U.J)) 1 (reduction _ 1 x) := rfl
  rw [hmk]
  change e (truncMap (toCompletion (U.toAmbient.Bf U.J)) (0 + 1) (Ideal.Quotient.mk _ x)) = c
  rw [hw, e.apply_symm_apply]

private theorem pow_mem_factorial_smul_pdFiltration {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) (n : ℕ) {x : A} (hx : x ∈ I) :
    x ^ n ∈ ((n.factorial : A) • hI.pdFiltration n : Ideal A) :=
  (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hI.dpow_mem_pdFiltration hx, by
    rw [smul_eq_mul, hI.factorial_mul_dpow_eq_pow hx]⟩

end AugHelpers


/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. A finite stage keeps its algebra, its actual
set of labels, simplex degree, and both positive precisions. -/
structure Stage where
  A : smoothRings.FullSubcategory
  V : generatingSets A.obj
  a : SimplexCategory
  m : ℕ+
  n : ℕ+

namespace Stage
variable (t : Stage)

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The repeated polynomial presentation evaluates
every block at the same labels in the constant lift. -/
@[expose] def presentation := (stage t.A t.V).blocks t.a.len

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The order ring on the algebraic envelope
before either completion. -/
@[expose] def orderRing := OrderRing.localB t.presentation.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The ring of the thickening is the quotient
by the sum of the parameter power and the factorial ideal. -/
@[expose] def ring : CommRingCat.{0} := CommRingCat.of
  (t.presentation.toAmbient.Bf t.presentation.J ⧸ t.orderRing.mixedIdeal (t.m, t.n))

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The canonical quotient of the completed
coefficient algebra evaluates the compatible residues at this pair of indices. -/
@[expose] def projection : (finiteCech (stage t.A t.V)).obj t.a →+* t.ring :=
  let e := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
  (Pi.evalRingHom _ (t.m.val, t.n.val)).comp (t.orderRing.mixedLimit.val.toRingHom.comp e.toRingHom)

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Every finite residue lifts to a completed coefficient. -/
theorem projection_surjective : Function.Surjective t.projection := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  let e := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
  let w : t.orderRing.mixedLimit := ⟨fun _ => Ideal.Quotient.mk _ b, fun _ _ _ => rfl⟩
  exact ⟨e.symm w,
    congrArg (fun z : t.orderRing.mixedLimit => z.val (t.m.val, t.n.val)) (e.apply_symm_apply w)⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The finite rings carry the completed scalar
action through the projection from the completed coefficient algebra. -/
@[expose] def algebra : CommAlgCat.{0} Sh :=
  letI := (t.projection.comp (algebraMap Sh _)).toAlgebra
  CommAlgCat.of Sh t.ring

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The polynomial label at a specified endpoint
is an element of the finite coefficient ring. -/
def variableAt (j : Fin (t.a.len+1)) (v : t.V.val) : t.ring :=
  t.projection (t.presentation.polynomial (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin v))))

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Characterizing lemma: the endpoint variable is
the residue of the corresponding polynomial generator. -/
theorem variableAt_def (j : Fin (t.a.len+1)) (v : t.V.val) : t.variableAt j v =
    t.projection (t.presentation.polynomial (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin v)))) := by
  rw [variableAt]

section AugKernel

private theorem aug_kernel (x) (hx : x ∈ t.orderRing.mixedIdeal (t.m, t.n)) :
    t.presentation.specialAug (t.orderRing.rho x) = 0 := by
  refine (sup_le (fun y hy => ?_) (fun y hy => ?_) : _ ≤ RingHom.ker
    (t.presentation.specialAug.comp t.orderRing.rho)) hx
  · have hy1 : y ∈ Ideal.span {parameter (t.presentation.toAmbient.Bf t.presentation.J)} :=
      Ideal.pow_le_self t.m.ne_zero hy
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_ hy1
    rw [RingHom.mem_ker, RingHom.comp_apply]
    change t.presentation.specialAug ((OrderRing.localB t.presentation.toPresentation _).rho _) = 0
    rw [localB_rho_parameter, map_zero]
  · exact localB_H_one t.presentation.toPresentation _ y
      (t.orderRing.H_antitone (Nat.one_le_iff_ne_zero.mpr t.n.ne_zero) hy)

end AugKernel

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. Reduction to the ordinary envelope followed by
its augmentation descends through the mixed ideal. -/
theorem exists_augmentation : ∃! f : t.ring →+* t.A.obj, ∀ b,
    f (Ideal.Quotient.mk _ b) =
      fiberEquiv t.A (Ideal.Quotient.factor (show level _ 1 ≤ Ideal.span {_} by
        rw [level, pow_one]) (t.presentation.specialAug (t.orderRing.rho b))) := by
  let g := (fiberEquiv t.A).toRingHom.comp ((Ideal.Quotient.factor (show level _ 1 ≤ Ideal.span {_} by
        rw [level, pow_one])).comp (t.presentation.specialAug.comp t.orderRing.rho))
  refine ⟨Ideal.Quotient.lift _ g (fun x hx => ?_), fun b => rfl, fun f hf => ?_⟩
  · simp only [g, RingHom.comp_apply, aug_kernel t x hx, map_zero]
  · exact Ideal.Quotient.ringHom_ext (RingHom.ext hf)

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The residue point evaluates q at one and every
endpoint variable at its specified label. -/
def augmentation : t.ring →+* t.A.obj := t.exists_augmentation.exists.choose

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. On an algebraic representative the
finite augmentation agrees with the ordinary PD augmentation at q = 1. -/
theorem augmentation_mk (b) : t.augmentation (Ideal.Quotient.mk _ b) =
    fiberEquiv t.A (Ideal.Quotient.factor (show level _ 1 ≤ Ideal.span {_} by
      rw [level, pow_one]) (t.presentation.specialAug (t.orderRing.rho b))) :=
  t.exists_augmentation.exists.choose_spec b

section AugValues

private theorem projection_polynomial (x) :
    t.projection (t.presentation.polynomial x) =
      Ideal.Quotient.mk _ (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x) :=
  congrArg (fun z : t.orderRing.mixedLimit => z.val (t.m.val, t.n.val))
    ((CompletionPair.localPolynomial t.presentation.toPresentation
      ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.commutes x)

private theorem augmentation_algebraMap (x) :
    t.augmentation (Ideal.Quotient.mk _ (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x)) =
      fiberEquiv t.A (Ideal.Quotient.mk _ (t.presentation.ε x)) := by
  rw [augmentation_mk]
  have h1 : t.orderRing.rho (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x) =
      algebraMap _ t.presentation.C x := localB_rho_coeff t.presentation.toPresentation _ x
  have h2 : t.presentation.specialAug (algebraMap _ t.presentation.C x) =
      Ideal.Quotient.mk _ (t.presentation.ε x) :=
    RingHom.congr_fun t.presentation.specialAug_spec.1 x
  rw [h1, h2, Ideal.Quotient.factor_mk]

end AugValues

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The augmentation is a surjection. -/
theorem augmentation_surjective : Function.Surjective t.augmentation := by
  intro a
  obtain ⟨y, rfl⟩ := (fiberEquiv t.A).surjective a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := t.presentation.onto r
  exact ⟨_, t.augmentation_algebraMap p⟩

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. At m = 1 the entire finite ring is the ordinary
PD envelope modulo n! times its nth divided power filtration. The isomorphism
sends every algebraic representative to its canonical special-fibre residue. -/
theorem first_ring (hm : t.m = 1) :
    let P := t.presentation.toPresentation
    let I : Ideal P.C := (t.n.val.factorial : P.C) • P.barOrder t.n.val
    ∃ e : t.ring ≃+* (P.C ⧸ I), ∀ b,
      e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk I (t.orderRing.rho b) := by
  intro P I
  have hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp t.orderRing.rho) :=
    Ideal.Quotient.mk_surjective.comp (localB_rho_surjective t.presentation.toPresentation _)
  have hker : t.orderRing.mixedIdeal (t.m, t.n) =
      RingHom.ker ((Ideal.Quotient.mk I).comp t.orderRing.rho) := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ level _ t.m.val ⊔ t.orderRing.H t.n.val ↔ _
    rw [hm, PNat.one_coe]
    exact localB_mem_sup_iff t.presentation.toPresentation _ t.n.val x
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj),
    fun _ => rfl⟩

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. Each element of the defining ideal is killed by
its own nm-th power. -/
theorem ker_pow (b : t.ring) (hb : b ∈ RingHom.ker t.augmentation) :
    b ^ (t.n.val * t.m.val) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hc : t.orderRing.rho c ∈ t.presentation.specialEnvelope.object.ideal := by
    have hb' : t.augmentation (Ideal.Quotient.mk _ c) = 0 := hb
    rw [augmentation_mk, EmbeddingLike.map_eq_zero_iff] at hb'
    have hz : t.presentation.specialAug (t.orderRing.rho c) = 0 := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (t.presentation.specialAug (t.orderRing.rho c))
      rw [← hr, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hb'
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
      exact hb'
    rw [← t.presentation.ker_specialAug]
    exact RingHom.mem_ker.mpr hz
  have h1 : c ^ t.n.val ∈ level (parameter (t.presentation.toAmbient.Bf t.presentation.J)) 1 ⊔
      t.orderRing.H t.n.val := by
    refine (localB_mem_sup_iff t.presentation.toPresentation _ t.n.val _).mpr ?_
    rw [map_pow]
    exact pow_mem_factorial_smul_pdFiltration t.presentation.specialEnvelope.object.dividedPowers
      t.n.val hc
  obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp h1
  rw [level, pow_one] at ha
  obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (a + y) a t.m.val
  rw [add_sub_cancel_left] at hk
  refine (map_pow (Ideal.Quotient.mk _) c _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  change _ ∈ level _ t.m.val ⊔ t.orderRing.H t.n.val
  rw [pow_mul, ← hay, ← sub_add_cancel ((a + y) ^ t.m.val) (a ^ t.m.val), hk]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_right k _ hy))
    (Ideal.mem_sup_left (Ideal.pow_mem_pow ha _))

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. The closed immersion induces a homeomorphism
on underlying prime spectra. -/
theorem homeomorph : IsHomeomorph (PrimeSpectrum.comap t.augmentation) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
    t.augmentation_surjective).isEmbedding, fun p => ?_⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap t.augmentation) := by
    rw [range_comap_of_surjective _ _ t.augmentation_surjective]
    intro x hx
    exact p.isPrime.mem_of_pow_mem _ ((t.ker_pow x hx).symm ▸ p.asIdeal.zero_mem)
  exact hp

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. On the closed subscheme every endpoint
variable has the original label as its residue. -/
theorem augmentation_variable (j : Fin (t.a.len+1)) (v : t.V.val) :
    t.augmentation (t.variableAt j v) = v.val := by
  rw [variableAt, projection_polynomial, augmentation_algebraMap]
  have he : t.presentation.ε (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin v))) =
      (stage t.A t.V).ε (MvPolynomial.X (t.V.val.equivFin v)) := by
    rw [presentation, ToricPresentation.blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, Equiv.symm_apply_apply]
  rw [he, stage_label, Equiv.symm_apply_apply]

variable {t} {u w : Stage}

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The ring direction of a substitution,
also allowing the arbitrary base map in equation (8.4.1). -/
@[ext] structure Substitution (t u : Stage) where
  base : t.A ⟶ u.A
  labels : ∀ x ∈ t.V.val, base.hom.hom x ∈ u.V.val
  θ : t.a ⟶ u.a
  parameterLE : u.m ≤ t.m
  factorialLE : u.n ≤ t.n

section MapHelpers
variable {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R] [Algebra S R]
  {P' : Type} [CommRing P'] [Algebra S P'] {R' : Type} [CommRing R'] [Algebra S R']
  (V : Presentation P R) (W : Presentation P' R')
  (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
  (poly' : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P'))

private theorem localCompletedMap_mixed_zero (f : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (z : V.localCcD poly) (i : ℕ × ℕ)
    (hz : ((CompletionPair.localPolynomial V poly).mixedEquiv z).val i = 0) :
    ((CompletionPair.localPolynomial W poly').mixedEquiv
      (V.localCompletedMap W poly poly' f z)).val i = 0 := by
  have spec := (CompletionPair.localPolynomial V poly).exists_mixedEquiv.choose_spec
  have spec' := (CompletionPair.localPolynomial W poly').exists_mixedEquiv.choose_spec
  have h0 := (spec z i 0).mp (by rw [map_zero]; exact hz)
  rw [map_zero, map_zero] at h0
  rw [← map_zero (Ideal.Quotient.mk (OrderRing.mixedIdeal (OrderRing.localB W poly') i))]
  refine (spec' _ i 0).mpr ?_
  rw [map_zero, map_zero]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val i.2)
  rw [← hy] at h0
  have hy0 : y ∈ OrderRing.mixedIdeal (OrderRing.localD V poly) i :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmem : f.completedMap y ∈ OrderRing.mixedIdeal (OrderRing.localD W poly') i := by
    refine (sup_le ?_ ?_ : OrderRing.mixedIdeal (OrderRing.localD V poly) i ≤
      (OrderRing.mixedIdeal (OrderRing.localD W poly') i).comap f.completedMap) hy0
    · refine Ideal.map_le_iff_le_comap.mp (le_trans (le_of_eq ?_) le_sup_left)
      rw [level, level, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
        PresentationMap.completedMap_parameter]
    · exact (V.local_map_H W poly poly' f i.2).trans (Ideal.comap_mono le_sup_right)
  change Ideal.Quotient.factor _ (Ideal.quotientMap _ f.completedMap _ (z.val i.2)) = 0
  rw [← hy]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

end MapHelpers

section SubstitutionKernel

/-- The completed-coefficient composite through which a substitution acts. -/
private def substitutionLift (f : Substitution t u) : (finiteCech (stage t.A t.V)).obj t.a →+* u.ring :=
  u.projection.comp (((finiteCech (stage u.A u.V)).map f.θ).hom.toRingHom.comp
    ((stageMap f.base t.V u.V f.labels).app t.a).hom.toRingHom)

private theorem substitution_kernel (f : Substitution t u) (z : (finiteCech (stage t.A t.V)).obj t.a)
    (hz : t.projection z = 0) : substitutionLift f z = 0 := by
  let D := (stage t.A t.V).blocks t.a.len
  let E := (stage u.A u.V).blocks t.a.len
  let F := (stage u.A u.V).blocks u.a.len
  obtain ⟨g, -, hg⟩ := substitution_spec (stage t.A t.V) (stage u.A u.V) _ _
    (labelMap_eval f.base t.V u.V f.labels) t.a
  let z' := ((stageMap f.base t.V u.V f.labels).app t.a) z
  have hz' : z' = D.localCompletedMap E.toPresentation _ _ g z := RingHom.congr_fun hg z
  have h1 : ((CompletionPair.localPolynomial E.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
      z').val (t.m.val, t.n.val) = 0 := by
    rw [hz']
    exact localCompletedMap_mixed_zero D.toPresentation E.toPresentation _ _ g z _ hz
  let g₂ := (ToricPresentation.exists_rename F (ToricPresentation.blockIndex f.θ.toOrderHom)
    ((stage u.A u.V).blockIndex_eval f.θ.toOrderHom)).choose
  have h2 := localCompletedMap_mixed_zero E.toPresentation F.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
    ⟨_, ⟨AlgEquiv.refl⟩⟩ g₂ z' _ h1
  let w := (CompletionPair.localPolynomial F.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
    (E.localCompletedMap F.toPresentation _ _ g₂ z')
  have hle : ((u.m.val, u.n.val) : ℕ × ℕ) ≤ (t.m.val, t.n.val) :=
    ⟨PNat.coe_le_coe _ _ |>.mpr f.parameterLE, PNat.coe_le_coe _ _ |>.mpr f.factorialLE⟩
  have hc := w.property _ _ hle
  change w.val (u.m.val, u.n.val) = 0
  rw [← hc]
  change Ideal.Quotient.factorₐ _ _ (w.val (t.m.val, t.n.val)) = 0
  rw [show w.val (t.m.val, t.n.val) = 0 from h2, map_zero]

end SubstitutionKernel

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The finite map is uniquely determined by
the completed label substitution and simplex operator. -/
theorem exists_map (f : Substitution t u) :
    ∃! φ : t.algebra ⟶ u.algebra, ∀ z, φ (t.projection z) =
      u.projection ((finiteCech (stage u.A u.V)).map f.θ
        (((stageMap f.base t.V u.V f.labels).app t.a) z)) := by
  let e := RingHom.quotientKerEquivOfSurjective t.projection_surjective
  let L : (finiteCech (stage t.A t.V)).obj t.a ⧸ RingHom.ker t.projection →+* u.ring :=
    Ideal.Quotient.lift _ (substitutionLift f) (fun z hz => substitution_kernel f z hz)
  let φ₀ : t.ring →+* u.ring := L.comp e.symm.toRingHom
  have hφ₀ (z) : φ₀ (t.projection z) = substitutionLift f z := by
    have he : e.symm (t.projection z) = Ideal.Quotient.mk _ z :=
      e.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk _ _).symm
    change L (e.symm (t.projection z)) = _
    rw [he]
    rfl
  let _ := (t.projection.comp (algebraMap Sh _)).toAlgebra
  let _ := (u.projection.comp (algebraMap Sh _)).toAlgebra
  let φ : t.ring →ₐ[Sh] u.ring :=
    { φ₀ with
      commutes' := fun r => by
        change φ₀ (t.projection (algebraMap Sh _ r)) = u.projection (algebraMap Sh _ r)
        rw [hφ₀]
        change u.projection (((finiteCech (stage u.A u.V)).map f.θ).hom
          (((stageMap f.base t.V u.V f.labels).app t.a).hom (algebraMap Sh _ r))) = _
        rw [AlgHom.commutes, AlgHom.commutes] }
  refine ⟨CommAlgCat.ofHom φ, fun z => hφ₀ z, fun ψ hψ => ?_⟩
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := t.projection_surjective x
  exact (hψ z).trans (hφ₀ z).symm

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The induced map of the finite quotient algebras. -/
def Substitution.map (f : Substitution t u) : t.algebra ⟶ u.algebra := (exists_map f).exists.choose

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Evaluation of the finite map on completed residues. -/
theorem Substitution.map_projection (f : Substitution t u) (z) :
    f.map (t.projection z) = u.projection ((finiteCech (stage u.A u.V)).map f.θ
      (((stageMap f.base t.V u.V f.labels).app t.a) z)) :=
  (exists_map f).exists.choose_spec z

/-- Paper: Complete Equation (I.3.4.3.1), p. 97. The output variable is indexed by the
image label, even when that label is a polynomial in other labels. -/
theorem Substitution.map_variable (f : Substitution t u) (j : Fin (t.a.len+1)) (v : t.V.val) :
    f.map (t.variableAt j v) =
      u.variableAt (f.θ.toOrderHom j) ⟨f.base.hom.hom v.val, f.labels _ v.property⟩ := by
  rw [variableAt, variableAt]
  refine (map_projection f _).trans (congrArg u.projection ?_)
  have hs := substitution_X (stage t.A t.V) (stage u.A u.V) _ (labelMap f.base t.V u.V f.labels)
    (labelMap_eval f.base t.V u.V f.labels) t.a.len j (t.V.val.equivFin v)
  have hl : labelMap f.base t.V u.V f.labels (t.V.val.equivFin v) =
      u.V.val.equivFin ⟨f.base.hom.hom v.val, f.labels _ v.property⟩ := by
    simp only [labelMap, Equiv.symm_apply_apply]
  rw [hl] at hs
  change ((stage u.A u.V).blockMap f.θ.toOrderHom)
    (((stageMap f.base t.V u.V f.labels).app (SimplexCategory.mk t.a.len))
      (((stage t.A t.V).blocks t.a.len).polynomial _)) = _
  rw [stageMap, hs, ToricPresentation.blockMap_X]
  rfl

section MapAugmentation

private theorem coeff_scalar {k : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation k T) (p : S) :
    algebraMap Sh (coefficient D) (algebraMap S Sh p) =
      D.polynomial (algebraMap S (MvPolynomial (Fin k) S) p) := by
  let B := D.toAmbient.Bf D.J
  let Y := OrderRing.localD D.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩
  let g := ((algebraMap (MvPolynomial (Fin k) S) B).comp (algebraMap S _)).toIntAlgHom
  have hg : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap g :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  have he := AdicCompletion.mapₐ_of g hg p
  exact (congrArg Y.HSystem.of he).trans
    (congrArg Y.HSystem.of ((toCompletion B).commutes (algebraMap S _ p)))

private theorem fiberEquiv_scalar (A : smoothRings.FullSubcategory) (s : S) :
    fiberEquiv A (Ideal.Quotient.mk _ (algebraMap S (TensorProduct ℤ S A.obj) s)) =
      ((Polynomial.eval 1 s : ℤ) : A.obj) := by
  have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap S (TensorProduct ℤ S A.obj) h})
      (algebraMap S _ s) = Ideal.Quotient.mk _ (algebraMap S _ (Polynomial.C (Polynomial.eval 1 s))) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    obtain ⟨c, hc⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap S _ c, ?_⟩
    rw [hc, map_mul, h, Polynomial.C_1]
  rw [hmk, eq_intCast Polynomial.C, map_intCast, map_intCast, map_intCast]

end MapAugmentation

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 55. Substitution commutes with the specified residue points. -/
theorem Substitution.map_augmentation (f : Substitution t u) (x : t.ring) :
    u.augmentation (f.map x) = f.base.hom.hom (t.augmentation x) := by
  have : Algebra.Smooth ℤ u.A.obj := u.A.property
  have : IsReduced u.A.obj := Masullo.isReduced_of_smooth_of_isNoetherianRing ℤ u.A.obj
  let ψ : MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S →+* t.ring :=
    (Ideal.Quotient.mk _).comp (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J))
  let Φ₁ : t.ring →+* u.A.obj := u.augmentation.comp f.map.hom.toRingHom
  let Φ₂ : t.ring →+* u.A.obj := f.base.hom.hom.comp t.augmentation
  have hψ : Φ₁.comp ψ = Φ₂.comp ψ := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun k => ?_)
    · have ht : ψ (MvPolynomial.C s) = t.projection (algebraMap Sh _ (algebraMap S Sh s)) :=
        ((t.projection_polynomial (MvPolynomial.C s)).symm.trans
          (congrArg t.projection (coeff_scalar t.presentation s).symm))
      have hu : u.projection (algebraMap Sh _ (algebraMap S Sh s)) =
          Ideal.Quotient.mk _ (algebraMap _ (u.presentation.toAmbient.Bf u.presentation.J)
            (MvPolynomial.C s)) :=
        (congrArg u.projection (coeff_scalar u.presentation s)).trans
          (u.projection_polynomial (MvPolynomial.C s))
      have hmap : f.map (t.projection (algebraMap Sh _ (algebraMap S Sh s))) =
          u.projection (algebraMap Sh _ (algebraMap S Sh s)) := by
        rw [map_projection]
        congr 1
        exact (((finiteCech (stage u.A u.V)).map f.θ).hom.congr_arg
          (((stageMap f.base t.V u.V f.labels).app t.a).hom.commutes _)).trans
          (((finiteCech (stage u.A u.V)).map f.θ).hom.commutes _)
      change u.augmentation (f.map (ψ (MvPolynomial.C s))) = f.base.hom.hom (t.augmentation (ψ _))
      rw [ht, hmap, hu, ← ht]
      change u.augmentation (Ideal.Quotient.mk _ (algebraMap _ _ (MvPolynomial.C s))) =
        f.base.hom.hom (t.augmentation (Ideal.Quotient.mk _ (algebraMap _ _ (MvPolynomial.C s))))
      have hεu : u.presentation.ε (MvPolynomial.C s) = algebraMap S _ s :=
        u.presentation.ε.commutes s
      have hεt : t.presentation.ε (MvPolynomial.C s) = algebraMap S _ s :=
        t.presentation.ε.commutes s
      rw [augmentation_algebraMap, augmentation_algebraMap, hεu, hεt, fiberEquiv_scalar,
        fiberEquiv_scalar, map_intCast]
    · obtain ⟨⟨j, i'⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨w, rfl⟩ := t.V.val.equivFin.surjective i'
      have hv : ψ (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin w))) = t.variableAt j w :=
        (t.projection_polynomial _).symm
      change u.augmentation (f.map (ψ _)) = f.base.hom.hom (t.augmentation (ψ _))
      rw [hv, map_variable, augmentation_variable, augmentation_variable]
  obtain ⟨p, hp⟩ : ∃ p, t.augmentation (ψ p) = t.augmentation x := by
    obtain ⟨y, hy⟩ := (fiberEquiv t.A).surjective (t.augmentation x)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := t.presentation.onto r
    exact ⟨p, (t.augmentation_algebraMap p).trans hy⟩
  have hk : x - ψ p ∈ RingHom.ker t.augmentation := by
    rw [RingHom.mem_ker, map_sub, hp, sub_self]
  have h1 : Φ₁ (x - ψ p) = 0 :=
    IsNilpotent.eq_zero ⟨_, by rw [← map_pow, t.ker_pow _ hk, map_zero]⟩
  have h2 : Φ₂ (x - ψ p) = 0 := by
    change f.base.hom.hom (t.augmentation (x - ψ p)) = 0
    rw [RingHom.mem_ker.mp hk, map_zero]
  have e1 : Φ₁ x = Φ₁ (ψ p) := by
    rw [← sub_eq_zero, ← map_sub, h1]
  have e2 : Φ₂ x = Φ₂ (ψ p) := by
    rw [← sub_eq_zero, ← map_sub, h2]
  exact e1.trans ((RingHom.congr_fun hψ p).trans e2.symm)

section LineHelpers

private theorem line_aeval_injective (A : smoothRings.FullSubcategory) (e : A.obj ≃+* Polynomial ℤ)
    (V : generatingSets A.obj) (v : V.val)
    (hall : ∀ j, (stage A V).ε (MvPolynomial.X j) =
      (stage A V).ε (MvPolynomial.X (V.val.equivFin v))) :
    Function.Injective (Polynomial.aeval (R := S)
      ((stage A V).ε (MvPolynomial.X (V.val.equivFin v)))) := by
  set x' := (stage A V).ε (MvPolynomial.X (V.val.equivFin v)) with hx'
  let Φ : TensorProduct ℤ S A.obj ≃+* Polynomial S :=
    ((Algebra.TensorProduct.congr AlgEquiv.refl e.toIntAlgEquiv).trans
      (polyEquivTensor ℤ S).symm).toRingEquiv
  have hsurj : Function.Surjective (Polynomial.aeval (R := S) x') := by
    intro b
    obtain ⟨p, rfl⟩ := (stage A V).onto b
    refine ⟨MvPolynomial.aeval (fun _ => Polynomial.X) p, ?_⟩
    rw [← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.aeval_X, hall j]
  have hcomp : ∀ q : Polynomial S, Φ (Polynomial.aeval x' q) = q.comp (Φ x') := by
    have hrh : Φ.toRingHom.comp (Polynomial.aeval (R := S) x').toRingHom =
        Polynomial.compRingHom (Φ x') := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, Polynomial.coe_compRingHom_apply, Polynomial.C_comp]
        change Φ (a ⊗ₜ[ℤ] 1) = _
        simp only [Φ, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply,
          Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one,
          polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_one, Polynomial.smul_eq_C_mul,
          mul_one]
        rfl
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X, Polynomial.coe_compRingHom_apply, Polynomial.X_comp]
        rfl
    exact fun q => RingHom.congr_fun hrh q
  have hfnc : Φ x' ≠ Polynomial.C ((Φ x').coeff 0) := by
    intro hf
    obtain ⟨g, hg⟩ := hsurj (Φ.symm Polynomial.X)
    have h1 := hcomp g
    rw [hg, RingEquiv.apply_symm_apply, hf, Polynomial.comp_C] at h1
    exact Polynomial.X_ne_C _ h1
  intro q₁ q₂ hq
  rw [← sub_eq_zero]
  have h2 : (q₁ - q₂).comp (Φ x') = 0 := by
    rw [← hcomp, map_sub, hq, sub_self, map_zero]
  rcases Polynomial.comp_eq_zero_iff.mp h2 with h | ⟨-, h⟩
  · exact h
  · exact absurd h hfnc

end LineHelpers

/-- Paper: ADII Example 8.1.1, p. 18. For the singleton coordinate on the line
the one-block polynomial presentation has zero kernel and the two-block
presentation has the single equation equating its endpoint variables. -/
theorem line_presentations (A : smoothRings.FullSubcategory) (e : A.obj ≃+* Polynomial ℤ)
    (V : generatingSets A.obj) (v : V.val) (hv : e v.val = Polynomial.X)
    (onlyLabel : V.val = {v.val}) :
    let U := stage A V
    let i := V.val.equivFin v
    (U.blocks 0).J = ⊥ ∧ (U.blocks 1).J = Ideal.span
      {MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), i)) - MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), i))} := by
  -- The coordinate hypothesis is not needed: surjectivity of the presentation suffices.
  have _ := hv
  intro U i
  have hcard : ∀ j : Fin V.val.card, j = i := fun j => V.val.equivFin.symm.injective (Subtype.ext (by
    have h1 : (V.val.equivFin.symm j).val ∈ ({v.val} : Finset A.obj) :=
      onlyLabel ▸ (V.val.equivFin.symm j).property
    have h2 : (V.val.equivFin.symm i).val ∈ ({v.val} : Finset A.obj) :=
      onlyLabel ▸ (V.val.equivFin.symm i).property
    rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]))
  have hall : ∀ j, U.ε (MvPolynomial.X j) = U.ε (MvPolynomial.X i) := fun j => by rw [hcard j]
  have hinj := line_aeval_injective A e V v hall
  have hε (a : ℕ) : (U.blocks a).ε = (Polynomial.aeval (U.ε (MvPolynomial.X i))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) := by
    rw [ToricPresentation.blocks_eval]
    refine MvPolynomial.algHom_ext fun t => ?_
    rw [ToricPresentation.blockEval, MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X,
      Polynomial.aeval_X, hall]
  have hker (a : ℕ) (p : MvPolynomial (Fin ((a + 1) * V.val.card)) S) (k : Fin ((a + 1) * V.val.card))
      (hp : p ∈ (U.blocks a).J) :
      MvPolynomial.aeval (fun _ => (MvPolynomial.X k : MvPolynomial (Fin ((a + 1) * V.val.card)) S)) p =
        0 := by
    have h0 : (U.blocks a).ε p = 0 := hp
    rw [hε, AlgHom.comp_apply] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    have h2 : (MvPolynomial.aeval fun _ => (MvPolynomial.X k : MvPolynomial (Fin ((a + 1) * V.val.card)) S) :
        MvPolynomial (Fin ((a + 1) * V.val.card)) S →ₐ[S] _) =
        (Polynomial.aeval (MvPolynomial.X k)).comp (MvPolynomial.aeval fun _ => Polynomial.X) :=
      MvPolynomial.algHom_ext fun t => by
        rw [MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.aeval_X]
    rw [h2, AlgHom.comp_apply, h1, map_zero]
  constructor
  · rw [eq_bot_iff]
    intro p hp
    have h0 := hker 0 p (finProdFinEquiv ((0 : Fin 1), i)) hp
    have hid : (MvPolynomial.aeval fun _ => MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i)) :
        MvPolynomial (Fin ((0 + 1) * V.val.card)) S →ₐ[S] _) = AlgHom.id S _ :=
      MvPolynomial.algHom_ext fun t => by
        rw [MvPolynomial.aeval_X, AlgHom.id_apply, ← finProdFinEquiv.apply_symm_apply t]
        congr 2
        exact Prod.ext (Subsingleton.elim _ _) (hcard _).symm
    rw [hid, AlgHom.id_apply] at h0
    exact (Ideal.mem_bot.mpr h0)
  · apply le_antisymm
    · intro p hp
      have h0 := hker 1 p (finProdFinEquiv ((0 : Fin 2), i)) hp
      let I : Ideal (MvPolynomial (Fin ((1 + 1) * V.val.card)) S) :=
        Ideal.span {(MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), i)) -
          MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), i)))}
      have hmk : (Ideal.Quotient.mkₐ S I).comp
          (MvPolynomial.aeval fun _ => MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), i))) =
            Ideal.Quotient.mkₐ S I := MvPolynomial.algHom_ext fun t => by
        obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective t
        rw [hcard i', AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
        fin_cases j'
        · rfl
        · exact (Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)).symm
      have h1 := AlgHom.congr_fun hmk p
      rw [AlgHom.comp_apply, h0, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change (U.blocks 1).ε _ = 0
      rw [map_sub, hε, AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, sub_self]

section LineWitness

private theorem line_eps_sq : (Ideal.span {(DualNumber.eps : DualNumber ℤ)}) ^ 2 = 0 := by
  rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot.mpr rfl]
  rfl

private def lineDualRing : DividedPowerRing.{0} where
  carrier := DualNumber ℤ
  ideal := Ideal.span {DualNumber.eps}
  dividedPowers := @DividedPowers.OfSquareZero.dividedPowers _ _ _ (Classical.decPred _) line_eps_sq

private theorem lineDualRing_pdFiltration_two :
    lineDualRing.dividedPowers.pdFiltration 2 = ⊥ :=
  @DividedPowers.OfSquareZero.pdFiltration_eq_bot _ _ _ (Classical.decPred _) line_eps_sq 2 le_rfl

private def dpMorphismOfBot (R : Type) [CommRing R] (C : DividedPowerRing.{0}) (g : R →+* C) :
    DividedPowers.DPMorphism (Crystalline.botDPRing R).dividedPowers C.dividedPowers where
  toRingHom := g
  ideal_comp := by
    change (⊥ : Ideal R).map g ≤ _
    rw [Ideal.map_bot]
    exact bot_le
  dpow_comp := by
    intro n a ha
    have ha0 : a = 0 := Ideal.mem_bot.mp ha
    subst ha0
    change C.dividedPowers.dpow n (g (0 : R)) =
      g ((Crystalline.botDPRing R).dividedPowers.dpow n (0 : R))
    rw [map_zero g]
    rcases eq_or_ne n 0 with rfl | hn
    · have h1 := (Crystalline.botDPRing R).dividedPowers.dpow_zero
        (zero_mem (Crystalline.botDPRing R).ideal)
      rw [DividedPowers.dpow_zero _ (zero_mem _)]
      exact (map_one g).symm.trans (congrArg (fun x : R => g x) h1.symm)
    · have h1 := (Crystalline.botDPRing R).dividedPowers.dpow_eval_zero hn
      rw [DividedPowers.dpow_eval_zero _ hn]
      exact (map_zero g).symm.trans (congrArg (fun x : R => g x) h1.symm)

private theorem envelope_lift {A : DividedPowerRing.{0}} {B : Type} [CommRing B] {f : A →+* B}
    {J : Ideal B} {hJ : A.ideal.map f ≤ J} (Env : Crystalline.DividedPowerEnvelope A f J hJ)
    (C : DividedPowerRing.{0}) (a : DividedPowers.DPMorphism A.dividedPowers C.dividedPowers)
    (g : Crystalline.IdealPair.Hom J C.ideal) (hg : g.toRingHom.comp f = a.toRingHom) :
    ∃ q : DividedPowers.DPMorphism Env.object.dividedPowers C.dividedPowers,
      q.toRingHom.comp Env.algebraMap.toRingHom = g.toRingHom := by
  have h := Env.homEquiv_apply C a
    ((Env.homEquiv C a).symm ⟨g, Crystalline.IdealPair.Hom.ext_toRingHom _ _ hg⟩)
  have h2 := congrArg Subtype.val ((Env.homEquiv C a).apply_symm_apply
    ⟨g, Crystalline.IdealPair.Hom.ext_toRingHom _ _ hg⟩)
  exact ⟨_, congrArg Crystalline.IdealPair.Hom.toRingHom (h.symm.trans h2)⟩

end LineWitness

/-- Paper: ADII Example 8.1.1, p. 18. On the line the two variables have equal
principal opens and residue x. At degree one and sufficient factorial precision
their difference is nonzero. -/
theorem line_witness : ∃ (t : Stage) (e : t.A.obj ≃+* Polynomial ℤ) (v : t.V.val)
    (j k : Fin (t.a.len+1)), t.a.len = 1 ∧ t.V.val.card = 1 ∧
    e v.val = Polynomial.X ∧ t.variableAt j v ≠ t.variableAt k v ∧
    t.augmentation (t.variableAt k v) = v.val ∧
    PrimeSpectrum.basicOpen (t.variableAt j v) = PrimeSpectrum.basicOpen (t.variableAt k v) := by
  classical
  let L : smoothRings.FullSubcategory := ⟨CommRingCat.of (Polynomial ℤ), by
    change Algebra.Smooth ℤ (Polynomial ℤ)
    exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ Unit)⟩
  let V : generatingSets L.obj := ⟨{Polynomial.X}, by
    change Algebra.adjoin ℤ (({Polynomial.X} : Finset (Polynomial ℤ)) : Set (Polynomial ℤ)) = ⊤
    simpa only [Finset.coe_singleton] using (Polynomial.adjoin_X (R := ℤ))⟩
  let t : Stage := ⟨L, V, SimplexCategory.mk 1, 1, 2⟩
  let v : t.V.val := ⟨Polynomial.X, Finset.mem_singleton_self _⟩
  have hcard : t.V.val.card = 1 := Finset.card_singleton _
  -- The two endpoint variables differ in the ring with m = 1 and n = 2.
  have hne : t.variableAt 1 v ≠ t.variableAt 0 v := by
    intro heq
    obtain ⟨e, he⟩ := t.first_ring rfl
    have hvar (j : Fin (t.a.len + 1)) : t.variableAt j v = Ideal.Quotient.mk _
        (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J)
          (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin v)))) :=
      t.projection_polynomial _
    have hrho (x) : t.orderRing.rho (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x) =
        algebraMap _ t.presentation.C x := localB_rho_coeff t.presentation.toPresentation _ x
    rw [hvar, hvar] at heq
    have h1 := congrArg e heq
    rw [he, he, Ideal.Quotient.eq, hrho, hrho, ← map_sub] at h1
    -- A divided power map to the dual numbers separates the two variables.
    let P := MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S
    let g₀ : P →+* DualNumber ℤ := MvPolynomial.eval₂Hom
      ((algebraMap ℤ (DualNumber ℤ)).comp (Polynomial.evalRingHom 1))
      (fun s => if (finProdFinEquiv.symm s).1 = 0 then 0 else DualNumber.eps)
    have hg₀h : g₀ (algebraMap S P h) = 0 := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C h) = 0
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_evalRingHom, h,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
    have hg₀X (j : Fin (t.a.len + 1)) (i' : Fin t.V.val.card) :
        g₀ (MvPolynomial.X (finProdFinEquiv (j, i'))) = if j = 0 then 0 else DualNumber.eps := by
      change MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
      rw [MvPolynomial.eval₂_X, Equiv.symm_apply_apply]
    have h10 : (1 : Fin (t.a.len + 1)) ≠ 0 := by decide
    have hg₀d : g₀ (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
        MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))) =
          DualNumber.eps := by
      simp only [map_sub, hg₀X, h10, ↓reduceIte, sub_zero]
    let g : trunc (CommAlgCat.of P P) 1 →+* DualNumber ℤ :=
      Ideal.Quotient.lift _ g₀ (fun x hx => by
        rw [level, pow_one, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        rw [map_mul]
        change g₀ (algebraMap S P h) * _ = 0
        rw [hg₀h, zero_mul])
    have hJ := (line_presentations L (RingEquiv.refl _) V v rfl rfl).2
    have hg : (t.presentation.J.map (algebraMap P (trunc (CommAlgCat.of P P) 1))).map g ≤
        lineDualRing.ideal := by
      rw [Ideal.map_map]
      change (Ideal.map g₀ t.presentation.J) ≤ _
      change Ideal.map g₀ ((stage L V).blocks 1).J ≤ _
      rw [hJ, Ideal.map_span, Set.image_singleton]
      change Ideal.span {g₀ _} ≤ Ideal.span {(DualNumber.eps : DualNumber ℤ)}
      rw [Ideal.span_singleton_le_iff_mem]
      exact (congrArg (· ∈ Ideal.span {(DualNumber.eps : DualNumber ℤ)}) hg₀d).mpr
        (Ideal.mem_span_singleton_self _)
    obtain ⟨q, hq⟩ := envelope_lift t.presentation.specialEnvelope lineDualRing
      (dpMorphismOfBot (trunc (CommAlgCat.of P P) 1) lineDualRing g)
      (Crystalline.IdealPair.Hom.ofRingHom g hg) rfl
    have hqI : q.toRingHom (algebraMap P t.presentation.C
        (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
          MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v)))) = 0 := by
      obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
      rw [← hzx, smul_eq_mul]
      have hq2 : q.toRingHom z ∈ lineDualRing.dividedPowers.pdFiltration 2 :=
        DividedPowers.IsDPMorphism.map_pdFiltration_le ⟨q.ideal_comp, q.dpow_comp⟩ 2
          (Ideal.mem_map_of_mem _ hz)
      rw [lineDualRing_pdFiltration_two, Ideal.mem_bot] at hq2
      exact (map_mul q.toRingHom _ _).trans (by rw [hq2, mul_zero])
    have hval := RingHom.congr_fun hq (algebraMap P (trunc (CommAlgCat.of P P) 1)
      (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
        MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))))
    have hval' : (0 : DualNumber ℤ) = g₀
        (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
          MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))) :=
      hqI.symm.trans hval
    rw [hg₀d] at hval'
    have hsnd := congrArg TrivSqZeroExt.snd hval'
    rw [TrivSqZeroExt.snd_zero] at hsnd
    exact zero_ne_one hsnd
  have hbo : PrimeSpectrum.basicOpen (t.variableAt 1 v) =
      PrimeSpectrum.basicOpen (t.variableAt 0 v) := by
    have hker : t.variableAt 1 v - t.variableAt 0 v ∈ RingHom.ker t.augmentation := by
      rw [RingHom.mem_ker, map_sub, t.augmentation_variable, t.augmentation_variable, sub_self]
    have hnil := t.ker_pow _ hker
    ext p
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    have hp : t.variableAt 1 v - t.variableAt 0 v ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem _ (hnil.symm ▸ p.asIdeal.zero_mem)
    constructor
    · intro h1 h0
      exact h1 (by simpa only [sub_add_cancel] using p.asIdeal.add_mem hp h0)
    · intro h0 h1
      exact h0 (by simpa only [sub_sub_cancel] using p.asIdeal.sub_mem h1 hp)
  exact ⟨t, RingEquiv.refl _, v, 1, 0, rfl, hcard, rfl, hne, t.augmentation_variable 0 v, hbo⟩

end Stage
end Masullo.ADII.Site
