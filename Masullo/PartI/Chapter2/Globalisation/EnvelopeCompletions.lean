module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
public import Masullo.PartI.Chapter2.Crystals.Newton
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Strict
import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletions_Imports

/-! # The fractions, the operators and the completions on the two envelopes
(Complete Theorem I.2.3.5.1, pp. 68–69)

Multiplication `B ⟶ F` carries the divided differences `N_ν`, the Jackson operators and the
representatives `ψ^n(x)/t_n` at a root of unity of prime-power order to the same fractions of the
common localization `P[1/t_m : m > 1]`. The completion of `F` for the ideals `H_n F` is again an
`ℋ`-algebra, functorial in the presentation, and multiplication identifies it with the completion
`𝒟_ℋ(P, J)` of `B`. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
  Masullo.ADII.ToricPresentation Masullo.ADII.Scholze.RelativeNerve

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-! ### The same fractions -/

section Fractions

variable (U : ToricPresentation e R)

private theorem i23Swp_adamsDenoms_le (n : ℕ) : adamsDenoms P[n] ≤ nonZeroDivisors P[n] := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨m, -, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  have hinj : Function.Injective (algebraMap S P[n]) := MvPolynomial.C_injective (Fin n) S
  exact Polynomial.cyclotomic_ne_zero m ℤ (hinj (h0.trans (map_zero _).symm))

private theorem i23Swp_cancel_scalar {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (V : ToricPresentation n T) (s : S) (hs : s ≠ 0) (x y : FV V)
    (h : algebraMap P[n] (FV V) (algebraMap S P[n] s) * x =
      algebraMap P[n] (FV V) (algebraMap S P[n] s) * y) : x = y := by
  have : IsDomain (Localization (adamsDenoms P[n])) :=
    IsLocalization.isDomain_localization (i23Swp_adamsDenoms_le n)
  apply inclF_injective V
  have h2 := congrArg (inclF V) h
  rw [map_mul, map_mul, AlgHom.commutes] at h2
  refine mul_left_cancel₀ ?_ h2
  rw [Ne, ← map_zero (algebraMap P[n] (Localization (adamsDenoms P[n])))]
  intro h3
  have h4 := IsLocalization.injective (Localization (adamsDenoms P[n])) (i23Swp_adamsDenoms_le n) h3
  have hinj : Function.Injective (algebraMap S P[n]) := MvPolynomial.C_injective (Fin n) S
  exact hs (hinj (h4.trans (map_zero _).symm))

private theorem i23Swp_c_ne_zero {n : ℕ} (ν : Crystals.Exps n) : ν.c ≠ 0 := by
  classical
  unfold Crystals.Exps.c Crystals.cScalar Crystals.tm
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
  exact pow_ne_zero _ (Polynomial.cyclotomic_ne_zero m ℤ)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The divided differences `N_ν(X_c, X_d)` are the
same fractions on both sides: there is exactly one element `N` of `F` with `c_ν N` equal to the
product `∏ (X_{d,v} − q^l X_{c,v})`, and it is the image of `N_ν` in `B`. -/
theorem newton_fraction (a : ℕ) (c d : Fin (a + 1)) (hcd : c ≠ d) (ν : Crystals.Exps e)
    (N : FV (U.blocks a)) :
    algebraMap P[(a + 1) * e] (FV (U.blocks a)) (algebraMap S _ ν.c) * N =
        ∏ v, ∏ l ∈ Finset.range (ν v), algebraMap P[(a + 1) * e] (FV (U.blocks a))
          (MvPolynomial.X (finProdFinEquiv (d, v)) -
            algebraMap S _ (Polynomial.X ^ l) * MvPolynomial.X (finProdFinEquiv (c, v))) ↔
      N = toF (U.blocks a) (Crystals.newtonAt U a c d ν) := by
  have hnum : toF (U.blocks a) (Crystals.newtonNumeratorAt U a c d ν) =
      ∏ v, ∏ l ∈ Finset.range (ν v), algebraMap P[(a + 1) * e] (FV (U.blocks a))
          (MvPolynomial.X (finProdFinEquiv (d, v)) -
            algebraMap S _ (Polynomial.X ^ l) * MvPolynomial.X (finProdFinEquiv (c, v))) := by
    have h1 : Crystals.newtonNumeratorAt U a c d ν =
        ∏ v, ∏ l ∈ Finset.range (ν v),
          (algebraMap P[(a + 1) * e] ((U.blocks a).toAmbient.Bf (U.blocks a).J)
              (MvPolynomial.X (finProdFinEquiv (d, v))) -
            algebraMap P[(a + 1) * e] ((U.blocks a).toAmbient.Bf (U.blocks a).J)
              (algebraMap S _ (Polynomial.X ^ l)) *
            algebraMap P[(a + 1) * e] ((U.blocks a).toAmbient.Bf (U.blocks a).J)
              (MvPolynomial.X (finProdFinEquiv (c, v)))) := rfl
    rw [h1]
    simp only [map_prod, map_sub, map_mul, AlgHom.commutes]
  have key : algebraMap P[(a + 1) * e] (FV (U.blocks a)) (algebraMap S _ ν.c) *
      toF (U.blocks a) (Crystals.newtonAt U a c d ν) =
      ∏ v, ∏ l ∈ Finset.range (ν v), algebraMap P[(a + 1) * e] (FV (U.blocks a))
          (MvPolynomial.X (finProdFinEquiv (d, v)) -
            algebraMap S _ (Polynomial.X ^ l) * MvPolynomial.X (finProdFinEquiv (c, v))) := by
    have hs := congrArg (toF (U.blocks a)) (Crystals.newtonAt_spec U a c d hcd ν)
    rw [hnum] at hs
    rw [← hs]
    change _ = toF (U.blocks a) (algebraMap P[(a + 1) * e] ((U.blocks a).toAmbient.Bf (U.blocks a).J)
      (algebraMap S _ ν.c) *
      (show (U.blocks a).toAmbient.Bf (U.blocks a).J from Crystals.newtonAt U a c d ν))
    rw [map_mul, AlgHom.commutes]
  constructor
  · intro h
    exact i23Swp_cancel_scalar (U.blocks a) ν.c (i23Swp_c_ne_zero ν) _ _ (h.trans key.symm)
  · rintro rfl
    exact key

/-- The substitution `σ_i : X_i ↦ q X_i` preserves the cyclotomic denominators. -/
theorem adamsDenoms_le_shift (i : Fin e) :
    adamsDenoms P[e] ≤ (adamsDenoms P[e]).comap (jacksonShift i).toRingHom.toMonoidHom := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  exact Submonoid.subset_closure ⟨m, hm, (jacksonShift i).commutes _⟩

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The substitution `σ_i : X_i ↦ q X_i` on the common
localization `P[1/t_m : m > 1]`. -/
@[expose] def shiftAdams (i : Fin e) : Localization (adamsDenoms P[e]) →+* Localization (adamsDenoms P[e]) :=
  IsLocalization.map _ (jacksonShift i).toRingHom (adamsDenoms_le_shift i)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operator `∂_{q,i}` of the common
localization preserves `F`: for `z` in `F` there is exactly one `w` in `F` with
`h X_i w = σ_i(z) − z`. -/
theorem existsUnique_partialF (i : Fin e) (z : FV U) : ∃! w : FV U,
    algebraMap P[e] _ (MvPolynomial.C h * MvPolynomial.X i) * inclF U w =
      shiftAdams i (inclF U z) - inclF U z := by
  sorry

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operator `∂_{q,i}` on `F`. -/
@[expose] def partialF (i : Fin e) (z : FV U) : FV U := (existsUnique_partialF U i z).exists.choose

theorem partialF_spec (i : Fin e) (z : FV U) :
    algebraMap P[e] _ (MvPolynomial.C h * MvPolynomial.X i) * inclF U (partialF U i z) =
      shiftAdams i (inclF U z) - inclF U z :=
  (existsUnique_partialF U i z).exists.choose_spec

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operators on the polynomial
presentations agree in the two descriptions of the envelope. -/
theorem toF_fractionPartial (i : Fin e) (b : U.toAmbient.Bf U.J) :
    toF U (fractionPartial U i b) = partialF U i (toF U b) := by
  sorry

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The representatives of the classes at a root of
unity of order `n = p^a`: for `x` in `J` there is an element `b` of `B` with `t_n b = ψ^n(x)`, and its
image in `F` is the fraction `ψ^n(x)/t_n`. -/
theorem exists_root_fraction {n : ℕ} (hn : IsPrimePow n) {x : P[e]} (hx : x ∈ U.J) :
    ∃ b : U.toAmbient.Bf U.J,
      algebraMap P[e] _ (algebraMap S P[e] (Polynomial.cyclotomic n ℤ)) * b =
        algebraMap P[e] _ (U.toAmbient.lambda.adams n x) ∧
      inclF U (toF U b) = IsLocalization.mk' (Localization (adamsDenoms P[e]))
        (U.toAmbient.lambda.adams n x)
        (⟨_, cyclotomic_mem_adamsDenoms P[e] hn.one_lt⟩ : adamsDenoms P[e]) := by
  sorry

end Fractions

/-! ### The completed envelope -/

section Helpers

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Transporting compatible sequences along ring maps is functorial. -/
private theorem i23_map_comp (F : Masullo.System A) (G : Masullo.System B) (H : Masullo.System C)
    (f : A →+* B) (g : B →+* C) (c : A →+* C) (hc : ∀ x, c x = g (f x))
    (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hg : ∀ n, G.level (id n) ≤ (H.level n).comap g)
    (hc' : ∀ n, F.level (id n) ≤ (H.level n).comap c) (x : F.limit) :
    F.map H c id monotone_id hc' x =
      G.map H g id monotone_id hg (F.map G f id monotone_id hf x) := by
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (H.level n) c (show F.level n ≤ (H.level n).comap c from hc' n) (x.val n) =
    Ideal.quotientMap (H.level n) g (show G.level n ≤ (H.level n).comap g from hg n)
      (Ideal.quotientMap (G.level n) f (show F.level n ≤ (G.level n).comap f from hf n) (x.val n))
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hc]

private theorem i23_map_id (F : Masullo.System A) (f : A →+* A) (hf : ∀ x, f x = x)
    (h : ∀ n, F.level (id n) ≤ (F.level n).comap f) (x : F.limit) :
    F.map F f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (F.level n) f (show F.level n ≤ (F.level n).comap f from h n) (x.val n) =
    x.val n
  rw [← hb, Ideal.quotientMap_mk, hf]

/-- A ring map which is bijective on every quotient is bijective on compatible sequences. -/
private theorem i23_map_bijective (F : Masullo.System A) (G : Masullo.System B) (f : A →+* B)
    (h : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hb : ∀ n, Function.Bijective (Ideal.quotientMap (G.level n) f (h n))) :
    Function.Bijective (F.map G f id monotone_id h) := by
  refine ⟨fun x y hxy => Subtype.ext (funext fun n => (hb n).1 ?_), fun y => ?_⟩
  · exact congrFun (congrArg Subtype.val hxy) n
  · choose x hx using fun n => (hb n).2 (y.val n)
    have hmem : (x : ∀ n, A ⧸ F.level n) ∈ F.limit := by
      unfold Masullo.System.limit
      rw [TauCeti.mem_ringTowerLimit]
      intro n
      apply (hb n).1
      rw [hx n, ← G.compat y (Nat.le_succ n), ← hx (n + 1)]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x (n + 1))
      rw [← hb]
      rfl
    exact ⟨⟨x, hmem⟩, Subtype.ext (funext hx)⟩

end Helpers

section Completion

variable (U : ToricPresentation e R)

/-- The ideals `H_n F` as a system for completion. -/
@[expose] def systemF : Masullo.System (FV U) := ⟨HF U, HF_antitone U⟩

theorem a_mem_HF (r : ℕ) : algebraMap P[e] (FV U) (algebraMap S P[e] (a r)) ∈ HF U r := by
  have h := a_mem_H U.fractional r
  rw [← HF_comap] at h
  exact (toF U).commutes _ ▸ h

/-- The maps `S/(a_r) ⟶ F/H_r F` on compatible residues. -/
@[expose] def habiroToF : Habiro →+* (systemF U).limit :=
  habiroSystem.map (systemF U) ((algebraMap P[e] (FV U)).comp (algebraMap S P[e])) id monotone_id
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_HF U r)))

/-- Paper: Complete §I.2.3.5, p. 68. The completion `lim_r F/H_r F` of the prime-power Adams algebra, as an
`ℋ`-algebra. -/
@[expose] def envelopeF : CommAlgCat.{0} Habiro :=
  letI := (habiroToF U).toAlgebra
  CommAlgCat.of Habiro (systemF U).limit

/-- The residue of an element of `F` in the completion. -/
@[expose] def toEnvelopeF : FV U →+* envelopeF U := (systemF U).of

/-- The map `𝒟_ℋ(P, J) ⟶ lim_r F/H_r F` induced by multiplication, as a ring map. -/
@[expose] def envelopeRingHom : U.habiroEnvelope →+* envelopeF U :=
  U.fractional.HSystem.map (systemF U) (toF U).toRingHom id monotone_id (fun n => (HF_comap U n).ge)

theorem envelopeRingHom_commutes (x : Habiro) :
    envelopeRingHom U (algebraMap Habiro U.habiroEnvelope x) = algebraMap Habiro (envelopeF U) x :=
  (i23_map_comp habiroSystem U.fractional.HSystem (systemF U) _ _ _
    (fun _ => ((toF U).commutes _).symm) _ _ _ x).symm

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The map of `ℋ`-algebras from the completion of `B` to
the completion of `F` induced by multiplication. -/
@[expose] def envelopeComparison : U.habiroEnvelope ⟶ envelopeF U :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.habiroEnvelope : Type)) (Y := (envelopeF U : Type))
    (show U.habiroEnvelope →ₐ[Habiro] envelopeF U from
      { envelopeRingHom U with commutes' := envelopeRingHom_commutes U })

/-- On residues of elements of `B` the comparison is multiplication. -/
theorem envelopeComparison_apply (b : U.toAmbient.Bf U.J) :
    envelopeComparison U (U.toHabiroEnvelope b) = toEnvelopeF U (toF U b) :=
  Subtype.ext (funext fun n => quotH_mk U n b)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. Multiplication induces an isomorphism of the
completed envelopes, since it is an isomorphism at every index. -/
theorem isIso_envelopeComparison : IsIso (envelopeComparison U) := by
  have h : Function.Bijective (envelopeRingHom U) :=
    i23_map_bijective U.fractional.HSystem (systemF U) (toF U).toRingHom
      (fun n => (HF_comap U n).ge) (quotH_bijective U)
  exact (ConcreteCategory.isIso_iff_bijective (envelopeComparison U)).mpr h

end Completion

/-- Paper: Complete Theorem I.2.3.5.1 (proof), pp. 68–69. Joint non-vacuity witness for the envelope: for
the presentation `S[X] ⟶ S` sending `X` to `0` (so `J = (X)`), the quotients `F/H_1`, `F/G_1` and the
completion `envelopeF` are nonzero, and the Jackson operator `∂_{q} X = 1`. The presentation contains
`x = X` and permits `n = 2` in `exists_root_fraction` and two distinct blocks in `newton_fraction`. -/
theorem envelope_witness :
    ∃ U : ToricPresentation 1 S, MvPolynomial.X (0 : Fin 1) ∈ U.J ∧
      Nontrivial (FV U ⧸ HF U 1) ∧ Nontrivial (FV U ⧸ GF U 1) ∧ Nontrivial (envelopeF U) ∧
      partialF U 0 (algebraMap _ (FV U) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) S)) = 1 := by
  sorry

section CompletionMaps

variable {U : ToricPresentation e R} {V : ToricPresentation k R'} {W : ToricPresentation l R''}

/-- The map of completions of `F` induced by a map of presentations, as a ring map. -/
@[expose] def envelopeFRingHom (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    envelopeF U →+* envelopeF V :=
  (systemF U).map (systemF V) (mapF g) id monotone_id (mapF_HF g)

theorem envelopeFRingHom_commutes (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : Habiro) :
    envelopeFRingHom g (algebraMap Habiro (envelopeF U) x) = algebraMap Habiro (envelopeF V) x :=
  (i23_map_comp habiroSystem (systemF U) (systemF V) _ _ _
    (fun s => ((mapF_algebraMap g _).trans (congrArg _ (g.over s))).symm) _ _ _ x).symm

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. A map of presentations induces a map of `ℋ`-algebras between
the completions of `F`. -/
@[expose] def envelopeFMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    envelopeF U ⟶ envelopeF V :=
  CommAlgCat.ofHom (R := Habiro) (X := (envelopeF U : Type)) (Y := (envelopeF V : Type))
    (show envelopeF U →ₐ[Habiro] envelopeF V from
      { envelopeFRingHom g with commutes' := envelopeFRingHom_commutes g })

theorem envelopeFMap_id (U : ToricPresentation e R) :
    envelopeFMap (PresentationMap.id U.toAmbient U.J) = 𝟙 (envelopeF U) :=
  CommAlgCat.hom_ext (AlgHom.ext (i23_map_id (systemF U) _ (mapF_id U) _))

theorem envelopeFMap_comp (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    envelopeFMap (g.comp f) = envelopeFMap f ≫ envelopeFMap g :=
  CommAlgCat.hom_ext (AlgHom.ext
    (i23_map_comp (systemF U) (systemF V) (systemF W) _ _ _ (mapF_comp f g) _ _ _))

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The comparison of the completed envelopes commutes with all
maps of presentations. -/
theorem envelopeComparison_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    habiroEnvelopeMap g ≫ envelopeComparison V = envelopeComparison U ≫ envelopeFMap g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  have h₁ := i23_map_comp U.fractional.HSystem V.fractional.HSystem (systemF V) (fractionalMap g)
    (toF V).toRingHom ((toF V).toRingHom.comp (fractionalMap g)) (fun _ => rfl)
    (fractionalMap_H g) (fun n => (HF_comap V n).ge)
    (fun n _ hb => (HF_comap V n).ge (fractionalMap_H g n hb)) x
  have h₂ := i23_map_comp U.fractional.HSystem (systemF U) (systemF V) (toF U).toRingHom
    (mapF g) ((toF V).toRingHom.comp (fractionalMap g)) (toF_natural g)
    (fun n => (HF_comap U n).ge) (mapF_HF g)
    (fun n _ hb => (HF_comap V n).ge (fractionalMap_H g n hb)) x
  exact h₁.symm.trans h₂

end CompletionMaps

/-- Paper: Complete §I.2.3.5, p. 68, in the notation of (I.1.6.1.2). The completions of the prime-power
Adams algebras `F` as envelope data for the Čech–Alexander construction: we use `F` in every
degree. -/
@[expose] def dataF : EnvelopeData where
  obj U := envelopeF U
  map g _ := envelopeFMap g
  map_id U := envelopeFMap_id U
  map_comp f g _ _ _ := envelopeFMap_comp f g

open scoped Simplicial in
/-- Paper: Complete Theorem I.2.3.5.1, p. 69. The comparison `B ⟶ F` of envelopes, before totalization:
there is an isomorphism of the functors `commonFunctor habiroData ≅ commonFunctor dataF` on smooth
`ℤ`-algebras whose component at a generating set `V` and simplex degree `j` is the multiplication
comparison `envelopeComparison` of the block presentation, compatibly with the colimit inclusions. -/
theorem change_common :
    ∃ e : commonFunctor habiroData ≅ commonFunctor dataF,
      ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : SimplexCategory),
        (colimit.ι (stages habiroData A) V).app j ≫ (e.hom.app A).app j =
          envelopeComparison ((stage A V).blocks j.len) ≫
            (colimit.ι (stages dataF A) V).app j := by
  sorry

/-- Paper: Complete Theorem I.2.3.5.1, pp. 68–69. Whiskering `change_common` through the alternating
complex and the completion identifies the complex computing `habiroCohomologyComplex` with the one
built from the envelopes `F`. -/
theorem change_complex :
    Nonempty (habiroCohomologyComplex ≅ totalComplexFunctor dataF ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ cyclotomicCompletionComplex) := by
  sorry

end Masullo.Complete.Globalisation
