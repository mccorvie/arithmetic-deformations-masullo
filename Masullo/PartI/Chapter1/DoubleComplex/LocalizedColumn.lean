module

public import Masullo.PartI.Chapter1.DoubleComplex.NormalizedComplex
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Envelope
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Exterior
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Masullo.PartI.Chapter1.DoubleComplex.LocalizedColumn_Imports

/-! Complete, Part I, Chapter 1, §I.1.7.1, pp. 46–50.

The double complex (I.1.7.1.1) over Habiro's ring `ℋ`, the map `ι` of (I.1.7.1.2) from the
normalized cosimplicial algebra `N𝒟_•`, and Proposition I.1.7.1.4: `ι` becomes a quasi-isomorphism
after derived extension of scalars to `ℤ_(p)[q]/(Φ_{p^b}(q)^s)`.

`ToricPresentation.iota` in `DoubleComplex.Augmentations` is the same map for the `h`-completed
coefficients over `S = ℤ[q]`, where it is a quasi-isomorphism without any extension of scalars
(`ToricPresentation.quasiIso_iota`). Over `ℋ` this fails in general (Examples I.1.7.1.2 and
I.1.7.1.3), so the statement of Proposition I.1.7.1.4 needs the coefficients `𝒟_ℋ(P,J)`
(`ToricPresentation.habiroEnvelope`) used here. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory SimplexCategory Hab Scholze.RelativeNerve Scholze.RelativeTotal
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "upN" => ComplexShape.up ℕ
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)
attribute [local instance] affineTensorSigns

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-! ### The distinguished block -/

/-- Paper: Complete §I.1.7.1, p. 46. Extending a monotone map of labels by the distinguished label,
placed last and kept fixed, gives a monotone map. -/
theorem keepStar_monotone {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : Monotone (keepStar f) := by
  intro i j
  refine Fin.lastCases (fun hij => ?_) (fun j' => ?_) j
  · simp only [keepStar, Fin.lastCases_last]
    exact Fin.le_last _
  · refine Fin.lastCases (fun hij => ?_) (fun i' hij => ?_) i
    · exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
    · simp only [keepStar, Fin.lastCases_castSucc]
      exact Fin.castSucc_le_castSucc_iff.mpr (f.monotone (Fin.castSucc_le_castSucc_iff.mp hij))

/-- Paper: Complete §I.1.7.1, p. 46. The functor `[a] ↦ [a] ⊔ {*}` on the simplex category. The
distinguished label `*` is the last element of `[a+1]` and every map fixes it. -/
@[expose] def adjoinStar : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f := SimplexCategory.mkHom ⟨keepStar f.toOrderHom, keepStar_monotone f.toOrderHom⟩
  map_id a := by
    ext i : 3
    exact congrFun (keepStar_id a.len) i
  map_comp f g := by
    ext i : 3
    exact congrFun (keepStar_comp f.toOrderHom g.toOrderHom) i

/-- Paper: Complete §I.1.7.1, p. 46. The maps fix the distinguished label and act on the others by
the given simplex map. -/
theorem adjoinStar_map_apply {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 2)) :
    (adjoinStar.map f).toOrderHom i = keepStar f.toOrderHom i := by
  rfl

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The inclusion `[a] → [a] ⊔ {*}` of the old labels,
natural in `[a]`. -/
@[expose] def oldLabels : 𝟭 SimplexCategory ⟶ adjoinStar where
  app a := SimplexCategory.mkHom (Fin.castSuccOrderEmb (n := a.len + 1)).toOrderHom
  naturality a b f := by
    ext i : 3
    exact (Fin.lastCases_castSucc (motive := fun _ => Fin (b.len + 2)) i).symm

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The cosimplicial `ℋ`-algebra
`a ↦ 𝒟_ℋ(P(a) ⊗_S P_*, J(a,*))`. The factor `P_*` is the last of the `a+2` blocks and is fixed by
every simplex map. -/
@[expose] def habiroStarred : SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  adjoinStar ⋙ Hab.cech habiroData U

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The term in degree `a` is the envelope of the
kernel of the product evaluation on `a+2` blocks. -/
theorem habiroStarred_obj (a : ℕ) :
    U.habiroStarred.obj ⦋a⦌ = (U.blocks (a + 1)).habiroEnvelope := by
  rfl

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The map `𝒟_a → 𝒟_ℋ(P(a) ⊗_S P_*, J(a,*))` that
includes the old blocks, natural for the simplex maps. -/
@[expose] def includeOldHabiro : Hab.cech habiroData U ⟶ U.habiroStarred :=
  (Functor.leftUnitor _).inv ≫ Functor.whiskerRight oldLabels (Hab.cech habiroData U)

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. In degree `a` the inclusion of the old blocks is
the map of envelopes sending `T_{j,i}` to `T_{j,i}`, `0 ≤ j ≤ a`. -/
theorem includeOldHabiro_app (a : ℕ) (x : (Hab.cech habiroData U).obj ⦋a⦌) :
    U.includeOldHabiro.app ⦋a⦌ x =
      habiroEnvelopeMap (blockPresentationMap U (Fin.castSucc : Fin (a + 1) → Fin (a + 2))) x := by
  rfl

/-! ### Jackson derivatives in the distinguished variables -/

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The Jackson derivative of the column of degree `a`
in the variable `T_{*,i}` of the distinguished block, an `ℋ`-linear endomorphism of
`𝒟_ℋ(P(a) ⊗_S P_*, J(a,*))`. -/
@[expose] def habiroStarPartial (a : ℕ) (i : Fin e) :
    (U.blocks (a + 1)).habiroEnvelope →ₗ[Habiro] (U.blocks (a + 1)).habiroEnvelope :=
  envelopePartial (U.blocks (a + 1)) (finProdFinEquiv (Fin.last (a + 1), i))

section

attribute [local instance] jacksonBase

private theorem rename_partial {m n : ℕ} (v : Fin n → Fin m) (i : Fin n)
    (hv : ∀ l, v l = v i → l = i) (b : P[n]) :
    MvPolynomial.rename v (jacksonPolynomial i b) =
      jacksonPolynomial (v i) (MvPolynomial.rename v b) := by
  have hs : (jacksonShift (v i)).comp (MvPolynomial.rename v (R := S)) =
      (MvPolynomial.rename v).comp (jacksonShift i) := by
    apply MvPolynomial.algHom_ext
    intro l
    by_cases hl : l = i
    · subst l
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
        ite_true, map_mul, MvPolynomial.rename_C]
    · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
        ite_eq_right hl, ite_eq_right (fun he => hl (hv l he))]
  have hh : (MvPolynomial.C h * MvPolynomial.X (v i) : P[m]) ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr
      (by simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)))
      (MvPolynomial.X_ne_zero _)
  apply mul_left_cancel₀ hh
  rw [jacksonPolynomial_difference, ← AlgHom.comp_apply, hs, AlgHom.comp_apply, ← map_sub,
    ← jacksonPolynomial_difference, map_mul, map_mul, MvPolynomial.rename_C,
    MvPolynomial.rename_X]

private theorem localized_mk {n m : ℕ} {L : Ambient P[n]} {J : Ideal P[n]}
    {L' : Ambient P[m]} {J' : Ideal P[m]} (g : PresentationMap L J L' J')
    (p : Nat.Primes) (x : P[n]) (s : L.denoms p) :
    g.localized p (Localization.mk x s) =
      Localization.mk (g.toRingHom x) ⟨g.toRingHom s, g.maps_denoms p s.property⟩ := by
  have h := IsLocalization.map_mk' (M := L.denoms p) (T := L'.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L'.denoms p))
    (g := g.toRingHom) (g.maps_denoms p) x s
  exact (congrArg (g.localized p) (Localization.mk_eq_mk'_apply x s)).trans
    (h.trans (Localization.mk_eq_mk'_apply _ _).symm)

variable {m n : ℕ} {C C' : Type} [CommRing C] [CommRing C'] [Algebra S C] [Algebra S C']
  (V : ToricPresentation n C) (W : ToricPresentation m C')
  (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (i : Fin n) (j : Fin m)

private theorem localized_partial
    (hg : ∀ x, g.toRingHom (jacksonPolynomial i x) = jacksonPolynomial j (g.toRingHom x))
    (p : Nat.Primes) (x : Localization (V.toAmbient.denoms p)) :
    g.localized p (V.toAmbient.jacksonLocalization p i x) =
      W.toAmbient.jacksonLocalization p j (g.localized p x) := by
  induction x using Localization.induction_on with
  | H y =>
    erw [(V.toAmbient.exists_jacksonLocalization p i).exists.choose_spec, localized_mk,
      localized_mk, (W.toAmbient.exists_jacksonLocalization p j).exists.choose_spec, hg]

private theorem fractional_partial
    (hg : ∀ x, g.toRingHom (jacksonPolynomial i x) = jacksonPolynomial j (g.toRingHom x))
    (hX : g.toRingHom (MvPolynomial.C h * MvPolynomial.X i) =
      MvPolynomial.C h * MvPolynomial.X j) (x : V.toAmbient.Bf V.J) :
    fractionalMap g (fractionPartial V i x) = fractionPartial W j (fractionalMap g x) := by
  refine fractionPartial_natural V W (fractionalMap g) i j ?_ ?_ x
  · exact (fractional_coeff (U := V) (U' := W) g _).trans (congrArg _ hX)
  · intro p y
    rw [fractionPartial_prime, fractionalMap_includeFraction, fractionalMap_includeFraction,
      fractionPartial_prime]
    exact congrArg (W.toAmbient.includeFraction W.J p)
      (Subtype.ext (localized_partial V W g i j hg p y.val))

private theorem envelope_partial (v : Fin n → Fin m)
    (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (hv : ∀ l, v l = v i → l = i) (x : V.habiroEnvelope) :
    habiroEnvelopeMap g (envelopePartial V i x) =
      envelopePartial W (v i) (habiroEnvelopeMap g x) :=
  (envelopePartial_residue V i).natural (envelopePartial_residue W (v i))
    (fractionalMap g) (fractionalMap_H g)
    (fractional_partial V W g i (v i)
      (by rw [hg]; exact rename_partial v i hv)
      (by
        rw [hg]
        change MvPolynomial.rename v (MvPolynomial.C h * MvPolynomial.X i) = _
        rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X])) x

private theorem star_index {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (i : Fin e) :
    blockIndex (keepStar f) (finProdFinEquiv (Fin.last (a + 1), i)) =
      finProdFinEquiv (Fin.last (b + 1), i) := by
  simp only [blockIndex, Equiv.symm_apply_apply, keepStar, Fin.lastCases_last]

private theorem star_index_unique {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (i : Fin e)
    (l : Fin ((a + 2) * e))
    (hl : blockIndex (keepStar f) l =
      blockIndex (keepStar f) (finProdFinEquiv (Fin.last (a + 1), i))) :
    l = finProdFinEquiv (Fin.last (a + 1), i) := by
  rw [star_index] at hl
  obtain ⟨⟨u, w⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [blockIndex, Equiv.symm_apply_apply] at hl
  have he := finProdFinEquiv.injective hl
  have h₂ : w = i := congrArg Prod.snd he
  have h₁ : keepStar f u = Fin.last (b + 1) := congrArg Prod.fst he
  subst h₂
  congr 2
  induction u using Fin.lastCases with
  | last => rfl
  | cast k =>
    simp only [keepStar, Fin.lastCases_castSucc] at h₁
    exact absurd h₁ (Fin.castSucc_ne_last _)

private theorem old_index_ne (a : ℕ) (i : Fin e) (l : Fin ((a + 1) * e)) :
    blockIndex (Fin.castSucc : Fin (a + 1) → Fin (a + 2)) l ≠
      finProdFinEquiv (Fin.last (a + 1), i) := by
  intro hl
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst (finProdFinEquiv.injective hl))

end

/-- Paper: Complete §I.1.7.1, p. 47. The derivatives in the distinguished variables commute with all
simplex maps, because these fix the distinguished block and no other variable is sent to it. -/
theorem habiroStarPartial_map {a b : SimplexCategory} (f : a ⟶ b) (i : Fin e)
    (x : U.habiroStarred.obj a) :
    U.habiroStarPartial b.len i (U.habiroStarred.map f x) =
      U.habiroStarred.map f (U.habiroStarPartial a.len i x) := by
  have hn := envelope_partial (U.blocks (a.len + 1)) (U.blocks (b.len + 1))
    (blockPresentationMap U (keepStar f.toOrderHom)) (finProdFinEquiv (Fin.last (a.len + 1), i))
    (blockIndex (keepStar f.toOrderHom)) (blockPresentationMap_toRingHom U _)
    (star_index_unique f.toOrderHom i) x
  rw [star_index] at hn
  exact hn.symm

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The derivatives in the distinguished variables
vanish on the old coefficients `𝒟_a`. -/
theorem habiroStarPartial_old (a : ℕ) (i : Fin e) (x : (Hab.cech habiroData U).obj ⦋a⦌) :
    U.habiroStarPartial a i (U.includeOldHabiro.app ⦋a⦌ x) = 0 :=
  Framed.envelope_zero (U.blocks a) (U.blocks (a + 1))
    (blockPresentationMap U (Fin.castSucc : Fin (a + 1) → Fin (a + 2))) _ _
    (blockPresentationMap_toRingHom U _) (old_index_ne a i) x

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The derivative in `T_{*,i}` as an endomorphism of
the cosimplicial `ℋ`-module of coefficients. -/
@[expose] def habiroStarDerivative (i : Fin e) :
    U.habiroStarred ⋙ (U₀) ⟶ U.habiroStarred ⋙ (U₀) where
  app a := ModuleCat.ofHom (U.habiroStarPartial a.len i)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => U.habiroStarPartial_map f i x)

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The derivative in `T_{*,i}` on normalized
cochains. -/
@[expose] def habiroNormalizedPartial (i : Fin e) :
    (normalization Habiro).obj (U.habiroStarred ⋙ (U₀)) ⟶
      (normalization Habiro).obj (U.habiroStarred ⋙ (U₀)) :=
  (normalization Habiro).map (U.habiroStarDerivative i)

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. On a normalized coefficient the operator is the
Jackson derivative in the distinguished variable. -/
theorem habiroNormalizedPartial_val (a : ℕ) (i : Fin e)
    (x : term (U.habiroStarred ⋙ (U₀)) a) :
    ((U.habiroNormalizedPartial i).f a x).val = U.habiroStarPartial a i x.val :=
  normalization_map_val (U.habiroStarDerivative i) a x

/-- Paper: Complete §I.1.7.1, p. 47. The derivatives in the distinguished variables commute. -/
theorem habiroNormalizedPartial_commute (i j : Fin e) (a : ℕ) :
    Function.Commute ((U.habiroNormalizedPartial i).f a) ((U.habiroNormalizedPartial j).f a) :=
  fun x =>
    have hv (k l : Fin e) : ((U.habiroNormalizedPartial k).f a
        ((U.habiroNormalizedPartial l).f a x)).val =
          U.habiroStarPartial a k (U.habiroStarPartial a l x.val) :=
      (U.habiroNormalizedPartial_val a k _).trans
        (congrArg (U.habiroStarPartial a k) (U.habiroNormalizedPartial_val a l x))
    Subtype.ext ((hv i j).trans
      ((envelopePartial_commute (U.blocks (a + 1)) _ _ x.val).trans (hv j i).symm))

/-! ### The double complex and the map `ι` -/

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The normalized double complex. Its term of bidegree
`(a,b)` is the sum over `i_1 < ⋯ < i_b` of copies of the normalized part of
`𝒟_ℋ(P(a) ⊗_S P_*, J(a,*))`, the copy belonging to `dT_{*,i_1} ∧ ⋯ ∧ dT_{*,i_b}`. The first
differential is the alternating sum of the cofaces and the second one is the Jackson differential
in the distinguished variables. -/
@[expose] def habiroBicomplex : HomologicalComplex₂ (ModuleCat.{0} Habiro) upN upN :=
  (Framed.exterior U.habiroNormalizedPartial
    (fun i j a => U.habiroNormalizedPartial_commute i j a)).flip

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The term of bidegree `(a,b)`. -/
theorem habiroBicomplex_X (a b : ℕ) :
    (U.habiroBicomplex.X a).X b =
      ModuleCat.of Habiro ((Fin b ↪o Fin e) → term (U.habiroStarred ⋙ (U₀)) a) := by
  rfl

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The vertical differential of column `a` is the
exterior differential of the commuting Jackson derivatives in the distinguished variables. -/
theorem habiroBicomplex_vertical (a b : ℕ) :
    (U.habiroBicomplex.X a).d b (b + 1) =
      Framed.wedge (fun i => (U.habiroNormalizedPartial i).f a) b :=
  (congrArg (fun g => HomologicalComplex.Hom.f g a) (Framed.exterior_d U.habiroNormalizedPartial
    (fun i j a => U.habiroNormalizedPartial_commute i j a) b)).trans
    (Framed.exteriorStep_f U.habiroNormalizedPartial b a)

/-- Paper: Complete Equation (I.1.7.1.1), p. 47. The horizontal differential acts on every symbol by
the differential of the normalized cochains. -/
theorem habiroBicomplex_horizontal (a b : ℕ) :
    (U.habiroBicomplex.d a (a + 1)).f b =
      Framed.copies (Fin b ↪o Fin e)
        (((normalization Habiro).obj (U.habiroStarred ⋙ (U₀))).d a (a + 1)) :=
  Framed.family_d _ a

/-- Paper: Complete §I.1.7.1, p. 47. The total complex of the double complex, the sum over
`a + b = n` with differential `δ + (−1)^a d_*`. Each diagonal is finite. -/
@[expose] def habiroTotal : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  U.habiroBicomplex.total upN

/-- Paper: Complete §I.1.7.1, p. 46. The normalized cochains `N𝒟_•` of the cosimplicial `ℋ`-algebra
`𝒟_a = 𝒟_ℋ(P(a), J(a))`. -/
@[expose] def habiroCochains : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (normalization Habiro).obj (Hab.cech habiroData U ⋙ (U₀))

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The inclusion of the old blocks on normalized
cochains. -/
@[expose] def oldCochains :
    U.habiroCochains ⟶ (normalization Habiro).obj (U.habiroStarred ⋙ (U₀)) :=
  (normalization Habiro).map (Functor.whiskerRight U.includeOldHabiro (U₀))

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The inclusion of the old blocks on a normalized
coefficient. -/
theorem oldCochains_val (a : ℕ) (x : term (Hab.cech habiroData U ⋙ (U₀)) a) :
    (U.oldCochains.f a x).val = U.includeOldHabiro.app ⦋a⦌ x.val :=
  normalization_map_val (Functor.whiskerRight U.includeOldHabiro (U₀)) a x

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The inclusion of the old coefficients in the zero
forms of column `a`. -/
@[expose] def oldZeroForm (a : ℕ) : U.habiroCochains.X a ⟶ (U.habiroBicomplex.X a).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ : Fin 0 ↪o Fin e => (U.oldCochains.f a).hom)

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The coefficient of the empty symbol. -/
theorem oldZeroForm_apply (a : ℕ) (x : U.habiroCochains.X a) (I : Fin 0 ↪o Fin e) :
    U.oldZeroForm a x I = U.oldCochains.f a x := by
  rfl

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The inclusions of the old coefficients commute with
the horizontal differentials. -/
theorem oldZeroForm_horizontal (a : ℕ) :
    U.oldZeroForm a ≫ (U.habiroBicomplex.d a (a + 1)).f 0 =
      U.habiroCochains.d a (a + 1) ≫ U.oldZeroForm (a + 1) := by
  rw [U.habiroBicomplex_horizontal a 0]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun _ =>
    ConcreteCategory.congr_hom (U.oldCochains.comm a (a + 1)) x)

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The old coefficients are closed for the vertical
differential. -/
theorem oldZeroForm_vertical (a : ℕ) :
    U.oldZeroForm a ≫ (U.habiroBicomplex.X a).d 0 1 = 0 := by
  rw [U.habiroBicomplex_vertical a 0]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun I => ?_)
  refine (Framed.wedge_apply (fun i => (U.habiroNormalizedPartial i).f a) 0
    (U.oldZeroForm a x) I).trans (Finset.sum_eq_zero fun j _ => ?_)
  have hz : (U.habiroNormalizedPartial (I j)).f a (U.oldCochains.f a x) = 0 :=
    Subtype.ext ((U.habiroNormalizedPartial_val a (I j) _).trans
      ((congrArg (U.habiroStarPartial a (I j)) (U.oldCochains_val a x)).trans
        (U.habiroStarPartial_old a (I j) x.val)))
  exact (congrArg (fun y => ((-1 : ℤ) ^ j.val) • y) hz).trans (smul_zero _)

section

private theorem row_comm (B : HomologicalComplex₂ (ModuleCat.{0} Habiro) upN upN)
    {C : CochainComplex (ModuleCat.{0} Habiro) ℕ} (i : ∀ a, C.X a ⟶ (B.X a).X 0)
    (h₁ : ∀ a, i a ≫ (B.d a (a + 1)).f 0 = C.d a (a + 1) ≫ i (a + 1))
    (h₂ : ∀ a, i a ≫ (B.X a).d 0 1 = 0) (n m : ℕ) (hnm : (upN).Rel n m) :
    (i n ≫ B.ιTotal upN n 0 n rfl) ≫ (B.total upN).d n m =
      C.d n m ≫ i m ≫ B.ιTotal upN m 0 m rfl := by
  obtain rfl : n + 1 = m := hnm
  rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Preadditive.comp_add,
    B.d₁_eq upN (show (upN).Rel n (n + 1) from rfl) 0 (n + 1) rfl,
    B.d₂_eq upN n (show (upN).Rel 0 1 from rfl) (n + 1) rfl,
    Linear.comp_units_smul, Linear.comp_units_smul, ← Category.assoc (i n) ((B.d n (n + 1)).f 0),
    h₁, ← Category.assoc (i n) ((B.X n).d 0 1), h₂, Limits.zero_comp, smul_zero, add_zero]
  rw [show ComplexShape.ε₁ upN upN upN (n, 0) = 1 from rfl, one_smul, Category.assoc]

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The inclusions of the old coefficients in the
summands `(a,0)` commute with the total differential. -/
theorem habiroIota_comm (n m : ℕ) (hnm : (upN).Rel n m) :
    (U.oldZeroForm n ≫ U.habiroBicomplex.ιTotal upN n 0 n rfl) ≫ U.habiroTotal.d n m =
      U.habiroCochains.d n m ≫ U.oldZeroForm m ≫ U.habiroBicomplex.ιTotal upN m 0 m rfl :=
  row_comm U.habiroBicomplex U.oldZeroForm U.oldZeroForm_horizontal U.oldZeroForm_vertical n m hnm

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The map `ι : N𝒟_• → Tot M^{•,•}`. It adjoins the
distinguished copy of the presentation: a normalized coefficient of `𝒟_a` goes to the zero form with
the same coefficient in the summand `(a,0)`. -/
@[expose] def habiroIota : U.habiroCochains ⟶ U.habiroTotal where
  f a := U.oldZeroForm a ≫ U.habiroBicomplex.ιTotal upN a 0 a rfl
  comm' := U.habiroIota_comm

/-- Paper: Complete Equation (I.1.7.1.2), p. 47. The value of `ι` on a normalized coefficient. -/
theorem habiroIota_apply (a : ℕ) (x : U.habiroCochains.X a) :
    U.habiroIota.f a x = U.habiroBicomplex.ιTotal upN a 0 a rfl (U.oldZeroForm a x) := by
  rfl

end Masullo.ADII.ToricPresentation

namespace Masullo.ADII.Hab

local notation "S" => Polynomial ℤ

/-! ### The localized prime-power divisor -/

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ideal `(p)` of `ℤ` is prime. -/
theorem span_natCast_isPrime (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring `ℤ_(p)`, the localization of `ℤ` at the
prime ideal `(p)`. It is not completed. -/
@[expose] def LocalIntegers (p : ℕ) [Fact p.Prime] : Type :=
  haveI := span_natCast_isPrime p
  Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring structure of `ℤ_(p)`. -/
instance instCommRingLocalIntegers (p : ℕ) [Fact p.Prime] : CommRing (LocalIntegers p) :=
  haveI := span_natCast_isPrime p
  inferInstanceAs (CommRing (Localization.AtPrime (Ideal.span {(p : ℤ)})))

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. `ℤ_(p)` is the localization of `ℤ` at `(p)`, for the
unique `ℤ`-algebra structure. -/
theorem localIntegers_isLocalization (p : ℕ) [Fact p.Prime] :
    haveI := span_natCast_isPrime p
    IsLocalization.AtPrime (LocalIntegers p) (Ideal.span {(p : ℤ)}) := by
  have := span_natCast_isPrime p
  let i : Algebra ℤ (LocalIntegers p) :=
    inferInstanceAs (Algebra ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})))
  have hi : i = Ring.toIntAlgebra (LocalIntegers p) := Subsingleton.elim _ _
  rw [← hi]
  exact inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime (Ideal.span {(p : ℤ)})) _)

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring `ℤ_(p)[q]/(Φ_n(q)^s)` for `n = p^b`. -/
@[expose] def PrimePowerDivisor (p b s : ℕ) [Fact p.Prime] : Type :=
  Polynomial (LocalIntegers p) ⧸
    Ideal.span {Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s}

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring structure of
`ℤ_(p)[q]/(Φ_n(q)^s)`. -/
instance instCommRingPrimePowerDivisor (p b s : ℕ) [Fact p.Prime] :
    CommRing (PrimePowerDivisor p b s) :=
  inferInstanceAs (CommRing (Polynomial (LocalIntegers p) ⧸
    Ideal.span {Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s}))

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The map `ℤ[q] → ℤ_(p)[q]/(Φ_n(q)^s)` fixing `q`. -/
@[expose] def primePowerMap (p b s : ℕ) [Fact p.Prime] : S →+* PrimePowerDivisor p b s :=
  (Ideal.Quotient.mk (Ideal.span {Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s})).comp
    (Polynomial.mapRingHom (Int.castRingHom (LocalIntegers p)))

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The map includes the integral coefficients in
`ℤ_(p)` and reduces modulo `Φ_n(q)^s`. -/
theorem primePowerMap_apply (p b s : ℕ) [Fact p.Prime] (f : S) :
    primePowerMap p b s f =
      Ideal.Quotient.mk (Ideal.span {Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s})
        (f.map (Int.castRingHom (LocalIntegers p))) := by
  rfl

section

private theorem cyclotomic_pow_dvd_a {n : ℕ} (hn : 0 < n) (s : ℕ) :
    Polynomial.cyclotomic n ℤ ^ s ∣ a (n * s) := by
  induction s with
  | zero => exact pow_zero (Polynomial.cyclotomic n ℤ) ▸ one_dvd _
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, n * (s + 1) = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn s.succ_pos).ne'
    have hle : n * s ≤ k := by
      rw [Nat.mul_succ] at hk
      omega
    have hlow : Polynomial.cyclotomic n ℤ ^ s ∣ a k :=
      ih.trans (Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hle))
    have hlast : Polynomial.cyclotomic n ℤ ∣ 1 - Polynomial.X ^ (k + 1) := by
      rw [← hk, pow_mul, ← neg_sub, dvd_neg]
      exact (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ).trans
        (sub_one_dvd_pow_sub_one _ _)
    rw [hk, a_succ, pow_succ]
    exact mul_dvd_mul hlow hlast

end

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The scalar `a_{ns}` vanishes in
`ℤ_(p)[q]/(Φ_n(q)^s)`, because each of `1 − q^n, 1 − q^{2n}, …, 1 − q^{sn}` is divisible by
`Φ_n(q)`. Hence this ring is a quotient of a localization of `S/(a_{ns})`. -/
theorem primePowerMap_a (p b s : ℕ) [hp : Fact p.Prime] :
    primePowerMap p b s (a (p ^ b * s)) = 0 := by
  obtain ⟨c, hc⟩ := cyclotomic_pow_dvd_a (pow_pos hp.out.pos b) s
  rw [primePowerMap_apply, hc, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_cyclotomic]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring map `ℋ → ℤ_(p)[q]/(Φ_n(q)^s)`,
`n = p^b`, along which the proposition extends scalars. It factors through `S/(a_{ns})`. -/
@[expose] def primePowerPoint (p b s : ℕ) [Fact p.Prime] : Habiro →+* PrimePowerDivisor p b s :=
  habiroPoint (primePowerMap p b s) (p ^ b * s) (primePowerMap_a p b s)

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. On `ℤ[q]` the map `ℋ → ℤ_(p)[q]/(Φ_n(q)^s)` is the
one fixing `q`. -/
theorem primePowerPoint_algebraMap (p b s : ℕ) [Fact p.Prime] (f : S) :
    primePowerPoint p b s (algebraMap S Habiro f) = primePowerMap p b s f :=
  habiroPoint_algebraMap _ _ _ f

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The ring `ℤ_(p)[q]/(Φ_n(q)^s)` is nonzero for
`s ≥ 1`, so the extension of scalars in the proposition is not to the zero ring. -/
theorem primePowerDivisor_nontrivial (p b s : ℕ) [hp : Fact p.Prime] (hs : 1 ≤ s) :
    Nontrivial (PrimePowerDivisor p b s) := by
  have := span_natCast_isPrime p
  have : Nontrivial (LocalIntegers p) :=
    inferInstanceAs (Nontrivial (Localization.AtPrime (Ideal.span {(p : ℤ)})))
  refine Ideal.Quotient.nontrivial_iff.mpr fun ht => ?_
  have hm := Polynomial.cyclotomic.monic (p ^ b) (LocalIntegers p)
  have hu : IsUnit (Polynomial.cyclotomic (p ^ b) (LocalIntegers p)) :=
    (isUnit_pow_iff (by omega)).mp (Ideal.span_singleton_eq_top.mp ht)
  have hd := Polynomial.natDegree_cyclotomic (p ^ b) (LocalIntegers p)
  rw [hm.isUnit_iff.mp hu, Polynomial.natDegree_one] at hd
  exact (Nat.totient_pos.mpr (pow_pos hp.out.pos b)).ne hd

end Masullo.ADII.Hab

namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab CochainComplex.DerivedExtensionScalars
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] HasDerivedCategory.standard affineTensorSigns

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-! ### The column comparison -/

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The map `ι ⊗ᴸ_ℋ T` in `D(T)`: derived extension of
scalars, along a ring map `f : ℋ → T`, of the map `ι : N𝒟_• → Tot N_a M^{•,•}`. -/
@[expose] def derivedIota {T : Type} [CommRing T] (f : Habiro →+* T) :
    derivedBaseChange f
        (DerivedCategory.Q.obj (U.habiroCochains.extend ComplexShape.embeddingUpNat)) ⟶
      derivedBaseChange f
        (DerivedCategory.Q.obj (U.habiroTotal.extend ComplexShape.embeddingUpNat)) :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.map (DerivedCategory.Q.map
    (HomologicalComplex.extendMap U.habiroIota ComplexShape.embeddingUpNat))

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. The map `ι ⊗ᴸ_ℋ T` is the image of `ι` under the
derived extension of scalars functor `D(ℋ) → D(T)`. -/
theorem derivedIota_def {T : Type} [CommRing T] (f : Habiro →+* T) :
    U.derivedIota f = (derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.map
      (DerivedCategory.Q.map
        (HomologicalComplex.extendMap U.habiroIota ComplexShape.embeddingUpNat)) := by
  rfl

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. Let `P = S[T] → R` be a finite polynomial
presentation of a smooth `S`-algebra with its toric structure. For `n = p^b`, `b ≥ 1`, and `s ≥ 1`,
the map `ι : N𝒟_• → Tot N_a M^{•,•}` of (I.1.7.1.2) is a quasi-isomorphism after derived extension of
scalars from `ℋ` to `ℤ_(p)[q]/(Φ_n(q)^s)`, that is, `ι ⊗ᴸ` is an isomorphism in the derived category
of this ring. The coefficients are localized at the same prime `p`, not at another one
(Example I.1.7.1.3). -/
theorem isIso_derivedIota_primePower (p b s : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    IsIso (U.derivedIota (primePowerPoint p b s)) := by
  sorry

section

private theorem envelope_nontrivial {n : ℕ} {C : Type} [CommRing C] [Algebra S C]
    (V : ToricPresentation n C) [Nontrivial V.coeff] : Nontrivial V.habiroEnvelope := by
  by_contra hn
  have hsub : Subsingleton V.habiroEnvelope := not_nontrivial_iff_subsingleton.mp hn
  let E := Scholze.RelativeNerve.coefficientEquiv V
  have h10 : (1 : V.habiroEnvelope) = 0 := Subsingleton.elim _ _
  have hE : E 1 = E 0 := by
    rw [map_one, map_zero, ← map_one (algebraMap V.habiroEnvelope _), h10, map_zero]
  exact one_ne_zero (E.injective hE)

private theorem jacksonPolynomial_X {n : ℕ} (i : Fin n) :
    jacksonPolynomial i (MvPolynomial.X i) = 1 := by
  have hx := jacksonPolynomial_X_pow i 1
  simpa only [pow_one, qInt_one, map_one, Nat.sub_self, pow_zero, mul_one, one_mul] using hx

private def totalZeroProjection
    (B : HomologicalComplex₂ (ModuleCat.{0} Habiro) (.up ℕ) (.up ℕ)) :
    (B.total (.up ℕ)).X 0 ⟶ (B.X 0).X 0 := by
  refine B.totalDesc (fun a b hab => ?_)
  obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.mp (show a + b = 0 from hab)
  subst a
  subst b
  exact 𝟙 _

private theorem totalZero_injective
    (B : HomologicalComplex₂ (ModuleCat.{0} Habiro) (.up ℕ) (.up ℕ)) :
    Function.Injective (B.ιTotal (.up ℕ) 0 0 0 rfl) := by
  have hi : B.ιTotal (.up ℕ) 0 0 0 rfl ≫ totalZeroProjection B = 𝟙 _ := by
    simp only [totalZeroProjection, B.ι_totalDesc]
  intro x y hxy
  have he := congrArg (fun z => totalZeroProjection B z) hxy
  simpa only [← ModuleCat.comp_apply, hi, ModuleCat.id_apply] using he

end

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. Joint non-vacuity of the data of
`isIso_derivedIota_primePower`, with `p = 2`, `b = s = 1` and the plane `S[T_1,T_2] → S`,
`T_i ↦ 0`. The ring `ℤ_(2)[q]/(q+1)` is nonzero, `ι` is nonzero already on the unit in degree zero,
and the vertical differential is the genuine Jackson differential: the derivative of the
distinguished coordinate `T_{*,1}` is the nonzero element `1`. -/
theorem localizedColumn_witness :
    let U : ToricPresentation 2 S :=
      ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let x : U.habiroCochains.X 0 := ⟨(1 : (U.blocks 0).habiroEnvelope), Submodule.mem_top⟩
    let t := (U.blocks 1).toHabiroEnvelope
      (algebraMap P[(1 + 1) * 2] _ (MvPolynomial.X (finProdFinEquiv (Fin.last 1, (0 : Fin 2)))))
    Nontrivial (PrimePowerDivisor 2 1 1) ∧ U.habiroIota.f 0 x ≠ 0 ∧
      U.habiroStarPartial 0 0 t = 1 ∧ (1 : (U.blocks 1).habiroEnvelope) ≠ 0 := by
  intro U x t
  obtain ⟨-, -, -, -, ht⟩ := normalized_witness
  have hc : Nontrivial (U.blocks 1).coeff := ⟨⟨_, _, ht⟩⟩
  have hn : Nontrivial (U.blocks 1).habiroEnvelope := envelope_nontrivial (U.blocks 1)
  refine ⟨primePowerDivisor_nontrivial 2 1 1 le_rfl, fun hz => ?_, ?_, one_ne_zero⟩
  · have h0 : U.oldZeroForm 0 x = 0 := totalZero_injective U.habiroBicomplex
      ((U.habiroIota_apply 0 x).symm.trans (hz.trans (map_zero
        (U.habiroBicomplex.ιTotal (.up ℕ) 0 0 0 rfl).hom).symm))
    let I : Fin 0 ↪o Fin 2 := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)
    have h1 : U.oldCochains.f 0 x = 0 := (U.oldZeroForm_apply 0 x I).symm.trans (congrFun h0 I)
    have h2 : (U.includeOldHabiro.app ⦋0⦌).hom
        (1 : (U.blocks 0).habiroEnvelope) = (0 : (U.blocks 1).habiroEnvelope) :=
      (U.oldCochains_val 0 x).symm.trans (congrArg Subtype.val h1)
    have h3 : (U.includeOldHabiro.app ⦋0⦌).hom
        (1 : (U.blocks 0).habiroEnvelope) = (1 : (U.blocks 1).habiroEnvelope) :=
      map_one (U.includeOldHabiro.app ⦋0⦌).hom
    exact (one_ne_zero : (1 : (U.blocks 1).habiroEnvelope) ≠ 0) (h3.symm.trans h2)
  · refine (Scholze.RelativeNerve.envelopePartial_of (U.blocks 1)
      (finProdFinEquiv (Fin.last 1, (0 : Fin 2))) _).trans ?_
    rw [Scholze.RelativeNerve.fractionPartial_coeff, jacksonPolynomial_X, map_one, map_one]

end Masullo.ADII.ToricPresentation
