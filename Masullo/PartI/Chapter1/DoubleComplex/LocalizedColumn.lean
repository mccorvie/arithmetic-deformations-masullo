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

section

open Masullo.Complete.Crystals Scholze.RelativeNerve

private theorem block_fractional_scalar {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (r : S) :
    fractionalMap (blockPresentationMap U f) (scalarB U a r) = scalarB U b r := by
  exact (fractional_coeff (blockPresentationMap U f) _).trans
    (congrArg (algebraMap P[(b+1)*e] _) ((blockPresentationMap U f).over r))

private theorem block_fractional_var {a b : ℕ} (f : Fin (a+1) → Fin (b+1))
    (c : Fin (a+1)) (i : Fin e) :
    fractionalMap (blockPresentationMap U f) (varB U a c i) = varB U b (f c) i := by
  refine (fractional_coeff (blockPresentationMap U f) _).trans ?_
  apply congrArg (algebraMap P[(b+1)*e] _)
  rw [blockPresentationMap_toRingHom]
  change MvPolynomial.rename (blockIndex f) (MvPolynomial.X (finProdFinEquiv (c,i)) : P[(a+1)*e]) =
    MvPolynomial.X (finProdFinEquiv (f c,i))
  rw [MvPolynomial.rename_X, blockIndex, Equiv.symm_apply_apply]

private theorem block_fractional_newton {a b : ℕ} (f : Fin (a+1) → Fin (b+1))
    (c d : Fin (a+1)) (hcd : f c ≠ f d) (ν : Exps e) :
    fractionalMap (blockPresentationMap U f) (newtonAt U a c d ν) =
      newtonAt U b (f c) (f d) ν := by
  have hne : c ≠ d := fun he => hcd (congrArg f he)
  have hn := congrArg (fractionalMap (blockPresentationMap U f)) (newtonAt_spec U a c d hne ν)
  erw [map_mul, block_fractional_scalar] at hn
  have hnum : fractionalMap (blockPresentationMap U f) (newtonNumeratorAt U a c d ν) =
      newtonNumeratorAt U b (f c) (f d) ν := by
    rw [newtonNumeratorAt, newtonNumeratorAt]
    erw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    erw [map_prod]
    apply Finset.prod_congr rfl
    intro l _
    erw [map_sub, map_mul, block_fractional_var, block_fractional_scalar, block_fractional_var]
    rfl
  rw [hnum] at hn
  apply (exists_unique_newtonAt U b (f c) (f d) hcd ν).unique hn
  exact newtonAt_spec U b (f c) (f d) hcd ν

private def starNewton (a : ℕ) (ν : Exps e) : (U.blocks (a+1)).habiroEnvelope :=
  (U.blocks (a+1)).toHabiroEnvelope
    (newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν)

private theorem starNewton_zero (a : ℕ) :
    starNewton U a 0 = 1 := by
  have hne := Fin.castSucc_ne_last (0 : Fin (a+1))
  have h : newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) 0 = 1 := by
    apply (exists_unique_newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) hne 0).unique
      (newtonAt_spec U _ _ _ hne 0)
    rw [Exps.c_zero, map_one, one_mul, newtonNumeratorAt]
    simp only [Exps.zero_apply, Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
  exact (congrArg (U.blocks (a+1)).toHabiroEnvelope h).trans (map_one _)

private theorem starNewton_map (a : ℕ) (ν : Exps e) :
    habiroEnvelopeMap (blockPresentationMap U (keepStar (fun _ : Fin 1 => (0 : Fin (a+1)))))
      ((U.blocks 1).toHabiroEnvelope (newtonB U ν)) = starNewton U a ν := by
  refine (habiroEnvelopeMap_apply (blockPresentationMap U
    (keepStar (fun _ : Fin 1 => (0 : Fin (a+1))))) (newtonB U ν)).trans ?_
  exact congrArg (U.blocks (a+1)).toHabiroEnvelope
    (block_fractional_newton U (keepStar (fun _ : Fin 1 => (0 : Fin (a+1))))
      0 1 (Fin.castSucc_ne_last (0 : Fin (a+1))) ν)

private theorem starNewton_partial_map (a : ℕ) (i : Fin e) (x : (U.blocks 1).habiroEnvelope) :
    habiroEnvelopeMap (blockPresentationMap U (keepStar (fun _ : Fin 1 => (0 : Fin (a+1)))))
      (envelopePartial (U.blocks 1) (finProdFinEquiv ((1 : Fin 2), i)) x) =
      U.habiroStarPartial a i
        (habiroEnvelopeMap (blockPresentationMap U
          (keepStar (fun _ : Fin 1 => (0 : Fin (a+1))))) x) := by
  let f : Fin 1 → Fin (a+1) := fun _ => 0
  have h := envelope_partial (U.blocks 1) (U.blocks (a+1))
    (blockPresentationMap U (keepStar f)) (finProdFinEquiv (Fin.last 1, i))
    (blockIndex (keepStar f)) (blockPresentationMap_toRingHom U _)
    (star_index_unique f i) x
  rw [star_index] at h
  exact h

private theorem starNewton_partial_succ (a : ℕ) (i : Fin e) (ν : Exps e) (hν : 0 < ν i) :
    (algebraMap S Habiro (bScalar (ν i - 1))) • U.habiroStarPartial a i (starNewton U a ν) =
      (algebraMap S Habiro (bScalar (ν i))) • starNewton U a (ν.dec i) := by
  let g := blockPresentationMap U (keepStar (fun _ : Fin 1 => (0 : Fin (a+1))))
  have h := congrArg (habiroEnvelopeMap g) (newton_jackson_succ U i ν hν)
  have hs (r : S) : habiroEnvelopeMap g ((U.blocks 1).toHabiroEnvelope (scalarB U 1 r)) =
      (U.blocks (a+1)).toHabiroEnvelope (scalarB U (a+1) r) :=
    (habiroEnvelopeMap_apply g (scalarB U 1 r)).trans
      (congrArg (U.blocks (a+1)).toHabiroEnvelope (block_fractional_scalar U _ r))
  erw [map_mul, map_mul, hs, hs] at h
  dsimp only [g] at h
  rw [starNewton_partial_map, starNewton_map, starNewton_map] at h
  rw [Algebra.smul_def, Algebra.smul_def, ← (U.blocks (a+1)).toHabiroEnvelope_algebraMap,
    ← (U.blocks (a+1)).toHabiroEnvelope_algebraMap]
  exact h

private theorem starNewton_partial_zero (a : ℕ) (i : Fin e) (ν : Exps e) (hν : ν i = 0) :
    U.habiroStarPartial a i (starNewton U a ν) = 0 := by
  have h := congrArg (habiroEnvelopeMap
    (blockPresentationMap U (keepStar (fun _ : Fin 1 => (0 : Fin (a+1))))))
    (newton_jackson_zero U i ν hν)
  simpa only [starNewton_partial_map, starNewton_map, map_zero] using h

end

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

section

open Polynomial

private theorem cyclotomicQuotient_unit_of_eval_one {A : Type} [CommRing A] [IsLocalRing A]
    (p b s : ℕ) [hp : Fact p.Prime] (hs : 1 ≤ s)
    (hpA : (p : A) ∈ IsLocalRing.maximalIdeal A) (f : A[X]) (hf : f.eval 1 = 1) :
    IsUnit (AdjoinRoot.mk (cyclotomic (p ^ b) A ^ s) f) := by
  have _ := hs
  let g := cyclotomic (p ^ b) A ^ s
  let B := AdjoinRoot g
  by_contra hn
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {AdjoinRoot.mk g f})
    (fun h => hn (Ideal.span_singleton_eq_top.mp h))
  let : M.IsMaximal := hM
  let : Algebra.IsIntegral A B := AdjoinRoot.isIntegral_of_monic ((cyclotomic.monic _ _).pow s)
  have hmax : M.under A = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hpM : (p : B) ∈ M := by
    have hm : (p : A) ∈ M.under A := hmax ▸ hpA
    have he : algebraMap A B (p : A) ∈ M := hm
    rwa [map_natCast] at he
  let K := B ⧸ M
  let q : A[X] →+* K := (Ideal.Quotient.mk M).comp (AdjoinRoot.mk g)
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpM
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpK
  have hg : q g = 0 := by rw [RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]
  have hc : q (cyclotomic (p ^ b) A) = 0 := by
    have hpow : q (cyclotomic (p ^ b) A) ^ s = 0 := (map_pow q _ _).symm.trans hg
    by_contra hne
    exact pow_ne_zero s hne hpow
  obtain ⟨z, hz⟩ := cyclotomic.dvd_X_pow_sub_one (p ^ b) A
  have hz' := congrArg q hz
  rw [map_sub, map_pow, map_one, map_mul, hc, zero_mul] at hz'
  have hroot : q X = 1 := by
    have hi : (q X - 1) ^ p ^ b = 0 := by rw [sub_pow_char_pow, one_pow, hz']
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.mpr hne) hi
  have hd : X - C 1 ∣ f - 1 := by
    simpa only [hf, C_1] using (Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := 1))
  obtain ⟨y, hy⟩ := hd
  have hq := congrArg q hy
  rw [map_sub, map_one, map_mul, map_sub, C_1, map_one, hroot, sub_self, zero_mul] at hq
  have hzero : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_singleton_self _))
  rw [hzero, zero_sub, neg_eq_zero] at hq
  exact one_ne_zero hq

private theorem primePower_bScalar_unit (p b s j : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    IsUnit (primePowerMap p b s (Masullo.Complete.Crystals.bScalar j)) := by
  have hprime := span_natCast_isPrime p
  let : (Ideal.span {(p : ℤ)}).IsPrime := hprime
  let := localIntegers_isLocalization p
  let : IsLocalRing (LocalIntegers p) :=
    IsLocalization.AtPrime.isLocalRing (LocalIntegers p) (Ideal.span {(p : ℤ)})
  have hmem : (p : LocalIntegers p) ∈ IsLocalRing.maximalIdeal (LocalIntegers p) := by
    have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalIntegers p)
      (Ideal.span {(p : ℤ)}) (p : ℤ)).mpr (Ideal.mem_span_singleton_self _)
    simpa only [map_natCast] using h
  let f := (Masullo.Complete.Crystals.bScalar j).map (Int.castRingHom (LocalIntegers p))
  have hf : f.eval 1 = 1 := by
    simp only [f, Polynomial.eval_map, Polynomial.eval₂_at_one,
      Masullo.Complete.Crystals.bScalar_eval_one, map_one]
  rw [primePowerMap_apply]
  exact cyclotomicQuotient_unit_of_eval_one p b s hs hmem f hf

end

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

section

open Limits Scholze.RelativeTotal
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)

-- Localize the polynomial quotient at the image of the integers outside (p).
attribute [local instance] Polynomial.algebra in
private theorem primePowerQuotient_flat (p b s : ℕ) [Fact p.Prime]
    (g : (S ⧸ Ideal.span {cycl (p ^ b) ^ s}) →+* PrimePowerDivisor p b s)
    (hg : ∀ x, g (Ideal.Quotient.mk _ x) = primePowerMap p b s x) : g.Flat := by
  have := span_natCast_isPrime p
  let M := (Ideal.span {(p : ℤ)}).primeCompl
  have : IsLocalization M (LocalIntegers p) := localIntegers_isLocalization p
  have := Polynomial.isLocalization M (LocalIntegers p)
  let I := Ideal.span {cycl (p ^ b) ^ s}
  let J := Ideal.span {Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s}
  let := g.toAlgebra
  have : IsLocalization ((M.map Polynomial.C).map (Ideal.Quotient.mk I))
      (PrimePowerDivisor p b s) := by
    refine IsLocalization.of_surjective (M.map Polynomial.C) (Polynomial (LocalIntegers p))
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective (RingHom.ext fun x => (hg x).symm) ?_
    refine le_trans (le_of_eq (Ideal.mk_ker (I := J))) ?_
    rw [Ideal.mk_ker]
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]
    have he : algebraMap S (Polynomial (LocalIntegers p)) (cycl (p ^ b) ^ s) =
        Polynomial.cyclotomic (p ^ b) (LocalIntegers p) ^ s := by
      rw [map_pow, Polynomial.algebraMap_def]
      exact congrArg (fun x => x ^ s) (Polynomial.map_cyclotomic (p ^ b)
        (algebraMap ℤ (LocalIntegers p)))
    exact le_of_eq (congrArg (fun x => Ideal.span {x}) he.symm)
  exact IsLocalization.flat (PrimePowerDivisor p b s)
    ((M.map Polynomial.C).map (Ideal.Quotient.mk I))

-- The comparison of the two cyclotomic quotients identifies this flat
-- localization with the second map in the factorization of the given point.
private theorem primePowerPoint_factor (p b s : ℕ) [Fact p.Prime] (hn : 1 < p ^ b) (hs : 1 ≤ s) :
    ∃ g : (Habiro ⧸ Ideal.span {algebraMap S Habiro (cycl (p ^ b) ^ s)}) →+*
      PrimePowerDivisor p b s, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = primePowerPoint p b s := by
  have hk : Ideal.span {algebraMap S Habiro (cycl (p ^ b) ^ s)} ≤
      RingHom.ker (primePowerPoint p b s) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, primePowerPoint_algebraMap,
      primePowerMap_apply, Polynomial.map_pow, cycl, Polynomial.map_cyclotomic]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  refine ⟨Ideal.Quotient.lift _ _ (fun _ hx => hk hx), ?_, rfl⟩
  apply (RingHom.Flat.comp_iff_of_bijective_right
    (quotient_bijective (Or.inr ⟨p ^ b, hn, rfl⟩) hs)).mp
  exact primePowerQuotient_flat p b s _ (primePowerPoint_algebraMap p b s)

-- Each total degree is a finite coproduct of the regular bidegrees.
private theorem regular_coproduct {ι : Type} [Finite ι] (F : ι → ModuleCat.{0} Habiro)
    {r : Habiro} (hr : ∀ i, IsSMulRegular (F i) r) :
    IsSMulRegular ((∐ F) : ModuleCat.{0} Habiro) r := by
  let e := ((biproduct.isoCoproduct F).symm ≪≫ ModuleCat.biproductIsoPi F).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective (IsSMulRegular.pi hr)

private theorem regular_total (B : HomologicalComplex₂ (ModuleCat.{0} Habiro) (.up ℕ) (.up ℕ))
    {r : Habiro} (hr : ∀ a b, IsSMulRegular ((B.X a).X b) r) (n : ℕ) :
    IsSMulRegular ((B.total (.up ℕ)).X n) r := by
  let π := ComplexShape.π (.up ℕ) (.up ℕ) (.up ℕ)
  let ι := π ⁻¹' ({n} : Set ℕ)
  have hsum (i : ι) : i.val.1 + i.val.2 = n := i.property
  let fst : ι → Fin (n+1) := fun i => ⟨i.val.1, by have := hsum i; omega⟩
  have : Finite ι := Finite.of_injective fst (by
    intro i j hij
    have he : i.val.1 = j.val.1 := congrArg Fin.val hij
    exact Subtype.ext (Prod.ext he (by have := hsum i; have := hsum j; omega)))
  let F : ι → ModuleCat.{0} Habiro := B.toGradedObject.mapObjFun π n
  exact regular_coproduct F (fun i => hr i.val.1 i.val.2)

private theorem regular_extend (K : CochainComplex (ModuleCat.{0} Habiro) ℕ) (t : Habiro)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (i : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) t := by
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK n)
  · have := ModuleCat.subsingleton_of_isZero
      (K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem primePower_comparison (p b s : ℕ) [Fact p.Prime] (hn : 1 < p ^ b) (hs : 1 ≤ s)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) (algebraMap S Habiro (cycl (p ^ b)))) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (primePowerPoint p b s)).comparison.app
      (K.extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨g, hg, he⟩ := primePowerPoint_factor p b s hn hs
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨p ^ b, hn, rfl⟩)
  refine Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ?_ _ ?_
  · rw [map_pow]
    exact ht.pow s
  · intro i
    rw [map_pow]
    exact (regular_extend K _ hK i).pow s

private theorem isIso_derived_iff_quasiIso {T : Type} [CommRing T] (f : Habiro →+* T)
    {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ} (v : K ⟶ L)
    (hK : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app K))
    (hL : IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).comparison.app L)) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.map (DerivedCategory.Q.map v)) ↔
      QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map v) := by
  let D := derivedExtensionScalarsGeneral.{0, 0, 0} f
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((DerivedCategory.Q ⋙ D.functor).map v) ↔
    IsIso ((extensionOfScalarsComplexGeneral.{0, 0, 0} f).map v)
  rw [← isIso_comp_right_iff _ (D.comparison.app L), D.comparison.naturality,
    isIso_comp_left_iff]

/-- Paper: Complete Proposition I.1.7.1.4, pp. 49–50. Both complexes have regular
terms, so ordinary extension computes the derived comparison at the localized point. -/
private theorem primePower_reduction (p b s : ℕ) [hp : Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    IsIso (U.derivedIota (primePowerPoint p b s)) ↔
      QuasiIso (((ModuleCat.extendScalars (primePowerPoint p b s)).mapHomologicalComplex
        (.up ℤ)).map (HomologicalComplex.extendMap U.habiroIota ComplexShape.embeddingUpNat)) := by
  have hn : 1 < p ^ b := Nat.one_lt_pow (by omega) hp.out.one_lt
  rw [U.derivedIota_def]
  refine isIso_derived_iff_quasiIso _ _ (primePower_comparison p b s hn hs _ ?_) (primePower_comparison p b s hn hs _ ?_)
  · intro a
    exact IsSMulRegular.of_injective (term (Hab.cech habiroData U ⋙ (U₀)) a).subtype
      Subtype.val_injective (habiroEnvelope_regular (U.blocks a) hn (isCyclOrQInt_cycl _))
  · refine regular_total U.habiroBicomplex (fun a j => ?_)
    have hr : IsSMulRegular (term (U.habiroStarred ⋙ (U₀)) a)
        (algebraMap S Habiro (cycl (p ^ b))) :=
      IsSMulRegular.of_injective (term (U.habiroStarred ⋙ (U₀)) a).subtype Subtype.val_injective
        (habiroEnvelope_regular (U.blocks (a+1)) hn (isCyclOrQInt_cycl _))
    exact IsSMulRegular.pi (fun _ : Fin j ↪o Fin e => hr)

end

section

open HomologicalComplex HomologicalComplex₂.TotalMap
local notation "upN" => ComplexShape.up ℕ

private theorem quasiIso_of_columns {T : Type} [CommRing T]
    (C : CochainComplex (ModuleCat.{0} T) ℕ) (B : HomologicalComplex₂ (ModuleCat.{0} T) upN upN)
    (i : ∀ a, C.X a ⟶ (B.X a).X 0)
    (hc : ∀ a, i a ≫ (B.d a (a+1)).f 0 = C.d a (a+1) ≫ i (a+1))
    (hcol : ∀ a, ∃ f : (CochainComplex.single₀ (ModuleCat T)).obj (C.X a) ⟶ B.X a,
      f.f 0 = i a ∧ QuasiIso f)
    (v : C ⟶ B.total upN)
    (hv : ∀ a, v.f a = i a ≫ B.ιTotal upN a 0 a rfl) : QuasiIso v := by
  choose f hf hq using hcol
  let u : ((CochainComplex.single₀ (ModuleCat T)).mapHomologicalComplex upN).obj C ⟶ B :=
    { f := f
      comm' := by
        rintro a _ rfl
        apply HomologicalComplex.from_single_hom_ext
        change (f a ≫ B.d a (a+1)).f 0 =
          ((CochainComplex.single₀ _).map (C.d a (a+1)) ≫ f (a+1)).f 0
        rw [comp_f, comp_f, hf, hf, CochainComplex.single₀_map_f_zero, hc] }
  exact AffineCris.quasiIso_of_rowEdge C u hq v
    (fun a => (hv a).trans (congrArg (· ≫ B.ιTotal upN a 0 a rfl) (hf a).symm))

-- Under the total complex comparison, the image of the old coefficient
-- inclusion is supported on precisely the summand of vertical degree zero.
private theorem primePower_edge_map {T : Type} [CommRing T] (r : Habiro →+* T)
    (hcol : ∀ a, ∃ f : (CochainComplex.single₀ (ModuleCat T)).obj
      ((ModuleCat.extendScalars r).obj (U.habiroCochains.X a)) ⟶
        ((ModuleCat.extendScalars r).mapHomologicalComplex upN).obj (U.habiroBicomplex.X a),
      f.f 0 = (ModuleCat.extendScalars r).map (U.oldZeroForm a) ∧ QuasiIso f) :
    QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex upN).map U.habiroIota) := by
  let F := ModuleCat.extendScalars.{0,0,0} r
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} r).left_adjoint_additive
  let E := totalIso (c₁₂ := upN) F U.habiroBicomplex
  refine (quasiIso_iff_comp_right _ E.inv).mp ?_
  refine quasiIso_of_columns ((F.mapHomologicalComplex upN).obj U.habiroCochains)
    (mapBicomplex F U.habiroBicomplex) (fun a => F.map (U.oldZeroForm a)) ?_ hcol _ ?_
  · intro a
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (U.oldZeroForm_horizontal a)).trans (F.map_comp _ _))
  · intro a
    erw [comp_f]
    apply (HomologicalComplex.Hom.isoApp E a).comp_inv_eq.mpr
    exact (F.map_comp (U.oldZeroForm a) (U.habiroBicomplex.ιTotal upN a 0 a rfl)).trans
      ((congrArg (F.map (U.oldZeroForm a) ≫ ·)
        (ι_totalMapf (c₁₂ := upN) F U.habiroBicomplex a a 0 rfl).symm).trans
          (Category.assoc _ _ _).symm)

/-- Paper: Complete Proposition I.1.7.1.4, pp. 49–50. It suffices to check the
ordinary column maps after localization and reduction modulo the indicated power. -/
private theorem primePower_of_columns (p b s : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hcol : let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
            ∀ a, ∃ f : (CochainComplex.single₀ (ModuleCat (PrimePowerDivisor p b s))).obj
              (F.obj (U.habiroCochains.X a)) ⟶
                (F.mapHomologicalComplex upN).obj (U.habiroBicomplex.X a),
              f.f 0 = F.map (U.oldZeroForm a) ∧ QuasiIso f) :
    IsIso (U.derivedIota (primePowerPoint p b s)) := by
  let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
  let e := ComplexShape.embeddingUpNat
  apply (primePower_reduction U p b s hb hs).mpr
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso F U.habiroCochains e).symm
      (mapHomologicalComplexExtendIso F U.habiroTotal e).symm
      (mapHomologicalComplexExtendIso_inv_naturality F U.habiroCochains U.habiroIota e).symm)).mpr
        ((quasiIso_extendMap_iff _ e).mpr (primePower_edge_map U _ hcol))

end


section

open SimplexCategory Scholze.RelativeNerve Scholze.RelativeTotal HomologicalComplex
open AlgebraicTopology DoldKan Opposite Limits
local notation "upN" => ComplexShape.up ℕ
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "I[" n "]" => Fin n ↪o Fin e

-- Use the dual Dold–Kan projector on each nerve degree. Its factorization
-- through the joint kernel is natural for cosimplicial coefficient maps.
private def normalizationProjection {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) : X.obj ⦋a⦌ ⟶ X.obj ⦋a⦌ :=
  ((PInfty (X := X.op)).f a).unop

private theorem normalizationProjection_mem {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) (x : X.obj ⦋a⦌) :
    normalizationProjection X a x ∈ term X a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    apply (mem_term X a _).mpr
    intro i
    have h : normalizationProjection X (a+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom h x

private def normalizationRetraction {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    X.obj ⦋a⦌ ⟶ ((normalization A).obj X).X a :=
  ModuleCat.ofHom ((normalizationProjection X a).hom.codRestrict _
    (normalizationProjection_mem X a))

private def normalizationInclusion {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    ((normalization A).obj X).X a ⟶ X.obj ⦋a⦌ :=
  ModuleCat.ofHom (term X a).subtype

private theorem normalizationInclusion_natural {A : Type} [CommRing A]
    {X Y : CosimplicialObject (ModuleCat.{0} A)} (f : X ⟶ Y) (a : ℕ) :
    ((normalization A).map f).f a ≫ normalizationInclusion Y a =
      normalizationInclusion X a ≫ f.app ⦋a⦌ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => normalization_map_val f a x)

private theorem normalizationRetraction_split {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    normalizationInclusion X a ≫ normalizationRetraction X a = 𝟙 _ := by
  let inc := normalizationInclusion X a
  have hv : DegeneraciesVanish (X := X.op) (n := a) inc.op := by
    cases a with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : normalizationInclusion X (n+1) ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_term X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := a) inc.op).mp hv
  have he := congrArg (· ≫ inc.op) (PInfty_f_add_QInfty_f (X := X.op) a)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have he' : inc ≫ normalizationProjection X a = inc := congrArg Quiver.Hom.unop he
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => Subtype.ext (ConcreteCategory.congr_hom he' x)

private theorem normalizationRetraction_natural {A : Type} [CommRing A]
    {X Y : CosimplicialObject (ModuleCat.{0} A)} (f : X ⟶ Y) (a : ℕ) :
    f.app ⦋a⦌ ≫ normalizationRetraction Y a =
      normalizationRetraction X a ≫ ((normalization A).map f).f a := by
  have h : f.app ⦋a⦌ ≫ normalizationProjection Y a =
      normalizationProjection X a ≫ f.app ⦋a⦌ :=
    by
      have he := PInfty_f_naturality (C := (ModuleCat.{0} A)ᵒᵖ) a (NatTrans.op f)
      exact congrArg Quiver.Hom.unop he.symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change normalizationProjection Y a (f.app ⦋a⦌ x) =
    (((normalization A).map f).f a (normalizationRetraction X a x)).val
  exact (ConcreteCategory.congr_hom h x).trans
    (normalization_map_val f a (normalizationRetraction X a x)).symm

private def rawHabiroColumn (a : ℕ) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  ((Framed.exterior (fun i => (Alt).map (U.habiroStarDerivative i))
    (fun i j a => envelopePartial_commute (U.blocks (a+1))
      (finProdFinEquiv (Fin.last (a+1), i)) (finProdFinEquiv (Fin.last (a+1), j)))).flip).X a

private theorem rawHabiroColumn_d (a n : ℕ) :
    (rawHabiroColumn U a).d n (n+1) =
      Framed.wedge (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n := by
  exact (congrArg (fun g => HomologicalComplex.Hom.f g a)
    (Framed.exterior_d (fun i => (Alt).map (U.habiroStarDerivative i))
      (fun i j a => envelopePartial_commute (U.blocks (a+1))
      (finProdFinEquiv (Fin.last (a+1), i)) (finProdFinEquiv (Fin.last (a+1), j))) n)).trans
      (Framed.exteriorStep_f _ n a)

private def rawOldZeroForm (a : ℕ) :
    (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌ ⟶ (rawHabiroColumn U a).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ : I[0] =>
    ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌).hom)

private theorem rawOldZeroForm_closed (a : ℕ) :
    rawOldZeroForm U a ≫ (rawHabiroColumn U a).d 0 1 = 0 := by
  rw [rawHabiroColumn_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  refine (Framed.wedge_apply (fun i => (U.habiroStarDerivative i).app ⦋a⦌)
    0 (rawOldZeroForm U a x) I).trans (Finset.sum_eq_zero fun j _ => ?_)
  have hz : (U.habiroStarDerivative (I j)).app ⦋a⦌ (rawOldZeroForm U a x
      (j.succAboveOrderEmb.trans I)) = 0 := U.habiroStarPartial_old a (I j) x
  rw [hz, smul_zero]

private def rawHabiroAug (a : ℕ) :
    (CochainComplex.single₀ (ModuleCat Habiro)).obj
      ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) ⟶ rawHabiroColumn U a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨rawOldZeroForm U a, rawOldZeroForm_closed U a⟩

private theorem rawHabiroAug_f (a : ℕ) :
    (rawHabiroAug U a).f 0 = rawOldZeroForm U a :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def normalizedHabiroAug (a : ℕ) :
    (CochainComplex.single₀ (ModuleCat Habiro)).obj (U.habiroCochains.X a) ⟶
      U.habiroBicomplex.X a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨U.oldZeroForm a, U.oldZeroForm_vertical a⟩

private theorem normalizedHabiroAug_f (a : ℕ) :
    (normalizedHabiroAug U a).f 0 = U.oldZeroForm a :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def columnInclusion (a : ℕ) :
    U.habiroBicomplex.X a ⟶ rawHabiroColumn U a :=
  CochainComplex.ofHom
    (fun n => Framed.copies I[n] (normalizationInclusion (U.habiroStarred ⋙ (U₀)) a))
    (fun n => by
      rw [U.habiroBicomplex_vertical, rawHabiroColumn_d]
      exact Framed.wedge_natural _ _ _ (fun i =>
        normalizationInclusion_natural (U.habiroStarDerivative i) a) n)

private def columnRetraction (a : ℕ) :
    rawHabiroColumn U a ⟶ U.habiroBicomplex.X a :=
  CochainComplex.ofHom
    (fun n => Framed.copies I[n] (normalizationRetraction (U.habiroStarred ⋙ (U₀)) a))
    (fun n => by
      rw [rawHabiroColumn_d, U.habiroBicomplex_vertical]
      exact Framed.wedge_natural _ _ _ (fun i =>
        normalizationRetraction_natural (U.habiroStarDerivative i) a) n)

private theorem columnRetraction_split (a : ℕ) :
    columnInclusion U a ≫ columnRetraction U a = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  exact ConcreteCategory.congr_hom (normalizationRetraction_split
    (U.habiroStarred ⋙ (U₀)) a) (x I)

private def normalizedAug_retract (a : ℕ) :
    RetractArrow (normalizedHabiroAug U a) (rawHabiroAug U a) := by
  let X := Hab.cech habiroData U ⋙ (U₀)
  let single := CochainComplex.single₀ (ModuleCat Habiro)
  let inc := normalizationInclusion X a
  let pr := normalizationRetraction X a
  have hi : single.map inc ≫ rawHabiroAug U a =
      normalizedHabiroAug U a ≫ columnInclusion U a := by
    apply from_single_hom_ext
    change (single.map inc).f 0 ≫ (rawHabiroAug U a).f 0 =
      (normalizedHabiroAug U a).f 0 ≫ (columnInclusion U a).f 0
    rw [CochainComplex.single₀_map_f_zero, rawHabiroAug_f, normalizedHabiroAug_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact (U.oldCochains_val a x).symm
  have hp : single.map pr ≫ normalizedHabiroAug U a =
      rawHabiroAug U a ≫ columnRetraction U a := by
    apply from_single_hom_ext
    change (single.map pr).f 0 ≫ (normalizedHabiroAug U a).f 0 =
      (rawHabiroAug U a).f 0 ≫ (columnRetraction U a).f 0
    rw [CochainComplex.single₀_map_f_zero, rawHabiroAug_f, normalizedHabiroAug_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact ConcreteCategory.congr_hom
      (normalizationRetraction_natural (Functor.whiskerRight U.includeOldHabiro (U₀)) a).symm x
  refine ⟨Arrow.homMk (single.map inc) (columnInclusion U a) hi,
    Arrow.homMk (single.map pr) (columnRetraction U a) hp, ?_⟩
  apply Arrow.hom_ext
  · change single.map inc ≫ single.map pr = 𝟙 _
    rw [← single.map_comp, normalizationRetraction_split, single.map_id]
  · exact columnRetraction_split U a

private theorem normalizedAug_quasi_of_raw {T : Type} [CommRing T]
    (r : Habiro →+* T) (a : ℕ)
    (h : QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex upN).map
      (rawHabiroAug U a))) :
    ∃ f : (CochainComplex.single₀ (ModuleCat T)).obj
        ((ModuleCat.extendScalars r).obj (U.habiroCochains.X a)) ⟶
          ((ModuleCat.extendScalars r).mapHomologicalComplex upN).obj (U.habiroBicomplex.X a),
      f.f 0 = (ModuleCat.extendScalars r).map (U.oldZeroForm a) ∧ QuasiIso f := by
  let F := ModuleCat.extendScalars.{0,0,0} r
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} r).left_adjoint_additive
  let G := F.mapHomologicalComplex upN
  have hq : QuasiIso (G.map (normalizedHabiroAug U a)) :=
    quasiIso_of_retractArrow ((normalizedAug_retract U a).map G)
  let E := (singleMapHomologicalComplex F upN 0).app (U.habiroCochains.X a)
  refine ⟨E.inv ≫ G.map (normalizedHabiroAug U a), ?_, quasiIso_comp _ _⟩
  rw [comp_f, Functor.mapHomologicalComplex_map_f, normalizedHabiroAug_f]
  have he : E.inv.f 0 = 𝟙 (F.obj (U.habiroCochains.X a)) := by
    exact (singleMapHomologicalComplex_inv_app_self F upN 0 _).trans
      (by rw [show (singleObjXSelf upN 0 (F.obj (U.habiroCochains.X a))).hom = 𝟙 _ from rfl,
        show (singleObjXSelf upN 0 (U.habiroCochains.X a)).inv = 𝟙 _ from rfl,
        F.map_id, Category.id_comp])
  exact congrArg (· ≫ F.map (U.oldZeroForm a)) he |>.trans (Category.id_comp _)

end

section

open SimplexCategory Scholze.RelativeNerve Scholze.RelativeTotal HomologicalComplex
open Crystalline LocalizedColumn
open scoped TensorProduct ChangeOfRings
local notation "upN" => ComplexShape.up ℕ
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)
local notation "I[" n "]" => Fin n ↪o Fin e

private theorem rawAug_quasi_of_model {T B : Type} [CommRing T] [CommRing B]
    (r : Habiro →+* T) (a : ℕ)
    (old : (ModuleCat.extendScalars r).obj ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) ≃+ B)
    (coeff : (ModuleCat.extendScalars r).obj ((U.habiroStarred ⋙ (U₀)).obj ⦋a⦌) ≃+
      PDPoly B e)
    (hinc : ∀ x, coeff ((ModuleCat.extendScalars r).map
      ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌) x) =
        algebraMap B (PDPoly B e) (old x))
    (hD : ∀ i x, coeff ((ModuleCat.extendScalars r).map
      ((U.habiroStarDerivative i).app ⦋a⦌) x) = pdPartial e i (coeff x)) :
    QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex upN).map (rawHabiroAug U a)) := by
  classical
  let F := ModuleCat.extendScalars.{0,0,0} r
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} r).left_adjoint_additive
  let G := F.mapHomologicalComplex upN
  let M := (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌
  let N := (U.habiroStarred ⋙ (U₀)).obj ⦋a⦌
  let K := G.obj (rawHabiroColumn U a)
  let S₀ := (singleMapHomologicalComplex F upN 0).app M
  let f : (CochainComplex.single₀ (ModuleCat T)).obj (F.obj M) ⟶ K :=
    S₀.inv ≫ G.map (rawHabiroAug U a)
  have hf : f.f 0 = F.map (rawOldZeroForm U a) := by
    change S₀.inv.f 0 ≫ (G.map (rawHabiroAug U a)).f 0 = _
    rw [Functor.mapHomologicalComplex_map_f, rawHabiroAug_f]
    have he : S₀.inv.f 0 = 𝟙 (F.obj M) :=
      (singleMapHomologicalComplex_inv_app_self F upN 0 M).trans (by
        rw [show (singleObjXSelf upN 0 (F.obj M)).hom = 𝟙 _ from rfl,
          show (singleObjXSelf upN 0 M).inv = 𝟙 _ from rfl, F.map_id, Category.id_comp])
    exact (congrArg (· ≫ F.map (rawOldZeroForm U a)) he).trans (Category.id_comp _)
  let E (n : ℕ) : K.X n ≃+ (I[n] → PDPoly B e) :=
    (copiesEquiv r I[n] N).toAddEquiv.trans (AddEquiv.piCongrRight fun _ => coeff)
  apply (quasiIso_iff_comp_left S₀.inv _).mp
  apply quasiIso_of_pdCoordinates f old E
  · intro x I
    have h := copiesEquiv_const r M N
      ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌) I[0] x
    rw [hf]
    change coeff (copiesEquiv r I[0] N (F.map (rawOldZeroForm U a) x) I) = _
    exact (congrArg (fun z => coeff (z I)) h).trans (hinc x)
  · intro n x I
    have h := copiesEquiv_wedge r N (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n x
    have hd : K.d n (n+1) = F.map (Framed.wedge
        (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n) :=
      congrArg F.map (rawHabiroColumn_d U a n)
    rw [hd]
    change coeff (copiesEquiv r I[n+1] N
      (F.map (Framed.wedge (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n) x) I) = _
    rw [h, Framed.wedge_apply, map_sum]
    simp only [map_zsmul, hD]
    rfl

open Masullo.Complete.Crystals

private def rawOldValue (a : ℕ) (x : (U.blocks a).habiroEnvelope) :
    (U.blocks (a+1)).habiroEnvelope :=
  U.includeOldHabiro.app ⦋a⦌ x

private def oldNewton (a : ℕ) (ν : Fin e →₀ ℕ) :
    (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌ ⟶ (U.habiroStarred ⋙ (U₀)).obj ⦋a⦌ :=
  ModuleCat.ofHom ((LinearMap.mulRight Habiro (starNewton U a ν)).comp
    ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌).hom)

private theorem oldNewton_zero (a : ℕ) :
    oldNewton U a 0 = (Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change rawOldValue U a x * starNewton U a 0 = rawOldValue U a x
  erw [starNewton_zero, mul_one]

private theorem oldNewton_partial (a : ℕ) (i : Fin e) (ν : Fin e →₀ ℕ)
    (x : (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) :
    (U.habiroStarDerivative i).app ⦋a⦌ (oldNewton U a ν x) =
      rawOldValue U a x * U.habiroStarPartial a i (starNewton U a ν) := by
  have h := envelopePartial_mul (U.blocks (a+1)) (finProdFinEquiv (Fin.last (a+1),i))
    (rawOldValue U a x) (starNewton U a ν)
  have hz : envelopePartial (U.blocks (a+1)) (finProdFinEquiv (Fin.last (a+1),i))
      (rawOldValue U a x) = 0 := U.habiroStarPartial_old a i x
  rw [hz, zero_mul, mul_zero, add_zero, zero_add] at h
  exact h

private theorem localizedNewton_partial_succ (p b s a : ℕ) [Fact p.Prime] (i : Fin e)
    (ν : Fin e →₀ ℕ) (hν : 0 < ν i)
    (x : (ModuleCat.extendScalars (primePowerPoint p b s)).obj
        ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌)) :
    let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
    primePowerMap p b s (bScalar (ν i - 1)) •
      F.map ((U.habiroStarDerivative i).app ⦋a⦌) (F.map (oldNewton U a ν) x) =
      primePowerMap p b s (bScalar (ν i)) • F.map (oldNewton U a (Exps.dec ν i)) x := by
  have h (x : (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) :
      (algebraMap S Habiro (bScalar (ν i - 1))) •
        (U.habiroStarDerivative i).app ⦋a⦌ (oldNewton U a ν x) =
      (algebraMap S Habiro (bScalar (ν i))) • oldNewton U a (Exps.dec ν i) x := by
    have he := oldNewton_partial U a i ν x
    change (algebraMap S Habiro (bScalar (ν i - 1))) •
      (U.habiroStarPartial a i (rawOldValue U a x * starNewton U a ν)) =
        (algebraMap S Habiro (bScalar (ν i))) •
          (rawOldValue U a x * starNewton U a (Exps.dec ν i))
    have he' : U.habiroStarPartial a i (rawOldValue U a x * starNewton U a ν) =
        rawOldValue U a x * U.habiroStarPartial a i (starNewton U a ν) := he
    rw [he', ← mul_smul_comm, ← mul_smul_comm]
    exact congrArg (rawOldValue U a x * ·) (starNewton_partial_succ U a i ν hν)
  have he := extendScalars_weighted (primePowerPoint p b s) (oldNewton U a ν)
    (oldNewton U a (Exps.dec ν i)) ((U.habiroStarDerivative i).app ⦋a⦌)
    (algebraMap S Habiro (bScalar (ν i - 1))) (algebraMap S Habiro (bScalar (ν i))) h x
  simpa only [primePowerPoint_algebraMap] using he

private theorem localizedNewton_partial_zero (p b s a : ℕ) [Fact p.Prime] (i : Fin e)
    (ν : Fin e →₀ ℕ) (hν : ν i = 0)
    (x : (ModuleCat.extendScalars (primePowerPoint p b s)).obj
        ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌)) :
    let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
    F.map ((U.habiroStarDerivative i).app ⦋a⦌) (F.map (oldNewton U a ν) x) = 0 := by
  let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} _).left_adjoint_additive
  have h : oldNewton U a ν ≫ (U.habiroStarDerivative i).app ⦋a⦌ = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (oldNewton_partial U a i ν x).trans (by
      rw [starNewton_partial_zero U a i ν hν, mul_zero]
      rfl)
  have he := F.map_comp (oldNewton U a ν) ((U.habiroStarDerivative i).app ⦋a⦌)
  rw [h, F.map_zero] at he
  exact (ConcreteCategory.congr_hom he x).symm

private theorem exps_b_unit (p b s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) (ν : Exps e) :
    IsUnit (primePowerMap p b s ν.b) := by
  rw [Exps.b_def, map_prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun j _ => primePower_bScalar_unit p b s (ν j) hs)

private theorem exps_b_dec (ν : Exps e) (i : Fin e) :
    bScalar (ν i - 1) * ν.b = bScalar (ν i) * (ν.dec i).b := by
  classical
  rw [Exps.b_def, Exps.b_def,
    ← Finset.mul_prod_erase Finset.univ (fun j => bScalar (ν j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => bScalar (ν.dec i j)) (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i, bScalar (ν j) =
      ∏ j ∈ Finset.univ.erase i, bScalar (ν.dec i j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Exps.dec_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [h, Exps.dec_apply, ite_eq_left rfl]
  ac_rfl

private theorem exps_dec_eq (ν : Fin e →₀ ℕ) (i : Fin e) :
    let δ : Fin e →₀ ℕ := Exps.dec ν i
    δ = ν - Finsupp.single i 1 := by
  ext j
  have h := Exps.dec_apply ν i j
  have hr : (ν - Finsupp.single i 1 : Fin e →₀ ℕ) j =
      if j = i then ν j - 1 else ν j := by
    rw [Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
    · simp only [hji, Ne.symm hji, ite_false, Nat.sub_zero]
  have hl : (if j = i then ν i - 1 else ν j) =
      (if j = i then ν j - 1 else ν j) := by
    split
    · next hji => rw [hji]
    · rfl
  exact h.trans (hl.trans hr.symm)

section

private theorem initMap_eq_block (a : ℕ) :
    initMap U a = fractionalMap
      (blockPresentationMap U (Fin.castSucc : Fin (a+1) → Fin (a+2))) := by
  let g := (exists_initMap U a).choose
  let g' := blockPresentationMap U (Fin.castSucc : Fin (a+1) → Fin (a+2))
  have he : g.toRingHom = g'.toRingHom :=
    (exists_initMap U a).choose_spec.trans (blockPresentationMap_toRingHom U _).symm
  have hg (f f' : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
      (U.blocks (a+1)).toAmbient (U.blocks (a+1)).J)
      (h : f.toRingHom = f'.toRingHom) : f = f' := by
    cases f with
    | mk f pf hf =>
      cases f' with
      | mk f' pf' hf' =>
        congr 1
        apply TauCeti.PreLambdaHom.ext
        exact RingHom.congr_fun h
  exact congrArg fractionalMap (hg g g' he)

private local instance scalarAlgebraBV (a : ℕ) : Algebra S (BV U a) := (scalarB U a).toAlgebra

private local instance scalarAlgebraEnvelope (a : ℕ) : Algebra S (U.blocks a).habiroEnvelope :=
  ((algebraMap Habiro (U.blocks a).habiroEnvelope).comp (algebraMap S Habiro)).toAlgebra

private def completedCoefficientMap (a : ℕ) : BV U a →ₐ[S] (U.blocks a).habiroEnvelope :=
  { (U.blocks a).toHabiroEnvelope with
    commutes' := (U.blocks a).toHabiroEnvelope_algebraMap }

private def initLinear (a : ℕ) : BV U a →ₗ[S] BV U (a+1) where
  toFun := initMap U a
  map_add' := map_add (initMap U a)
  map_smul' r x := by
    change initMap U a (scalarB U a r * x) = scalarB U (a+1) r * initMap U a x
    rw [initMap_eq_block]
    erw [map_mul, block_fractional_scalar]

private theorem fractionalNewton_basis (a : ℕ) :
    ∃ E : ((Fin e →₀ ℕ) →₀ BV U a) ≃ₗ[S] BV U (a+1),
      ∀ ν x, E (Finsupp.single ν x) =
        initMap U a x * newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν := by
  let L : ((Fin e →₀ ℕ) →₀ BV U a) →ₗ[S] BV U (a+1) :=
    Finsupp.lsum S fun ν => (LinearMap.mulRight S
      (newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν)).comp (initLinear U a)
  have hL : Function.Bijective L := by
    have h : ∀ f, L f =
        f.sum (fun ν x => initMap U a x *
          newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν) :=
      fun f => Finsupp.lsum_apply S _ f
    exact (show Function.Bijective (fun f : (Fin e →₀ ℕ) →₀ BV U a => L f) by
      simp only [h]
      exact newton_basis_last U a 0)
  refine ⟨LinearEquiv.ofBijective L hL, fun ν x => ?_⟩
  change L (Finsupp.single ν x) = _
  exact Finsupp.lsum_single S _ ν x

private theorem primePowerMap_cycl_pow (p b s : ℕ) [Fact p.Prime] :
    primePowerMap p b s (cycl (p^b) ^ s) = 0 := by
  rw [primePowerMap_apply, Polynomial.map_pow, cycl, Polynomial.map_cyclotomic]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem primePower_completionEquiv (p b s a : ℕ) [hp : Fact p.Prime]
    (hb : 1 ≤ b) (hs : 1 ≤ s) :
    let T := PrimePowerDivisor p b s
    letI : Algebra S T := (primePowerMap p b s).toAlgebra
    letI : Algebra Habiro T := (primePowerPoint p b s).toAlgebra
    ∃ E : T ⊗[S] BV U a ≃ₗ[T] T ⊗[Habiro] (U.blocks a).habiroEnvelope,
      ∀ t x, E (t ⊗ₜ[S] x) = t ⊗ₜ[Habiro] (completedCoefficientMap U a x) := by
  let T := PrimePowerDivisor p b s
  let : Algebra S T := (primePowerMap p b s).toAlgebra
  let : Algebra Habiro T := (primePowerPoint p b s).toAlgebra
  let : IsScalarTower S Habiro T := IsScalarTower.of_algebraMap_eq
    (fun x => (primePowerPoint_algebraMap p b s x).symm)
  let : IsScalarTower S Habiro (U.blocks a).habiroEnvelope :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hn : 1 < p^b := Nat.one_lt_pow (by omega) hp.out.one_lt
  let c := cycl (p^b) ^ s
  have hc : algebraMap S T c = 0 := primePowerMap_cycl_pow p b s
  have hlift (z : Habiro) : ∃ a u, z = algebraMap S Habiro a + algebraMap S Habiro c * u := by
    have hq := (quotient_bijective (Or.inr ⟨p^b, hn, rfl⟩) hs).surjective
    obtain ⟨y, hy⟩ := hq (Ideal.Quotient.mk _ z)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨u, hu⟩ := hy
    exact ⟨r, u, sub_eq_iff_eq_add'.mp hu⟩
  apply completionEquiv (H := Habiro) c hc (completedCoefficientMap U a) _ hlift
  exact habiroEnvelope_quotient_bijective (U.blocks a) hn (isCyclOrQInt_cycl _) s

/-- Paper: Complete, Lemma I.2.2.2.1, p. 58, and Theorem I.1.4.2.1, p. 39.
At the localized prime-power divisor, the Newton basis of the algebra before completion
gives a finitely supported expansion over the old coefficient module. The canonical maps
on basis vectors are multiplication of the old coefficients by the corresponding Newton
polynomial in the added block. -/
private theorem localizedNewton_basis (p b s a : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    let T := PrimePowerDivisor p b s
    let F := ModuleCat.extendScalars.{0,0,0} (primePowerPoint p b s)
    ∃ E : ((Fin e →₀ ℕ) →₀ F.obj ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌)) ≃ₗ[T]
        F.obj ((U.habiroStarred ⋙ (U₀)).obj ⦋a⦌),
      ∀ ν x, E (Finsupp.single ν x) = F.map (oldNewton U a ν) x := by
  let T := PrimePowerDivisor p b s
  let r := primePowerPoint p b s
  let F := ModuleCat.extendScalars.{0,0,0} r
  let : Algebra S T := (primePowerMap p b s).toAlgebra
  let : Algebra Habiro T := r.toAlgebra
  let M := F.obj ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌)
  let N := F.obj ((U.habiroStarred ⋙ (U₀)).obj ⦋a⦌)
  obtain ⟨E, hE⟩ := fractionalNewton_basis U a
  obtain ⟨Eold, hOld⟩ := primePower_completionEquiv U p b s a hb hs
  obtain ⟨Enew, hNew⟩ := primePower_completionEquiv U p b s (a+1) hb hs
  let Q (ν : Fin e →₀ ℕ) : M →ₗ[T] N := (F.map (oldNewton U a ν)).hom
  apply transportBasis (R := S) (T := T) (M := M) (N := N) E Eold Enew Q
  intro ν t x
  have hinit : (completedCoefficientMap U (a+1)) (initMap U a x) =
      rawOldValue U a (completedCoefficientMap U a x) := by
    change (U.blocks (a+1)).toHabiroEnvelope (initMap U a x) =
      U.includeOldHabiro.app ⦋a⦌ ((U.blocks a).toHabiroEnvelope x)
    rw [initMap_eq_block]
    exact (habiroEnvelopeMap_apply
      (blockPresentationMap U (Fin.castSucc : Fin (a+1) → Fin (a+2))) x).symm.trans
      (U.includeOldHabiro_app a ((U.blocks a).toHabiroEnvelope x)).symm
  have hmul : (completedCoefficientMap U (a+1))
      (initMap U a x * newtonAt U (a+1) (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν) =
        oldNewton U a ν (completedCoefficientMap U a x) := by
    rw [map_mul, hinit]
    rfl
  let z : BV U (a+1) := initMap U a x * newtonAt U (a+1)
    (0 : Fin (a+1)).castSucc (Fin.last (a+1)) ν
  let y : (U.blocks (a+1)).habiroEnvelope := oldNewton U a ν (completedCoefficientMap U a x)
  have h1 : Enew (t ⊗ₜ[S] E (Finsupp.single ν x)) = Enew (t ⊗ₜ[S] z) :=
    congrArg (fun y : BV U (a+1) => Enew (t ⊗ₜ[S] y)) (hE ν x)
  have h2 : Enew (t ⊗ₜ[S] z) = t ⊗ₜ[Habiro] completedCoefficientMap U (a+1) z :=
    hNew t z
  have h3 : t ⊗ₜ[Habiro] completedCoefficientMap U (a+1) z = t ⊗ₜ[Habiro] y :=
    congrArg (fun y : (U.blocks (a+1)).habiroEnvelope => t ⊗ₜ[Habiro] y) hmul
  have h4 : (t ⊗ₜ[Habiro] y) = Q ν (t ⊗ₜ[Habiro] completedCoefficientMap U a x) :=
    (ModuleCat.ExtendScalars.map_tmul r (oldNewton U a ν) t (completedCoefficientMap U a x)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (congrArg (Q ν) (hOld t x).symm))))

end

/-- Paper: Complete Proposition I.1.7.1.4, pp. 49–50, via the divided differences
of Lemma I.2.2.2.1 and equation (I.2.2.2.7), pp. 57–59. After reduction and localization,
the divided differences in the added block identify its coefficient module, with its
coordinate derivatives, with the module of divided power polynomials over the old
coefficients. The identification carries the inclusion of old coefficients to constants. -/
private theorem localizedNewton_model (p b s a : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    let T := PrimePowerDivisor p b s
    let r := primePowerPoint p b s
    let F := ModuleCat.extendScalars.{0,0,0} r
    letI : Algebra Habiro T := r.toAlgebra
    let B := T ⊗[Habiro] (U.blocks a).habiroEnvelope
    ∃ (old : F.obj ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) ≃+ B)
      (coeff : F.obj ((U.habiroStarred ⋙ (U₀)).obj ⦋a⦌) ≃+ PDPoly B e),
      (∀ x, coeff (F.map ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌) x) =
        algebraMap B (PDPoly B e) (old x)) ∧
      (∀ i x, coeff (F.map ((U.habiroStarDerivative i).app ⦋a⦌) x) =
        pdPartial e i (coeff x)) := by
  classical
  let T := PrimePowerDivisor p b s
  let r := primePowerPoint p b s
  let F := ModuleCat.extendScalars.{0,0,0} r
  let : Algebra Habiro T := r.toAlgebra
  let B := T ⊗[Habiro] (U.blocks a).habiroEnvelope
  let M := F.obj ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌)
  let N := F.obj ((U.habiroStarred ⋙ (U₀)).obj ⦋a⦌)
  let old : M ≃+ B := AddEquiv.refl _
  refine ⟨old, ?_⟩
  obtain ⟨E₀, hE₀⟩ := localizedNewton_basis U p b s a hb hs
  let E : ((Fin e →₀ ℕ) →₀ M) ≃ₗ[T] N := E₀
  have hE (ν : Fin e →₀ ℕ) (x : M) :
      E (Finsupp.single ν x) = F.map (oldNewton U a ν) x := hE₀ ν x
  let W (ν : Fin e →₀ ℕ) : Tˣ := (exps_b_unit (e := e) p b s hs ν).unit
  have hW (ν : Fin e →₀ ℕ) : (W ν : T) = primePowerMap p b s (Exps.b ν) :=
    (exps_b_unit (e := e) p b s hs ν).unit_spec
  let E' : ((Fin e →₀ ℕ) →₀ M) ≃ₗ[T] N :=
    (scaleCoefficients (fun ν => (W ν)⁻¹)).trans E
  have hscale (ν : Fin e →₀ ℕ) (x : M) :
      (W ν : T) • E' (Finsupp.single ν x) = E (Finsupp.single ν x) := by
    change (W ν : T) • E (scaleCoefficients (fun ν => (W ν)⁻¹) (Finsupp.single ν x)) = _
    rw [scaleCoefficients_single, map_smul, smul_smul, show (↑(W ν) : T) *
      ↑((W ν)⁻¹) = 1 from (W ν).val_inv, one_smul]
  apply pdModel_of_shift old E'
    (F.map ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌))
    (fun i => F.map ((U.habiroStarDerivative i).app ⦋a⦌))
  · intro x
    have hw0 : (W 0 : T) = 1 := by
      exact (hW 0).trans ((congrArg (primePowerMap p b s)
        (show Exps.b (0 : Exps e) = 1 by simp [Exps.b_def, Exps.zero_apply, bScalar])).trans
          (map_one _))
    have he := hscale 0 x
    rw [hw0, one_smul, hE, oldNewton_zero] at he
    exact he
  · intro i ν x
    let δ : N ⟶ N := F.map ((U.habiroStarDerivative i).app ⦋a⦌)
    change δ (E' (Finsupp.single ν x)) =
      if ν i = 0 then 0 else E' (Finsupp.single (ν - Finsupp.single i 1) x)
    by_cases hz : ν i = 0
    · rw [ite_eq_left hz]
      apply (W ν).isSMulRegular (M := N)
      change (W ν : T) • δ (E' (Finsupp.single ν x)) = (W ν : T) • (0 : N)
      rw [smul_zero, ← map_smul, hscale, hE]
      exact localizedNewton_partial_zero U p b s a i ν hz x
    · rw [ite_eq_right hz, ← exps_dec_eq ν i]
      let j := ν i
      let ν' : Fin e →₀ ℕ := Exps.dec ν i
      let c := primePowerMap p b s (bScalar (j-1))
      let c' := primePowerMap p b s (bScalar j)
      have hc : IsUnit c := primePower_bScalar_unit p b s (j-1) hs
      have hw : c * (W ν : T) = c' * (W ν' : T) := by
        change primePowerMap p b s (bScalar (ν i-1)) * ↑(W ν) =
          primePowerMap p b s (bScalar (ν i)) * ↑(W ν')
        rw [hW, hW, ← map_mul, ← map_mul]
        exact congrArg (primePowerMap p b s) (exps_b_dec ν i)
      apply (hc.mul (W ν).isUnit).isSMulRegular (M := N)
      change (c * (W ν : T)) • δ (E' (Finsupp.single ν x)) =
        (c * (W ν : T)) • E' (Finsupp.single ν' x)
      calc
        (c * (W ν : T)) • δ (E' (Finsupp.single ν x)) =
            c • δ (E (Finsupp.single ν x)) := by
              rw [mul_smul, ← map_smul, hscale]
        _ = c' • E (Finsupp.single ν' x) := by
              rw [hE, hE]
              exact localizedNewton_partial_succ U p b s a i ν (Nat.pos_of_ne_zero hz) x
        _ = (c' * (W ν' : T)) • E' (Finsupp.single ν' x) := by
              rw [mul_smul, hscale]
        _ = (c * (W ν : T)) • E' (Finsupp.single ν' x) := by rw [hw]

private theorem rawAug_primePower (p b s a : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    QuasiIso (((ModuleCat.extendScalars (primePowerPoint p b s)).mapHomologicalComplex upN).map
      (rawHabiroAug U a)) := by
  obtain ⟨old, coeff, hinc, hD⟩ := localizedNewton_model U p b s a hb hs
  exact rawAug_quasi_of_model U _ a old coeff hinc hD

end

/-- Paper: Complete Proposition I.1.7.1.4, p. 49. Let `P = S[T] → R` be a finite polynomial
presentation of a smooth `S`-algebra with its toric structure. For `n = p^b`, `b ≥ 1`, and `s ≥ 1`,
the map `ι : N𝒟_• → Tot N_a M^{•,•}` of (I.1.7.1.2) is a quasi-isomorphism after derived extension of
scalars from `ℋ` to `ℤ_(p)[q]/(Φ_n(q)^s)`, that is, `ι ⊗ᴸ` is an isomorphism in the derived category
of this ring. The coefficients are localized at the same prime `p`, not at another one
(Example I.1.7.1.3). -/
theorem isIso_derivedIota_primePower (p b s : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hs : 1 ≤ s) :
    IsIso (U.derivedIota (primePowerPoint p b s)) := by
  apply primePower_of_columns U p b s hb hs
  intro F a
  exact normalizedAug_quasi_of_raw U (primePowerPoint p b s) a
    (rawAug_primePower U p b s a hb hs)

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
