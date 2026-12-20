module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.Products

/-! Complete, Appendix A.

Complete §§A.7.6.2–A.7.6.3, pp. 594–596 (ADI §7.6, Lemma 7.6.8 to Proposition 7.6.12): geometric
base change for prismatic cohomology (Lemma A.7.6.9, display (A.7.6.11)), the two completed scalar
extensions (Lemma A.7.6.10, display (A.7.6.12)), the pro-étale complex `AΩ_Y` (Definition A.7.6.11,
display (A.7.6.13)), its identification with the value at `q = [ε]` (Lemma A.7.6.12), and the
comparison of multiplication and Frobenius (Proposition A.7.6.14).

Conventions and deviations (whole file).
* `R` is a smooth `ℤ`-algebra, `C` a complete algebraically closed extension of `ℚ_p` with ring of
  integers `𝒪 = valuationRing C`, `ε` a compatible system of `p`-power roots of unity in `𝒪^♭`,
  `A_inf = W(𝒪^♭)`, `μ = [ε] - 1`, `ξ̃ = φ(ξ)`, and `Y = Spf((R ⊗_ℤ 𝒪)^∧_p)`.
* Coefficients are lifted to `Type 1` (`LargeRing`), the universe of the sites of test objects.
* Prismatic cohomology is the derived limit of the structure ring over all bounded test prisms, as
  a functor of `R` and of the base prism. The base change maps are then maps, not only abstract
  isomorphisms. See `prismaticSections` for the comparison with sheaf cohomology.
* The pro-étale site of the generic fibre is replaced by the big site of affinoid perfectoid spaces
  over `C`, and the Zariski site of `Y` by the big Zariski site of affine formal schemes, so that
  `AΩ` is functorial in `Y` by construction. See `proEtaleTopology`, `formalZariskiTopology`.
* `E∞`-algebras are strict commutative `ℐ`-chain algebras, as in Theorem A.7.1.6. -/


public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem mu xi)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open Masullo.ADIV.PrimeComparison (RelativeMark RelativeCech affineComplex)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory

/-- Paper: Complete Lemma A.7.6.10, p. 595, with Lemma A.7.6.3, p. 592, and Theorem A.6.1.7(i), p. 565.
The identification `κ` of `(qΩ_R)^{∧,L}_p` with prismatic cohomology over `(D_p, (d))` is the
comparison of the system `sys` of §A.6. The system is selected by the graph comparison on both sides
(`Selected` for the pullbacks `sys.u`, `PrismSelected` for the pullbacks `sys.v`), and `κ_R` is the
composite of
* `e₀`: the identification of `Φ(R)` with `C_q(X_R)` of Theorem A.7.1.6, natural in `R`;
* `e₁`: the first isomorphism `(𝒦)^{∧,L}_p ≃ qΩ` of (A.6.1.9), a comparison of presheaves
  (`primeRoof`) carrying the pullbacks of `D` to `sys.u`;
* `e₂`: the second isomorphism `qΩ ≃ Δ` of (A.6.1.9), carrying `sys.u` to `sys.v`;
* `l`: an identification of the global sections of `sys.Δ` on the constant family `X_R` with
  `Δ_{R(D_p/d)/D_p}` (`qPrismatic`), carrying the pullbacks `sys.v` along `X_{R'} → X_R` to the maps
  of `qPrismatic`.
The conditions on `sys, e₁, e₂` are the hypotheses of `period_graphs`, which therefore computes the
extension along `q ↦ [ε]` of this very `e₁ ≫ e₂` by the primewise graph complexes, naturally for
inclusions of graph factors and changes of étale coordinates.
Deviation: `sys.Δ` (`DeltaSite`) and `qPrismatic` are two models of prismatic cohomology; `l` is
required to be natural for all maps of smooth `ℤ`-algebras, but it is not further specified. -/
@[expose] def IsSystemComparison (p : Nat.Primes) [Fact p.val.Prime] (Φ : SmoothZ ⥤ IAlgebra)
    (D : Action) (Lp : DPCompletion p) (sys : QSystem p)
    (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p) : Prop :=
  Selected p sys ∧ PrismSelected p sys ∧
  ∃ (e₀ : ∀ R : SmoothZ, DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
        DerivedCategory.Q.obj (Cq (D.M (constMap R.obj) (constMap_smooth R.obj R.property))))
    (e₁ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
      (V : (EtaleSite.thickening f 0).Etale),
      Lp.F.obj (DerivedCategory.Q.obj (sectionsCx (D.M f hf).I V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)))
    (e₂ : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
      (V : (EtaleSite.thickening f 0).Etale),
      DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.B f hf).I).obj (op V)) ≅
        DerivedCategory.Q.obj ((secFunctor Dp[p] (sys.Δ f hf).J).obj (op V)))
    (l : ∀ R : SmoothZ, (largeModD Dp[p]).obj (DerivedCategory.Q.obj
        ((secFunctor Dp[p] (sys.Δ (constMap R.obj) (constMap_smooth R.obj R.property)).J).obj
          (op (topEtale _)))) ≅ (qPrismatic p).obj R),
    (∀ {R R' : SmoothZ} (f : R ⟶ R'),
      DerivedCategory.Q.map (IAlgebra.underlying.map (Φ.map f)) ≫ (e₀ R').hom =
        (e₀ R).hom ≫ DerivedCategory.Q.map (pb D (Spec.map (constHom f.hom)) (constHom_over f.hom)
          (constMap_smooth R'.obj R'.property) (constMap_smooth R.obj R.property))) ∧
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      primeRoof p Lp (D.M f hf) (sys.B f hf) (e₁ f hf)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g) (W : (EtaleSite.thickening g 0).Etale)
      (V : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left)
      (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      Lp.F.map (DerivedCategory.Q.map (D.θ a ha hf hg W V t ht)) ≫ (e₁ f hf V).hom =
        (e₁ g hg W).hom ≫ DerivedCategory.Q.map (sys.u a ha hf hg W V t ht)) ∧
    (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
      {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f)
      (hg : Smooth g) (W : (EtaleSite.thickening g 0).Etale)
      (V : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left)
      (ht : t ≫ W.hom = V.hom ≫ specialMap a ha),
      DerivedCategory.Q.map (sys.u a ha hf hg W V t ht) ≫ (e₂ f hf V).hom =
        (e₂ g hg W).hom ≫ DerivedCategory.Q.map (sys.v a ha hf hg W V t ht)) ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R'),
      (largeModD Dp[p]).map (DerivedCategory.Q.map
          (sys.v (Spec.map (constHom f.hom)) (constHom_over f.hom)
            (constMap_smooth R'.obj R'.property) (constMap_smooth R.obj R.property)
            (topEtale _) (topEtale _) (specialMap _ (constHom_over f.hom))
            ((Category.comp_id _).trans (Category.id_comp _).symm))) ≫ (l R').hom =
        (l R).hom ≫ (qPrismatic p).map f) ∧
    ∀ R : SmoothZ, κ.hom.app R =
      (largeModD Dp[p]).map (Lp.F.map (e₀ R).hom ≫
        (e₁ (constMap R.obj) (constMap_smooth R.obj R.property) (topEtale _)).hom ≫
        (e₂ (constMap R.obj) (constMap_smooth R.obj R.property) (topEtale _)).hom) ≫ (l R).hom

/-- Paper: Complete Theorem A.6.1.7(i), p. 565. The system of `IsSystemComparison` has the properties
asserted in Theorem A.6.1.7(i): it is selected, and both comparisons of (A.6.1.9) are natural for its
pullbacks. -/
theorem IsSystemComparison.natural {p : Nat.Primes} [Fact p.val.Prime] {Φ : SmoothZ ⥤ IAlgebra}
    {D : Action} {Lp : DPCompletion p} {sys : QSystem p}
    {κ : qCompletedLarge p Φ Lp ≅ qPrismatic p} (hκ : IsSystemComparison p Φ D Lp sys κ) :
    Selected p sys ∧ primeNat p D Lp sys ∧ prismSquares p sys := by
  obtain ⟨hs, hv, -, e₁, e₂, -, -, hr, h₁, h₂, -⟩ := hκ
  exact ⟨hs, ⟨e₁, hr, h₁⟩, hv, e₂, h₂⟩

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. Multiplication and
Frobenius in the period comparison (Conjecture 4.3 of Scholze). For the functor `qΩ` of Proposition
A.7.2.4, with its Frobenius over `q ↦ q^p` on `p`-completions (`RealizesFr`) and its changes of
parameter, there are, for each `p` and `Lp`, a selected system `sys` and the identification `κ` of
`(qΩ_R)^{∧,L}_p` with prismatic cohomology over `(D_p, (d))` which it gives, and then for every geometric point `(C, ε)` and model `M` of
`AΩ` the equivalences `t`, `β`, `cmp = t ≪≫ β` of Lemmas A.7.6.10 and A.7.6.12 (`HasTwoPeriodValues`,
`FixedComparison`) such that the comparison `cmp` between the completed extension of `qΩ_R` along
`q ↦ [ε]` and the derived sections of `AΩ_Y` is an equivalence of `E∞`-`A_inf`-algebras, natural in
`R`, which carries the semilinear extension of the Frobenius to the Frobenius of `AΩ_Y`
(`ComparesAlgebras`). This is the single joint statement from which `two_period_values` and
`cyclotomic_value` are projected, with one `Φ, D, c, Φp, e, Fr`. Deviation: `E∞`-algebras are
modelled by strict commutative `ℐ`-chain algebras, as in Theorem A.7.1.6, and equivalences by zigzags
of strict maps. The functor is asserted to exist, as in `scholze_operations`, since
`IsScholzeFunctor` does not determine the multiplication. The identification `κ` is the comparison of
a selected §A.6 system `sys` for `D, p, Lp` with its pullbacks `sys.u`, `sys.v`
(`IsSystemComparison`), in the form to which `period_graphs` applies. Deviation (unpinned): `β` is
not yet the map of [BS, Theorem 17.2]. TODO(later): pin `β`; this needs the comparison of the
prismatic site with the pro-étale site.
Forward proof: the structural inputs are `exists_periodAlgebra` and the descent of `AΩ`
(`RealizesAOmega`); the last sentence of Lemma A.7.6.12 on algebra structures points forward to this
proposition. -/
theorem period_products :
    ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action)
      (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
        DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
          DerivedCategory.Q.obj (chartCx F)),
      IsScholzeFunctor Φ D ∧ (∀ a : ℤ, a ≠ 0 → ParameterPart Φ c a) ∧
      ∀ (p : Nat.Primes) (Lp : DPCompletion p),
        ∃ (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
          (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
            Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ Lp.F)
          (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p)
            (Φp.obj R)),
          RealizesFr Φ c p Lp Φp e Fr ∧
          ∀ [Fact p.val.Prime],
            ∃ (sys : QSystem p) (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p),
            IsSystemComparison p Φ D Lp sys κ ∧
            ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
              [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
              [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
              [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
              (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (M : AOmegaModel ε),
              ∃ (t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
                  ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
                    xiPrismatic p C ε hε ⋙ frobeniusPullback p C)
                (β : xiPrismatic p C ε hε ⋙ frobeniusPullback p C ≅ M.derivedSections)
                (cmp : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
                  ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅ M.derivedSections),
                HasTwoPeriodValues p C ε hε Φ Lp κ t ∧
                ComparesAlgebras p C ε hε Φ Lp Φp e Fr M κ t β cmp := by
  sorry

/-- Paper: Complete Lemma A.7.6.10 (ADI Lemma 7.6.9), p. 595. The two completed scalar extensions,
display (A.7.6.12). There is an algebra-valued functor `Φ = qΩ` as in Theorem A.7.1.6 such that for
every prime `p` and `p`-completion `Lp` there are a selected system `sys` of §A.6 and the
identification `κ` of `(qΩ_R)^{∧,L}_p` with prismatic cohomology over `(D_p, (d))` given by its
comparisons `(𝒦)^{∧,L}_p ≃ qΩ ≃ Δ` (`IsSystemComparison`), and for every complete algebraically closed `C` over `ℚ_p`
with compatible roots of unity `ε`, naturally in `R`, the extension along `f_-` is `Δ_{Y/(A,(ξ))}`
and along `f` is `φ^*Δ_{Y/(A,(ξ))}`, through `κ` (`HasTwoPeriodValues`). The functor is asserted to
exist, rather than taken to be any functor with `IsScholzeFunctor`, since the lemma concerns the
constructed `qΩ` and that predicate does not determine it. Forward proof: a projection of
`period_products`, which is stated jointly with the algebra structures. -/
theorem two_period_values :
    ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action), IsScholzeFunctor Φ D ∧
      ∀ (p : Nat.Primes) [Fact p.val.Prime] (Lp : DPCompletion p),
        ∃ (sys : QSystem p) (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p),
        IsSystemComparison p Φ D Lp sys κ ∧
        ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
          [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
          [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
          [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
          (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε),
          ∃ t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
              ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
                xiPrismatic p C ε hε ⋙ frobeniusPullback p C,
            HasTwoPeriodValues p C ε hε Φ Lp κ t := by
  obtain ⟨Φ, D, c, hΦ, -, h⟩ := period_products
  refine ⟨Φ, D, hΦ, fun p _ Lp ↦ ?_⟩
  obtain ⟨Φp, e, Fr, -, h⟩ := h p Lp
  obtain ⟨sys, κ, hκ, h⟩ := h
  refine ⟨sys, κ, hκ, fun C _ _ _ _ _ _ _ ε hε ↦ ?_⟩
  obtain ⟨M⟩ := nonempty_aOmegaModel (p := p) (C := C) ε
  obtain ⟨t, -, -, ht, -⟩ := h C ε hε M
  exact ⟨t, ht⟩

/-- Paper: Complete Lemma A.7.6.12 (ADI Lemma 7.6.11), p. 595. Identification of the value at the
cyclotomic parameter: for the functor `qΩ` of Lemma A.7.6.10, the second equivalence of (A.7.6.12)
and the equivalence `β` identify the completed extension along `q ↦ [ε]` with the derived sections of
`AΩ_Y`, naturally in `R`, as the fixed map `t ≪≫ β` (`FixedComparison`), with `κ` the comparison of a
selected system of §A.6 (`IsSystemComparison`). The equivalence `β` is not
yet the map of [BS, Theorem 17.2] (see `period_products`), so this records the existence of the
comparison through a Frobenius twist of `κ`. The last sentence of the lemma, on algebra structures, is
Proposition A.7.6.14 (`period_products`). Forward proof: a projection of `period_products`. -/
theorem cyclotomic_value :
    ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action), IsScholzeFunctor Φ D ∧
      ∀ (p : Nat.Primes) [Fact p.val.Prime] (Lp : DPCompletion p),
        ∃ (sys : QSystem p) (κ : qCompletedLarge p Φ Lp ≅ qPrismatic p),
        IsSystemComparison p Φ D Lp sys κ ∧
        ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
          [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
          [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
          [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
          (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (M : AOmegaModel ε),
          ∃ (t : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
              ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅
                xiPrismatic p C ε hε ⋙ frobeniusPullback p C)
            (β : xiPrismatic p C ε hε ⋙ frobeniusPullback p C ≅ M.derivedSections)
            (e : qCompletedLarge p Φ Lp ⋙ largeCompletedExt (periodMapDp p C ε hε)
              ((p.val : ℕ) : Ainf(p.val, C)) (periodXiTilde p C ε hε) ≅ M.derivedSections),
            FixedComparison p C ε hε Φ Lp M κ t β e := by
  obtain ⟨Φ, D, c, hΦ, -, h⟩ := period_products
  refine ⟨Φ, D, hΦ, fun p _ Lp ↦ ?_⟩
  obtain ⟨Φp, e, Fr, -, h⟩ := h p Lp
  obtain ⟨sys, κ, hκ, h⟩ := h
  refine ⟨sys, κ, hκ, fun C _ _ _ _ _ _ _ ε hε M ↦ ?_⟩
  obtain ⟨t, β, cmp, -, X, FX, r, G, FG, b, w, -, -, -, -, -, -, -, hfix, -⟩ := h C ε hε M
  exact ⟨t, β, cmp, hfix⟩

/-! ### Non-vacuity -/

section Witnesses

/-- Paper: Complete Proposition A.7.6.14 (ADI Proposition 7.6.12), p. 596. Joint non-vacuity witness
for this file, at `p = 3`, `C = ℂ_3`, with the hypotheses on `(C, ε)` and with the zero-dimensional
frame `ℤ` of Example A.7.6.13, pp. 595–596, in place of a coordinate ring. It asserts jointly: the
frame `R₀ = ℤ` is torus framed; the test prisms over `(D_p, (d))`, `(A_inf, (ξ̃))` and `(A_inf, (ξ))`
have nonzero rings; the identity of the geometric point `𝒪` is an étale affinoid cover, a finite étale
cover, a pro-finite-étale cover and a formal localization at `1`, with a map from the chart of the
point `Spf ℤ`; and the joint data of `period_products` exist for it: a `p`-completion `L`, a model
`M` of `AΩ`, the Scholze functor `Φ` with its Frobenius realization, a selected system `sys` of §A.6
with its comparison `κ` (`IsSystemComparison`), and the comparison `t, β, cmp` of `HasTwoPeriodValues` and `ComparesAlgebras`. Only the statement is recorded here.
-/
theorem geometricWitness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    letI : Fact p3.val.Prime := ⟨p3.property⟩
    let Z : SmoothZ := ⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ),
      show Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ) from inferInstance⟩
    ∃ (_ : Fact ¬IsUnit ((p3.val : ℕ) : valuationRing ℂ_[3]))
      (_ : IsAdicComplete (Ideal.span {((p3.val : ℕ) : valuationRing ℂ_[3])}) (valuationRing ℂ_[3]))
      (ε : tilt(p3.val, ℂ_[3])) (hε : IsRootSystem p3.val ℂ_[3] ε),
      letI := deltaRingAinf p3 ℂ_[3]
      letI := deltaRingDp p3
      let R₀ : SmoothZ := ⟨CommRingCat.of (MvPolynomial (Fin 0) ℤ),
        show Algebra.Smooth ℤ (MvPolynomial (Fin 0) ℤ) from inferInstance⟩
      IsTorusFramed R₀ ∧
      (∃ X : TestPrism p3 (qDeRhamGen p3) Z.obj, Nontrivial X.ring) ∧
      (∃ X : TestPrism p3 (periodXiTilde p3 ℂ_[3] ε hε) Z.obj, Nontrivial X.ring) ∧
      (∃ X : TestPrism p3 (xi p3.val ℂ_[3] ε hε) Z.obj, Nontrivial X.ring) ∧
      (∃ T : PerfectoidTest p3 ℂ_[3],
        let A := (perfectoidRing p3 ℂ_[3]).obj T
        let f := RingHom.id A
        Nonempty (chart p3 ℂ_[3] Z ⟶ A) ∧ IsEtaleAffinoid p3 f ∧
        JointlySurjective p3 (fun _ : Fin 1 ↦ f) ∧ IsFiniteEtaleCover p3 f ∧
        IsProFiniteEtaleCover (𝟙 T) ∧ IsFormalLocalization p3 f 1) ∧
      ∃ (L : DPCompletion p3) (M : AOmegaModel ε) (Φ : SmoothZ ⥤ IAlgebra) (D : Action)
        (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
          DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
            DerivedCategory.Q.obj (chartCx F))
        (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p3])) (e : _) (Fr : _)
        (sys : QSystem p3) (κ : _) (t : _) (β : _) (cmp : _),
        IsScholzeFunctor Φ D ∧ RealizesFr Φ c p3 L Φp e Fr ∧
        IsSystemComparison p3 Φ D L sys κ ∧
        HasTwoPeriodValues p3 ℂ_[3] ε hε Φ L κ t ∧
        ComparesAlgebras p3 ℂ_[3] ε hε Φ L Φp e Fr M κ t β cmp := by
  sorry

end Witnesses

end Masullo.ADI.Scholze
