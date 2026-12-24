module

public import Masullo.PartIV.Chapter2.ModuliSpecialization
public import Masullo.PartIV.Chapter2.AdicFamilySpecialization
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.WittVector.Isocrystal
import Masullo.PartIV.Chapter2.LocalSpaces_Imports

/-! Complete §IV.2.8 (sht:sec:spaces), pp. 435–438. Both maps land in
the same spaces of local shtukas. This hub records descent, the locally
spatial presentation and joint witnesses for the interfaces. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Opposite

variable {p n : ℕ} [Fact p.Prime]

section Descent

variable {J : GrothendieckTopology (LegTest p)} {S : Sheaf J (Type 1)}
variable {C Z : LegTest p} {T : LegCharts C}

/-- Paper: Complete IV.2.8.2, p. 436. The value prescribed on a cover is
independent of local frames. On each common refinement the comparison
is witnessed by a chart mapping to both representatives. This applies
to both specialization maps, including nonconstant T. -/
theorem LegMapOver.descend (sp : LegMapOver T S) (V : Sieve Z) (hV : V ∈ J Z)
    (c : Z ⟶ C) (x : ∀ ⦃W⦄ (f : W ⟶ Z), V f → T.obj W)
    (base : ∀ ⦃W⦄ (f : W ⟶ Z) (h : V f), T.base (x f h) = f ≫ c)
    (matchOn : ∀ ⦃W₁ W₂ X⦄ (a : LegMap X W₁) (b : LegMap X W₂)
      ⦃f : W₁ ⟶ Z⦄ ⦃g : W₂ ⟶ Z⦄ (hf : V f) (hg : V g), a.arrow ≫ f = b.arrow ≫ g →
      ∃ y : T.obj X, T.relates a y (x f hf) ∧ T.relates b y (x g hg)) :
    ∃! z : S.obj.obj (op Z), ∀ ⦃W⦄ (f : W ⟶ Z) (h : V f),
      T.base (x f h) = f ≫ c ∧ S.obj.map f.op z = sp.app (x f h) := by
  let y : Presieve.FamilyOfElements S.obj V.arrows := fun _ f hf => sp.app (x f hf)
  have hy : y.Compatible := by
    intro W₁ W₂ X a b f g hf hg e
    obtain ⟨w, hw, hw'⟩ := matchOn a b hf hg e
    exact (sp.natural a w _ hw).trans (sp.natural b w _ hw').symm
  obtain ⟨z, hz, huniq⟩ := (isSheaf_iff_isSheaf_of_type J S.obj).mp S.property V hV y hy
  exact ⟨z, fun _ f h => ⟨base f h, hz f h⟩, fun w hw => huniq w (fun _ f h => (hw f h).2)⟩

end Descent

section Spatial

variable {X Z : LegTest p} {J : GrothendieckTopology (LegTest p)}

/-- Paper: Complete IV.2.8.1, p. 435. A condition on maps to an affinoid
cuts out an open if membership means that every geometric point belongs
to a union of rational domains |aᵢ| ≤ |d| ≠ 0. Denominators and numerators
are integral after clearing a power of p. -/
@[expose] def LegOpen (P : ∀ ⦃W : LegTest p⦄, (W ⟶ Z) → Prop) : Prop :=
  ∃ U : Set (Z.O × Finset Z.O),
    (∀ q ∈ U, ∃ m : ℕ, (p : Z.O) ^ m ∈ Ideal.span (insert q.1 (q.2 : Set Z.O))) ∧
    ∀ (W : LegTest p) (f : W ⟶ Z), P f ↔
      ∀ (V : LegTest p) (_ : V.Geometric) (g : V ⟶ W), ∃ q ∈ U,
        let h : LegMap V Z := g ≫ f
        h.plus q.1 ≠ 0 ∧ ∀ a ∈ q.2, h.plus q.1 ∣ h.plus a

/-- Paper: Complete IV.2.8.1, p. 435. An open immersion of affinoid tests,
characterized by the represented open subfunctor. -/
@[expose] def LegOpenImmersion (f : X ⟶ Z) : Prop :=
  Mono f ∧ LegOpen (Z := Z) (fun W g => ∃ h : W ⟶ X, h ≫ f = g)

/-- Paper: Complete IV.2.8.1, p. 435. A finite étale map on generic
fibres with the integral closure as plus ring. -/
@[expose] def LegFiniteEtale (f : LegMap X Z) : Prop :=
  let R := Localization.Away (p : Z.O)
  let B := Localization.Away (p : X.O)
  ∃ g : R →+* B, g.comp (algebraMap Z.O R) = (algebraMap X.O B).comp f.plus ∧
    letI := g.toAlgebra
    letI := ((algebraMap X.O B).comp f.plus).toAlgebra
    g.Finite ∧ Algebra.Etale R B ∧
      ∀ x : B, IsIntegral Z.O x ↔ x ∈ Set.range (algebraMap X.O B)

/-- Paper: Complete IV.2.8.1, p. 435. Étale charts locally factor into
open immersions and a finite étale map. -/
@[expose] def LegEtale (f : X ⟶ Z) : Prop :=
  ∀ (W : LegTest p) (_ : W.Geometric) (w : W ⟶ X),
    ∃ (A B C : LegTest p) (i : A ⟶ X) (j : A ⟶ B) (g : B ⟶ C) (k : C ⟶ Z),
      LegOpenImmersion i ∧ LegOpenImmersion j ∧ LegFiniteEtale g ∧ LegOpenImmersion k ∧
      i ≫ f = j ≫ g ≫ k ∧ ∃ t : W ⟶ A, t ≫ i = w

/-- Paper: Complete IV.2.8.1, p. 435. Affinoid pro-étale maps as
cofiltered limits of affinoid étale maps over the target. -/
@[expose] def LegProEtale (f : X ⟶ Z) : Prop :=
  ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I)
    (F : I ⥤ Over Z) (c : Limits.Cone F),
    (∀ i, LegEtale (F.obj i).hom) ∧ Nonempty (Limits.IsLimit c) ∧
      Nonempty (Over.mk f ≅ c.pt)

/-- Paper: Complete IV.2.8.1, p. 435. A quasi-compact open quotient
chart. The kernel pair has a finite open affinoid cover pro-étale over
both factors, giving quasi-separatedness. -/
structure SpatialLegPatch (S : Sheaf J (Type 1)) where
  X : LegTest p
  x : S.obj.obj (op X)
  image {Z : LegTest p} : S.obj.obj (op Z) → Prop
  isOpen {Z : LegTest p} (z : S.obj.obj (op Z)) :
    LegOpen (Z := Z) (fun _ f => image (S.obj.map f.op z))
  quotient {Z : LegTest p} (z : S.obj.obj (op Z)) : image z ↔
    ∃ V : Sieve Z, V ∈ J Z ∧ ∀ ⦃W⦄ (f : W ⟶ Z), V f →
      ∃ g : W ⟶ X, S.obj.map f.op z = S.obj.map g.op x
  m : ℕ
  R : Fin m → LegTest p
  a (i) : R i ⟶ X
  b (i) : R i ⟶ X
  fst (i) : LegProEtale (a i)
  snd (i) : LegProEtale (b i)
  pair (i) : S.obj.map (a i).op x = S.obj.map (b i).op x
  mono (i) {W} (s t : W ⟶ R i) : s ≫ a i = t ≫ a i → s ≫ b i = t ≫ b i → s = t
  opens (i) {W} (s t : W ⟶ X) (h : S.obj.map s.op x = S.obj.map t.op x) :
    LegOpen (Z := W) (fun U f => ∃ g : U ⟶ R i, g ≫ a i = f ≫ s ∧ g ≫ b i = f ≫ t)
  cover {W} (s t : W ⟶ X) (h : S.obj.map s.op x = S.obj.map t.op x) :
    ∃ V : Sieve W, V ∈ J W ∧ ∀ ⦃U⦄ (f : U ⟶ W), V f →
      ∃ (i : Fin m) (g : U ⟶ R i), g ≫ a i = f ≫ s ∧ g ≫ b i = f ≫ t

/-- Paper: Complete IV.2.8.1, p. 435. A basis of quasi-compact open
diamond charts, tested at geometric points. -/
@[expose] def LocallySpatialLegDiamond (S : Sheaf J (Type 1)) : Prop :=
  ∀ U : ∀ ⦃Z⦄, S.obj.obj (op Z) → Prop,
    (∀ Z (z : S.obj.obj (op Z)), LegOpen (Z := Z) (fun _ f => U (S.obj.map f.op z))) →
    ∀ (W : LegTest p) (_ : W.Geometric) (w : S.obj.obj (op W)), U w →
      ∃ T : SpatialLegPatch S, T.image w ∧ ∀ Z (z : S.obj.obj (op Z)), T.image z → U z

/-- Paper: Complete IV.2.9.1, p. 438. The basic case of the Newton condition.
In a suitable basis a positive iterate of bφ acts on every basis vector
by the same power of p, so all slopes are equal.
Deviation: this singles out the constant Newton vector for the nonemptiness test. -/
@[expose] def ShtukaDatum.IsBasic (D : ShtukaDatum p n) : Prop :=
  let Q := FractionRing (WittVector p (AlgebraicClosure (ZMod p)))
  let σ := WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p))
  let F := fun x : Fin n → Q => (GeneralLinearGroup.toLin D.b).toLinearEquiv (σ ∘ x)
  ∃ (m : ℕ) (_ : 0 < m) (a : ℤ) (e : Module.Basis (Fin n) Q (Fin n → Q)),
    ∀ i, F^[m] (e i) = (p : Q) ^ a • e i

end Spatial

section Frames

open Matrix.GeneralLinearGroup (map)

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {P : DeRhamPeriods p} {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
variable {r : ℕ} {X : Shtuka.{0,0,0,0} G (𝓞 F) r} {a : AdicExtensionAt X v w U.hw}
variable {B : FrobeniusSpecialization J a} {L : CyclicFactors J}

local notation "rankL" => r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)
local notation "ιₐ" => algebraMap (DeRhamPeriods.A P) (Localization.Away (DeRhamPeriods.ξ P))
local notation "φιₐ" => RingHom.comp ιₐ (RingEquiv.toRingHom (DeRhamPeriods.φp P))
local notation "sumN" => Fin (v.asIdeal.inertiaDeg ℤ) →
  PullbackModule (PeriodEvaluation.i J 1)
    (PullbackModule (localFamilyDiscMap F H w (𝓞 F)) (Shtuka.carrier X))

/-- Paper: Complete IV.2.8.1, p. 435. In a basis of the Tate module,
the meromorphic identification is a framing of the replaced lattice
exactly when the inverse image of the completed target lattice is Ξ.
No bound has yet been imposed.
Deviation: Uses the accepted stand-in `FarguesPair` (`Masullo.PartIV.Shtukas.FarguesPair`, Ruling C) axiomatizing the Fargues–Fontaine curve pair `(B_dR^+, B_dR)` and period ring data rather than constructing the Fargues–Fontaine curve natively. -/
@[expose] def FramesPair (C : PeriodPoint P) (Y : LegCurve p) (D : ShtukaDatum p n)
    (T : FarguesPair P (Fin n → ℤ_[p])) (β : GL (Fin n) (Y.M C.test)) : Prop :=
  map (Y.coeff C.test) D.b * map (Y.φ C.test).toRingHom β = β ∧
  ∀ x : PullbackModule P.zp (Fin n → ℤ_[p]), x ∈ T.Ξ ↔
    ∀ i, (GeneralLinearGroup.toLin (map (Y.expand C.test) β)).toLinearEquiv
      (fun j => C.field (PullbackModule.piEquiv P.zp n x j)) i ∈
        Set.range (algebraMap C.test.R C.test.K)

/-- Paper: Complete IV.2.8.1, p. 435. Comparison of the two framings for
one cyclic BKF module (Scholze–Weinstein, Proposition 23.3.1). The source
coordinates restrict to a horizontal basis over the fixed integral germ
at the characteristic-p end. In these Tate coordinates the completed
module at ξ gives the standard lattice.
The image of its integral Frobenius pullback gives Ξ. Thus a simple pole
enlarges the lattice. A far-end frame exists for some b, and its transition
to the Tate frame determines β before imposing the bound. -/
structure CyclicComparison (C : PeriodPoint P) (Y : LegCurve p)
    (ES : LegEndSystem Y) (M : CyclicBKF L B)
    extends CyclicEnd C Y where
  pair : FarguesPair P (Fin (rankL) → ℤ_[p])
  nearA : Localization.Away P.ξ →+* (ES.comp C.test).integral
  nearA_witt (x : P.A) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    nearA (algebraMap _ _ x) = (ES.comp C.test).near (algebraMap _ _
      (WittVector.map (PreTilt.map p C.integers.toRingHom) (P.witt x)))
  nearA_eq : (ES.comp C.test).nearMap.comp nearA = (ES.comp C.test).toS.comp sections
  T : letI := M.action
      PullbackModule nearA (PullbackModule ιₐ (sumN)) ≃ₗ[(ES.comp C.test).integral]
        (Fin (rankL) → (ES.comp C.test).integral)
  T_horizontal : letI := M.action
                 ∀ x : sumN,
                   T (PullbackModule.tmul nearA 1
                     (M.ordinary.linear (PullbackModule.tmul φιₐ 1 x))) =
                   fun i => (ES.comp C.test).σ (T (PullbackModule.tmul nearA 1
                     (PullbackModule.tmul ιₐ 1 x)) i)
  source : letI := M.action
           PullbackModule sections (PullbackModule ιₐ (sumN)) ≃ₗ[Y.M C.test]
             (Fin (rankL) → Y.M C.test)
  south : letI := M.action
          ∀ (x : sumN) i, let y := PullbackModule.tmul ιₐ 1 x
            (ES.comp C.test).toS (source (PullbackModule.tmul sections 1 y) i) =
              (ES.comp C.test).nearMap (T (PullbackModule.tmul nearA 1 y) i)
  horizontal : letI := M.action
               ∀ x : sumN,
                 source (PullbackModule.tmul sections 1
                   (M.ordinary.linear (PullbackModule.tmul φιₐ 1 x))) =
                 Y.φ C.test ∘ source (PullbackModule.tmul sections 1 (PullbackModule.tmul ιₐ 1 x))
  lattices : letI := M.action
             let completed := fun y : PullbackModule ιₐ (sumN) =>
               (PullbackModule.piEquiv P.zp (rankL)).symm
                 (C.field.symm ∘ Y.expand C.test ∘ source (PullbackModule.tmul sections 1 y))
             Submodule.span P.B (Set.range fun x : sumN => completed (PullbackModule.tmul ιₐ 1 x)) =
               Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin (rankL) → ℤ_[p]))) ∧
             pair.Ξ = Submodule.span P.B (Set.range fun x : sumN =>
               completed (M.ordinary.linear (PullbackModule.tmul φιₐ 1 x)))
  exists_frame : letI := M.action
                 ∃ D : ShtukaDatum p (rankL), Nonempty (EndFrame tail D M.ordinary.linear)
  matchFrames : letI := M.action
                ∀ D : ShtukaDatum p (rankL),
                  EndFrame tail D M.ordinary.linear ≃
                    {β : GL (Fin (rankL)) (Y.M C.test) // FramesPair C Y D pair β}
  compare : letI := M.action
            ∀ (D : ShtukaDatum p (rankL)) (ρ : EndFrame tail D M.ordinary.linear) x,
              mer ∘ (GeneralLinearGroup.toLin (matchFrames D ρ).val).toLinearEquiv
                (source (PullbackModule.tmul sections 1 x)) =
                  far ∘ ρ.frame (PullbackModule.tmul tail.ι 1 x)

/-- Paper: Complete IV.2.8.1, p. 435, and IV.2.9.1, p. 438.
The analytic input for the canonical sheafification of the chart quotient.
The relative curve and its two ends must be chosen jointly. Geometric
refinements of v-covers detect equality of orbit classes, geometric sections
of the quotient sheaf admit charts, and that sheaf has spatial patches.
Basic data of rank at least two require geometric bounded modifications.
The comparison of cyclic modules uses the same analytic realization
(Scholze–Weinstein, Theorem 23.1.4 and Propositions 23.3.1 and 24.1.2). -/
private theorem localShtukaAnalyticData (p : ℕ) [Fact p.Prime] :
    ∃ (Y : LegCurve p) (ES : LegEndSystem Y),
      (∀ (W : LegTest p), W.Geometric → ∀ (V : Sieve W), V ∈ Y.v W →
        ∃ (U : LegTest p) (_ : U.Geometric) (f : LegMap U W),
          V f.arrow ∧ Function.Injective f.punct) ∧
      (∀ (n : ℕ) (D : ShtukaDatum p n) (K : TateLevel p n),
        (∀ Z, Z.Geometric → Function.Surjective ((orbitChartUnit Y D K).app (op Z))) ∧
        LocallySpatialLegDiamond (orbitChartSheaf Y D K)) ∧
      (∀ (n : ℕ) (D : ShtukaDatum p n), 2 ≤ n → D.IsBasic →
        D.HasDegree (∑ i, D.μ i) → ∃ W : LegTest p,
          W.Geometric ∧ Nonempty (LocalShtukaChart Y D W)) ∧
      ∀ {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
        {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
        {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
        {P : DeRhamPeriods p} {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
        {r : ℕ} {X : Shtuka.{0,0,0,0} G (𝓞 F) r} {a : AdicExtensionAt X v w U.hw}
        {B : FrobeniusSpecialization J a} {L : CyclicFactors J}
        (C : PeriodPoint P) (M : CyclicBKF L B), Nonempty (CyclicComparison C Y ES M) := by sorry

/-- Paper: Complete IV.2.8.1, p. 435. One relative curve gives locally
spatial diamonds at every level, including infinite level. Its fixed
system of ends serves both the comparison for all cyclic specializations
and `family_framing_vLocal_exists` (Scholze–Weinstein, Theorem 23.1.4
and Proposition 23.3.1).
Deviation: the analytic section interface is included, with a geometric
point for degree-compatible basic data, including lines, as in IV.2.9.1,
p. 438. The balanced tuple of that degree is dominated by μ. -/
theorem localShtukaSpaces (p : ℕ) [Fact p.Prime] :
    ∃ (Y : LegCurve p) (ES : LegEndSystem Y),
      (∀ (n : ℕ) (D : ShtukaDatum p n) (K : TateLevel p n),
        ∃ S : LocalShtukaSpace Y D K, LocallySpatialLegDiamond S.sht ∧
          ((n = 1 ∨ D.IsBasic) → D.HasDegree (∑ i, D.μ i) →
            ∃ W : LegTest p, W.Geometric ∧ Nonempty (S.sht.obj.obj (op W)))) ∧
      ∀ {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
        {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
        {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
        {P : DeRhamPeriods p} {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
        {r : ℕ} {X : Shtuka.{0,0,0,0} G (𝓞 F) r} {a : AdicExtensionAt X v w U.hw}
        {B : FrobeniusSpecialization J a} {L : CyclicFactors J}
        (C : PeriodPoint P) (M : CyclicBKF L B), Nonempty (CyclicComparison C Y ES M) := by
  obtain ⟨Y, ES, hrefine, hspace, hbasic, hcomp⟩ := localShtukaAnalyticData p
  obtain ⟨P, _⟩ := deRhamPeriods_exist p
  obtain ⟨C⟩ := complexPeriodPoint P
  refine ⟨Y, ES, ?_, hcomp⟩
  intro n D K
  obtain ⟨hgeom, hspatial⟩ := hspace n D K
  let hsep := orbitChartUnit_injective Y D K hrefine
  let S := localShtukaSpaceOfOrbitSheaf Y D K hsep hgeom
  refine ⟨S, ?_, ?_⟩
  · change LocallySpatialLegDiamond (localShtukaSpaceOfOrbitSheaf Y D K hsep hgeom).sht
    rw [localShtukaSpaceOfOrbitSheaf_sht]
    exact hspatial
  · intro hD hd
    by_cases hzero : n = 0
    · subst n
      obtain ⟨x⟩ := rankZeroChart_exists Y C.test D
      exact ⟨C.test, C.geometric, ⟨S.point x⟩⟩
    by_cases hone : n = 1
    · subst n
      obtain ⟨x⟩ := rankOneChart_exists Y C.test C.geometric D hd
      exact ⟨C.test, C.geometric, ⟨S.point x⟩⟩
    obtain ⟨W, hW, ⟨x⟩⟩ := hbasic n D (by omega) (hD.resolve_left hone) hd
    exact ⟨W, hW, ⟨S.point x⟩⟩

/-- Paper: Complete IV.2.8.1, p. 435. The two descriptions are available
on the same relative curve for each cyclic specialization at C.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem cyclic_frame_comparison (C : PeriodPoint P) (M : CyclicBKF L B) :
    let Y := (localShtukaSpaces p).choose
    let ES := (localShtukaSpaces p).choose_spec.choose
    Nonempty (CyclicComparison C Y ES M) ∧
      ∀ (D : ShtukaDatum p (rankL)) (K : TateLevel p (rankL)),
        Nonempty (LocalShtukaSpace Y D K) := by
  let h := (localShtukaSpaces p).choose_spec.choose_spec
  refine ⟨h.2 C M, fun D K => ?_⟩
  obtain ⟨S, _, _⟩ := h.1 rankL D K
  exact ⟨S⟩

end Frames

section Witnesses

open Matrix.GeneralLinearGroup (map)
local notation "Q₀[" q "]" => FractionRing (WittVector q (AlgebraicClosure (ZMod q)))

/-- Paper: Complete IV.2.8.1, p. 435. On the line b = p⁻¹ the sign convention
gives degree one. The determinant is nonzero. -/
theorem isocrystal_degree_one (p : ℕ) [Fact p.Prime] :
    ∃ d : ShtukaDatum p 1, d.μ = (fun _ => 1) ∧
      (GeneralLinearGroup.det d.b : Q₀[p]) = (p : Q₀[p])⁻¹ ∧
      d.HasDegree 1 ∧ LegMinuscule d.μ := by
  have hp : (p : Q₀[p]) ≠ 0 := WittVector.FractionRing.p_ne_zero p _
  let u := Units.mk0 (p : Q₀[p]) hp
  let d : ShtukaDatum p 1 := ⟨GeneralLinearGroup.scalar (Fin 1) u⁻¹, fun _ => 1,
    fun _ _ _ => le_rfl⟩
  have hd : (GeneralLinearGroup.det d.b : Q₀[p]) = (p : Q₀[p])⁻¹ := by
    dsimp only [d]
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
    rfl
  refine ⟨d, rfl, hd, ⟨1, ?_⟩, d.dominant, 0, fun _ => Or.inr rfl⟩
  rw [hd, zpow_neg_one, Units.val_one, map_one, mul_one]

section LineWitness
variable {p : ℕ} [Fact p.Prime]
local notation "uₚ" => Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _)

private theorem det_one_dim_injective {R : Type*} [CommRing R] :
    Function.Injective (GeneralLinearGroup.det : GL (Fin 1) R → Rˣ) := by
  intro A B h
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  exact (Matrix.det_fin_one _).symm.trans
    ((congrArg Units.val h).trans (Matrix.det_fin_one _))

private theorem degreeOneDatum :
    ∃ D : ShtukaDatum p 1, D.b = GeneralLinearGroup.scalar _ uₚ⁻¹ ∧
      D.μ = (fun _ => 1) ∧ D.HasDegree 1 ∧ LegMinuscule D.μ := by
  obtain ⟨D, hμ, hdet, hdegree, hmin⟩ := isocrystal_degree_one p
  refine ⟨D, ?_, hμ, hdegree, hmin⟩
  apply det_one_dim_injective
  apply Units.ext
  rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, hdet]
  rfl

private theorem scalar_power_one {R : Type} [CommRing R] (z : Rˣ) :
    legDiagonal (n := 1) z (fun _ => 1) = GeneralLinearGroup.scalar _ z := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin 1 => (z ^ (1 : ℤ)).val) = Matrix.scalar _ z.val
  rw [zpow_one]
  rfl

private theorem pull_parameter_unit {Z W : LegTest p} (f : LegMap W Z) :
    ∃ u : W.Rˣ, f.dR (Z.inc Z.ξ) = u.val * W.inc W.ξ := by
  have h := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at h
  have h' := congrArg (Ideal.map W.inc) h
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h'
  have he : f.dR (Z.inc Z.ξ) = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  rw [← he] at h'
  have h₁ : f.dR (Z.inc Z.ξ) ∈ Ideal.span {W.inc W.ξ} :=
    h'.symm ▸ Ideal.mem_span_singleton_self _
  have h₂ : W.inc W.ξ ∈ Ideal.span {f.dR (Z.inc Z.ξ)} :=
    h' ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h₁
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h₂
  have hm : W.inc W.ξ * (u * v) = W.inc W.ξ * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv : u * v = 1 := W.parameter.left hm
  exact ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _)⟩

-- The pullback of Fontaine's period has exponent one because the pulled
-- back parameter generates the new leg ideal.
private theorem degreeOneChartFromPeriod (Y : LegCurve p) (Z : LegTest p) (hn : n = 1)
    (D : ShtukaDatum p n) (hb : D.b = GeneralLinearGroup.scalar _ uₚ⁻¹) (hμ : D.μ = fun _ => 1)
    (t : (Y.M Z)ˣ) (v : Z.Rˣ) (ht : Y.φ Z t.val = Y.coeff Z (p : Q₀[p]) * t.val)
    (hv : Y.expand Z t.val = algebraMap Z.R Z.K (v.val * Z.inc Z.ξ)) :
    ∃ x : LocalShtukaChart Y D Z, x.β = GeneralLinearGroup.scalar _ t ∧
      map (Y.expand Z) x.β = GeneralLinearGroup.scalar _
        (Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer) := by
  subst n
  refine ⟨⟨GeneralLinearGroup.scalar _ t, ?_, ?_⟩, rfl, ?_⟩
  · rw [hb, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul]
    congr 1
    apply Units.ext
    change Y.coeff Z (uₚ⁻¹).val * Y.φ Z t.val = t.val
    rw [ht, ← mul_assoc]
    have e : (uₚ⁻¹).val * (p : Q₀[p]) = 1 := Units.inv_mul uₚ
    rw [← map_mul, e, map_one, one_mul]
  · intro W hW f
    obtain ⟨u, hu⟩ := pull_parameter_unit f
    refine ⟨D.μ, GeneralLinearGroup.scalar _ (Units.map f.dR.toMonoidHom v * u), 1,
      LegBound.refl D.dominant, ?_⟩
    rw [hμ, scalar_power_one, map_one, mul_one, GeneralLinearGroup.map_scalar,
      GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, ← map_mul]
    congr 1
    apply Units.ext
    change f.punct (Y.expand Z t.val) =
      algebraMap W.R W.K (f.dR v.val * u.val) * W.uniformizer.val
    rw [hv, ← RingHom.comp_apply, f.square, RingHom.comp_apply, map_mul f.dR, hu,
      LegTest.uniformizer, IsUnit.unit_spec, ← map_mul, mul_assoc]
  · dsimp only
    rw [GeneralLinearGroup.map_scalar]
    congr 1
    apply Units.ext
    change Y.expand Z t.val = algebraMap Z.R Z.K v.val * Z.uniformizer.val
    rw [hv, LegTest.uniformizer, IsUnit.unit_spec, map_mul]

private theorem degreeOneChart (Y : LegCurve p) (Z : LegTest p) (geom : Z.Geometric)
    (D : ShtukaDatum p 1) (hb : D.b = GeneralLinearGroup.scalar _ uₚ⁻¹) (hμ : D.μ = fun _ => 1) :
    ∃ (x : LocalShtukaChart Y D Z) (v : Z.Rˣ),
      map (Y.expand Z) x.β = GeneralLinearGroup.scalar _
        (Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer) := by
  obtain ⟨t, v, ht, hv⟩ := Y.fontaineT Z geom
  obtain ⟨x, _, hx⟩ := degreeOneChartFromPeriod Y Z rfl D hb hμ t v ht hv
  exact ⟨x, v, hx⟩

private theorem degreeOneChartN (Y : LegCurve p) (Z : LegTest p) (geom : Z.Geometric)
    (hn : n = 1) (D : ShtukaDatum p n) (hb : D.b = GeneralLinearGroup.scalar _ uₚ⁻¹)
    (hμ : D.μ = fun _ => 1) :
    ∃ (x : LocalShtukaChart Y D Z) (v : Z.Rˣ),
      map (Y.expand Z) x.β = GeneralLinearGroup.scalar _
        (Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer) := by
  subst n
  exact degreeOneChart Y Z geom D hb hμ


private theorem scalar_action_one {R : Type} [CommRing R] (u : Rˣ) (v : Fin 1 → R) (i : Fin 1) :
    (GeneralLinearGroup.toLin (GeneralLinearGroup.scalar _ u)).toLinearEquiv v i = u.val * v i := by
  change Matrix.mulVec (Matrix.scalar (Fin 1) u.val) v i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.scalar_apply, Subsingleton.elim i 0,
    Matrix.diagonal_apply_eq]

private theorem leg_inc_injective (Z : LegTest p) : Function.Injective (algebraMap Z.R Z.K) := by
  exact IsLocalization.injective Z.K (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp Z.parameter))

private theorem period_parameter_nonunit {P : DeRhamPeriods p} (C : PeriodPoint P) :
    ¬ IsUnit (C.test.inc C.test.ξ) := by
  have : Nontrivial P.B := P.res.toRingHom.domain_nontrivial
  have : Nontrivial C.test.R := C.plus.injective.nontrivial
  have := C.test.separated
  exact IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)

private theorem periodPointParameter {P : DeRhamPeriods p} (C : PeriodPoint P) (d : P.A)
    (hd : Ideal.span {d} = Ideal.span {P.ξ}) :
    ∃ u : C.test.Rˣ, C.plus (P.inc d) = u.val * C.test.inc C.test.ξ := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  have hθ : (WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp P.witt.toRingHom = P.θ :=
    RingHom.ext fun a => (P.theta_spec a).symm
  have hP : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {P.witt d} := by
    have h := Ideal.map_comap_of_surjective P.witt.toRingHom P.witt.surjective
      (RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p))
    rw [RingHom.comap_ker, hθ, P.ker_theta, ← hd, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  have hk := WittVector.map_mapEquiv_ker_fontaineTheta (p := p) C.integers
  rw [hP, C.test.kernel, Ideal.map_span, Set.image_singleton] at hk
  have hmap : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
    RingHom.ext (PreTilt.mapEquiv_apply C.integers)
  simp only [RingEquiv.toRingHom_eq_coe] at hmap
  have h : Ideal.span {C.plus (P.inc d)} = Ideal.span {C.test.inc C.test.ξ} := by
    rw [C.witt d]
    simpa only [Ideal.map_span, Set.image_singleton, WittVector.mapEquiv_apply, hmap,
      RingEquiv.toRingHom_eq_coe] using
      congrArg (Ideal.map C.test.inc) hk
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_span_singleton_self (C.plus (P.inc d)))
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.mem_span_singleton_self (C.test.inc C.test.ξ))
  have hm : C.test.inc C.test.ξ * (u * v) = C.test.inc C.test.ξ * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv : u * v = 1 := C.test.parameter.left hm
  exact ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _)⟩

-- Transport the integral line back through the scalar comparison.
private theorem period_line_pair {P : DeRhamPeriods p} (C : PeriodPoint P)
    {Y : LegCurve p} {D : ShtukaDatum p 1} (x : LocalShtukaChart Y D C.test) (v : C.test.Rˣ)
    (hx : map (Y.expand C.test) x.β = GeneralLinearGroup.scalar _
      (Units.map (algebraMap C.test.R C.test.K).toMonoidHom v * C.test.uniformizer)) :
    ∃ (B : FarguesPair P (Fin 1 → ℤ_[p])) (t : FramedFarguesPair C Y D B),
      t.chart = x ∧ t.coords = PullbackModule.piEquiv P.zp 1 ∧ FramesPair C Y D B x.β ∧
      B.Ξ ≠ ⊥ ∧ (∀ m, PullbackModule.tmul P.zp 1 m ∈ B.Ξ) ∧
      ∃ m, m ∈ B.Ξ ∧ m ∉ Submodule.span P.B
        (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p]))) := by
  let V := PullbackModule P.zp (Fin 1 → ℤ_[p])
  let q := algebraMap P.B P.K
  let q' := algebraMap C.test.R C.test.K
  let d := C.plus.symm (v.val * C.test.inc C.test.ξ)
  let u := Units.map C.field.symm.toMonoidHom
    (Units.map q'.toMonoidHom v * C.test.uniformizer)
  have hd : q d = u.val := by
    apply C.field.injective
    have hh := RingHom.congr_fun C.square d
    change C.field (q d) = q' (C.plus d) at hh
    rw [hh, show C.plus d = _ from C.plus.apply_symm_apply _, map_mul]
    change q' v.val * q' (C.test.inc C.test.ξ) =
      C.field (C.field.symm (q' v.val * C.test.uniformizer.val))
    rw [C.field.apply_symm_apply, LegTest.uniformizer, IsUnit.unit_spec]
  have hnu : ¬ IsUnit d := by
    intro hu
    have he := hu.map C.plus.toRingHom
    change IsUnit (C.plus (C.plus.symm _)) at he
    rw [C.plus.apply_symm_apply] at he
    exact period_parameter_nonunit C (isUnit_of_dvd_unit (dvd_mul_left _ _) he)
  have hqi : Function.Injective q := by
    intro a b h
    apply C.plus.injective
    apply leg_inc_injective C.test
    exact (RingHom.congr_fun C.square a).symm.trans
      ((congrArg C.field h).trans (RingHom.congr_fun C.square b))
  let e₀ := (PullbackModule.piEquiv P.zp 1).trans (LinearEquiv.funUnique (Fin 1) P.K P.K)
  let e : V ≃ₗ[P.K] P.K := e₀.trans (LinearEquiv.smulOfUnit u)
  have he (m : V) : e m = u.val * (PullbackModule.piEquiv P.zp 1 m) 0 := rfl
  let y := e.symm 1
  let Λ := Submodule.span P.B ({y} : Set V)
  have hm (m : V) : m ∈ Λ ↔ e m ∈ Set.range q := by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, by
        change q b = e (q b • y)
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]⟩
    · rintro ⟨b, hb⟩
      refine ⟨b, e.injective ?_⟩
      change e (q b • y) = e m
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, hb]
  have hy : y ∈ Λ := Submodule.subset_span (Set.mem_singleton y)
  have hfull : Λ.IsFullLattice P.K := by
    refine { toIsLattice := ⟨Submodule.fg_span_singleton y, fun _ _ h =>
                h.localization P.K (Submonoid.powers (P.inc P.ξ))⟩
             span_eq_top := ?_ }
    apply top_unique
    intro m _
    have hx' : m = e m • y := e.injective (by
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one])
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  have hframe (m : V) : m ∈ Λ ↔
      ∀ i, (GeneralLinearGroup.toLin (map (Y.expand C.test) x.β)).toLinearEquiv
        (fun j => C.field (PullbackModule.piEquiv P.zp 1 m j)) i ∈ Set.range q' := by
    rw [hm]
    have heq (i : Fin 1) :
        (GeneralLinearGroup.toLin (map (Y.expand C.test) x.β)).toLinearEquiv
          (fun j => C.field (PullbackModule.piEquiv P.zp 1 m j)) i = C.field (e m) := by
      rw [hx, scalar_action_one, he, map_mul, Subsingleton.elim i 0]
      have hu : C.field u.val =
          (Units.map q'.toMonoidHom v * C.test.uniformizer).val := C.field.apply_symm_apply _
      rw [hu]
    constructor
    · rintro ⟨b, hb⟩ i
      exact ⟨C.plus b, (RingHom.congr_fun C.square b).symm.trans
        ((congrArg C.field hb).trans (heq i).symm)⟩
    · intro h
      obtain ⟨b, hb⟩ := h 0
      refine ⟨C.plus.symm b, C.field.injective ?_⟩
      exact (RingHom.congr_fun C.square _).trans
        ((congrArg q' (C.plus.apply_symm_apply b)).trans (hb.trans (heq 0)))
  let B : FarguesPair P (Fin 1 → ℤ_[p]) := ⟨inferInstance, inferInstance, Λ, hfull⟩
  let t : FramedFarguesPair C Y D B :=
    { basis := Pi.basisFun ℤ_[p] _
      chart := x
      coords := PullbackModule.piEquiv P.zp 1
      standard := fun i => by
        rw [PullbackModule.piEquiv_tmul]
        ext j
        rw [Pi.basisFun_apply]
        by_cases h : j = i
        · simp only [h, Pi.single_eq_same, map_one, mul_one]
        · simp only [Pi.single_eq_of_ne h, map_zero, mul_zero]
      rho := hframe }
  refine ⟨B, t, rfl, rfl, ⟨x.descent, hframe⟩, ?_, ?_, y, hy, ?_⟩
  · intro h
    have hz : y = 0 := (Submodule.mem_bot P.B).mp (h ▸ hy)
    exact one_ne_zero ((e.apply_symm_apply 1).symm.trans
      ((congrArg e hz).trans (map_zero e)))
  · intro m
    apply (hm _).mpr
    exact ⟨d * P.inc (algebraMap ℤ_[p] P.A (m 0)), by
      simp only [he, PullbackModule.piEquiv_tmul, one_mul, map_mul, hd]
      rfl⟩
  · let H := Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p])))
    have rangeH : H ≤ (LinearMap.range (Algebra.linearMap P.B P.K)).comap
        (e₀.restrictScalars P.B).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact ⟨P.inc (algebraMap ℤ_[p] P.A (m 0)), by
        rw [PullbackModule.toBase_apply]
        change q _ = (PullbackModule.piEquiv P.zp 1 (PullbackModule.tmul P.zp 1 m)) 0
        simp only [PullbackModule.piEquiv_tmul, one_mul]
        rfl⟩
    intro h
    obtain ⟨b, hb⟩ := rangeH h
    have hb' : q b = PullbackModule.piEquiv P.zp 1 y 0 := hb
    have hdb : d * b = 1 := hqi (by
      rw [map_mul, hd, hb', ← he, e.apply_symm_apply, map_one])
    exact hnu (isUnit_of_dvd_unit (Dvd.intro b hdb) isUnit_one)

end LineWitness

section LegIdentities
variable {p : ℕ} [Fact p.Prime]

private theorem leg_open_true (Z : LegTest p) : LegOpen (Z := Z) (fun _ _ => True) := by
  have nontrivial (W : LegTest p) : Nontrivial W.O :=
    (subsingleton_or_nontrivial W.O).resolve_left
      (fun h => (Fact.out : ¬ IsUnit (p : W.O)) (by let := h; exact isUnit_of_subsingleton _))
  refine ⟨{(1, ∅)}, ?_, ?_⟩
  · rintro q (rfl : q = (1, ∅))
    exact ⟨0, by rw [pow_zero]; exact Ideal.subset_span (Set.mem_insert _ _)⟩
  · intro W f
    refine ⟨fun _ V _ g => ⟨(1, ∅), rfl, ?_, ?_⟩, fun _ => trivial⟩
    · let := nontrivial V
      exact (map_one (LegMap.plus (g ≫ f : LegMap V Z))).trans_ne one_ne_zero
    · intro a ha
      exact (Finset.notMem_empty a ha).elim

private theorem leg_identity (Z : LegTest p) :
    LegOpenImmersion (𝟙 Z) ∧ LegFiniteEtale (𝟙 Z) ∧ LegEtale (𝟙 Z) ∧ LegProEtale (𝟙 Z) := by
  have hopen : LegOpenImmersion (𝟙 Z) := by
    refine ⟨inferInstance, ?_⟩
    obtain ⟨U, hU, h⟩ := leg_open_true Z
    refine ⟨U, hU, fun W f => ?_⟩
    exact (Iff.intro (fun _ => trivial) (fun _ => ⟨f, Category.comp_id f⟩)).trans (h W f)
  have hfinite : LegFiniteEtale (𝟙 Z) := by
    let R := Localization.Away (p : Z.O)
    have hclosed : ∀ x : R, IsIntegral Z.O x ↔ x ∈ Set.range (algebraMap Z.O R) := by
      let := Z.closed
      exact fun x => ⟨fun h => IsIntegrallyClosedIn.algebraMap_eq_of_integral h,
        fun h => by obtain ⟨a, rfl⟩ := h; exact isIntegral_algebraMap⟩
    refine ⟨RingHom.id R, rfl, ?_, ?_, hclosed⟩
    · exact RingHom.Finite.id R
    · infer_instance
  have hetale : LegEtale (𝟙 Z) := by
    intro W hW w
    exact ⟨Z, Z, Z, 𝟙 Z, 𝟙 Z, 𝟙 Z, 𝟙 Z, hopen, hopen, hfinite, hopen, rfl, w, Category.comp_id w⟩
  refine ⟨hopen, hfinite, hetale, ?_⟩
  let I := Discrete PUnit
  let : IsCofiltered I :=
    { nonempty := ⟨⟨PUnit.unit⟩⟩
      cone_objs := fun a b => ⟨a, 𝟙 a, eqToHom (Subsingleton.elim a b), trivial⟩
      cone_maps := fun a _ f g => ⟨a, 𝟙 a, congrArg _ (Subsingleton.elim f g)⟩ }
  let X := Over.mk (𝟙 Z)
  refine ⟨I, inferInstance, inferInstance, (Functor.const I).obj X, Limits.constCone I X,
    fun _ => hetale, ⟨Limits.isLimitConstCone I X⟩, ⟨Iso.refl X⟩⟩

private theorem degreeOneBasic (D : ShtukaDatum p 1)
    (hb : D.b = GeneralLinearGroup.scalar _ (Units.mk0
      (p : FractionRing (WittVector p (AlgebraicClosure (ZMod p))))
      (WittVector.FractionRing.p_ne_zero p _))⁻¹) : D.IsBasic := by
  let Q := FractionRing (WittVector p (AlgebraicClosure (ZMod p)))
  let e : Module.Basis (Fin 1) Q (Fin 1 → Q) := Pi.basisFun Q (Fin 1)
  let σ := WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p))
  refine ⟨1, Nat.one_pos, -1, e, fun i => ?_⟩
  rw [Function.iterate_one, hb]
  have h (j : Fin 1) : e i j = 1 := by
    simp only [e, Pi.basisFun_apply, Subsingleton.elim j i, Pi.single_eq_same]
  have h' : (⇑σ ∘ e i) = e i := funext fun j => by
    rw [Function.comp_apply, h, map_one]
  dsimp only [σ] at h'
  rw [h']
  ext j
  rw [scalar_action_one, zpow_neg_one]
  rfl

private theorem periodLegValuation {P : DeRhamPeriods p} (C : PeriodPoint P) :
    Nonempty (LegValuation C.test) := by
  let v := NormedField.valuation (K := ℂ_[p])
  let f := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp C.integers.symm.toRingHom
  have h0 : f (p : C.test.O) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨{ Γ := NNReal, val := v.comap f, bounded := fun x => ?_,
            analytic := ?_, continuous := fun γ hγ => ?_ }⟩
  · exact (complexNormIntegers p).map_le_one _
  · exact fun he => h0 (nnNorm_eq_zero.mp he)
  · have hn : ‖algebraMap 𝓞_ℂ_[p] ℂ_[p] (p : 𝓞_ℂ_[p])‖ < 1 :=
      (complexNormIntegers p).norm_algebraMap_lt_one_iff.mpr (period_prime_nonunit p)
    have hpv : v (f (p : C.test.O)) < 1 := by
      rw [map_natCast, NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      rwa [map_natCast] at hn
    exact exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hγ) hpv

end LegIdentities

/-- Paper: Complete IV.2.8.1, p. 435. A nonzero Tate line with a genuine
simple enlargement, at infinite and full integral level. Both signs and
the non-constant uniformizer are tested on the same untilt.
Deviation: Uses the accepted stand-in `FarguesPair` (`Masullo.PartIV.Shtukas.FarguesPair`, Ruling C) axiomatizing the Fargues–Fontaine curve pair `(B_dR^+, B_dR)` and period ring data rather than constructing the Fargues–Fontaine curve natively; accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem local_space_witness (p : ℕ) [Fact p.Prime] :
    ∃ (P : DeRhamPeriods p) (C : PeriodPoint P) (Y : LegCurve p)
      (D : ShtukaDatum p 1) (K K' : TateLevel p 1)
      (S : LocalShtukaSpace Y D K) (S' : LocalShtukaSpace Y D K')
      (B : FarguesPair P (Fin 1 → ℤ_[p])) (t : FramedFarguesPair C Y D B),
      Y = (localShtukaSpaces p).choose ∧ K.K = ⊤ ∧ K'.K = ⊥ ∧
      D.IsBasic ∧ D.HasDegree 1 ∧ D.μ = (fun _ => 1) ∧
      LegBound D.μ D.μ ∧ LegMinuscule D.μ ∧ LocallySpatialLegDiamond S.sht ∧
      LocallySpatialLegDiamond S'.sht ∧
      (∃ V : SpatialLegPatch S.sht, V.image (S.point t.chart)) ∧
      Nonempty (LegValuation C.test) ∧ P.inc P.ξ ≠ 0 ∧ C.test.uniformizer ≠ 1 ∧
      LegOpen (Z := C.test) (fun _ _ => True) ∧ LegOpenImmersion (𝟙 C.test) ∧
      LegFiniteEtale (𝟙 C.test) ∧ LegEtale (𝟙 C.test) ∧ LegProEtale (𝟙 C.test) ∧
      t.coords = PullbackModule.piEquiv P.zp 1 ∧ FramesPair C Y D B t.chart.β ∧
      B.Ξ ≠ ⊥ ∧ (∀ x, PullbackModule.tmul P.zp 1 x ∈ B.Ξ) ∧
      (∃ x, x ∈ B.Ξ ∧ x ∉ Submodule.span P.B
        (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p])))) ∧
      (∃ h : K'.K ≤ K.K, (forgetTateLevel S' S h).choose.hom.app (op C.test)
        (S'.point t.chart) = S.point t.chart) := by
  obtain ⟨P, hP⟩ := deRhamPeriods_exist p
  obtain ⟨C⟩ := complexPeriodPoint P
  let Y := (localShtukaSpaces p).choose
  have hy := (localShtukaSpaces p).choose_spec.choose_spec.1
  obtain ⟨D, hb, hμ, hdegree, hmin⟩ := degreeOneDatum (p := p)
  obtain ⟨K, hK⟩ := integralLevel_exists p 1
  let K' : TateLevel p 1 := ⟨⊥, Or.inl rfl⟩
  obtain ⟨S, hs, _⟩ := hy 1 D K
  obtain ⟨S', hs', _⟩ := hy 1 D K'
  obtain ⟨x, v, hx⟩ := degreeOneChart Y C.test C.geometric D hb hμ
  obtain ⟨B, t, ht, hcoord, hframe, hB, hcontains, hstrict⟩ := period_line_pair C x v hx
  obtain ⟨hopen, hfinite, hetale, hpro⟩ := leg_identity C.test
  have hforget : K'.K ≤ K.K := bot_le
  have hpatch : ∃ V : SpatialLegPatch S.sht, V.image (S.point t.chart) := by
    obtain ⟨V, hv, _⟩ := hs (fun {_} _ => True) (fun Z _ => leg_open_true Z)
      C.test C.geometric (S.point t.chart) trivial
    exact ⟨V, hv⟩
  have hδ : C.test.uniformizer ≠ 1 := by
    intro hz
    have h := congrArg Units.val hz
    rw [LegTest.uniformizer, IsUnit.unit_spec, Units.val_one, ← map_one (algebraMap C.test.R C.test.K)] at h
    have he := leg_inc_injective C.test h
    exact period_parameter_nonunit C (he.symm ▸ isUnit_one)
  exact ⟨P, C, Y, D, K, K', S, S', B, t, rfl, hK, rfl, degreeOneBasic D hb, hdegree, hμ,
    LegBound.refl D.dominant, hmin, hs, hs', hpatch, periodLegValuation C, hP, hδ,
    leg_open_true C.test, hopen, hfinite, hetale, hpro, hcoord, ht.symm ▸ hframe, hB, hcontains,
    hstrict, hforget, (forgetTateLevel S' S hforget).choose_spec.1 C.test t.chart⟩


section FixedWitness

private theorem fixedLegOfRationalTower {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {G : IntegralModel c} {v : HeightOneSpectrum (𝓞 ℚ)} {P : DeRhamPeriods p}
    (C : PeriodPoint P) (U : DivisionTower G v v p)
    (J : PeriodEvaluation P U) (d : DiscPeriods J) :
    ∃ L : FixedLeg G ⟨v, v, U.hw, 0⟩ C, L.tower.ι 0 ≠ L.tower.ι 1 := by
  let coeff (j : ℕ) := ((d.ε j).comp (toDivisionDisc G v v (𝓞 ℚ) j)).comp
    (algebraMap (𝓞 ℚ) (LocalDisc ℚ ℚ v (𝓞 ℚ)))
  let L : FixedLeg G ⟨v, v, U.hw, 0⟩ C :=
    { tower := U
      J := J
      d := d
      coeff := coeff 0
      onA := fun j => by
        change coeff j = coeff 0
        let e := Rat.ringOfIntegersEquiv.symm
        have h : (coeff j).comp e.toRingHom = (coeff 0).comp e.toRingHom := Subsingleton.elim _ _
        exact RingHom.ext fun x => by
          obtain ⟨a, rfl⟩ := e.surjective x
          exact RingHom.congr_fun h a }
  exact ⟨L, fun h => U.point_one_ne_zero ((RingHom.congr_fun h _).symm.trans U.point_zero)⟩

private theorem fixedFrameId {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
    {i : PunctureIndex F H} {P : DeRhamPeriods p} {C : PeriodPoint P}
    {L : FixedLeg G i C} {Y : LegCurve p} {D : ShtukaDatum p n} {Z : LegTest p}
    (K : TateLevel p n) (z : FixedFrame L Y D Z) : FixedFrame.Relates K (𝟙 Z) z z := by
  let := z.alg
  obtain ⟨e, he⟩ := FixedShtuka.idIso G (R := Z.R) n
  refine ⟨(Category.id_comp _).symm, AlgHom.id _ _, rfl, e.hom.app z.X, 1, ?_, ?_, ?_⟩
  · intro W hW f
    exact ⟨⟨1, K.K.one_mem⟩, (map_one _).trans (map_one _).symm⟩
  · change map (Y.expand Z) z.chart.β * map (algebraMap Z.R Z.K) 1 =
      map ((RingHom.id Z.K).comp (Y.expand Z)) z.chart.β
    rw [map_one, mul_one, RingHom.id_comp]
  · intro m
    dsimp only
    rw [he z.X m]
    constructor
    · rw [map_one]
      rfl
    · rfl

private theorem degreeOnePoint (p : ℕ) [Fact p.Prime] {P : DeRhamPeriods p} (C : PeriodPoint P) :
    ∃ (Y : LegCurve p) (D : ShtukaDatum p 1) (K : TateLevel p 1)
      (S : LocalShtukaSpace Y D K) (_ : S.sht.obj.obj (op C.test)),
      K.K = ⊤ ∧ D.μ = (fun _ => 1) ∧ LegMinuscule D.μ ∧ D.HasDegree 1 := by
  let Y := (localShtukaSpaces p).choose
  have hS := (localShtukaSpaces p).choose_spec.choose_spec.1
  obtain ⟨D, hb, hμ, hdegree, hmin⟩ := degreeOneDatum (p := p)
  obtain ⟨K, hK⟩ := integralLevel_exists p 1
  obtain ⟨S, _, _⟩ := hS 1 D K
  obtain ⟨x, _, _⟩ := degreeOneChart Y C.test C.geometric D hb hμ
  exact ⟨Y, D, K, S, S.point x, hK, hμ, hmin, hdegree⟩

private theorem fixedParameterNonunit {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
    {i : PunctureIndex F H} {P : DeRhamPeriods p} {C : PeriodPoint P}
    {L : FixedLeg G i C} {Y : LegCurve p} {D : ShtukaDatum p n}
    (z : FixedFrame L Y D C.test) :
    letI := z.alg
    ∃ d : C.test.R, algebraMap C.test.R C.test.K d = z.e.delta.val ∧ d ≠ 0 ∧ ¬ IsUnit d := by
  let := z.alg
  obtain ⟨d, hd, _, hspan⟩ := z.e.parameter
  have : Nontrivial P.B := P.res.toRingHom.domain_nontrivial
  have : Nontrivial C.test.R := C.plus.injective.nontrivial
  refine ⟨d, hd, ?_, ?_⟩
  · intro h
    apply C.test.parameter.ne_zero
    rw [h, Ideal.span_singleton_zero, eq_comm, Ideal.span_singleton_eq_bot] at hspan
    exact hspan
  · intro h
    exact period_parameter_nonunit C (Ideal.span_singleton_eq_top.mp
      (hspan.symm.trans (Ideal.span_singleton_eq_top.mpr h)))

private theorem lineMatrixNonunit {R K : Type} [CommRing R] [CommRing K]
    (q : R →+* K) (hq : Function.Injective q) (U V : GL (Fin 1) R) (δ : Kˣ)
    {d : R} (hd : q d = δ.val) (hnu : ¬ IsUnit d) :
    map q U * GeneralLinearGroup.scalar _ δ * map q V ≠ 1 := by
  intro h
  have hmap (W : GL (Fin 1) R) :
      (GeneralLinearGroup.det (map q W)).val = q (GeneralLinearGroup.det W).val := by
    change Matrix.det ((W.val).map q) = q (Matrix.det W.val)
    exact (RingHom.map_det q W.val).symm
  have hh := congrArg (fun x : GL (Fin 1) K => (GeneralLinearGroup.det x).val) h
  simp only [map_one, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one,
    Units.val_mul, Units.val_one, hmap, ← hd] at hh
  rw [← map_mul q, ← map_mul q] at hh
  have h1 := hq (hh.trans (map_one q).symm)
  apply hnu
  apply isUnit_of_dvd_unit _ isUnit_one
  refine ⟨(GeneralLinearGroup.det U).val * (GeneralLinearGroup.det V).val, ?_⟩
  rw [← h1]
  ac_rfl

private theorem fixedLineComparisonNeOne {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
    {i : PunctureIndex F H} {P : DeRhamPeriods p} {C : PeriodPoint P}
    {L : FixedLeg G i C} {Y : LegCurve p} {D : ShtukaDatum p 1}
    (z : FixedFrame L Y D C.test) (hμ : D.μ = fun _ => 1) (hmin : LegMinuscule D.μ)
    (hz : z.SingleLift) : map (Y.expand C.test) z.chart.β ≠ 1 := by
  let := z.alg
  obtain ⟨d, hd, _, hnu⟩ := fixedParameterNonunit z
  obtain ⟨a, U, V, _, hbound, hβ, _, _, _⟩ := hz
  have ha := (hbound.eq_minuscule hmin).trans hμ
  rw [hβ, ha, scalar_power_one]
  exact lineMatrixNonunit _ (leg_inc_injective C.test) U V _ hd hnu

end FixedWitness

/-- Paper: Complete IV.2.8.2, p. 436. The rational cyclotomic test at the
first division point has a nonzero comparison with exponent +1. Its
parameter is neither zero nor a unit before puncturing.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem fixed_space_witness (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (P : DeRhamPeriods p)
      (C : PeriodPoint P) (U : DivisionTower G v v p)
      (L : FixedLeg G ⟨v,v,U.hw,0⟩ C) (Y : LegCurve p)
      (D : ShtukaDatum p 1) (K : TateLevel p 1) (S : LocalShtukaSpace Y D K)
      (z : FixedFrame L Y D C.test),
      letI := z.alg
      K.K = ⊤ ∧ D.μ = (fun _ => 1) ∧ LegMinuscule D.μ ∧ D.HasDegree 1 ∧
      L.tower.ι 0 ≠ L.tower.ι 1 ∧ z.b.arrow = 𝟙 C.test ∧
      z.e.delta ≠ 1 ∧ (∃ d, algebraMap C.test.R C.test.K d = z.e.delta.val ∧
        d ≠ 0 ∧ ¬ IsUnit d) ∧
      z.SingleLift ∧ FixedFrame.Relates K (𝟙 C.test) z z ∧
      (fixedLegSpecialization L S).LocallySurjective ∧
      (fixedLegSpecialization L S).app z = S.point z.chart ∧
      map (Y.expand C.test) z.chart.β ≠ 1 := by
  obtain ⟨g, c, G, v, P, U, J, d, _, _, _, _, _, _⟩ := period_specialization_witness p
  obtain ⟨C⟩ := complexPeriodPoint P
  obtain ⟨L, hL⟩ := fixedLegOfRationalTower C U J d
  obtain ⟨Y, D, K, S, w, hK, hμ, hmin, hdegree⟩ := degreeOnePoint p C
  obtain ⟨z, hz, hlift, _⟩ := specializes_geometric L S hK (𝟙 C.test) C.geometric w
  let := z.alg
  have hd := fixedParameterNonunit z
  have hne : z.e.delta ≠ 1 := by
    obtain ⟨d, hd, _, hn⟩ := hd
    intro h
    rw [h, Units.val_one, ← map_one (algebraMap C.test.R C.test.K)] at hd
    exact hn (leg_inc_injective C.test hd ▸ isUnit_one)
  exact ⟨g, c, G, v, P, C, U, L, Y, D, K, S, z, hK, hμ, hmin, hdegree, hL, hz,
    hne, hd, hlift, fixedFrameId K z, specializes_minuscule L S hK hmin,
    fixedLegSpecialization_apply S z, fixedLineComparisonNeOne z hμ hmin hlift⟩


section SimultaneousWitness

private theorem prescribedRationalLine {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (G : IntegralModel c) (p : ℕ) [Fact p.Prime] :
    ∃ (i : PunctureIndex ℚ ℚ) (z : PrescribedLeg G 1 i),
      residueChar i.v = p ∧ z.p = p ∧ z.datum.μ = fun _ => 1 := by
  obtain ⟨_, _, v, s, _, _, _, _, hv, _, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p (Fact.out : p.Prime)
  obtain ⟨P, _⟩ := deRhamPeriods_exist p
  obtain ⟨C⟩ := complexPeriodPoint P
  obtain ⟨U⟩ := divisionTower_exists G s.liesOver hv
  obtain ⟨J⟩ := periodEvaluation_exists P U
  obtain ⟨b⟩ := ramifiedCompletion_exists J
  obtain ⟨d, _⟩ := periodMap b
  obtain ⟨L, _⟩ := fixedLegOfRationalTower C U J d
  obtain ⟨Y, D, K, S, w, hK, hμ, _, _⟩ := degreeOnePoint p C
  exact ⟨⟨v, v, U.hw, 0⟩, ⟨p, P, C, L, Y, D, K, hK, S, C.test, C.geometric, 𝟙 C.test, w⟩,
    hv, rfl, hμ⟩

private theorem independentLineParameters (M : MatrixParameters (𝓞 ℚ) Bool 1) :
    M.U false ≠ M.U true ∧ M.U true ≠ M.V true := by
  let u : ℚˣ := Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero)
  let A := GeneralLinearGroup.scalar (Fin 1) u
  have hn : A ≠ 1 := by
    intro h
    have he := congrArg (fun Y : GL (Fin 1) ℚ => (GeneralLinearGroup.det Y).val) h
    dsimp only [A] at he
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, map_one] at he
    exact (neg_ne_self.mpr one_ne_zero) he
  obtain ⟨f, hU, hV, hOther⟩ := M.evaluate true A 1
  have hF := (hOther false Bool.false_ne_true).1
  constructor
  · intro h
    rw [h] at hF
    exact hn (hU.symm.trans hF)
  · intro h
    rw [h] at hU
    exact hn (hU.symm.trans hV)

end SimultaneousWitness

/-- Paper: Complete Corollary IV.2.8.2.2, p. 437. Joint witness over
A = 𝓞_ℚ at two different rational primes. Both modifications have
exponent one, with independent parameter matrices even in rank one. -/
theorem simultaneous_space_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (xs : Bool → PunctureIndex ℚ ℚ) (z : ∀ i, PrescribedLeg G 1 (xs i))
      (M : MatrixParameters (𝓞 ℚ) Bool 1)
      (A : (fixedShtukaDiagram G M.R).GLProd 1) (a : Bool → Fin 1 → ℤ),
      Function.Injective xs ∧ (z false).p = 2 ∧ (z true).p = 3 ∧
      a false 0 = 1 ∧ a true 0 = 1 ∧
      M.U false ≠ M.U true ∧ M.U true ≠ M.V true ∧
      (∀ i, A (xs i) = liftedComparison G (xs i) (M.U i) (M.V i) (a i)) ∧
      (∀ y, y ∉ Set.range xs → A y = 1) ∧ ∀ i, (z i).Realized M A i (a i) := by
  obtain ⟨g, c, _⟩ := rationalExample
  obtain ⟨G⟩ := globalRelativeFormalModule (c := c)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x₂, z₂, hv₂, hp₂, hμ₂⟩ := prescribedRationalLine G 2
  obtain ⟨x₃, z₃, hv₃, hp₃, hμ₃⟩ := prescribedRationalLine G 3
  have hx : x₂ ≠ x₃ := fun h =>
    (by decide : (2 : ℕ) ≠ 3) (hv₂.symm.trans ((congrArg (fun x =>
      residueChar (PunctureIndex.v x)) h).trans hv₃))
  let xs : Bool → PunctureIndex ℚ ℚ := fun i => if i then x₃ else x₂
  let z : ∀ i, PrescribedLeg G 1 (xs i)
    | false => z₂
    | true => z₃
  have hinj : Function.Injective xs := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hx h).elim
    · exact (hx h.symm).elim
    · rfl
  obtain ⟨M, A, a, hf, h1, hreal⟩ := simultaneous_specialization xs hinj z
  obtain ⟨hU, hV⟩ := independentLineParameters M
  have ha (i : Bool) : a i 0 = (z i).datum.μ 0 := by
    obtain ⟨w, _, _, hbound, _⟩ := hreal i
    simpa only [Fin.sum_univ_one] using hbound.2.2.2
  exact ⟨g, c, G, xs, z, M, A, a, hinj, hp₂, hp₃,
    (ha false).trans (congrFun hμ₂ 0), (ha true).trans (congrFun hμ₃ 0), hU, hV, hf, h1, hreal⟩

section AdicLines

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 ℚ)} {P : DeRhamPeriods p}
variable {C : PeriodPoint P} {U : DivisionTower G v v p} {J : PeriodEvaluation P U}
variable {L : CyclicFactors J} {Y : LegCurve p} {ES : LegEndSystem Y}

local notation "fᵥ" => v.asIdeal.inertiaDeg ℤ
local notation "dᵥ" => 1 * (v.asIdeal.ramificationIdx ℤ * fᵥ)
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "loc[" a "," z "]" => algebraMap a (Localization.Away z)

private theorem rationalIndices (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.inertiaDeg ℤ = 1 ∧ 1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) = 1 := by
  have h := Rat.algebraMap_int_ringOfIntegers_bijective.surjective
  have hf := Ideal.inertiaDeg_eq_one_of_surjective h v.asIdeal
  exact ⟨hf, by rw [hf, ← Ideal.ramificationIdx_eq_of_surjective h,
    Ideal.ramificationIdx_eq_one v.asIdeal (𝓞 ℚ), mul_one, mul_one]⟩

private theorem rationalCoefficients (L : CyclicFactors J) :
    letI := L.zpOL
    Function.Bijective (algebraMap ℤ_[p] Oᵥ) := by
  let := L.zpOL
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  have hv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pp = v := by
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_eq.mpr
    apply Subtype.ext
    rw [Rat.HeightOneSpectrum.coe_primesEquiv, ← Rat.HeightOneSpectrum.absNorm_asIdeal,
      absNorm_eq_residueChar_pow_inertiaDeg, U.below, (rationalIndices v).1, pow_one]
  have he : Nonempty (ℤ_[p] ≃+* Oᵥ) := by
    rw [← hv]
    exact ⟨(PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) pp).toRingEquiv⟩
  obtain ⟨e⟩ := he
  have hnu : ¬ IsUnit (p : Oᵥ) := fun hu => period_prime_nonunit p (by
    simpa only [map_natCast] using (hu.map (canonicalLocalGround g U.hw).intMap).map U.emb)
  let : IsHausdorff (Ideal.span {(p : Oᵥ)}) Oᵥ :=
    IsHausdorff.of_isDomain _ (Ideal.span_singleton_ne_top hnu)
  rw [PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] Oᵥ) e.toRingHom]
  exact e.bijective

-- Over ℚ the completed coefficient ring is ℤ_p. The one-factor splitting
-- therefore identifies both versions of ramified Witt vectors with the base.
private theorem splitLine {A O B : Type} [CommRing A] [CommRing O] [CommRing B]
    [Algebra ℤ_[p] A] [Algebra ℤ_[p] O] (h : Function.Bijective (algebraMap ℤ_[p] O))
    {f : ℕ} (hf : f = 1) (i : Fin f) (b : A →+* B) (s : A ⊗[ℤ_[p]] O ≃+* (Fin f → B))
    (hs : ∀ x, s (x ⊗ₜ[ℤ_[p]] (1 : O)) i = b x) : Function.Bijective b := by
  subst f
  have he : Function.Bijective (fun y : Fin 1 → B => y i) :=
    ⟨fun _ _ e => funext fun j => by rw [Subsingleton.elim j i]; exact e,
      fun y => ⟨fun _ => y, rfl⟩⟩
  have hb := he.comp (s.bijective.comp
    (Algebra.TensorProduct.includeLeft_bijective (S := ℤ_[p]) (A := A) h))
  exact (funext hs : (fun x => s (x ⊗ₜ[ℤ_[p]] (1 : O)) i) = b) ▸
    (hb : Function.Bijective (fun x => s (x ⊗ₜ[ℤ_[p]] (1 : O)) i))

private theorem weakProper {b : LegMap C.test C.test} (B : RelativeWitt L b) :
    B.weakIdeal ≠ ⊤ := by
  intro h
  have hz : B.modπ (B.ol (canonicalLocalUniformizer v)) = 0 := by
    rw [← RingHom.mem_ker, B.kernel]
    exact Ideal.mem_span_singleton_self _
  have he := congrArg (Ideal.map B.modπ) h
  rw [RelativeWitt.weakIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    hz, B.coeff, WittVector.teichmuller_coeff_zero, Ideal.span_insert_zero, Ideal.map_top] at he
  have hu := WittVector.isUnit_iff_isUnit_coeff_zero.mpr (Ideal.span_singleton_eq_top.mp he)
  exact period_parameter_nonunit C (hu.map C.test.inc)

private theorem sourceProper {b : LegMap C.test C.test} {B : RelativeWitt L b}
    {R : Type} [CommRing R] [Algebra (𝓞 ℚ) R] (u : FamilySubstitution B R) :
    familyAdicIdeal U R ≠ ⊤ := by
  intro h
  obtain ⟨k, hk⟩ := u.continuous 1
  rw [h, Ideal.top_pow, pow_one, ← Ideal.map_le_iff_le_comap, Ideal.map_top] at hk
  exact weakProper B (top_unique hk)

section Coordinates

variable {A B R S N : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [AddCommGroup N] [Module B N]

private theorem lineCoordinate (f : R →+* B) :
    ∃ e : PullbackModule f (Fin 1 → R) ≃ₗ[B] B,
      e (PullbackModule.tmul f 1 (fun _ => 1)) = 1 := by
  refine ⟨(PullbackModule.piEquiv f 1).trans (LinearEquiv.piUnique B fun _ => B), ?_⟩
  rw [LinearEquiv.trans_apply, PullbackModule.piEquiv_tmul, map_one, one_mul]
  rfl

private theorem cyclicCoordinate {f : ℕ} (hf : f = 1) (i : Fin f)
    [Module A (Fin f → N)] (b : A →+* B) (hb : Function.Bijective b)
    (hs : ∀ a (x : Fin f → N), (a • x) i = b a • x i)
    (e : N ≃ₗ[B] B) {x : N} (hx : e x = 1) :
    ∃ E : (Fin f → N) ≃ₗ[A] A, E (Pi.single i x) = 1 := by
  let u := RingEquiv.ofBijective b hb
  have he : Function.Bijective (fun y : Fin f → N => y i) := by
    subst f
    exact ⟨fun _ _ h => funext fun j => by rw [Subsingleton.elim j i]; exact h,
      fun y => ⟨fun _ => y, rfl⟩⟩
  let l : (Fin f → N) →ₗ[A] A :=
    { toFun := fun y => u.symm (e (y i))
      map_add' := fun y z => by rw [Pi.add_apply, map_add, map_add]
      map_smul' := fun a y => by
        rw [hs, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
          show u.symm (b a) = a from u.symm_apply_apply a] }
  refine ⟨LinearEquiv.ofBijective l (u.symm.bijective.comp (e.bijective.comp he)), ?_⟩
  have hi : (Pi.single i x : Fin f → N) i = x := by rw [Pi.single_eq_same]
  exact (congrArg u.symm ((congrArg e hi).trans hx)).trans (map_one _)

-- At the wrap, the two formulas for the cleared numerator determine
-- the same generator. First cancel in the ramified coordinate, then
-- cancel the invertible power of ξ in the ordinary localization.
private theorem lineFixed {f : ℕ} (hf : f = 1) (i : Fin f)
    [Module A (Fin f → N)] (b : A →+* B)
    (hs : ∀ a (x : Fin f → N), (a • x) i = b a • x i)
    (e : N ≃ₗ[B] B) (l : B →+* S) (hl : Function.Injective l)
    {ξ : A} {τ : A →+* Localization.Away ξ}
    (F : PullbackModule τ (Fin f → N) ≃ₗ[Localization.Away ξ]
      PullbackModule loc[A,ξ] (Fin f → N)) (x y : N) (k : ℕ)
    (hy : l (b ξ) ^ k • PullbackModule.tmul l 1 x = PullbackModule.tmul l 1 y)
    (hF : loc[A,ξ] ξ ^ k • F (PullbackModule.tmul τ 1 (Pi.single i x)) =
      PullbackModule.tmul loc[A,ξ] 1 (Pi.single i y)) :
    F (PullbackModule.tmul τ 1 (Pi.single i x)) =
      PullbackModule.tmul loc[A,ξ] 1 (Pi.single i x) := by
  have he := congrArg ((PullbackModule.mapEquiv l e).trans (PullbackModule.selfEquiv l)) hy
  simp only [map_smul, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.selfEquiv_tmul, one_mul, smul_eq_mul, ← map_pow, ← map_mul] at he
  have h : ξ ^ k • (Pi.single i x : Fin f → N) = Pi.single i y := by
    funext j
    have hj : j = i := by subst f; exact Subsingleton.elim _ _
    rw [hj, hs, Pi.single_eq_same, Pi.single_eq_same]
    apply e.injective
    rw [map_smul, smul_eq_mul]
    exact hl he
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow k).smul_left_cancel.mp
  rw [hF, ← h, PullbackModule.tmul_smul, map_pow, one_mul, PullbackModule.smul_tmul, mul_one]

end Coordinates

section Horizontal

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
  {σ : A ≃+* A} {ξ : A}
local notation "ι" => loc[A,ξ]
local notation "φι" => RingHom.comp ι σ.toRingHom

private theorem extendCoordinate {R : Type} [CommRing R] (hn : n = 1)
    (e : N ≃ₗ[A] A) (j : Localization.Away ξ →+* R) :
    ∃ E : PullbackModule j (PullbackModule ι N) ≃ₗ[R] (Fin n → R),
      ∀ (y : N) i, E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i = j (ι (e y)) := by
  subst n
  let l := (PullbackModule.mapEquiv ι e).trans (PullbackModule.selfEquiv ι)
  refine ⟨((PullbackModule.mapEquiv j l).trans (PullbackModule.selfEquiv j)).trans
    (LinearEquiv.piUnique R fun _ : Fin 1 => R).symm, fun y i => ?_⟩
  simp only [l, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.selfEquiv_tmul, one_mul]
  rfl

-- The generator is fixed, so checking horizontality on its multiples
-- reduces to Frobenius compatibility of the coefficient map.
private theorem horizontalCoordinate {R : Type} [CommRing R]
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1)
    (hF : F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x)
    (j : Localization.Away ξ →+* R) (s : R ≃+* R)
    (hs : ∀ a, s (j (ι a)) = j (ι (σ a)))
    (E : PullbackModule j (PullbackModule ι N) ≃ₗ[R] (Fin n → R))
    (he : ∀ (y : N) i, E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i = j (ι (e y)))
    (y : N) :
    E (PullbackModule.tmul j 1 (F (PullbackModule.tmul φι 1 y))) =
      fun i => s (E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i) := by
  have hy : y = e y • x := by apply e.injective; rw [map_smul, hx, smul_eq_mul, mul_one]
  have h : F (PullbackModule.tmul φι 1 y) = PullbackModule.tmul ι 1 (σ (e y) • x) := by
    conv => lhs; rw [hy]
    rw [PullbackModule.tmul_smul, one_mul, ← mul_one (φι (e y)), ← PullbackModule.smul_tmul,
      map_smul, hF, PullbackModule.smul_tmul, PullbackModule.tmul_smul, mul_one, one_mul]
    rfl
  funext i
  rw [h, he, he, hs, map_smul, hx, smul_eq_mul, mul_one]

private theorem trivialEndFrame (D : ShtukaDatum p n) (hb : D.b = 1) (hn : n = 1)
    (tail : FrobeniusEnd (p := p) σ ξ)
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1)
    (hF : F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x) :
    ∃ ρ : EndFrame tail D F, ∀ (y : N) i,
      ρ.frame (PullbackModule.tmul tail.ι 1 (PullbackModule.tmul ι 1 y)) i = tail.ι (ι (e y)) := by
  obtain ⟨E, hE⟩ := extendCoordinate hn e tail.ι
  refine ⟨⟨E, fun y => ?_⟩, hE⟩
  rw [hb, map_one, map_one]
  exact horizontalCoordinate F e hx hF _ _ tail.frob E hE y

end Horizontal

local notation "X₀" => trivialAdicShtuka G (𝓞 ℚ) 1
local notation "δ₀" => localFamilyDiscMap ℚ ℚ v (𝓞 ℚ)
local notation "m₀" => (fun _ : Fin 1 => (1 : GlobalDisc ℚ ℚ (𝓞 ℚ)))
local notation "t₁" => familyDivisionFactor G v v (𝓞 ℚ) 1

private def lineExtension (u : DivisionTower G v v p) :
    AdicExtensionAt (X₀).toShtuka v v u.hw :=
  ⟨(X₀).adicComp v v u.hw, fun _ => rfl⟩

/-- Paper: Complete Example IV.2.9.1.1, p. 438. The simple pole at the
chosen rational prime, with the identity comparison at the other places. -/
private def poleAdicLine (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 ℚ)) :
    AdicShtuka G (𝓞 ℚ) 1 :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 ℚ))
  divisionDivisorAdicLine G (fun x => if x.v = v ∧ x.w = v then -1 else 0)

private def poleLineExtension (u : DivisionTower G v v p) :
    AdicExtensionAt (poleAdicLine G v).toShtuka v v u.hw :=
  ⟨(poleAdicLine G v).adicComp v v u.hw, fun _ => rfl⟩

private theorem poleLineExtension_apply (u : DivisionTower G v v p) :
    let j := fun k => legMap G (canonicalLocalGround g u.hw) (𝓞 ℚ)
      (algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))) k
    let d := (IsLocalization.Away.algebraMap_isUnit (S := AdicLocalRing G v v (𝓞 ℚ)) t₁).unit
    (poleLineExtension u).adicComp (PullbackModule.tmul (j 1) 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))) =
      d⁻¹.val • PullbackModule.tmul (j 0) 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ)) := by
  classical
  dsimp only [poleLineExtension, poleAdicLine, divisionDivisorAdicLine]
  simp only [and_self, ite_true, zpow_neg_one]
  apply (PullbackModule.selfEquiv _).injective
  erw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    PullbackModule.selfEquiv_tmul, map_smul, PullbackModule.selfEquiv_tmul, map_one, mul_one]
  simp only [LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def,
    map_one, mul_one]

private theorem compareFreeLine {R S : Type} [CommRing R] [CommRing S] (a b : R →+* S) :
    ((PullbackModule.piEquiv a 1).trans (PullbackModule.piEquiv b 1).symm)
      (PullbackModule.tmul a 1 (fun _ => 1)) = PullbackModule.tmul b 1 (fun _ => 1) := by
  apply (PullbackModule.piEquiv b 1).injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, PullbackModule.piEquiv_tmul,
    PullbackModule.piEquiv_tmul, map_one, map_one]

private theorem lineExtension_apply (u : DivisionTower G v v p) :
    (lineExtension u).adicComp (PullbackModule.tmul
      (legMap G (canonicalLocalGround g u.hw) (𝓞 ℚ)
        (algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))) 1) 1 m₀) =
    PullbackModule.tmul
      (legMap G (canonicalLocalGround g u.hw) (𝓞 ℚ)
        (algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))) 0) 1 m₀ := by
  exact compareFreeLine _ _

private theorem firstNonzero {b : LegMap C.test C.test} (hb : b.arrow = 𝟙 C.test)
    {B : RelativeWitt L b} (u : FamilySubstitution B (𝓞 ℚ)) :
    u.u t₁ ≠ 0 := by
  have he := u.restriction
  rw [Algebra.ofId_self, LocalDisc.baseChange_id, RingHom.comp_id] at he
  rw [he, RingHom.comp_apply]
  intro hz
  let a := familyDivisionFactor G v v (𝓞 ℚ) 0
  have ha := congrArg B.fromC (period_parameter_zero J)
  rw [map_mul, hz, mul_zero] at ha
  have hφ : J.W.φ (J.i 1 a) = J.i 0 a := (RingHom.congr_fun J.first_equivariant a).symm.trans
    (RingHom.congr_fun (J.i_phi 0) a)
  have h₁ : B.φ (B.fromC (J.i 1 a)) = 0 :=
    (RingHom.congr_fun B.extend_φ _).symm.trans ((congrArg B.fromC hφ).trans ha)
  have h₂ := B.φ.injective (h₁.trans B.φ.map_zero.symm)
  have h₃ := RingHom.congr_fun B.extend_θ (J.i 1 a)
  have hplus : b.plus = RingHom.id _ := congrArg (fun f : LegMap C.test C.test => f.plus) hb
  rw [RingHom.comp_apply, h₂, map_zero, hplus, RingHom.id_comp, RingHom.comp_apply] at h₃
  apply U.point_one_ne_zero
  rw [← J.theta_i, RingHom.comp_apply]
  exact C.integers.injective (h₃.symm.trans C.integers.map_zero.symm)

private theorem ordinaryLine (D : ShtukaDatum p dᵥ) (hb : D.b = 1)
    {B : FrobeniusSpecialization J (lineExtension U)} (M : CyclicBKF L B)
    (E : CyclicComparison C Y ES M) : Nonempty (CyclicFraming C Y D M) := by
  let := M.action
  let := L.zpOL
  let i : Fin fᵥ := ⟨0, L.positive⟩
  obtain ⟨hf, hn⟩ := rationalIndices v
  have hbase := splitLine (rationalCoefficients L) hf i J.W.base L.split (by
    intro a
    rw [L.factors, map_one, mul_one, show i.val = 0 from rfl, pow_zero]
    rfl)
  let x := PullbackModule.tmul (J.i 1) 1 (PullbackModule.tmul δ₀ 1 m₀)
  obtain ⟨e₀, he₀⟩ := lineCoordinate δ₀
  let e := (PullbackModule.mapEquiv (J.i 1) e₀).trans (PullbackModule.selfEquiv (J.i 1))
  have he : e x = 1 := by
    dsimp only [e, x]
    rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, he₀,
      PullbackModule.selfEquiv_tmul, map_one, one_mul]
  have hs := fun a z => M.scalar a z i
  simp only [i, pow_zero] at hs
  obtain ⟨l, hl⟩ := cyclicCoordinate hf i _ hbase hs e he
  obtain ⟨k, y, hy, hF⟩ := M.last i hf.symm x
  have hm := (B.matrix m₀).trans ((congrArg B.target (lineExtension_apply U)).trans
    (B.target_tmul m₀))
  erw [hm] at hy
  have hz : J.i 1 t₁ ≠ 0 := by
    intro h
    have hu := first_parameter_isUnit J
    rw [h, map_zero] at hu
    have hne : J.W.base P.ξ ≠ 0 := fun h0 =>
      (IsLocalization.Away.algebraMap_isUnit (S := P.K) (P.inc P.ξ)).ne_zero (by
        rw [hbase.1 (h0.trans J.W.base.map_zero.symm), map_zero, map_zero])
    let := (IsLocalization.injective (Localization.Away (J.W.base P.ξ))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne))).nontrivial
    exact not_isUnit_zero hu
  have hi := IsLocalization.injective (Localization.Away (J.i 1 t₁))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hz))
  have hfix := lineFixed hf i J.W.base hs e _ hi M.ordinary.linear x y k hy hF
  obtain ⟨ρ, _⟩ := trivialEndFrame D hb hn E.tail M.ordinary.linear l hl hfix
  exact ⟨⟨E.toCyclicEnd, ρ⟩⟩

private theorem ordinaryPoleOnGenerator (B : FrobeniusSpecialization J (poleLineExtension U)) :
    let l := loc[J.W.P,J.i 1 t₁]
    let x := PullbackModule.tmul (J.i 1) 1
      (PullbackModule.tmul δ₀ 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ)))
    l (J.i 1 t₁) • B.bkf.linear (PullbackModule.tmul (l.comp J.W.φ.toRingHom) 1 x) =
      PullbackModule.tmul l 1 x := by
  let l := loc[J.W.P,J.i 1 t₁]
  let j := (IsLocalization.Away.algebraMap_isUnit (S := AdicLocalRing G v v (𝓞 ℚ)) t₁).unit
  have hj : B.extend j.val = l (J.i 1 t₁) := by
    rw [IsUnit.unit_spec]
    exact RingHom.congr_fun B.extend_eq t₁
  have hm := (B.matrix (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))).trans
    (congrArg B.target (poleLineExtension_apply U))
  have htarget := B.target_tmul (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))
  dsimp only
  erw [hm, B.target.map_smulₛₗ, htarget, smul_smul, ← hj, ← map_mul, Units.mul_inv, map_one, one_smul]
  rfl

private theorem ordinaryPoleCoordinate
    {B : FrobeniusSpecialization J (poleLineExtension U)} (M : CyclicBKF L B) :
    letI := M.action
    ∃ d : P.A, J.W.base d = J.i 1 t₁ ∧ Ideal.span {d} = Ideal.span {P.ξ} ∧
      HasClearedLineBasis (σ := P.φp) (ξ := P.ξ) M.ordinary.linear d := by
  let := M.action
  let := L.zpOL
  let i : Fin fᵥ := ⟨0, L.positive⟩
  obtain ⟨hf, hn⟩ := rationalIndices v
  have hbase := splitLine (rationalCoefficients L) hf i J.W.base L.split (by
    intro a
    rw [L.factors, map_one, mul_one, show i.val = 0 from rfl, pow_zero]
    rfl)
  let δ := J.i 1 t₁
  let b := RingEquiv.ofBijective J.W.base hbase
  let d := b.symm δ
  have hd : J.W.base d = δ := b.apply_symm_apply δ
  have hparam : Ideal.span {d} = Ideal.span {P.ξ} := by
    ext a
    rw [← P.ker_theta, RingHom.mem_ker, ← J.W.theta_base, ← RingHom.mem_ker,
      ← J.first_parameter]
    change a ∈ Ideal.span {d} ↔ J.W.base a ∈ Ideal.span {δ}
    rw [← hd, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact (map_dvd_iff b).symm
  let : IsDomain P.A := P.witt_reduction.1
  have hne : P.ξ ≠ 0 := fun h => P.witt_reduction.2.2 (h ▸ Ideal.zero_mem _)
  have hdne : d ≠ 0 := (Ideal.span_singleton_eq_span_singleton.mp hparam).ne_zero_iff.mpr hne
  have hδ : δ ≠ 0 := hd ▸ (hbase.1.ne hdne).trans_eq J.W.base.map_zero
  let l := loc[J.W.P,δ]
  have hi : Function.Injective l := IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hδ))
  let x := PullbackModule.tmul (J.i 1) 1 (PullbackModule.tmul δ₀ 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ)))
  let e := (PullbackModule.mapEquiv (J.i 1) (PullbackModule.selfEquiv δ₀)).trans
    (PullbackModule.selfEquiv (J.i 1))
  have he : e x = 1 := by
    simp only [e, x, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      PullbackModule.selfEquiv_tmul, map_one, mul_one]
  have hs := fun a z => M.scalar a z i
  simp only [i, pow_zero] at hs
  obtain ⟨E, hE⟩ := cyclicCoordinate hf i J.W.base hbase hs e he
  obtain ⟨k, y, hy, hF⟩ := M.last i hf.symm x
  have hm : l δ • B.bkf.linear (PullbackModule.tmul (l.comp J.W.φ.toRingHom) 1 x) =
      PullbackModule.tmul l 1 x := ordinaryPoleOnGenerator B
  have h' := congrArg (fun z => l δ • z) hy
  rw [smul_comm (l δ), hm] at h'
  have hclear := lineClearedFrobenius hf i J.W.base hs e l hi M.ordinary.linear x y k
    (by rw [hd]; exact h'.symm) hF
  exact ⟨d, hd, hparam, E, Pi.single i x, hE, hclear⟩

private theorem ordinaryPoleLattice {B : FrobeniusSpecialization J (poleLineExtension U)}
    (M : CyclicBKF L B) (E : CyclicComparison C Y ES M) :
    ∃ (d : P.B) (u : C.test.Rˣ), C.plus d = u.val * C.test.inc C.test.ξ ∧
      E.pair.Ξ.map (d • LinearMap.id) = Submodule.span P.B
        (Set.range (PullbackModule.toBase P.zp (Fin dᵥ → ℤ_[p]))) := by
  let := M.action
  let N := Fin fᵥ → PullbackModule (J.i 1) (PullbackModule δ₀ (poleAdicLine G v).toShtuka.carrier)
  obtain ⟨d, _, hd, l, x, hx, hF⟩ := ordinaryPoleCoordinate M
  obtain ⟨e, he⟩ := clearedFrobenius_generators M.ordinary.linear l hx hF
  obtain ⟨u, hu⟩ := periodPointParameter C d hd
  let ι := loc[P.A,P.ξ]
  let coords := PullbackModule.piEquiv P.zp dᵥ
  let completed := fun y : PullbackModule ι N => coords.symm
    (C.field.symm ∘ Y.expand C.test ∘ E.source (PullbackModule.tmul E.sections 1 y))
  have hscalar : C.field.symm (Y.expand C.test (E.sections (ι d))) = algebraMap P.B P.K (P.inc d) := by
    apply C.field.injective
    rw [C.field.apply_symm_apply]
    let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    change Y.expand C.test (E.sections (loc[P.A,P.ξ] d)) = C.field (algebraMap P.B P.K (P.inc d))
    rw [E.witt d, Y.mer_expand, ← C.witt d]
    exact (RingHom.congr_fun C.square (P.inc d)).symm
  have hscale (y : PullbackModule ι N) : P.inc d • completed y = completed (ι d • y) := by
    apply coords.injective
    funext i
    rw [← algebraMap_smul P.K (P.inc d), map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [completed, LinearEquiv.apply_symm_apply, Function.comp_apply]
    have hs : PullbackModule.tmul E.sections 1 (ι d • y) =
      E.sections (ι d) • PullbackModule.tmul E.sections 1 y := by
      simp only [PullbackModule.tmul_smul, PullbackModule.smul_tmul, one_mul, mul_one]
    rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, hscalar]
  have hspan := span_cleared_generators (P.inc d)
    (fun x : N => completed (M.ordinary.linear
      (PullbackModule.tmul (ι.comp P.φp.toRingHom) 1 x)))
    (fun x : N => completed (PullbackModule.tmul ι 1 x)) e
    (fun x => (hscale _).trans (congrArg completed (he x)))
  have hlat := E.lattices
  dsimp only at hlat
  exact ⟨P.inc d, u, hu, hlat.2 ▸ hlat.1 ▸ hspan⟩

private theorem ordinaryPoleFrames (D : ShtukaDatum p dᵥ)
    (hb : D.b = GeneralLinearGroup.scalar _
      (Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _))⁻¹)
    (hμ : D.μ = fun _ => 1) {B : FrobeniusSpecialization J (poleLineExtension U)}
    (M : CyclicBKF L B) (E : CyclicComparison C Y ES M) : ∃ β, FramesPair C Y D E.pair β := by
  have hn := (rationalIndices v).2
  obtain ⟨x, v, hx⟩ := degreeOneChartN Y C.test C.geometric hn D hb hμ
  obtain ⟨d, u, hu, hlat⟩ := ordinaryPoleLattice M E
  exact ⟨x.β, x.descent, poleLine_lattice_iff C hn E.pair d u v hu hlat _ hx⟩

-- The two identity pullback isomorphisms agree on the global generators.
-- This gives the adic compatibility of the underlying shtuka isomorphism.
private theorem adicUnit (u : DivisionTower G v v p) :
    let t := AlgHom.id (𝓞 ℚ) (𝓞 ℚ)
    let f := GlobalDisc.baseChange ℚ ℚ t
    let j := fun k => legMap G (canonicalLocalGround g u.hw) (𝓞 ℚ)
      (algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))) k
    let a := (lineExtension u).adicComp
    ∃ e : ShtukaEquiv ((Shtuka.pullback G t 1).obj (X₀).toShtuka) (X₀).toShtuka,
      (AdicShtuka.pullbackComp G t u.hw a).trans (PullbackModule.mapEquiv (j 0) e.toLinearEquiv) =
        (PullbackModule.mapEquiv (j 1) e.toLinearEquiv).trans a ∧
      ∀ m, e.toLinearEquiv (PullbackModule.tmul f 1 m) = m := by
  obtain ⟨e, he⟩ := Shtuka.idIso G (R := 𝓞 ℚ) 1
  obtain ⟨d, hd⟩ := AdicShtuka.idIso G (R := 𝓞 ℚ) 1
  refine ⟨e.hom.app (X₀).toShtuka, ?_, he _⟩
  have h : (e.hom.app (X₀).toShtuka).toLinearEquiv = (d.hom.app X₀).toLinearEquiv := by
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro m
    exact (he _ m).trans (hd _ m).symm
  dsimp only
  rw [h]
  symm
  apply (equiv_comm_iff _ _ _ _ _).mpr
  exact (d.hom.app X₀).comm v v u.hw

private theorem trivialTransport {D : ShtukaDatum p dᵥ}
    {B : RelativeWitt (C := C) L (𝟙 C.test)} {u : FamilySubstitution B (𝓞 ℚ)}
    {M : FamilyCyclic u (lineExtension U)} (F : FramedFamilyCyclic M Y ES D) :
    let z := AdicFrame.mk (𝟙 C.test) B (X₀).toShtuka (lineExtension U) u M F
    Nonempty (AdicTransport ES (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) (𝟙 C.test) z z) := by
  obtain ⟨e, had, he⟩ := adicUnit U
  refine ⟨⟨rfl, RingHom.id _, ?_, rfl, rfl, ?_, e, had, 1, ?_, ?_⟩⟩
  · rw [show (𝟙 C.test : LegMap C.test C.test).plus = RingHom.id _ from rfl,
      PreTilt.map_id, WittVector.map_id, RingHom.comp_id, RingHom.id_comp]
  · rw [LocalDisc.baseChange_id, RingHom.comp_id, RingHom.id_comp]
  · intro V _ _
    exact ⟨1, (map_one _).trans (map_one _).symm⟩
  · intro i s x
    dsimp only
    rw [he, Y.pull_id, map_one]
    exact ⟨rfl, rfl⟩

private theorem zeroChart (Y : LegCurve p) (Z : LegTest p)
    (D : ShtukaDatum p n) (hb : D.b = 1) (hμ : D.μ = fun _ => 0) :
    ∃ x : LocalShtukaChart Y D Z, x.β = 1 := by
  refine ⟨⟨1, by rw [hb, map_one, map_one, mul_one], ?_⟩, rfl⟩
  intro W _ f
  refine ⟨D.μ, 1, 1, LegBound.refl D.dominant, ?_⟩
  rw [map_one, map_one, map_one, one_mul, mul_one, hμ]
  apply Units.ext
  simp only [legDiagonal, zpow_zero, Units.val_one, Matrix.diagonal_one]

local notation "Aᵢ" => WittVector p (PreTilt (LegTest.O (PeriodPoint.test C)) p)
local notation "ξᵢ" => LegTest.ξ (PeriodPoint.test C)

private theorem relativeBase {b : LegMap C.test C.test} (B : RelativeWitt L b) :
    Function.Bijective B.base := by
  let := L.zpOL
  let := B.zp
  apply splitLine (rationalCoefficients L) (rationalIndices v).1 ⟨0, L.positive⟩ B.base B.split
  intro a
  rw [B.factors, map_one, mul_one, Fin.val_mk, pow_zero]
  rfl

private theorem relativeInjective {b : LegMap C.test C.test} (B : RelativeWitt L b)
    (ES : LegEndSystem Y) : Function.Injective loc[B.PZ,B.base ξᵢ] := by
  let e := RingEquiv.ofBijective B.base (relativeBase B)
  let E := (ES.comp C.test).far
  let j := (E.ι.comp loc[Aᵢ,ξᵢ]).comp e.symm.toRingHom
  have hu : IsUnit (j (B.base ξᵢ)) := by
    rw [RingHom.comp_apply, show e.symm.toRingHom (B.base ξᵢ) = ξᵢ from e.symm_apply_apply _]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξᵢ) ξᵢ).map E.ι
  intro x y h
  apply (E.faithful.comp e.symm.injective)
  exact ((IsLocalization.Away.lift_eq (S := Localization.Away (B.base ξᵢ)) _ hu x).symm.trans
    (congrArg (IsLocalization.Away.lift _ hu) h)).trans (IsLocalization.Away.lift_eq _ hu y)

private theorem relativePoleParameter {B : RelativeWitt L (𝟙 C.test)}
    (u : FamilySubstitution B (𝓞 ℚ)) :
    ∃ d : Aᵢ, B.base d = u.u t₁ ∧ Ideal.span {d} = Ideal.span {ξᵢ} := by
  let b := RingEquiv.ofBijective B.base (relativeBase B)
  let d := b.symm (u.u t₁)
  have hd : B.base d = u.u t₁ := b.apply_symm_apply _
  refine ⟨d, hd, ?_⟩
  ext a
  have ht := RingHom.congr_fun B.theta_base a
  change B.θ (B.base a) = WittVector.fontaineTheta C.test.O p a at ht
  rw [← C.test.kernel, RingHom.mem_ker, ← ht, ← RingHom.mem_ker, ← u.leg, ← hd,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact (map_dvd_iff b).symm

private def periodWittAt (C : PeriodPoint P) : P.A →+* WittVector p (PreTilt C.test.O p) :=
  letI := Fact.mk (period_prime_nonunit p)
  (WittVector.map (PreTilt.map p C.integers.toRingHom)).comp P.witt.toRingHom

private theorem relativePoleFromOrdinary {B : RelativeWitt L (𝟙 C.test)}
    (u : FamilySubstitution B (𝓞 ℚ)) (d : P.A) (hd : J.W.base d = J.i 1 t₁) :
    B.base (periodWittAt C d) = u.u t₁ := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  have hu := u.restriction
  rw [Algebra.ofId_self, LocalDisc.baseChange_id, RingHom.comp_id] at hu
  rw [hu, RingHom.comp_apply, ← hd, B.extend_base]
  change B.base (WittVector.map (PreTilt.map p C.integers.toRingHom) (P.witt d)) =
    B.base (WittVector.map (PreTilt.map p ((𝟙 C.test : LegMap C.test C.test).plus.comp
      C.integers.toRingHom)) (P.witt d))
  rw [show (𝟙 C.test : LegMap C.test C.test).plus = RingHom.id _ from rfl,
    RingHom.id_comp]

private theorem familyPoleOnGenerator {B : RelativeWitt L (𝟙 C.test)}
    {u : FamilySubstitution B (𝓞 ℚ)} (M : FamilyCyclic u (poleLineExtension U)) :
    let l := loc[B.PZ,B.base ξᵢ]
    l (u.u t₁) • M.target ((poleLineExtension U).adicComp (PullbackModule.tmul
      (legMap G (canonicalLocalGround g U.hw) (𝓞 ℚ)
        (algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))) 1) 1
      (1 : GlobalDisc ℚ ℚ (𝓞 ℚ)))) =
      PullbackModule.tmul l 1 (PullbackModule.tmul (u.u.comp δ₀) 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))) := by
  let l := loc[B.PZ,B.base ξᵢ]
  let j := (IsLocalization.Away.algebraMap_isUnit (S := AdicLocalRing G v v (𝓞 ℚ)) t₁).unit
  have hj : M.extend j.val = l (u.u t₁) := by
    rw [IsUnit.unit_spec]
    exact RingHom.congr_fun M.square t₁
  have h := congrArg M.target (poleLineExtension_apply U)
  have htarget := M.target_tmul (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))
  dsimp only
  erw [h, M.target.map_smulₛₗ, htarget, smul_smul, ← hj, ← map_mul, Units.mul_inv, map_one, one_smul]
  rfl

private theorem familyPoleCoordinate {B : RelativeWitt L (𝟙 C.test)}
    {u : FamilySubstitution B (𝓞 ℚ)} (M : FamilyCyclic u (poleLineExtension U))
    (ES : LegEndSystem Y) (d : Aᵢ) (hd : B.base d = u.u t₁) :
    letI := M.action
    HasClearedLineBasis (σ := WittVector.frobeniusEquiv p (PreTilt C.test.O p)) (ξ := ξᵢ) M.linear d := by
  let := M.action
  let i : Fin fᵥ := ⟨0, L.positive⟩
  obtain ⟨hf, hn⟩ := rationalIndices v
  let f := u.u.comp δ₀
  let e := PullbackModule.selfEquiv f
  let x := PullbackModule.tmul f 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))
  have he : e x = 1 := by simp only [e, x, PullbackModule.selfEquiv_tmul, map_one, mul_one]
  have hs := fun a z => M.scalar a z i
  simp only [i, pow_zero] at hs
  obtain ⟨E, hE⟩ := cyclicCoordinate hf i B.base (relativeBase B) hs e he
  obtain ⟨k, y, hy, hF⟩ := M.last i hf.symm 1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))
  simp only [map_one, mul_one] at hy
  let l := loc[B.PZ,B.base ξᵢ]
  have h' := congrArg (fun z => l (u.u t₁) • z) hy
  erw [smul_comm (l (u.u t₁)), familyPoleOnGenerator M] at h'
  have hc := lineClearedFrobenius hf i B.base hs e l (relativeInjective B ES) M.linear x y k
    (by rw [hd]; exact h'.symm) hF
  exact ⟨E, Pi.single i x, hE, hc⟩

-- A source basis cannot vanish on every generator of every summand.
private theorem columnSurvives {R S A B M : Type} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Nontrivial B] [AddCommGroup M] [Module R M] {f : ℕ}
    (a : R →+* S) [Module A (Fin f → PullbackModule a M)]
    (b : A →+* B) (hn : n = 1)
    (E : PullbackModule b (Fin f → PullbackModule a M) ≃ₗ[B] (Fin n → B)) :
    ∃ i s m, E (PullbackModule.tmul b 1 (Pi.single i (PullbackModule.tmul a s m))) ≠ 0 := by
  by_contra! h
  have hs (i : Fin f) (x : PullbackModule a M) :
      E (PullbackModule.tmul b 1 (Pi.single i x)) = 0 := by
    induction x using PullbackModule.inductionOn with
    | tmul s m => exact h i s m
    | add x y hx hy => rw [Pi.single_add, PullbackModule.tmul_add, map_add, hx, hy, add_zero]
  have hbase (x : Fin f → PullbackModule a M) : E (PullbackModule.toBase b _ x) = 0 := by
    rw [← Finset.univ_sum_single x, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [PullbackModule.toBase_apply, hs]
  obtain ⟨x, hx⟩ := E.surjective (fun _ => 1)
  revert hx
  have hz : E x = 0 := by
    induction x using PullbackModule.inductionOn with
    | tmul s m =>
      have hh := hbase m
      rw [PullbackModule.toBase_apply] at hh
      rw [← mul_one s, ← PullbackModule.smul_tmul, map_smul, hh, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  intro hx
  exact one_ne_zero (congrFun (hx.symm.trans hz) ⟨0, by rw [hn]; decide⟩)

private theorem adicColumnSurvives {D : ShtukaDatum p dᵥ}
    (z : AdicFrame (r := 1) C L Y ES D (𝓞 ℚ) C.test) :
    ∃ i s m, z.column i s m ≠ 0 := by
  let := z.M.action
  have : Nontrivial (Y.M C.test) :=
    (C.field.symm.toRingHom.comp (Y.expand C.test)).domain_nontrivial
  let l := algebraMap (WittVector p (PreTilt C.test.O p)) (Localization.Away C.test.ξ)
  let a := z.u.u.comp (localFamilyDiscMap ℚ ℚ v (𝓞 ℚ))
  let j := Y.mer C.test
  let N := Fin (v.asIdeal.inertiaDeg ℤ) → PullbackModule a z.X.carrier
  let E := (PullbackModule.compEquiv l j N).symm.trans z.framed.source
  obtain ⟨i, s, m, h⟩ := columnSurvives a (j.comp l) (rationalIndices v).2 E
  refine ⟨i, s, m, ?_⟩
  rw [LinearEquiv.trans_apply, PullbackModule.compEquiv_symm_tmul] at h
  exact h

private theorem familyLine {B : RelativeWitt (C := C) L (𝟙 C.test)}
    {u : FamilySubstitution B (𝓞 ℚ)} (M : FamilyCyclic u (lineExtension U))
    (ES : LegEndSystem Y) (D : ShtukaDatum p dᵥ) (hb : D.b = 1) (hμ : D.μ = fun _ => 0) :
    Nonempty (FramedFamilyCyclic M Y ES D) := by
  let := M.action
  let i : Fin fᵥ := ⟨0, L.positive⟩
  obtain ⟨hf, hn⟩ := rationalIndices v
  let f := u.u.comp δ₀
  obtain ⟨e, he⟩ := lineCoordinate f
  have hs := fun a z => M.scalar a z i
  simp only [i, pow_zero] at hs
  obtain ⟨l, hl⟩ := cyclicCoordinate hf i B.base (relativeBase B) hs e he
  obtain ⟨k, y, hy, hF⟩ := M.last i hf.symm 1 m₀
  have hm := (congrArg M.target (lineExtension_apply U)).trans (M.target_tmul m₀)
  erw [hm, map_one, map_one, mul_one] at hy
  have hfix := lineFixed hf i B.base hs e _ (relativeInjective B ES) M.linear
    (PullbackModule.tmul f 1 m₀) y k hy hF
  let E := ES.comp C.test
  obtain ⟨ρ, hρ⟩ := trivialEndFrame D hb hn E.far M.linear l hl hfix
  obtain ⟨T, hT⟩ := extendCoordinate hn l E.near
  obtain ⟨S, hS⟩ := extendCoordinate hn l (Y.mer C.test)
  obtain ⟨chart, hc⟩ := zeroChart Y C.test D hb hμ
  refine ⟨⟨ρ, T, horizontalCoordinate M.linear l hl hfix _ _ E.frob T hT, S, chart,
    ?_, ?_⟩⟩
  · intro x j
    dsimp only
    rw [hT, hS]
    exact RingHom.congr_fun E.near_eq _
  · intro x j
    dsimp only
    rw [hc, map_one, hρ]
    exact (congrArg E.toN (hS x j)).trans (RingHom.congr_fun E.far_eq _)

/-- Scalar period data for the pole line on the two ends of the same curve.
The meromorphic transition is Fontaine's period with weight one. -/
private structure PoleLinePeriods (C : PeriodPoint P) (Y : LegCurve p) (ES : LegEndSystem Y)
    (d : WittVector p (PreTilt C.test.O p)) where
  t : (Y.M C.test)ˣ
  v : C.test.Rˣ
  nearBasis : (ES.comp C.test).integralˣ
  sourceBasis : (Y.M C.test)ˣ
  farBasis : (ES.comp C.test).far.Gˣ
  t_weight : Y.φ C.test t.val = Y.coeff C.test (p : Q₀[p]) * t.val
  t_expand : Y.expand C.test t.val = algebraMap C.test.R C.test.K (v.val * C.test.inc C.test.ξ)
  near_frob : (ES.comp C.test).near (loc[WittVector p (PreTilt C.test.O p),C.test.ξ] d) *
    (ES.comp C.test).σ nearBasis.val = nearBasis.val
  south : (ES.comp C.test).toS sourceBasis.val = (ES.comp C.test).nearMap nearBasis.val
  far_frob : (ES.comp C.test).far.ι (loc[WittVector p (PreTilt C.test.O p),C.test.ξ] d) *
    (ES.comp C.test).far.coeff ((p : Q₀[p])⁻¹) * (ES.comp C.test).far.φ farBasis.val = farBasis.val
  north : (ES.comp C.test).toN (t.val * sourceBasis.val) = (ES.comp C.test).farMap farBasis.val

local notation "poleN" => Fin fᵥ → PullbackModule (J.i 1)
  (PullbackModule δ₀ (Shtuka.carrier (AdicShtuka.toShtuka (poleAdicLine G v))))
local notation "ιP" => loc[P.A,P.ξ]
local notation "φP" => RingHom.comp ιP P.φp.toRingHom

/-- The far-end period needed to continue the meromorphic coordinate supplied
by an ordinary cyclic comparison. -/
private structure PoleFarPeriods (C : PeriodPoint P) (Y : LegCurve p) (ES : LegEndSystem Y)
    {B : FrobeniusSpecialization J (poleLineExtension U)} {M : CyclicBKF L B}
    (E : CyclicComparison C Y ES M) (d : P.A) (x : poleN) where
  t : (Y.M C.test)ˣ
  v : C.test.Rˣ
  farBasis : (ES.comp C.test).far.Gˣ
  t_weight : Y.φ C.test t.val = Y.coeff C.test (p : Q₀[p]) * t.val
  t_expand : Y.expand C.test t.val = algebraMap C.test.R C.test.K (v.val * C.test.inc C.test.ξ)
  far_frob : (ES.comp C.test).far.ι (loc[WittVector p (PreTilt C.test.O p),C.test.ξ]
    (periodWittAt C d)) * (ES.comp C.test).far.coeff ((p : Q₀[p])⁻¹) *
      (ES.comp C.test).far.φ farBasis.val = farBasis.val
  north : letI := M.action
    ∀ i, (ES.comp C.test).toN (t.val * E.source
      (PullbackModule.tmul E.sections 1 (PullbackModule.tmul ιP 1 x)) i) =
        (ES.comp C.test).farMap farBasis.val

/-- The ordinary comparison already supplies the horizontal integral basis
and the meromorphic source basis of the pole line. -/
private theorem poleLinePeriodsOfComparison {B : FrobeniusSpecialization J (poleLineExtension U)}
    {M : CyclicBKF L B} (E : CyclicComparison C Y ES M) (d : P.A) (x : poleN)
    (e : letI := M.action; poleN ≃ₗ[P.A] P.A) (hx : e x = 1)
    (hF : letI := M.action; ιP d • M.ordinary.linear (PullbackModule.tmul φP 1 x) =
      PullbackModule.tmul ιP 1 x) (a : PoleFarPeriods C Y ES E d x) :
    Nonempty (PoleLinePeriods C Y ES (periodWittAt C d)) := by
  let := M.action
  have hn := (rationalIndices v).2
  let i : Fin dᵥ := ⟨0, hn.symm ▸ Nat.zero_lt_one⟩
  have hT := lineFrameCoordinate_isUnit hn e hx E.nearA E.T i
  have hS := lineFrameCoordinate_isUnit hn e hx E.sections E.source i
  refine ⟨⟨a.t, a.v, hT.unit, hS.unit, a.farBasis, a.t_weight, a.t_expand, ?_, ?_,
    a.far_frob, ?_⟩⟩
  · have h := congrArg (PullbackModule.tmul E.nearA 1) hF
    have ht : E.nearA (ιP d) •
        PullbackModule.tmul E.nearA 1 (M.ordinary.linear (PullbackModule.tmul φP 1 x)) =
        PullbackModule.tmul E.nearA 1 (PullbackModule.tmul ιP 1 x) := by
      simpa only [PullbackModule.tmul_smul, PullbackModule.smul_tmul, one_mul, mul_one] using h
    have h' := congrArg E.T ht
    rw [map_smul, E.T_horizontal x] at h'
    have hi := congrFun h' i
    change E.nearA (ιP d) * (ES.comp C.test).σ
      (E.T (PullbackModule.tmul E.nearA 1 (PullbackModule.tmul ιP 1 x)) i) =
        E.T (PullbackModule.tmul E.nearA 1 (PullbackModule.tmul ιP 1 x)) i at hi
    let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    rw [E.nearA_witt d] at hi
    rw [hT.unit_spec]
    exact hi
  · rw [hS.unit_spec, hT.unit_spec]
    exact E.south x i
  · rw [hS.unit_spec]
    exact a.north i

/-- Paper: Complete IV.2.8.1, p. 435, and Example IV.2.9.1.1, p. 438.
For the rational pole line choose a common analytic realization of the local
space and the ordinary comparison, with a far-end scalar frame compatible
with the meromorphic source basis. The transition has Fontaine weight one
and a simple zero at the leg. The far-end difference equation is for the
multiplier d⁻¹.
The analytic comparison is the one cited in IV.2.8.1 (Scholze–Weinstein,
Theorem 23.1.4 and Proposition 23.3.1). -/
private theorem poleLineAnalyticPeriods (C : PeriodPoint P) (L : CyclicFactors J)
    (D : ShtukaDatum p dᵥ) (K : TateLevel p dᵥ)
    {B : FrobeniusSpecialization J (poleLineExtension U)} (M : CyclicBKF L B)
    (d : P.A) (hd : Ideal.span {d} = Ideal.span {P.ξ}) (x : poleN)
    (e : letI := M.action; poleN ≃ₗ[P.A] P.A) (hx : e x = 1)
    (hF : letI := M.action; ιP d • M.ordinary.linear (PullbackModule.tmul φP 1 x) =
      PullbackModule.tmul ιP 1 x) :
    ∃ (Y : LegCurve p) (ES : LegEndSystem Y),
      Nonempty (LocalShtukaSpace Y D K) ∧ ∃ E : CyclicComparison C Y ES M,
      Nonempty (PoleFarPeriods C Y ES E d x) := by sorry

private theorem poleFamilyFrame {B : RelativeWitt (C := C) L (𝟙 C.test)}
    {u : FamilySubstitution B (𝓞 ℚ)} (M : FamilyCyclic u (poleLineExtension U))
    (D : ShtukaDatum p dᵥ) (hb : D.b = GeneralLinearGroup.scalar _
      (Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _))⁻¹)
    (hμ : D.μ = fun _ => 1) (d : Aᵢ) (hd : B.base d = u.u t₁)
    (hparam : Ideal.span {d} = Ideal.span {ξᵢ}) (a : PoleLinePeriods C Y ES d) :
    Nonempty (FramedFamilyCyclic M Y ES D) := by
  let := M.action
  let E := ES.comp C.test
  let ι := loc[Aᵢ,ξᵢ]
  have hn := (rationalIndices v).2
  have hdu : IsUnit (ι d) := by
    have hdiv : d ∣ ξᵢ := Ideal.mem_span_singleton.mp
      (hparam.symm ▸ Ideal.mem_span_singleton_self ξᵢ)
    exact isUnit_of_dvd_unit (map_dvd ι hdiv) (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨l, x, hx, hF⟩ := familyPoleCoordinate M ES d hd
  obtain ⟨T, hT⟩ := scaledLineCoordinate hn l E.near a.nearBasis
  obtain ⟨S, hS⟩ := scaledLineCoordinate hn l (Y.mer C.test) a.sourceBasis
  obtain ⟨F, hF'⟩ := scaledLineCoordinate hn l E.far.ι a.farBasis
  obtain ⟨chart, hchart, _⟩ := degreeOneChartFromPeriod Y C.test hn D hb hμ a.t a.v a.t_weight a.t_expand
  refine ⟨⟨⟨F, ?_⟩, T, ?_, S, chart, ?_, ?_⟩⟩
  · intro y
    funext i
    rw [hb, GeneralLinearGroup.map_scalar, scalarGL_apply]
    change F (PullbackModule.tmul E.far.ι 1 (M.linear (PullbackModule.tmul _ 1 y))) i =
      E.far.coeff ((p : Q₀[p])⁻¹) * E.far.φ (F (PullbackModule.tmul E.far.ι 1
        (PullbackModule.tmul ι 1 y)) i)
    exact poleCoordinate_frobenius M.linear l hx hF hdu E.far.ι E.far.φ E.far.frob
      a.farBasis _ a.far_frob F hF' y i
  · intro y
    funext i
    simpa only [one_mul] using poleCoordinate_frobenius M.linear l hx hF hdu E.near E.σ E.frob
      a.nearBasis 1 (by rw [mul_one]; exact a.near_frob) T hT y i
  · intro y i
    dsimp only
    rw [hS, hT, map_mul, map_mul, a.south]
    exact congrArg ((E.nearMap a.nearBasis.val) * ·) (RingHom.congr_fun E.near_eq _)
  · intro y i
    dsimp only
    rw [hchart, scalarGL_apply, hS, ← mul_assoc, map_mul, a.north, hF', map_mul]
    exact congrArg ((E.farMap a.farBasis.val) * ·) (RingHom.congr_fun E.far_eq _)

end AdicLines

/-- Paper: Complete IV.2.8.3, p. 437. At R₀=A the trivial adic line
has a genuine nonzero cyclic module. Both end framings exist and the
identity change of coefficients preserves the resulting point.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem adic_space_witness (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (P : DeRhamPeriods p)
      (C : PeriodPoint P) (U : DivisionTower G v v p) (J : PeriodEvaluation P U)
      (L : CyclicFactors J) (Y : LegCurve p) (ES : LegEndSystem Y)
      (D : ShtukaDatum p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)))
      (K : TateLevel p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)))
      (T : LocalShtukaSpace Y D K) (full : K.K = ⊤)
      (z : AdicFrame C L Y ES D (𝓞 ℚ) C.test),
      let X := (trivialAdicShtuka G (𝓞 ℚ) 1).toShtuka
      z.X = X ∧ D.b = 1 ∧ D.μ = (fun _ => 0) ∧ z.b.arrow = 𝟙 C.test ∧
      z.u.u = z.B.fromC.comp (J.i 1) ∧
      z.u.u (familyDivisionFactor G v v (𝓞 ℚ) 1) ≠ 0 ∧
      z.B.weakIdeal ≠ ⊤ ∧ familyAdicIdeal U (𝓞 ℚ) ≠ ⊤ ∧
      (∃ i s m, z.column i s m ≠ 0) ∧
      Nonempty (AdicTransport ES (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) (𝟙 C.test) z z) ∧
      (adicSpecialization C L ES (𝓞 ℚ) T full).app z = T.point z.framed.chart ∧
      ∃ (a : AdicExtensionAt X v v U.hw) (B : FrobeniusSpecialization J a) (M : CyclicBKF L B),
        Nonempty (CyclicFraming C Y D M) ∧ Nonempty (CyclicComparison C Y ES M) := by
  obtain ⟨g, c, G, v, P, U, J, _⟩ := period_specialization_witness p
  obtain ⟨C⟩ := complexPeriodPoint P
  obtain ⟨L⟩ := cyclicFactors_exist J
  obtain ⟨Y, ES, hspaces, hcomp⟩ := localShtukaSpaces p
  let n := 1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)
  let D : ShtukaDatum p n := ⟨1, fun _ => 0, fun _ _ _ => le_rfl⟩
  obtain ⟨K, full⟩ := integralLevel_exists p n
  obtain ⟨T, _⟩ := hspaces n D K
  obtain ⟨W⟩ := relativeWitt_exists (C := C) L (𝟙 C.test)
  obtain ⟨u, hu⟩ := familySubstitution_base W
  obtain ⟨M⟩ := familyCyclic_exists u (lineExtension U)
  obtain ⟨F⟩ := familyLine M ES D rfl rfl
  let z := AdicFrame.mk (𝟙 C.test) W (trivialAdicShtuka G (𝓞 ℚ) 1).toShtuka
    (lineExtension U) u M F
  obtain ⟨B⟩ := specializeFrobenius J (lineExtension U)
  obtain ⟨N⟩ := specializeOrdinary L B
  obtain ⟨E⟩ := hcomp C N
  exact ⟨g, c, G, v, P, C, U, J, L, Y, ES, D, K, T, full, z, rfl, rfl, rfl, rfl,
    hu, firstNonzero rfl u, weakProper W, sourceProper u, adicColumnSurvives z,
    trivialTransport F,
    adicSpecialization_apply T full z, lineExtension U, B, N, ordinaryLine D rfl N E, ⟨E⟩⟩

section DegreeOneAdic

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 ℚ)} {P : DeRhamPeriods p}
variable {C : PeriodPoint P} {U : DivisionTower G v v p} {J : PeriodEvaluation P U}
variable {L : CyclicFactors J} {Y : LegCurve p} {ES : LegEndSystem Y}

variable {D : ShtukaDatum p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}
variable {K : TateLevel p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}

private theorem adicLineNonidentity (hn : n = 1) {d : ShtukaDatum p n}
    (hμ : d.μ = fun _ => 1) (hmin : LegMinuscule d.μ)
    (x : LocalShtukaChart Y d C.test) : map (Y.expand C.test) x.β ≠ 1 := by
  subst n
  obtain ⟨a, V, W, ha, h⟩ := x.bound C.test C.geometric (𝟙 C.test)
  rw [(ha.eq_minuscule hmin).trans hμ, scalar_power_one] at h
  intro he
  rw [he, map_one] at h
  exact lineMatrixNonunit _ (leg_inc_injective C.test) V W C.test.uniformizer
    (IsLocalization.Away.algebraMap_isUnit (S := C.test.K) (C.test.inc C.test.ξ)).unit_spec.symm
    (period_parameter_nonunit C) h.symm

-- Extend the substitution by the first projection, a retraction of Δ.
private theorem diagonalTransport (T : LocalShtukaSpace Y D K) (full : K.K = ⊤)
    (z : AdicFrame (r := 1) C L Y ES D (𝓞 ℚ) C.test) :
    ∃ z' : AdicFrame (r := 1) C L Y ES D (𝓞 ℚ × 𝓞 ℚ) C.test,
      z'.b.arrow = z.b.arrow ∧ familyAdicIdeal U (𝓞 ℚ × 𝓞 ℚ) ≠ ⊤ ∧
      Nonempty (AdicTransport (r := 1) ES (Algebra.ofId (𝓞 ℚ) (𝓞 ℚ × 𝓞 ℚ)) (𝟙 C.test) z' z) ∧
      (adicSpecialization (r := 1) (D' := D) C L ES (𝓞 ℚ) T full).app z =
        (adicSpecialization (r := 1) (D' := D) C L ES (𝓞 ℚ × 𝓞 ℚ) T full).app z' := by
  let π := AlgHom.fst (𝓞 ℚ) (𝓞 ℚ) (𝓞 ℚ)
  let Δ := Algebra.ofId (𝓞 ℚ) (𝓞 ℚ × 𝓞 ℚ)
  obtain ⟨u, hu⟩ := z.u.restrict π
  have he : z.u.u = u.u.comp (LocalDisc.baseChange ℚ ℚ v Δ) := by
    rw [hu, RingHom.comp_assoc, ← LocalDisc.baseChange_comp,
      show π.comp Δ = AlgHom.id _ _ from AlgHom.ext fun x => π.commutes x,
      LocalDisc.baseChange_id, RingHom.comp_id]
  obtain ⟨X, a, M, F, ⟨h⟩⟩ := adic_change_exists Δ z u he
  refine ⟨AdicFrame.mk (r := 1) z.b z.B X a u M F, rfl, sourceProper u, ⟨h⟩, ?_⟩
  have hp := adic_specializes_change T full h
  rw [show (𝟙 C.test : LegMap C.test C.test).arrow = 𝟙 C.test from rfl, op_id,
    T.sht.obj.map_id, id_apply] at hp
  exact hp

-- Once the pole gives the two framings, the bound alone rules out the
-- identity modification. The ordinary frame uses the lattice comparison.
private theorem degreeOneAdicOfFrames (T : LocalShtukaSpace Y D K) (full : K.K = ⊤)
    (z : AdicFrame C L Y ES D (𝓞 ℚ) C.test) (hz : z.b.arrow = 𝟙 C.test)
    (hμ : D.μ = fun _ => 1) {B : FrobeniusSpecialization J z.a}
    {M : CyclicBKF L B} (E : CyclicComparison C Y ES M)
    (hpair : ∃ β, FramesPair C Y D E.pair β) :
    ∃ z' : AdicFrame C L Y ES D (𝓞 ℚ × 𝓞 ℚ) C.test,
      z'.b.arrow = 𝟙 C.test ∧ map (Y.expand C.test) z.framed.chart.β ≠ 1 ∧
      z.u.u = z.B.fromC.comp (J.i 1) ∧
      z.u.u (familyDivisionFactor G v v (𝓞 ℚ) 1) ≠ 0 ∧
      z.B.weakIdeal ≠ ⊤ ∧ familyAdicIdeal U (𝓞 ℚ × 𝓞 ℚ) ≠ ⊤ ∧
      (∃ i s m, z.column i s m ≠ 0) ∧
      Nonempty (AdicTransport ES (Algebra.ofId (𝓞 ℚ) (𝓞 ℚ × 𝓞 ℚ)) (𝟙 C.test) z' z) ∧
      (adicSpecialization C L ES (𝓞 ℚ) T full).app z =
        (adicSpecialization C L ES (𝓞 ℚ × 𝓞 ℚ) T full).app z' ∧
      Nonempty (CyclicFraming C Y D M) := by
  obtain ⟨z', hz', hp, ht, he⟩ := diagonalTransport T full z
  have hmin : LegMinuscule D.μ :=
    ⟨D.dominant, 0, fun i => Or.inr (congrFun hμ i)⟩
  have hu := z.u.restriction
  rw [Algebra.ofId_self, LocalDisc.baseChange_id, RingHom.comp_id] at hu
  obtain ⟨β, hβ⟩ := hpair
  let := M.action
  exact ⟨z', hz'.trans hz, adicLineNonidentity (C := C) (rationalIndices v).2 hμ hmin z.framed.chart,
    hu, firstNonzero hz z.u, weakProper z.B, hp, adicColumnSurvives z, ht, he,
    ⟨⟨E.toCyclicEnd, (E.matchFrames D).symm ⟨β, hβ⟩⟩⟩⟩

end DegreeOneAdic

/-- Paper: Complete Proposition IV.2.8.3.1 and Example IV.2.9.1.1, p. 438.
The degree-one line with b = p⁻¹ has a nonidentity modification. The
diagonal change of parameters A → A × A transports its framing and
preserves its specialized point at full integral level. -/
theorem adic_space_witness_nontrivial (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (P : DeRhamPeriods p)
      (C : PeriodPoint P) (U : DivisionTower G v v p) (J : PeriodEvaluation P U)
      (L : CyclicFactors J) (Y : LegCurve p) (ES : LegEndSystem Y)
      (D : ShtukaDatum p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)))
      (K : TateLevel p (1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)))
      (T : LocalShtukaSpace Y D K) (full : K.K = ⊤)
      (z : AdicFrame C L Y ES D (𝓞 ℚ) C.test)
      (z' : AdicFrame C L Y ES D (𝓞 ℚ × 𝓞 ℚ) C.test),
      D.b = GeneralLinearGroup.scalar _
        (Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _))⁻¹ ∧
      D.HasDegree 1 ∧ D.μ = (fun _ => 1) ∧ LegMinuscule D.μ ∧
      z.b.arrow = 𝟙 C.test ∧ z'.b.arrow = 𝟙 C.test ∧
      map (Y.expand C.test) z.framed.chart.β ≠ 1 ∧
      z.u.u = z.B.fromC.comp (J.i 1) ∧
      z.u.u (familyDivisionFactor G v v (𝓞 ℚ) 1) ≠ 0 ∧
      z.B.weakIdeal ≠ ⊤ ∧ familyAdicIdeal U (𝓞 ℚ × 𝓞 ℚ) ≠ ⊤ ∧
      (∃ i s m, z.column i s m ≠ 0) ∧
      Nonempty (AdicTransport ES (Algebra.ofId (𝓞 ℚ) (𝓞 ℚ × 𝓞 ℚ)) (𝟙 C.test) z' z) ∧
      (adicSpecialization C L ES (𝓞 ℚ) T full).app z =
        (adicSpecialization C L ES (𝓞 ℚ × 𝓞 ℚ) T full).app z' ∧
      ∃ (a : AdicExtensionAt z.X v v U.hw) (B : FrobeniusSpecialization J a) (M : CyclicBKF L B),
        Nonempty (CyclicFraming C Y D M) ∧ Nonempty (CyclicComparison C Y ES M) := by
  obtain ⟨g, c, G, v, P, U, J, _⟩ := period_specialization_witness p
  obtain ⟨C⟩ := complexPeriodPoint P
  obtain ⟨L⟩ := cyclicFactors_exist J
  let n := 1 * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)
  let D : ShtukaDatum p n := ⟨GeneralLinearGroup.scalar _
    (Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _))⁻¹,
    fun _ => 1, fun _ _ _ => le_rfl⟩
  have hdegree : D.HasDegree 1 := by
    refine ⟨1, ?_⟩
    dsimp only [D]
    have hn : n = 1 := (rationalIndices v).2
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, hn, pow_one,
      zpow_neg_one, Units.val_one, map_one, mul_one]
    rfl
  have hmin : LegMinuscule D.μ := ⟨D.dominant, 0, fun _ => Or.inr rfl⟩
  obtain ⟨K, full⟩ := integralLevel_exists p n
  obtain ⟨W⟩ := relativeWitt_exists (C := C) L (𝟙 C.test)
  obtain ⟨u, hu⟩ := familySubstitution_base W
  obtain ⟨M⟩ := familyCyclic_exists u (poleLineExtension U)
  obtain ⟨B⟩ := specializeFrobenius J (poleLineExtension U)
  obtain ⟨N⟩ := specializeOrdinary L B
  obtain ⟨d₀, hd₀, hparam₀, e, x, hx, hF⟩ := ordinaryPoleCoordinate N
  let d := periodWittAt C d₀
  have hd := relativePoleFromOrdinary u d₀ hd₀
  obtain ⟨d', hd', hparam'⟩ := relativePoleParameter u
  have hparam : Ideal.span {d} = Ideal.span {C.test.ξ} := by
    have he : d = d' := (relativeBase W).1 (hd.trans hd'.symm)
    rw [he]
    exact hparam'
  obtain ⟨Y, ES, ⟨T⟩, E, ⟨a⟩⟩ := poleLineAnalyticPeriods C L D K N d₀ hparam₀ x e hx hF
  obtain ⟨a'⟩ := poleLinePeriodsOfComparison E d₀ x e hx hF a
  obtain ⟨F⟩ := poleFamilyFrame M D rfl rfl d hd hparam a'
  let z := AdicFrame.mk (𝟙 C.test) W (poleAdicLine G v).toShtuka (poleLineExtension U) u M F
  have hpair := ordinaryPoleFrames D rfl rfl N E
  obtain ⟨z', hz', hne, hsub, hnonzero, hweak, hproper, hcolumn, htransport, hpoint, hframe⟩ :=
    degreeOneAdicOfFrames T full z rfl rfl E hpair
  exact ⟨g, c, G, v, P, C, U, J, L, Y, ES, D, K, T, full, z, z', rfl, hdegree, rfl, hmin,
    rfl, hz', hne, hsub, hnonzero, hweak, hproper, hcolumn, htransport, hpoint,
    poleLineExtension U, B, N, hframe, ⟨E⟩⟩

end Witnesses

end Masullo.PartIV.Shtukas
