module

public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion

/-!
# Pullback on complex points and integral Betti cohomology

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. These pullbacks on singular
cochains and cohomology are used in the étale comparison and in the
single-arrow comparison over the Laurent series ring.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADI.Scholze

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {X Y Z : Over Base(N)}

/-! ### Continuity in the classical chart topology -/

section Charts

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "loc(" r ")" => CommRingCat.of (Localization.Away r)
local notation "away(" A ", " r ")" =>
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))

variable {A : CommRingCat.{0}} {W : Scheme.{0}}

/-- A principal neighborhood of any complex point maps into an affine open of the target. -/
private theorem bpb347_chart (a : Spec A ⟶ W) (x : pt ⟶ Spec A) :
    ∃ (R : CommRingCat.{0}) (j : Spec R ⟶ W) (_ : IsOpenImmersion j)
      (r : A), (Scheme.Spec.preimage x).unop.hom r ≠ 0 ∧
      ∃ d : Spec loc(r) ⟶ Spec R, d ≫ j = away(A, r) ≫ a := by
  let y : PrimeSpectrum A := PrimeSpectrum.comap (Scheme.Spec.preimage x).unop.hom
    (⟨⊥, inferInstance⟩ : PrimeSpectrum ℂ)
  let U := W.affineCover
  let k := U.idx (a y)
  let j := U.f k
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U.f k))
  have hy : y ∈ a ⁻¹ᵁ j.opensRange := U.covers (a y)
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((a ⁻¹ᵁ j.opensRange).isOpen.mem_nhds hy)
  have hi : Set.range ⇑(away(A, r) ≫ a) ⊆ Set.range ⇑j := by
    rintro _ ⟨z, rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨z, rfl⟩
  have hl := IsOpenImmersion.lift_fac j (away(A, r) ≫ a) hi
  exact ⟨_, j, hj, r, hr, _, hl⟩

/-- Evaluation on a principal open is continuous, since the denominator is nonzero there. -/
private theorem bpb347_eval {T : Type} [TopologicalSpace T] (r : A)
    (e : T → (A →+* ℂ)) (he : ∀ t, IsUnit (e t r)) (hc : ∀ a, Continuous fun t => e t a)
    (z : Localization.Away r) :
    Continuous fun t => IsLocalization.Away.lift r (he t) z := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
  refine ((hc a).div ((hc r).pow n) (fun t => pow_ne_zero _ (he t).ne_zero)).congr ?_
  intro t
  apply (div_eq_iff (pow_ne_zero n (he t).ne_zero)).mpr
  have h := congrArg (IsLocalization.Away.lift (S := Localization.Away r) r (he t)) ha
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  exact h.symm

/-- A continuous family in affine coordinates stays continuous in the chart topology. -/
private theorem bpb347_intoChart {T : Type} [TopologicalSpace T] (g : W ⟶ pt)
    (j : Spec A ⟶ W) [hj : IsOpenImmersion j] (u : T → (pt ⟶ Spec A))
    (hu : ∀ t, (u t ≫ j) ≫ g = 𝟙 pt)
    (hc : ∀ a : A, Continuous fun t => (Scheme.Spec.preimage (u t)).unop.hom a) :
    @Continuous _ _ _ (complexPointTopology g)
      (fun t => (⟨u t ≫ j, hu t⟩ : ComplexPointSet g)) := by
  let β := (Scheme.Spec.preimage (j ≫ g)).unop
  have hβ : j ≫ g = Spec.map β := (Scheme.Spec.map_preimage (j ≫ g)).symm
  let v (t : T) : ComplexPointSet (Spec.map β) :=
    ⟨u t, by rw [← hβ, ← Category.assoc, hu]⟩
  have hv : @Continuous T _ _ (TopologicalSpace.induced (affineComplexEval β) Pi.topologicalSpace)
      v := continuous_induced_rng.mpr (continuous_pi hc)
  let := TopologicalSpace.induced (affineComplexEval β) Pi.topologicalSpace
  let := complexPointTopology g
  let w (p : ComplexPointSet (Spec.map β)) : ComplexPointSet g :=
    ⟨p.1 ≫ j, by rw [Category.assoc, hβ, p.2]⟩
  have hw : Continuous w := continuous_iff_coinduced_le.mpr
    (le_iSup_of_le A (le_iSup_of_le β (le_iSup_of_le j
      (le_iSup_of_le hβ (le_iSup_of_le hj le_rfl)))))
  exact hw.comp hv

/-- On the part of the source where `r` does not vanish, lift each point to the
principal open and apply the morphism there. -/
private theorem bpb347_local {T : Type} [TopologicalSpace T] (g : W ⟶ pt)
    (a : Spec A ⟶ W) (r : A) (R : CommRingCat.{0}) (j : Spec R ⟶ W) [IsOpenImmersion j]
    (d : Spec loc(r) ⟶ Spec R) (hd : d ≫ j = away(A, r) ≫ a)
    (u : T → (pt ⟶ Spec A)) (hu : ∀ t, (u t ≫ a) ≫ g = 𝟙 pt)
    (hr : ∀ t, (Scheme.Spec.preimage (u t)).unop.hom r ≠ 0)
    (hc : ∀ b : A, Continuous fun t => (Scheme.Spec.preimage (u t)).unop.hom b) :
    @Continuous _ _ _ (complexPointTopology g)
      (fun t => (⟨u t ≫ a, hu t⟩ : ComplexPointSet g)) := by
  let e (t : T) := (Scheme.Spec.preimage (u t)).unop.hom
  have he (t : T) : IsUnit (e t r) := isUnit_iff_ne_zero.mpr (hr t)
  let p (t : T) : pt ⟶ Spec loc(r) :=
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift r (he t)))
  have hp (t : T) : p t ≫ away(A, r) = u t := by
    dsimp only [p]
    rw [← Spec.map_comp]
    refine Eq.trans ?_ (Scheme.Spec.map_preimage (u t))
    exact congrArg (Spec.map (R := A) (S := CommRingCat.of ℂ))
      (CommRingCat.hom_ext (IsLocalization.Away.lift_comp r (he t)) :
        _ = (Scheme.Spec.preimage (u t)).unop)
  have hw (t : T) : (p t ≫ d) ≫ j = u t ≫ a := by
    rw [Category.assoc, hd, ← Category.assoc, hp]
  have hp' (t : T) : Scheme.Spec.preimage (p t) =
      (CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away r) r (he t))).op :=
    Scheme.Spec.preimage_map _
  let := complexPointTopology g
  have h := bpb347_intoChart g j (fun t => p t ≫ d)
    (fun t => by rw [hw, hu]) (fun b => by
      simp only [CategoryTheory.Functor.preimage_comp, hp']
      exact bpb347_eval r e he hc ((Scheme.Spec.preimage d).unop.hom b))
  exact h.congr fun t => Subtype.ext (hw t)

/-- Postcomposition on complex points is continuous for arbitrary scheme morphisms. -/
private theorem bpb347_continuous {V : Scheme.{0}} {f : V ⟶ pt} {g : W ⟶ pt}
    (m : V ⟶ W) (hm : m ≫ g = f) :
    @Continuous _ _ (complexPointTopology f) (complexPointTopology g)
      (fun x => (⟨x.val ≫ m, by rw [Category.assoc, hm, x.property]⟩ : ComplexPointSet g)) := by
  refine continuous_iSup_dom.mpr fun A => continuous_iSup_dom.mpr fun α =>
    continuous_iSup_dom.mpr fun j => continuous_iSup_dom.mpr fun hj =>
    continuous_iSup_dom.mpr fun _ => continuous_coinduced_dom.mpr ?_
  let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
  let := complexPointTopology g
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨R, k, hk, r, hr, d, hd⟩ := bpb347_chart (j ≫ m) x.val
  have hc (b : A) : Continuous fun y => affineComplexEval α y b :=
    (continuous_apply b).comp (continuous_induced_dom (f := affineComplexEval α))
  let S := {y | affineComplexEval α y r ≠ 0}
  have hs : IsOpen S := isOpen_ne_fun (hc r) continuous_const
  apply (continuousWithinAt_iff_continuousAt (hs.mem_nhds (show x ∈ S from hr))).mp
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show x ∈ S from hr)).mpr
  have he (y : S) : (y.val.val ≫ j ≫ m) ≫ g = 𝟙 pt := by
    rw [Category.assoc, Category.assoc, hm, hj, y.val.property]
  have h := bpb347_local g (j ≫ m) r R k d hd (fun y : S => y.val.val) he
    (fun y => y.property) (fun b => (hc b).comp continuous_subtypeVal)
  exact (h.congr fun y => Subtype.ext (Category.assoc y.val.val j m).symm).continuousAt

end Charts

section Betti

local notation "bc(" N ")" => Over.pullback (Spec.map (CommRingCat.ofHom (bettiToComplex N)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The map of complex points
induced by the base change of the morphism to `ℂ`. -/
def complexPointsMap (f : X ⟶ Y) : complexPoints X.hom ⟶ complexPoints Y.hom :=
  letI bpb347_sourceTopology := complexPointTopology ((bc(N)).obj X).hom
  letI bpb347_targetTopology := complexPointTopology ((bc(N)).obj Y).hom
  @TopCat.ofHom _ _ bpb347_sourceTopology bpb347_targetTopology
    ⟨_, bpb347_continuous _ (Over.w ((bc(N)).map f))⟩

/-- Evaluation on a point is postcomposition by the base-changed morphism. -/
theorem complexPointsMap_apply (f : X ⟶ Y) (x : complexPoints X.hom) :
    (complexPointsMap f x).val = x.val ≫ ((bc(N)).map f).left := by rfl

theorem complexPointsMap_id : complexPointsMap (𝟙 X) = 𝟙 _ := by
  refine TopCat.ext fun x => Subtype.ext ?_
  rw [complexPointsMap_apply, CategoryTheory.Functor.map_id, Over.id_left]
  exact Category.comp_id _

theorem complexPointsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexPointsMap (f ≫ g) = complexPointsMap f ≫ complexPointsMap g := by
  refine TopCat.ext fun x => Subtype.ext ?_
  change (complexPointsMap (f ≫ g) x).val = (complexPointsMap g (complexPointsMap f x)).val
  rw [complexPointsMap_apply, complexPointsMap_apply, complexPointsMap_apply,
    CategoryTheory.Functor.map_comp, Over.comp_left, Category.assoc]

local notation "Sing" => CategoryTheory.Functor.obj
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)) (ModuleCat.of ℤ ℤ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Singular cochains pull back
by precomposition with the induced map of integral singular chains. -/
@[expose] def singularPullback {U V : TopCat.{0}} (f : U ⟶ V) :
    singularCochainComplexInt V ⟶ singularCochainComplexInt U :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (((Sing).map f).f n).hom.dualMap) (by
    intro n
    dsimp only [singularCochainComplexInt, CochainComplex.of]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun p => LinearMap.ext fun x => ?_)
    exact congrArg p (congrArg (fun m => m.hom x) (((Sing).map f).comm (n + 1) n)))

theorem singularPullback_id {U : TopCat.{0}} : singularPullback (𝟙 U) = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  change ModuleCat.ofHom (((Sing).map (𝟙 U)).f n).hom.dualMap = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem singularPullback_comp {U V W : TopCat.{0}} (f : U ⟶ V) (g : V ⟶ W) :
    singularPullback (f ≫ g) = singularPullback g ≫ singularPullback f := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  change ModuleCat.ofHom (((Sing).map (f ≫ g)).f n).hom.dualMap = _
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Integral Betti pullback
`Hⁱ(Y(ℂ), ℤ) → Hⁱ(X(ℂ), ℤ)`, including the zero groups in negative degrees. -/
@[expose] def bettiPullback (i : ℤ) (f : X ⟶ Y) :
    bettiCoh Y.hom i →ₗ[ℤ] bettiCoh X.hom i :=
  match i with
  | .ofNat n => (HomologicalComplex.homologyMap (singularPullback (complexPointsMap f)) n).hom
  | .negSucc _ => 0

theorem bettiPullback_id (i : ℤ) : bettiPullback i (𝟙 X) = LinearMap.id := by
  cases i with
  | ofNat n =>
    rw [bettiPullback, complexPointsMap_id, singularPullback_id, HomologicalComplex.homologyMap_id]
    rfl
  | negSucc n => exact LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _

theorem bettiPullback_comp (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    bettiPullback i (f ≫ g) = bettiPullback i f ∘ₗ bettiPullback i g := by
  cases i with
  | ofNat n =>
    rw [bettiPullback, complexPointsMap_comp, singularPullback_comp, HomologicalComplex.homologyMap_comp]
    rfl
  | negSucc n => exact LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _

end Betti

end Masullo.Complete.BettiLattices
