module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightClosure
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Cover_Imports

/-!
# The two split points cover the integral Gaussian model

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. Over `𝒪[ℂ₃]`, where `2` is a unit, the two points
`z ↦ ±i` of the integral model `Spec ℤ[1/2][z]/(z² + 1) ×_{ℤ[1/2]} Spec 𝒪[ℂ₃]` are open immersions
that cover it (`splitPoint_isOpenImmersion`, `splitPoint_cover`): the tensor product splits as a
product of two copies of `𝒪[ℂ₃]` along the idempotents `(1 ∓ i z)/2`. Consequently the rigid chart
maps of the two split points, from the formal generic fibre of the point to that of the Gaussian
model, are open immersions (`splitMap_isOpenImmersion`) that are jointly surjective
(`splitMap_cover`). The comparison passes through an exposed two-chart model of the Gaussian scheme
whose charts are the chart of the point placed by the two split points.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

section SplitAlgebra

variable {B O : Type} [CommRing B] [CommRing O] [Algebra B O]

local notation "G" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B)
local notation "R'" => G ⊗[B] O

/-- The coordinate `z ⊗ 1`. -/
private def zc : R' := AdjoinRoot.root _ ⊗ₜ[B] (1 : O)

private def ιc : O →+* R' := Algebra.TensorProduct.includeRight.toRingHom

private theorem zc_sq : zc (B := B) (O := O) * zc = -1 := by
  rw [zc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_two]
  have h : (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B)) ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial B)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [h, TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]

/-- The point `z ↦ r`, as a `B`-algebra map on the tensor product. -/
private def psi (r : O) (hr : r ^ 2 + 1 = 0) : R' →ₐ[B] O :=
  Algebra.TensorProduct.lift (AdjoinRoot.liftAlgHom _ (Algebra.ofId B O) r (by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
      exact hr))
    (AlgHom.id B O) (fun _ _ => Commute.all _ _)

private theorem psi_zc (r : O) (hr : r ^ 2 + 1 = 0) : psi r hr (zc (B := B)) = r := by
  rw [psi, zc, Algebra.TensorProduct.lift_tmul, map_one, mul_one, AdjoinRoot.liftAlgHom_root]

private theorem psi_ι (r : O) (hr : r ^ 2 + 1 = 0) (a : O) : psi r hr (ιc (B := B) a) = a := by
  change psi r hr (1 ⊗ₜ a) = a
  rw [psi, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.id_apply]

/-- Every element of the tensor product satisfies a property closed under sums and products
that holds on `O` and on `z ⊗ 1`. -/
private theorem induction_R' {P : R' → Prop} (hι : ∀ a, P (ιc a)) (hz : P zc)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) (t : R') :
    P t := by
  have h0 : P 0 := by simpa only [map_zero] using hι 0
  have hG : ∀ s : G, P (s ⊗ₜ[B] (1 : O)) := by
    intro s
    induction s using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on with
      | C b =>
        rw [AdjoinRoot.mk_C, show (AdjoinRoot.of _ b : G) = algebraMap B G b from rfl,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        exact hι _
      | add p q hp hq =>
        rw [map_add, TensorProduct.add_tmul]
        exact hadd _ _ hp hq
      | monomial n b h =>
        rw [show Polynomial.C b * Polynomial.X ^ (n + 1) =
            (Polynomial.C b * Polynomial.X ^ n) * Polynomial.X by ring, map_mul, AdjoinRoot.mk_X,
          show (1 : O) = 1 * 1 from
          (mul_one 1).symm, ← Algebra.TensorProduct.tmul_mul_tmul]
        exact hmul _ _ h hz
  induction t using TensorProduct.inductionOn with
  | tmul s a =>
    rw [show s ⊗ₜ[B] a = (s ⊗ₜ[B] (1 : O)) * ιc a by
      change _ = (s ⊗ₜ[B] (1 : O)) * (1 ⊗ₜ a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact hmul _ _ (hG s) (hι a)
  | add x y hx hy => exact hadd _ _ hx hy

/-- The idempotent `(1 - r z) / 2` supported at the point `z ↦ r`. -/
private def idem (h2 : IsUnit (2 : O)) (r : O) : R' := ιc (B := B) (↑h2.unit⁻¹ : O) * (1 - ιc r * zc)

private theorem idem_mul (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0) (t : R') :
    idem h2 r * t = ιc (psi r hr t) * idem h2 r := by
  induction t using induction_R' with
  | hι a => rw [psi_ι, mul_comm]
  | hz =>
    have hz2 := zc_sq (B := B) (O := O)
    have hr' : ιc (B := B) r * ιc r + 1 = 0 := by
      rw [← map_mul, ← map_one (ιc (B := B)), ← map_add, ← pow_two, hr, map_zero]
    rw [psi_zc, idem]
    linear_combination (-(ιc (B := B) (↑h2.unit⁻¹ : O) * ιc r)) * hz2 +
      (ιc (B := B) (↑h2.unit⁻¹ : O) * zc) * hr'
  | hadd x y hx hy => rw [mul_add, hx, hy, map_add, map_add, add_mul]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul, map_mul]

private theorem psi_idem (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0) : psi r hr (idem (B := B) h2 r) = 1 := by
  rw [idem, map_mul, map_sub, map_one, map_mul, psi_ι, psi_ι, psi_zc]
  have h : (1 : O) - r * r = 2 := by linear_combination -hr
  rw [h, IsUnit.val_inv_mul]

private theorem idem_isIdempotent (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0) :
    IsIdempotentElem (idem (B := B) h2 r) := by
  change idem h2 r * idem h2 r = idem h2 r
  rw [idem_mul h2 r hr, psi_idem, map_one, one_mul]

private theorem idem_add_idem (h2 : IsUnit (2 : O)) (r : O) : idem (B := B) h2 r + idem h2 (-r) = 1 := by
  rw [idem, idem, map_neg, ← mul_add]
  have h : (1 - ιc (B := B) r * zc) + (1 - -ιc r * zc) = ιc 2 := by
    rw [map_ofNat]; ring
  rw [h, ← map_mul, IsUnit.val_inv_mul, map_one]

/-- The point `z ↦ r` exhibits `O` as the localization of the tensor product at the
idempotent `(1 - r z) / 2`. -/
private theorem psi_isLocalization (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0) :
    letI := (psi (B := B) r hr).toRingHom.toAlgebra
    IsLocalization.Away (idem (B := B) h2 r) O := by
  let := (psi (B := B) r hr).toRingHom.toAlgebra
  refine IsLocalization.away_of_isIdempotentElem_of_mul (idem_isIdempotent h2 r hr)
    (fun x y => ⟨fun h => ?_, fun h => ?_⟩) (fun a => ⟨ιc a, psi_ι r hr a⟩)
  · change psi r hr x = psi r hr y at h
    rw [idem_mul h2 r hr, idem_mul h2 r hr, h]
  · have h' := congrArg (psi r hr) h
    rwa [map_mul, map_mul, psi_idem, one_mul, one_mul] at h'

end SplitAlgebra

section SplitScheme

open AlgebraicGeometry

variable {B O : Type} [CommRing B] [CommRing O] [Algebra B O]

local notation "G" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B)
local notation "Yp" => pullback (Spec.map (CommRingCat.ofHom (algebraMap B G)))
  (Spec.map (CommRingCat.ofHom (algebraMap B O)))

/-- The point `z ↦ r` of `Spec G ×_{Spec B} Spec O`. -/
private def splitSpec (r : O) (hr : r ^ 2 + 1 = 0) : Spec (CommRingCat.of O) ⟶ Yp :=
  Spec.map (CommRingCat.ofHom (psi (B := B) r hr).toRingHom) ≫ (pullbackSpecIso B G O).inv

private theorem splitSpec_isOpenImmersion (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0) :
    IsOpenImmersion (splitSpec (B := B) r hr) := by
  let := (psi (B := B) r hr).toRingHom.toAlgebra
  have := psi_isLocalization (B := B) h2 r hr
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (G ⊗[B] O) O))) :=
    IsOpenImmersion.of_isLocalization (idem h2 r)
  exact IsOpenImmersion.comp _ _

private theorem splitSpec_fst (r : O) (hr : r ^ 2 + 1 = 0) :
    splitSpec (B := B) r hr ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      ((psi (B := B) r hr).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) := by
  rw [splitSpec, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  rfl

private theorem splitSpec_snd (r : O) (hr : r ^ 2 + 1 = 0) :
    splitSpec (B := B) r hr ≫ pullback.snd _ _ = 𝟙 _ := by
  rw [splitSpec, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact psi_ι r hr a

private theorem splitSpec_cover (h2 : IsUnit (2 : O)) (r : O) (hr : r ^ 2 + 1 = 0)
    (hr' : (-r) ^ 2 + 1 = 0) (y : ↑(Yp : Scheme.{0})) :
    y ∈ Set.range (splitSpec (B := B) r hr) ∨ y ∈ Set.range (splitSpec (B := B) (-r) hr') := by
  set y' := (pullbackSpecIso B G O).hom y
  have hy : (pullbackSpecIso B G O).inv y' = y := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have hmem (t : O) (ht : t ^ 2 + 1 = 0) (h : idem (B := B) h2 t ∉ y'.asIdeal) :
      y ∈ Set.range (splitSpec (B := B) t ht) := by
    let := (psi (B := B) t ht).toRingHom.toAlgebra
    have := psi_isLocalization (B := B) h2 t ht
    have hr := PrimeSpectrum.localization_away_comap_range O (idem (B := B) h2 t)
    obtain ⟨q, hq⟩ : y' ∈ Set.range (PrimeSpectrum.comap (algebraMap (G ⊗[B] O) O)) := by
      rw [hr]
      exact h
    refine ⟨q, ?_⟩
    change (pullbackSpecIso B G O).inv
      (Spec.map (CommRingCat.ofHom (algebraMap (G ⊗[B] O) O)) (show Spec (CommRingCat.of O) from q)) = y
    rw [← hy]
    exact congrArg _ hq
  by_cases h : idem (B := B) h2 r ∈ y'.asIdeal
  · right
    refine hmem (-r) hr' fun h' => y'.isPrime.ne_top ?_
    rw [Ideal.eq_top_iff_one, ← idem_add_idem h2 r]
    exact Ideal.add_mem _ h h'
  · exact Or.inl (hmem r hr h)

end SplitScheme

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local instance coverPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section SplitPoints

open AlgebraicGeometry
open scoped NormedField Valued
open Masullo.Foundations.PrismaticSite

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable (d : PeriodData 2 three)

local notation "O₃" => 𝒪[ℂ_[3]]

private theorem splitPoint_snd (r : O₃) (hr : r ^ 2 + 1 = 0) :
    splitPoint d r hr ≫ pullback.snd _ _ = 𝟙 _ :=
  splitPoint_over d r hr

/-- The base ring map read off from `base d`. -/
@[instance_reducible] private def baseAlg : Algebra B₂ O₃ := (Spec.preimage (base d)).hom.toAlgebra

private theorem pointRing_comp_of (r : O₃) (hr : r ^ 2 + 1 = 0) :
    (pointRing d r hr).comp (AdjoinRoot.of _) = (Spec.preimage (base d)).hom := by
  have h := pullback.condition (f := gaussian.hom) (g := base d)
  have h1 := congrArg (fun t => splitPoint d r hr ≫ t) h
  dsimp only at h1
  rw [← Category.assoc, ← Category.assoc, splitPoint_fst, splitPoint_snd,
    Category.id_comp] at h1
  change Spec.map (CommRingCat.ofHom (pointRing d r hr)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B₂ G(B₂))) = _ at h1
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
  have h2 := congrArg Spec.preimage h1
  rw [Spec.preimage_map] at h2
  rw [← h2]
  rfl

private theorem pointRing_eq (r : O₃) (hr : r ^ 2 + 1 = 0) :
    letI := baseAlg d
    pointRing d r hr = (psi (B := B₂) r hr).toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom := by
  let := baseAlg d
  apply AdjoinRoot.ringHom_ext
  · rw [pointRing_comp_of]
    refine RingHom.ext fun x => ?_
    change _ = psi r hr (AdjoinRoot.of _ x ⊗ₜ 1)
    rw [psi, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change _ = AdjoinRoot.liftAlgHom _ (Algebra.ofId B₂ O₃) r _ (algebraMap B₂ G(B₂) x)
    rw [AlgHom.commutes]
    rfl
  · rw [pointRing_root]
    exact (psi_zc r hr).symm

private theorem base_eq :
    letI := baseAlg d
    base d = Spec.map (CommRingCat.ofHom (algebraMap B₂ O₃)) :=
  (Spec.map_preimage (base d)).symm

private theorem congrHom_inv_fst {X₁ X₂ S T : Scheme.{0}} (f : X₁ ⟶ S) {g g' : X₂ ⟶ S}
    (h : g = g') (k : T ⟶ pullback f g') :
    (k ≫ (pullback.congrHom rfl h).inv) ≫ pullback.fst f g = k ≫ pullback.fst f g' := by
  subst h
  simp

private theorem congrHom_inv_snd {X₁ X₂ S T : Scheme.{0}} (f : X₁ ⟶ S) {g g' : X₂ ⟶ S}
    (h : g = g') (k : T ⟶ pullback f g') :
    (k ≫ (pullback.congrHom rfl h).inv) ≫ pullback.snd f g = k ≫ pullback.snd f g' := by
  subst h
  simp

/-- The identification of the integral Gaussian model with the abstract fibre product. -/
private def gaussianCongr :
    letI := baseAlg d
    pullback (Spec.map (CommRingCat.ofHom (algebraMap B₂ G(B₂))))
      (Spec.map (CommRingCat.ofHom (algebraMap B₂ O₃))) ≅ pullback gaussian.hom (base d) :=
  letI := baseAlg d
  (pullback.congrHom (f₁ := gaussian.hom) rfl (base_eq d)).symm

private theorem splitPoint_eq (r : O₃) (hr : r ^ 2 + 1 = 0) :
    letI := baseAlg d
    splitPoint d r hr = splitSpec (B := B₂) r hr ≫ (gaussianCongr d).hom := by
  let := baseAlg d
  apply pullback.hom_ext
  · rw [splitPoint_fst]
    refine Eq.trans ?_ (congrHom_inv_fst gaussian.hom (base_eq d) (splitSpec (B := B₂) r hr)).symm
    have e1 := splitSpec_fst (B := B₂) (O := O₃) r hr
    rw [← pointRing_eq] at e1
    exact e1.symm
  · rw [splitPoint_snd]
    refine Eq.trans ?_ (congrHom_inv_snd gaussian.hom (base_eq d) (splitSpec (B := B₂) r hr)).symm
    exact (splitSpec_snd (B := B₂) (O := O₃) r hr).symm

/-- Paper: Complete I.3.5.3.2 c5, p. 104. A split point of the integral Gaussian model is an open
immersion. -/
theorem splitPoint_isOpenImmersion (r : O₃) (hr : r ^ 2 + 1 = 0) :
    IsOpenImmersion (splitPoint d r hr) := by
  let := baseAlg d
  have h2 : IsUnit (2 : O₃) :=
    AOmega.GaussianSplit.two_isUnit_O (AOmega.InvertMu.cyclo d) rfl
  have := splitSpec_isOpenImmersion (B := B₂) h2 r hr
  have hc : IsOpenImmersion (splitSpec (B := B₂) r hr ≫ (gaussianCongr d).hom) := inferInstance
  exact (splitPoint_eq d r hr) ▸ hc

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The split points with coordinates `r` and `-r` cover the
integral Gaussian model. -/
theorem splitPoint_cover (r : O₃) (hr : r ^ 2 + 1 = 0) (hr' : (-r) ^ 2 + 1 = 0)
    (y : ↑(pullback gaussian.hom (base d) : Scheme.{0})) :
    y ∈ Set.range (splitPoint d r hr) ∨ y ∈ Set.range (splitPoint d (-r) hr') := by
  let := baseAlg d
  have h2 : IsUnit (2 : O₃) :=
    AOmega.GaussianSplit.two_isUnit_O (AOmega.InvertMu.cyclo d) rfl
  rw [splitPoint_eq, splitPoint_eq]
  obtain ⟨z, rfl⟩ := (gaussianCongr d).hom.homeomorph.surjective y
  rcases splitSpec_cover (B := B₂) h2 r hr hr' z with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨w, (Scheme.Hom.comp_apply _ _ w).trans (congrArg _ hw)⟩
  · exact Or.inr ⟨w, (Scheme.Hom.comp_apply _ _ w).trans (congrArg _ hw)⟩

end SplitPoints

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits PreAdicSpace
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

namespace ModelCover

variable (D : ModelCover p) (E : ModelCover q)

/-- A chart inclusion followed by the induced map of glued spaces is the chart inclusion of the
target, once the chart of the source is carried into a chart of the target over `f`. -/
theorem incl_map_of_patch [AlgebraicGeometry.IsProper q] (b : Side) (f : Y ⟶ Z) (hf : f ≫ q = p)
    (i : D.I) (k : E.I) (e : ((D.atlas b).U i).X ⟶ ((E.atlas b).U k).X)
    (he : ∀ {B : Test} (u : B.space.obj ⟶ ((D.atlas b).U i).X),
      ((D.atlas b).U i).alg u ≫ f = ((E.atlas b).U k).alg (u ≫ e)) :
    (D.atlas b).incl i ≫ (D.map E b f hf).hom = e ≫ (E.atlas b).incl k := by
  apply hom_ext_of_forall_exists_isOpenImmersion ((D.atlas b).U i).adic.isSheafy
  intro x
  obtain ⟨j, hj⟩ := (E.atlas b).cover (((D.atlas b).incl i ≫ (D.map E b f hf).hom).base x)
  obtain ⟨B, u, v, hu, hx, huv⟩ := Local.refineAt ((D.atlas b).U i).adic _ ((E.atlas b).incl j) hj
  have e₁ := (D.covered E b b f hf).over B.space.property u v (by rw [← Category.assoc]; exact huv)
  have e₂ : ((D.atlas b).U i).Along ((E.atlas b).U k) f u (u ≫ e) := Patch.Along.of_eq (he u)
  have e₃ := (E.atlas b).eq_of_match B.space.property (e₁.compare e₂)
  refine ⟨_, u, hu, hx, ?_⟩
  rw [huv, e₃, Category.assoc]

/-- The induced map only depends on the scheme map. -/
theorem map_congr_of_eq [AlgebraicGeometry.IsProper q] (b : Side) {f f' : Y ⟶ Z} (h : f = f')
    (hf : f ≫ q = p) (hf' : f' ≫ q = p) : D.map E b f hf = D.map E b f' hf' := by
  subst h
  rfl

/-- If a chart of a source model is carried by `f` onto a chart of a target model, then the induced
map from any other model of the source to any other model of the target is an open immersion
whose image contains the image of that target chart. -/
theorem isOpenImmersion_map_of_chart [AlgebraicGeometry.IsProper p]
    [AlgebraicGeometry.IsProper q] (D' : ModelCover p) (E' : ModelCover q) (b : Side)
    (f : Y ⟶ Z) (hf : f ≫ q = p) (i : D'.I) (k : E.I)
    (ε : ((D'.atlas b).U i).X ≅ ((E.atlas b).U k).X)
    (hi : ∀ x, x ∈ Set.range ((D'.atlas b).incl i).base)
    (he : ∀ {B : Test} (u : B.space.obj ⟶ ((D'.atlas b).U i).X),
      ((D'.atlas b).U i).alg u ≫ f = ((E.atlas b).U k).alg (u ≫ ε.hom)) :
    IsOpenImmersion (D.map E' b f hf).hom ∧
      ∀ z, ∃ y, (D.map E' b f hf).hom.base y =
        (E.map E' b (𝟙 Z) (Category.id_comp q)).hom.base (((E.atlas b).incl k).base z) := by
  let e := ε.hom
  have h := incl_map_of_patch D' E b f hf i k e he
  have e1 : D.map E' b f hf = D.map D' b (𝟙 Y) (Category.id_comp p) ≫ D'.map E b f hf ≫
      E.map E' b (𝟙 Z) (Category.id_comp q) := by
    rw [map_comp, map_comp]
    exact map_congr_of_eq _ _ _ (by rw [Category.id_comp, Category.comp_id]) _ _
  have hinc : PreAdicSpace.IsOpenImmersion ((D'.atlas b).incl i) := Atlas.incl_open _ _
  have hinc' : PreAdicSpace.IsOpenImmersion ((E.atlas b).incl k) := Atlas.incl_open _ _
  let g := PreAdicSpace.IsOpenImmersion.lift ((D'.atlas b).incl i) (𝟙 _) (fun y _ => hi y)
  have hg : g ≫ (D'.atlas b).incl i = 𝟙 _ := PreAdicSpace.IsOpenImmersion.lift_fac _ _ _
  have hg' : (D'.atlas b).incl i ≫ g = 𝟙 _ := by
    rw [← cancel_mono ((D'.atlas b).incl i), Category.assoc, hg, Category.comp_id,
      Category.id_comp]
  have : IsIso g := ⟨⟨(D'.atlas b).incl i, hg, hg'⟩⟩
  have hm : (D'.map E b f hf).hom = g ≫ e ≫ (E.atlas b).incl k := by
    rw [← h, ← Category.assoc, hg, Category.id_comp]
  have hD : IsIso (D.map D' b (𝟙 Y) (Category.id_comp p)).hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map (D.iso D' b b).hom))
  have hE : IsIso (E.map E' b (𝟙 Z) (Category.id_comp q)).hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map (E.iso E' b b).hom))
  rw [e1, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hm]
  refine ⟨inferInstance, fun z => ?_⟩
  let φ := D.map D' b (𝟙 Y) (Category.id_comp p)
  let w := ((D'.atlas b).incl i).base ((inv e).base z)
  refine ⟨(inv φ.hom).base w, ?_⟩
  have key : inv e ≫ (D'.atlas b).incl i ≫ inv φ.hom ≫ φ.hom ≫ (g ≫ e ≫ (E.atlas b).incl k) ≫
      (E.map E' b (𝟙 Z) (Category.id_comp q)).hom =
      (E.atlas b).incl k ≫ (E.map E' b (𝟙 Z) (Category.id_comp q)).hom := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, reassoc_of% hg']
  have hz := congrArg (fun t => t.base z) key
  simp only [comp_base_apply] at hz
  exact hz

/-- The map from a model to a model of the base `Spec 𝒪[K]` itself, along the structure map. -/
@[expose] def toBase [AlgebraicGeometry.IsProper p]
    (T : ModelCover (𝟙 (Spec (CommRingCat.of 𝒪[K])))) (b : Side) :
    (D.atlas b).space ⟶ (T.atlas b).space :=
  D.map T b p (Category.comp_id p)

/-- A section of the structure map induces a section of the map to the model of the base. -/
theorem map_toBase [AlgebraicGeometry.IsProper p]
    (T : ModelCover (𝟙 (Spec (CommRingCat.of 𝒪[K])))) (b : Side)
    (f : Spec (CommRingCat.of 𝒪[K]) ⟶ Y) (hf : f ≫ p = 𝟙 _) :
    T.map D b f hf ≫ D.toBase T b = 𝟙 _ :=
  (T.map_comp D T b f p hf (Category.comp_id p)).trans
    ((T.map_congr_of_eq T b hf _ _).trans (T.map_id b))

end ModelCover

/-- The same affine chart, placed in another scheme by an open immersion. -/
@[expose] def ModelOpen.relocate (U : ModelOpen p) (j' : Spec (CommRingCat.of U.R) ⟶ Z)
    (hj' : AlgebraicGeometry.IsOpenImmersion j') (h' : j' ≫ q = sp (algebraMap 𝒪[K] U.R)) :
    ModelOpen q :=
  { U with j := j', opened := hj', base_eq := h' }

/-- On a relocated chart the algebraic map is the original one followed by the scheme map. -/
theorem ModelOpen.alg_relocate (U : ModelOpen p) (j' : Spec (CommRingCat.of U.R) ⟶ Z)
    (hj' : AlgebraicGeometry.IsOpenImmersion j') (h' : j' ≫ q = sp (algebraMap 𝒪[K] U.R))
    (g : Y ⟶ Z) (hj : U.j ≫ g = j') (b : Side) {B : Test}
    (u : B.space.obj ⟶ (U.window b).patch.X) :
    (U.window b).patch.alg u ≫ g = ((U.relocate j' hj' h').window b).patch.alg u := by
  subst hj
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- The algebraic map of a patch is unchanged by composing with the identity. -/
theorem Patch.alg_comp_identity (P : Patch Y) {B : Test} (u : B.space.obj ⟶ P.X) :
    P.alg (u ≫ 𝟙 P.X) = P.alg u := by
  rw [Category.comp_id]

end Masullo.Foundations.PrismaticSite.Analytification

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu
open scoped NormedField Valued

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance gl2CoverSplitPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

local notation "O₃" => 𝒪[ℂ_[3]]

local instance coverField : NontriviallyNormedField (cyclo d).C := Cyclo.fieldC (cyclo d)
local instance coverUltra : IsUltrametricDist (cyclo d).C := Cyclo.ultra (cyclo d)
local instance coverComplete : CompleteSpace (cyclo d).C := Cyclo.complete (cyclo d)
local instance coverExtension : NormedAlgebra ℚ_[3] (cyclo d).C := Cyclo.extension (cyclo d)

section SplitCover

local notation "OC" => 𝒪[Cyclo.C (cyclo d)]

/-- The coordinate `r` or `-r` of a split point is a root of `X² + 1`. -/
theorem splitCoord_sq (r : O₃) (hr : r ^ 2 + 1 = 0) (b : Bool) : (cond b r (-r)) ^ 2 + 1 = 0 := by
  cases b
  · rw [Bool.cond_false, neg_sq]; exact hr
  · exact hr

/-- `3` is a pseudo-uniformizer of `ℂ₃`. -/
theorem pseudoUniformizer_three :
    TauCeti.Huber.IsPseudoUniformizer ((((three).val : ℕ) : OC) : (cyclo d).C) := by
  rw [Subring.coe_natCast, TauCeti.Huber.isPseudoUniformizer_iff_norm_lt_one,
    ← map_natCast (algebraMap ℚ_[3] (cyclo d).C), norm_algebraMap']
  exact ⟨(map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (three).property.ne_zero), Padic.norm_p_lt_one⟩

/-- The single chart of the point `Spec 𝒪[ℂ₃]`. -/
private def pointOpen : ModelOpen (K := (cyclo d).C) (𝟙 (Spec (CommRingCat.of OC))) :=
  ModelOpen.ofFiniteType _ (((three).val : ℕ) : OC) (pseudoUniformizer_three d) (CommRingCat.of OC)
    (𝟙 _) (by rw [Category.id_comp]; exact (AlgebraicGeometry.Spec.map_id _).symm)

/-- The one-chart model of the point `Spec 𝒪[ℂ₃]`, with exposed chart. -/
private def pointCover : ModelCover (K := (cyclo d).C) (𝟙 (Spec (CommRingCat.of OC))) where
  I := Unit
  U _ := pointOpen d
  cover y := ⟨(), y, rfl⟩

/-- The chart of the integral Gaussian scheme at a split point: the chart of the point, placed
in the Gaussian scheme by the split point. -/
private def splitOpen (r : O₃) (hr : r ^ 2 + 1 = 0) (b : Bool) :
    ModelOpen (K := (cyclo d).C) (structureMap d gaussian.hom) :=
  (pointOpen d).relocate (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))
    (splitPoint_isOpenImmersion d (cond b r (-r)) (splitCoord_sq r hr b))
    ((splitPoint_over d _ _).trans (AlgebraicGeometry.Spec.map_id _).symm)

/-- The two-chart model of the integral Gaussian scheme, with charts the two split points. -/
private def splitCover (r : O₃) (hr : r ^ 2 + 1 = 0)
    (hcov : ∀ y, ∃ b : Bool, y ∈ Set.range (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))) :
    ModelCover (K := (cyclo d).C) (structureMap d gaussian.hom) where
  I := Bool
  U := splitOpen d r hr
  cover := hcov

end SplitCover

/-- The two split points with coordinates `r` and `-r` cover the integral Gaussian model. -/
theorem splitCoord_cover (r : O₃) (hr : r ^ 2 + 1 = 0)
    (y : ↑(Limits.pullback gaussian.hom (base d) : Scheme.{0})) :
    ∃ b : Bool, y ∈ Set.range (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b)) := by
  rcases splitPoint_cover d r hr (by rw [neg_sq]; exact hr) y with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

section SplitMaps

private theorem splitMap_open (r : O₃) (hr : r ^ 2 + 1 = 0)
    (hcov : ∀ y, ∃ b : Bool, y ∈ Set.range (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b)))
    (b : Bool) :
    letI := properStructure d gaussian.hom gp
    TauCeti.PreAdicSpace.IsOpenImmersion
        ((pointModel (cyclo d)).map
          (model d gaussian.hom gs) .formal (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))
          (splitPoint_over d _ _)).hom ∧
      ∀ z, ∃ y, ((pointModel (cyclo d)).map
          (model d gaussian.hom gs) .formal (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))
          (splitPoint_over d _ _)).hom.base y =
        ((splitCover d r hr hcov).map (model d gaussian.hom gs) .formal (𝟙 _)
          (Category.id_comp _)).hom.base ((((splitCover d r hr hcov).atlas .formal).incl b).base z) := by
  let := properStructure d gaussian.hom gp
  refine ModelCover.isOpenImmersion_map_of_chart _ (splitCover d r hr hcov) (pointCover d) _ .formal _ _
    () b (Iso.refl (((pointCover d).atlas Side.formal).U ()).X) (fun x => ?_) (fun u => ?_)
  · obtain ⟨⟨⟩, hx⟩ := ((pointCover d).atlas .formal).cover x
    exact hx
  · exact (ModelOpen.alg_relocate (pointOpen d) _ _ _ _ (Category.id_comp _) .formal u).trans
      (Patch.alg_comp_identity (((splitCover d r hr hcov).atlas .formal).U b) u).symm

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The rigid chart map of a split point is an open
immersion of the formal generic fibre of the point into that of the Gaussian model. -/
theorem splitMap_isOpenImmersion (r : O₃) (hr : r ^ 2 + 1 = 0) (b : Bool) :
    letI := properStructure d gaussian.hom gp
    TauCeti.PreAdicSpace.IsOpenImmersion
        ((pointModel (cyclo d)).map
          (model d gaussian.hom gs) .formal (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))
          (splitPoint_over d _ _)).hom :=
  (splitMap_open d r hr (splitCoord_cover d r hr) b).1

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The rigid chart maps of the two split points are jointly
surjective onto the formal generic fibre of the Gaussian model. -/
theorem splitMap_cover (r : O₃) (hr : r ^ 2 + 1 = 0) (x : (model d gaussian.hom gs).rigid.obj) :
    letI := properStructure d gaussian.hom gp
    ∃ (b : Bool) (y : (pointModel (cyclo d)).rigid.obj),
      ((pointModel (cyclo d)).map (model d gaussian.hom gs) .formal
        (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b)) (splitPoint_over d _ _)).hom.base y = x := by
  let := properStructure d gaussian.hom gp
  let hcov := splitCoord_cover d r hr
  let φ := (splitCover d r hr hcov).iso (model d gaussian.hom gs) .formal .formal
  obtain ⟨b, z, hz⟩ := ((splitCover d r hr hcov).atlas .formal).cover (φ.inv.hom.base x)
  obtain ⟨y, hy⟩ := (splitMap_open d r hr hcov b).2 z
  refine ⟨b, y, hy.trans ?_⟩
  rw [hz]
  have h1 := congrArg (fun t => t.hom.base x) φ.inv_hom_id
  simp only [ObjectProperty.FullSubcategory.comp_hom] at h1
  exact h1.trans rfl

end SplitMaps

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
