module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.AffineLine
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Masullo.GeneralBases.PDPoly
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import StacksFrontier.RingTheory.DividedPowers.Polynomial.SetIndexedReindex
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.RingTheory.DividedPowers.DPMorphism
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal

/-! Complete, Part II, Chapter 1.

Lemma II.1.3.3.1, pp. 145–146 (`2:lem:diag-discrete`): the special fibre of the Adams algebra before
`h`-factorial completion, over the unified uncompleted base `Masullo.ADIV.AllOrders.Prism` and
`Normalized`. Both Adams algebras are covered at once through `ch : Choice`: `.primePower` is the
prime-power algebra `F` and `.all` is the all-order algebra `F⁺`.

For a normalized prism `N` and a smooth presentation `U : Presentation G R σ`, write `P₀ = P/IP`,
`K₀ = K/IP` and `D = D_{K₀}(P₀)` (`Presentation.pdEnvelope`) for the ordinary divided power envelope
over `A₀` with the zero divided power ideal. The lemma has seven clauses, all proved in this file
outright; they depend only on the existence statement `Presentation.exists_reduction` of `AffineLine`.

| clause | content | Lean |
| --- | --- | --- |
| 1 | `F ⊗ᴸ_A A₀` is discrete and equals `D` in `D(A₀)` | `diagFibre_c1`, `Presentation.DerivedFibreDiscrete` |
| 2 | `F/IF ≃ D` as `A₀`-algebras, `x mod I ↦ ρ x`, unique on polynomials | `diagFibre_c2`, `Reduction.fibreEquiv` |
| 3 | naturality for substitutions of presentations | `diagFibre_c3`, `Substitution.pdMap` |
| 4 | `ρ(Mᵣ) ⊆ 𝒥^{[r]}` | `diagFibre_c4`, `Reduction.order_map_le` |
| 5–7 | the same for `F⁺` | `diagFibre_c5`, `diagFibre_c6`, `diagFibre_c7` |

The proof follows the paper. A reduction `ρ : F → D` is determined by its restriction to `P`, since
the denominators of `F` are products of nonzero integers and of the generators `dₙ`, and these have
regular images in `D`: `D` is flat over `ℤ` because the structure map `A₀ → D` is flat on a smooth
presentation. For the filtration, the quotient `D/𝒥^{[r]}` is torsion-free over `ℤ`, so the vanishing
of `ρ x` in the rationalization, which holds for `x ∈ Mᵣ`, gives `ρ x ∈ 𝒥^{[r]}`. The flatness
arguments are those of `Masullo.ADIV.DiagonalChart` for the completed base, repeated here for an
arbitrary smooth presentation because the originals are private to those files.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Infrastructure


open DividedPowers
open scoped Pointwise

private theorem p28ii1331_hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{u}}
    (f g : DPMorphism Q.object.dividedPowers T.dividedPowers)
    (h : f.toRingHom.comp Q.algebraMap.toRingHom = g.toRingHom.comp Q.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext Q T f g _ h
  apply DPMorphism.ext
  funext x
  change f.toRingHom (Q.structureMap.toRingHom x) = g.toRingHom (Q.structureMap.toRingHom x)
  rw [← Q.algebraMap_comp]
  exact RingHom.congr_fun h (i x)

private theorem p28ii1331_flat_saturated {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ (k : ℕ), k ≠ 0 → ∀ x : B, k • x ∈ J → x ∈ J) :
    Module.Flat ℤ (B ⧸ J) := by
  have : HasUniqueDiv (B ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun k hk => by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k hk x
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) k x).trans hz)))
  infer_instance

private theorem p28ii1331_saturated_of_flat {B : Type*} [CommRing B] (J : Ideal B)
    (hf : Module.Flat ℤ (B ⧸ J)) (k : ℕ) (hk : k ≠ 0) (x : B) (hx : k • x ∈ J) : x ∈ J := by
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ) (M := B ⧸ J))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (nsmul_eq_zero_iff_right hk).mp
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

private theorem p28ii1331_polynomial_saturated {K : Type*} [CommRing K] [IsAddTorsionFree K] (d n k : ℕ)
    (hk : k ≠ 0) (b : PDPoly K d) (hb : k • b ∈ (PDPoly.gamma K d).pdFiltration n) :
    b ∈ (PDPoly.gamma K d).pdFiltration n := by
  have coeff (y : PDPoly K d) : y ∈ (PDPoly.gamma K d).pdFiltration n ↔
      ∀ a : Fin d →₀ ℕ, a.degree < n → (PDPoly.basis K d).repr y a = 0 := by
    have e := congrArg (fun W : Submodule K (PDPoly K d) => y ∈ W)
      (PDPoly.pdFiltration_eq_span K d n)
    refine (Iff.of_eq e).trans ((PDPoly.basis K d).mem_span_image.trans
      (Finsupp.support_subset_iff.trans ?_))
    simp only [Set.mem_ofPred_eq, not_le]
  apply (coeff b).mpr
  intro a ha
  apply (nsmul_eq_zero_iff_right hk).mp
  simpa only [map_nsmul, Finsupp.smul_apply] using (coeff _).mp hb a ha

private theorem p28ii1331_eq_filtration_of_ideal {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {I J : Ideal B} (h : I = J) (γ : DividedPowers I) (δ : DividedPowers J) :
    γ.pdFiltration = δ.pdFiltration := by
  subst J
  congr 1
  apply γ.ext δ
  intro n x hx
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero n) (AddCommute.all _ _)
  simp only [nsmul_eq_mul, factorial_mul_dpow_eq_pow _ hx]

-- Reindex the polynomial model by Fin d so the divided monomial basis applies.
private theorem p28ii1331_model_flat {K : DividedPowerRing.{u}} [IsAddTorsionFree K] (hK : K.ideal = ⊥) (d n : ℕ) :
    let Q := polynomialModelEnvelopeX (A := K) (ULift.{u} (Fin d))
    Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let e := setIndexedDividedPowerPolynomialReindexEquiv K (Equiv.ulift : W ≃ Fin d)
  let γ := setIndexedDividedPowerPolynomialDividedPowers K W
  let δ := setIndexedDividedPowerPolynomialDividedPowers K (Fin d)
  have he := (setIndexedDividedPowerPolynomialReindexEquiv_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hi := (setIndexedDividedPowerPolynomialReindexEquiv_symm_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hJ : dividedPowerPolynomialIdeal K.ideal (Fin d) = PDPoly.augIdeal K d := by
    rw [dividedPowerPolynomialIdeal, hK, Ideal.map_bot, ← Ideal.zero_eq_bot, zero_add]
    refine (positiveIdeal_eq_span_variableMonomials K (Fin d)).trans ?_
    refine Eq.trans ?_ (PDPoly.augIdeal_eq_span K d).symm
    apply congrArg (Ideal.span (α := PDPoly K d))
    ext x
    simp only [Set.mem_ofPred_eq, Nat.pos_iff_ne_zero, PDPoly.dpow_X]
    rfl
  have : IsAddTorsionFree (PDPoly K d) := (PDPoly.basis K d).isAddTorsionFree
  have heq := p28ii1331_eq_filtration_of_ideal (B := PDPoly K d) hJ δ (PDPoly.gamma K d)
  apply p28ii1331_flat_saturated (γ.pdFiltration n)
  intro k hk x hx
  have hx' : k • e x ∈ δ.pdFiltration n := (map_nsmul e k x) ▸
    Ideal.map_le_iff_le_comap.mp he hx
  have hm : e x ∈ δ.pdFiltration n := by
    have hm (y : PDPoly K d) := congrArg (fun t : ℕ → Ideal (PDPoly K d) => y ∈ t n) heq
    exact (hm _).mpr (p28ii1331_polynomial_saturated d n k hk _ ((hm _).mp hx'))
  exact (e.symm_apply_apply x) ▸ Ideal.map_le_iff_le_comap.mp hi hm

-- Over the zero base PD ideal the image of the equations generates the PD ideal.
private theorem p28ii1331_ideal_minimal {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) {H : Ideal Q.object}
    (hH : IsSubDPIdeal Q.object.dividedPowers H) (hJ : J.map Q.algebraMap.toRingHom ≤ H) :
    Q.object.ideal ≤ H := by
  classical
  let T := DividedPowerRing.of Q.object H (hH.dividedPowers Q.object.dividedPowers)
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := Q.structureMap.toRingHom) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) Q.algebraMap.toRingHom hJ
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ Q.algebraMap_comp⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = Q.algebraMap.toRingHom := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))
  let incl : DPMorphism T.dividedPowers Q.object.dividedPowers := .mk' (hH.isDPMorphism _)
  have he : incl.comp v.val = DPMorphism.id _ := p28ii1331_hom_ext_pd Q _ _ hv
  intro x hx
  have hx' := v.val.ideal_comp (Ideal.mem_map_of_mem v.val.toRingHom hx)
  have h : v.val.toRingHom x = x := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x
  exact h ▸ hx'

private theorem p28ii1331_base_change_filtration {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {i : K →+* B} {i' : K →+* B'} {J : Ideal B} {J' : Ideal B'}
    {hle : K.ideal.map i ≤ J} {hle' : K.ideal.map i' ≤ J'}
    (Q : DividedPowerEnvelope K i J hle) (Q' : DividedPowerEnvelope K i' J' hle')
    (hc : i' = (algebraMap B B').comp i) (hj : J' = J.map (algebraMap B B')) (n : ℕ) :
    (Q.object.dividedPowers.pdFiltration n).map (envelopeAlgebraMapHom Q Q' hc hj.ge).toRingHom =
      Q'.object.dividedPowers.pdFiltration n := by
  let g := envelopeAlgebraMapHom Q Q' hc hj.ge
  apply g.isDPMorphism.map_pdFiltration_eq
  apply le_antisymm g.ideal_comp
  apply p28ii1331_ideal_minimal hK Q' (isSubDPIdeal_map g.isDPMorphism)
  have he : Q'.algebraMap.toRingHom.comp (algebraMap B B') = g.toRingHom.comp Q.algebraMap.toRingHom :=
    (RingHom.ext (envelopeAlgebraMapHom_algebraMap Q Q' hc hj.ge)).symm
  refine (congrArg (Ideal.map Q'.algebraMap.toRingHom) hj).le.trans ?_
  rw [Ideal.map_map, he, ← Ideal.map_map]
  exact Ideal.map_mono Q.algebraMap.ideal_comp

-- The flat coordinate map induces a flat map on envelopes, then on truncations.
private theorem p28ii1331_local_quotient_flat {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {d : ℕ} (t : ULift.{u} (Fin d) → B)
    (ht : (MvPolynomial.aeval t : MvPolynomial _ K →ₐ[K] B).toRingHom.Flat)
    {J : Ideal B} (hj : J = K.ideal.map (algebraMap K B) ⊔ Ideal.span (Set.range t))
    {hle : K.ideal.map (algebraMap K B) ≤ J} (Q : DividedPowerEnvelope K (algebraMap K B) J hle)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let B₁ := MvPolynomial W K
  let : Algebra B₁ B := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower K B₁ B := IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval t).commutes a).symm
  have : Module.Flat B₁ B := ht
  let Q₁ := polynomialModelEnvelopeX (A := K) W
  have hi := IsScalarTower.algebraMap_eq K B₁ B
  have hJJ := map_polynomialModelIdeal_aeval t hj
  let g := envelopeAlgebraMapHom Q₁ Q hi hJJ.ge
  let : Algebra B₁ Q₁.object := Q₁.algebraMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := exists_envelope_tensor_equiv_of_flat Q₁ Q hi hJJ
  have hcomp : e.toRingHom.comp (algebraMap Q₁.object (Q₁.object ⊗[B₁] B)) = g.toRingHom := by
    ext x
    change e (x ⊗ₜ[B₁] 1) = g.toRingHom x
    rw [he, map_one, mul_one]
  have hg : g.toRingHom.Flat := hcomp ▸ (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat Q₁.object (Q₁.object ⊗[B₁] B))).comp (RingHom.Flat.of_bijective e.bijective)
  let I := Q₁.object.dividedPowers.pdFiltration n
  have heq := p28ii1331_base_change_filtration hK Q₁ Q hi hJJ n
  rw [← heq]
  let j := Ideal.quotientMap (I.map g.toRingHom) g.toRingHom Ideal.le_comap_map
  have h : (algebraMap ℤ (Q₁.object ⧸ I)).Flat := RingHom.flat_algebraMap_iff.mpr (p28ii1331_model_flat hK d n)
  apply RingHom.flat_algebraMap_iff.mp
  exact (Subsingleton.elim (j.comp (algebraMap ℤ _)) (algebraMap ℤ _)) ▸
    h.comp (RingHom.flat_quotientMap g.toRingHom hg I)

/-- The ordinary PD filtration quotients are flat over the integers on a flat-coordinate cover. -/
private theorem p28ii1331_quotient_flat_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {J : Ideal B} {hle : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hle) (hc : HasLocalFlatCoordinates (A := K) J)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let I := Q.object.dividedPowers.pdFiltration n
  apply p28ii1331_flat_saturated I
  intro k hk x hx
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hle b)
    let g := envelopeMapOfAlgebra le_rfl Q Q'
    let : Algebra Q.object Q'.object := g.toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl Q Q'
    obtain ⟨hf, hr⟩ := exists_ulift_coordinates t ht
    have hflat := p28ii1331_local_quotient_flat hK (t ∘ ULift.down) hf (by rwa [hr]) Q' n
    have hmap : I.map (algebraMap Q.object Q'.object) = Q'.object.dividedPowers.pdFiltration n :=
      p28ii1331_base_change_filtration hK Q Q' (IsScalarTower.algebraMap_eq K B B') rfl n
    have hx' : algebraMap Q.object Q'.object x ∈ I.map (algebraMap Q.object Q'.object) := by
      rw [hmap]
      apply p28ii1331_saturated_of_flat _ hflat k hk
      rw [← map_nsmul, ← hmap]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨_, ⟨j, rfl⟩, hh⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (Q.algebraMap.toRingHom b)) Q'.object I x).mp hx'
    exact ⟨j, hh⟩
  · exact ⟨n, I.mul_mem_right x (Q.object.dividedPowers.pow_le_pdFiltration n
      (Ideal.pow_mem_pow (Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)) n))⟩


/-- When the presentation ideal is the unit ideal, its PD envelope inverts all positive integers. -/
private theorem p28ii1331_flat_pd_top {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) (h : J = ⊤) :
    Q.algebraMap.toRingHom.Flat := by
  classical
  have hone : (1 : Q.object) ∈ Q.object.ideal := by
    rw [← Q.algebraMap.toRingHom.map_one]
    exact Q.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem Q.algebraMap.toRingHom (h ▸ (Submodule.mem_top : (1 : B) ∈ ⊤)))
  have hfac (n : ℕ) : IsUnit (n.factorial : Q.object) :=
    isUnit_iff_exists_inv.mpr ⟨_, ((Q.object.dividedPowers.factorial_mul_dpow_eq_pow hone).trans (one_pow n))⟩
  let M := (nonZeroDivisors ℤ).map (algebraMap ℤ B)
  let T := Localization M
  let k := algebraMap B T
  let z : ℚ →+* T := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := algebraMap ℤ T) fun s => by
    rw [IsScalarTower.algebraMap_apply ℤ B T]
    exact IsLocalization.map_units (M := M) T ⟨_, ⟨s.val, s.property, rfl⟩⟩
  let := z.toAlgebra
  let Tpd := DividedPowerRing.of T ⊤ (RatAlgebra.dividedPowers ⊤)
  let j := k.comp i
  let base : DPMorphism K.dividedPowers Tpd.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := j) le_top
      (fun n => (IsUnit.natCast_factorial_of_algebra ℚ n).isRegular.left))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := Tpd.ideal) k le_top
  let v := (Q.homEquiv Tpd base).symm
    ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = k := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply Tpd base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv Tpd base).apply_symm_apply _)))
  let g : T →+* Q.object := IsLocalization.lift (M := M) (g := Q.algebraMap.toRingHom) fun s => by
    obtain ⟨n, hn, he⟩ := s.property
    rw [← he]
    change IsUnit (Q.algebraMap.toRingHom (n : B))
    rw [map_intCast]
    have hpos := Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero ⟨n, hn⟩)
    have hu : IsUnit (n.natAbs : Q.object) := isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (Nat.dvd_factorial hpos le_rfl)) (hfac n.natAbs)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap ℤ Q.object) (Int.associated_natAbs n).dvd)
      (by simpa only [map_natCast] using hu)
  have hg : g.comp k = Q.algebraMap.toRingHom := RingHom.ext (IsLocalization.lift_eq _)
  have h₁ : v.val.toRingHom.comp g = RingHom.id T := by
    apply IsLocalization.ringHom_ext M
    rw [RingHom.comp_assoc, hg, hv, RingHom.id_comp]
  let gd : DPMorphism Tpd.dividedPowers Q.object.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := g)
      (le_top.trans ((Ideal.eq_top_iff_one _).mpr hone).ge) (fun n => (hfac n).isRegular.left))
  have h₂ : gd.comp v.val = DPMorphism.id _ := by
    apply p28ii1331_hom_ext_pd Q
    change g.comp (v.val.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hv, hg]
  have hbij : Function.Bijective g := ⟨Function.LeftInverse.injective (g := v.val.toRingHom) (RingHom.congr_fun h₁),
    Function.RightInverse.surjective (g := v.val.toRingHom) (RingHom.congr_fun (congrArg DPMorphism.toRingHom h₂))⟩
  rw [← hg]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B T)).comp
    (RingHom.Flat.of_bijective hbij)

/-- The ordinary PD envelope is flat over the base on a flat-coordinate cover. -/
private theorem p28ii1331_flat_pd_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] [Algebra K B]
    [Module.Flat K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) : Q.structureMap.toRingHom.Flat := by
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso Q.structureMap.toRingHom
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top]) ?_
  rintro ⟨_, b, hb, rfl⟩
  let B' := Localization.Away b
  let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
    (map_algebraMap_localization_le hJ b)
  let : Algebra Q.object Q'.object := (envelopeMapOfAlgebra le_rfl Q Q').toRingHom.toAlgebra
  refine ⟨Q'.object, inferInstance, inferInstance, isLocalization_away_envelopeMapOfAlgebra b rfl Q Q', ?_⟩
  have he : (algebraMap Q.object Q'.object).comp Q.structureMap.toRingHom = Q'.structureMap.toRingHom :=
    RingHom.ext (envelopeAlgebraMapHom_structureMap Q Q' _ le_rfl)
  rw [he]
  rcases hb with ⟨c, x, hx, hJ'⟩ | hb
  · obtain ⟨hf, hr⟩ := exists_ulift_coordinates x hx
    exact flat_structureMap_of_coordinates (x ∘ ULift.down) hf (by rwa [hr]) Q'
  · have hu := IsLocalization.Away.algebraMap_isUnit b (S := B')
    have ht := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap B B') hb) hu
    rw [← Q'.algebraMap_comp]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K B')).comp (p28ii1331_flat_pd_top Q' ht)


private theorem p28ii1331_polynomial_local_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

private theorem p28ii1331_envelope_exists {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u}) (b : B →+* T)
    (hb : L.map b ≤ T.ideal)
    (ha : R₀.dividedPowers.IsDPMorphism T.dividedPowers (b.comp g)) :
    ∃ k : E.object →+* T, k.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism T.dividedPowers k := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom g hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem p28ii1331_envelope_hom_ext {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

private theorem p28ii1331_isDPMorphism_bot {R₀ : Type u} [CommRing R₀] (T : DividedPowerRing.{u})
    (h : (botDPRing R₀) →+* T) :
    (botDPRing R₀).dividedPowers.IsDPMorphism T.dividedPowers h := by
  refine ⟨?_, ?_⟩
  · exact (Ideal.map_bot (f := h)).le.trans bot_le
  · intro n x hx
    have hx0 : x = 0 := Ideal.mem_bot.mp hx
    subst hx0
    by_cases hn : n = 0
    · subst hn
      rw [(botDPRing R₀).dividedPowers.dpow_zero (Ideal.zero_mem _), map_one,
        map_zero, T.dividedPowers.dpow_zero (Ideal.zero_mem _)]
    · rw [(botDPRing R₀).dividedPowers.dpow_eval_zero hn, map_zero,
        T.dividedPowers.dpow_eval_zero hn]

section LiftHelpers

variable {A : Type u} [CommRing A] {G : Prism A}

/-- The derived comparison followed by an ordinary scalar-extension map in degree zero. -/
private def p28ii1331_lift {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ T) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (DerivedCategory.singleFunctor _ 0).obj T :=
  let q := Ideal.Quotient.mk G.I
  let F := ModuleCat.extendScalars.{u,u,u} q
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  τ.app ((CochainComplex.singleFunctor _ 0).obj M) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app M) ≫
    (DerivedCategory.singleFunctor _ 0).map k

private theorem p28ii1331_lift_natural {M₁ M₂ : ModuleCat.{u} A} {T₁ T₂ : ModuleCat.{u} (A ⧸ G.I)}
    (φ : M₁ ⟶ M₂) (ψ : T₁ ⟶ T₂)
    (k₁ : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M₁ ⟶ T₁)
    (k₂ : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M₂ ⟶ T₂)
    (h : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map φ ≫ k₂ = k₁ ≫ ψ) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.map ((DerivedCategory.singleFunctor _ 0).map φ) ≫
        p28ii1331_lift k₂ =
      p28ii1331_lift k₁ ≫ (DerivedCategory.singleFunctor _ 0).map ψ := by
  let q := Ideal.Quotient.mk G.I
  let E := ModuleCat.extendScalars.{u,u,u} q
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  let i := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom
  let α : S ⋙ (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        q).functor ⟶ E ⋙ T :=
    Functor.whiskerLeft (CochainComplex.singleFunctor (ModuleCat.{u} A) 0) τ ≫
      Functor.whiskerRight i DerivedCategory.Q
  have hα : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        q).functor.map (S.map φ) ≫ α.app M₂ = α.app M₁ ≫ T.map (E.map φ) := α.naturality φ
  have he {M : ModuleCat.{u} A} {U : ModuleCat.{u} (A ⧸ G.I)} (k : E.obj M ⟶ U) :
      p28ii1331_lift (G := G) k = α.app M ≫ T.map k := (Category.assoc _ _ _).symm
  rw [he, he, ← Category.assoc, hα, Category.assoc, Category.assoc,
    ← T.map_comp, ← T.map_comp, h]

end LiftHelpers

end Infrastructure

section Basics

variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)

namespace Presentation

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Evaluation of the reduced presentation after
reducing the coefficients is the evaluation of the presentation. -/
theorem baseEval_map (x : MvPolynomial σ A) :
    U.baseEval (MvPolynomial.map (Ideal.Quotient.mk G.I) x) = U.eval x := by
  unfold baseEval eval
  exact MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I) _ _ _

private theorem p28ii1331_baseEval_surjective : Function.Surjective U.baseEval := by
  intro y
  obtain ⟨z, hz⟩ := U.eval_surjective y
  exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) z, (U.baseEval_map z).trans hz⟩

private theorem p28ii1331_flat_coordinates :
    HasLocalFlatCoordinates (A := botDPRing (A ⧸ G.I))
      (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.baseKernel := by
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have := U.finite
  exact p28ii1331_polynomial_local_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen (p28ii1331_baseEval_surjective U)

private theorem p28ii1331_structureMap_flat : U.pdEnvelope.structureMap.toRingHom.Flat :=
  p28ii1331_flat_pd_coordinates U.pdEnvelope (p28ii1331_flat_coordinates U)

private theorem p28ii1331_torsionFree (N : Normalized G) : IsAddTorsionFree (A ⧸ G.I) := by
  have := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))

private theorem p28ii1331_pdTruncation_flat (N : Normalized G) (r : ℕ) :
    Module.Flat ℤ (U.pdEnvelope.object ⧸ U.pdEnvelope.object.dividedPowers.pdFiltration r) :=
  have : IsAddTorsionFree (botDPRing (A ⧸ G.I)) := p28ii1331_torsionFree N
  p28ii1331_quotient_flat_coordinates (K := botDPRing (A ⧸ G.I)) rfl U.pdEnvelope
    (p28ii1331_flat_coordinates U) r

private theorem p28ii1331_flatZ (N : Normalized G) : Module.Flat ℤ U.pdEnvelope.object := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  have h1 : Module.Flat (A ⧸ G.I) U.pdEnvelope.object :=
    RingHom.flat_algebraMap_iff.mp (p28ii1331_structureMap_flat U)
  have h2 : Module.Flat ℤ (A ⧸ G.I) := N.flat
  exact Module.Flat.trans ℤ (A ⧸ G.I) U.pdEnvelope.object

private theorem p28ii1331_cyclotomic_ne_zero (n : ℕ) (hn : 1 < n) :
    (Polynomial.cyclotomic n ℤ).eval 1 ≠ 0 := by
  intro h
  have := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℤ) (n := n) (by omega) (μ := 1)).mp h
  exact absurd (this.eq_orderOf.trans orderOf_one) (by omega)

end Presentation

section Reduction

variable {U} (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K
local notation "Pol" => MvPolynomial σ A

namespace Presentation

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction sends a scalar `a ∈ A` to the image of
its residue class in the special fibre. -/
theorem Reduction.hom_algebraMap (ρ : U.Reduction N ch) (a : A) :
    ρ.hom (algebraMap A F a) = U.pdEnvelope.structureMap.toRingHom (Ideal.Quotient.mk G.I a) := by
  rw [IsScalarTower.algebraMap_apply A Pol F, ρ.base, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C]
  exact RingHom.congr_fun U.pdEnvelope.algebraMap_comp _

private theorem p28ii1331_denom_regular (ρ : U.Reduction N ch) (a : A) (ha : a ∈ N.denoms) :
    IsLeftRegular (ρ.hom (algebraMap A F a)) := by
  have hflat := p28ii1331_flatZ U N
  have hint (k : ℤ) (hk : k ≠ 0) : IsLeftRegular (k : U.pdEnvelope.object) := by
    have := Module.Flat.isSMulRegular_of_isRegular (M := U.pdEnvelope.object)
      (IsRegular.of_ne_zero hk)
    intro x y hxy
    exact this (by simpa only [zsmul_eq_mul] using hxy)
  induction ha using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩
    · rw [map_intCast, map_intCast]
      exact hint k hk
    · rw [Reduction.hom_algebraMap, N.residue_cyclotomic n hn]
      have h := hint _ (p28ii1331_cyclotomic_ne_zero n hn)
      rwa [← map_intCast U.pdEnvelope.structureMap.toRingHom] at h
  | one => rw [map_one, map_one]; exact isRegular_one.left
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul hy

/-- Two ring maps out of `F` agreeing on `P` agree if the denominators have regular images. -/
private theorem p28ii1331_hom_ext {K : Ideal Pol} {T : Type*} [CommRing T]
    (φ ψ : adams N σ ch K →+* T)
    (h : φ.comp (algebraMap Pol (adams N σ ch K)) = ψ.comp (algebraMap Pol (adams N σ ch K)))
    (hu : ∀ a ∈ N.denoms, IsLeftRegular (ψ (algebraMap A (adams N σ ch K) a))) : φ = ψ := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid Pol N.denoms)
    (x : Localization (Algebra.algebraMapSubmonoid Pol N.denoms))
  have hx : x * algebraMap Pol (adams N σ ch K) s.val = algebraMap Pol (adams N σ ch K) b :=
    Subtype.ext hb
  obtain ⟨a, ha, hs⟩ := s.property
  have hsa : algebraMap Pol (adams N σ ch K) s.val = algebraMap A (adams N σ ch K) a := by
    rw [← hs, ← IsScalarTower.algebraMap_apply]
  rw [hsa] at hx
  apply hu a ha
  show ψ (algebraMap A _ a) * φ x = ψ (algebraMap A _ a) * ψ x
  have hφ : φ (algebraMap A _ a) = ψ (algebraMap A _ a) := by
    rw [IsScalarTower.algebraMap_apply A Pol (adams N σ ch K), ← RingHom.comp_apply φ,
      ← RingHom.comp_apply ψ, h]
  calc ψ (algebraMap A _ a) * φ x = φ (algebraMap A _ a) * φ x := by rw [hφ]
    _ = φ (algebraMap Pol _ b) := by rw [← map_mul, mul_comm, hx]
    _ = ψ (algebraMap Pol _ b) := RingHom.congr_fun h b
    _ = ψ (algebraMap A _ a) * ψ x := by rw [← map_mul, mul_comm, hx]

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). A reduction `ρ : F → D` induces the
isomorphism of `A₀`-algebras `F/IF ≃ D`, where `D` is an `A₀`-algebra through the structure map of
the divided power envelope. It is the specified isomorphism of the lemma: the class of `x` modulo
`I` goes to `ρ x` (`Reduction.fibreEquiv_mk`). This is stated for both Adams algebras, `ch`
being `.primePower` for `F` and `.all` for `F⁺`. -/
@[expose] def Reduction.fibreEquiv (ρ : U.Reduction N ch) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object :=
  letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let i := (Ideal.quotEquivOfEq ρ.ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective ρ.surjective)
  AlgEquiv.ofCommutes i (fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (ρ.hom_algebraMap N ch y))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). The class of `x ∈ F` modulo `IF` is
sent to the reduction `ρ x`. -/
theorem Reduction.fibreEquiv_mk (ρ : U.Reduction N ch) (x : F) :
    ρ.fibreEquiv N ch (Ideal.Quotient.mk _ x) = ρ.hom x := by rfl

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). A reduction is determined by its
restriction to polynomials, because the denominators of `F` have regular images in `D`: any two
reductions have the same underlying ring map. -/
theorem Reduction.hom_unique (ρ ρ' : U.Reduction N ch) : ρ.hom = ρ'.hom :=
  p28ii1331_hom_ext N ch ρ.hom ρ'.hom (RingHom.ext fun p => (ρ.base p).trans (ρ'.base p).symm)
    (p28ii1331_denom_regular N ch ρ')

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). The reduction of an Adams algebra
onto the special fibre is unique when it exists. -/
theorem Reduction.eq (ρ ρ' : U.Reduction N ch) : ρ = ρ' := by
  have h := ρ.hom_unique N ch ρ'
  cases ρ
  cases ρ'
  cases h
  rfl

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). The isomorphism `F/IF ≃ D` is
unique with the property that it sends the class of a polynomial `p ∈ P` to the image of its
reduction modulo `I` in `D`: an `A₀`-algebra map out of `F/IF` is determined on the polynomial
generators, because every denominator of `F` has a regular image in `D`. -/
theorem Reduction.fibreEquiv_unique (ρ : U.Reduction N ch)
    (e : letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
        U.pdEnvelope.structureMap.toRingHom.toAlgebra
      (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object)
    (he : ∀ p : Pol, e (Ideal.Quotient.mk _ (algebraMap Pol F p)) =
      U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) :
    e = ρ.fibreEquiv N ch := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  have h : (e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _)) = ρ.hom := by
    refine p28ii1331_hom_ext N ch _ ρ.hom ?_ (p28ii1331_denom_regular N ch ρ)
    refine RingHom.ext fun p => ?_
    exact (he p).trans (ρ.base p).symm
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (RingHom.congr_fun h y).trans (ρ.fibreEquiv_mk N ch y).symm

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). On the polynomial generators the
isomorphism `F/IF ≃ D` is the map induced by reduction modulo `I` of the coefficients. -/
theorem Reduction.fibreEquiv_poly (ρ : U.Reduction N ch) (p : Pol) :
    ρ.fibreEquiv N ch (Ideal.Quotient.mk _ (algebraMap Pol F p)) =
      U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p) :=
  (ρ.fibreEquiv_mk N ch _).trans (ρ.base p)

variable (U) in
/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 2 and 5). For the polynomial presentation `U`
over the normalized global prism `N`, and for either Adams algebra `F` (`ch = .primePower`) or `F⁺`
(`ch = .all`), there is exactly one isomorphism of `A₀`-algebras `F/IF ≃ D_{K₀}(P₀)` sending the
class of a polynomial `p ∈ P` to the image of its reduction modulo `I` in the divided power
envelope `D` of the special fibre. -/
theorem existsUnique_fibreEquiv :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    ∃! e : (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object,
      ∀ p : Pol, e (Ideal.Quotient.mk _ (algebraMap Pol F p)) =
        U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p) := by
  obtain ⟨ρ⟩ := U.exists_reduction N ch
  exact ⟨ρ.fibreEquiv N ch, ρ.fibreEquiv_poly N ch, fun e he => ρ.fibreEquiv_unique N ch e he⟩

section Derived

open CochainComplex.DerivedExtensionScalars

private theorem p28ii1331_comparison_of_flat {R' S : Type u} [CommRing R'] [CommRing S]
    (φ : R' →+* S) (hφ : φ.Flat) (K : CochainComplex (ModuleCat.{u} R') ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} φ
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  let : (ModuleCat.extendScalars.{u,u,u} φ).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} φ).Additive :=
    (ModuleCat.extendRestrictScalarsAdj φ).left_adjoint_additive
  have : (ModuleCat.extendScalars.{u,u,u} φ).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} R') (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} φ) := by
    intro Y Z g hg
    have : QuasiIso g := hg
    change IsIso (DerivedCategory.Q.map
      ((ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex (ComplexShape.up ℤ) |>.map g))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars φ))
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts L.functor L.comparison hinv
  exact NatIso.isIso_app_of_isIso _ _

private theorem p28ii1331_single_regular {R' : Type u} [CommRing R'] (M : ModuleCat.{u} R')
    {h : R'} (hm : IsSMulRegular M h) (i : ℤ) :
    IsSMulRegular (((CochainComplex.singleFunctor (ModuleCat.{u} R') 0).obj M).X i) h := by
  by_cases hi : i = 0
  · subst i
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
    exact (e.toLinearEquiv.isSMulRegular_congr h).mpr hm
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem p28ii1331_fractions_regular {h : A} (hh : IsLeftRegular h) :
    IsSMulRegular F h := by
  have : Module.Flat A (Localization (Algebra.algebraMapSubmonoid Pol N.denoms)) := inferInstance
  have hs := Module.Flat.isSMulRegular_of_isRegular
    (M := Localization (Algebra.algebraMapSubmonoid Pol N.denoms))
    (isLeftRegular_iff_isRegular.mp hh)
  intro x y hxy
  exact Subtype.ext (hs (congrArg Subtype.val hxy))

end Derived

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). The canonical comparison from the
derived to the ordinary extension of scalars along `A → A₀` is invertible at the module `F`
(respectively `F⁺`) placed in degree zero: if `I = 0` the quotient map is flat, and if `I = (h)`
with `h` regular, multiplication by `h` stays injective on `F`, which sits inside the localization
`S⁻¹P`, flat over `A` (p. 146). Here this concerns the uncompleted algebra `F`. -/
theorem reductionComparison_isIso :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)).comparison.app
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A F))) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · have hf : (Ideal.Quotient.mk G.I).Flat := RingHom.Flat.of_bijective
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
        Ideal.Quotient.mk_surjective⟩
    exact p28ii1331_comparison_of_flat _ hf _
  · exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular G.I h hI
      (isLeftRegular_iff_isRegular.mp hh) _
      (p28ii1331_single_regular (ModuleCat.of A F) (p28ii1331_fractions_regular N ch hh))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). The ordinary tensor product
`A₀ ⊗_A F` is the special fibre `D`, through the identification `F/IF ≃ D` of the reduction `ρ`. -/
@[expose] def Reduction.tensorEquiv (ρ : U.Reduction N ch) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    ((A ⧸ G.I) ⊗[A] F) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object :=
  letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor F G.I).symm.trans (ρ.fibreEquiv N ch)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). The tensor comparison sends
`1 ⊗ x` to the reduction `ρ x`. -/
theorem Reduction.tensorEquiv_one_tmul (ρ : U.Reduction N ch) (x : F) :
    ρ.tensorEquiv N ch (1 ⊗ₜ[A] x) = ρ.hom x := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let i := Algebra.TensorProduct.quotIdealMapEquivQuotTensor F G.I
  exact (congrArg (ρ.fibreEquiv N ch) (i.symm_apply_apply (Ideal.Quotient.mk _ x))).trans
    (ρ.fibreEquiv_mk N ch x)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). Derived extension of scalars along
`A → A₀` takes the underlying module of `F` (respectively `F⁺`) in degree zero to the divided power
envelope `D_{K₀}(P₀)` of the special fibre in degree zero: `F ⊗ᴸ_A A₀` is discrete and equal to `D`.
The isomorphism is the canonical comparison composed with the `A₀`-algebra identification
`A₀ ⊗_A F ≃ D` of the reduction `ρ`. -/
@[expose] def Reduction.derivedFibre (ρ : U.Reduction N ch) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A F)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
        (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object) := by
  letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let L := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  let M := ModuleCat.of A F
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  let T := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)
  have : IsIso (L.comparison.app K) := reductionComparison_isIso N ch
  let d : T.obj M ≅ ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object :=
    (ρ.tensorEquiv N ch).toLinearEquiv.toModuleIso
  let i := (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).app M
  exact asIso (L.comparison.app K) ≪≫ DerivedCategory.Q.mapIso i ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).mapIso d

section Upper

private theorem p28ii1331_reduced_kernel_le :
    U.K.map ((U.pdEnvelope.algebraMap.toRingHom).comp
      (MvPolynomial.map (Ideal.Quotient.mk G.I) : Pol →+* MvPolynomial σ (A ⧸ G.I))) ≤
      U.pdEnvelope.object.ideal := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  apply U.pdEnvelope.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  exact RingHom.mem_ker.mpr ((U.baseEval_map x).trans (RingHom.mem_ker.mp hx))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 4 and 7). For every reduction `ρ`, the image of
the unweighted order ideal `Mᵣ` of fractions vanishing to order `r` along `K` over `ℚ` lies in the
`r`-th divided power ideal `𝒥^{[r]}` of the envelope of the special fibre (equation (II.1.3.3.2),
`ρ(Mᵣ) ⊆ 𝒥^{[r]}`). It holds for the prime-power fractions `F` (`ch = .primePower`) and the all-order
fractions `F⁺` (`ch = .all`) alike, and for every `r`. Proof, as on p. 146: modulo `𝒥^{[r]}` the
quotient of `D` is torsion-free over `ℤ`, and the reduction of `x ∈ Mᵣ` vanishes in its rationalization. -/
theorem Reduction.order_map_le (ρ : U.Reduction N ch) (r : ℕ) :
    (U.order N ch r).map ρ.hom ≤ U.pdEnvelope.object.dividedPowers.pdFiltration r := by
  let Q := U.pdEnvelope
  let H := Q.object.dividedPowers.pdFiltration r
  let B := Q.object ⧸ H
  let q := Ideal.Quotient.mk H
  let ρP : Pol →+* Q.object := Q.algebraMap.toRingHom.comp
    (MvPolynomial.map (Ideal.Quotient.mk G.I) : Pol →+* MvPolynomial σ (A ⧸ G.I))
  let e : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  have hflat : Module.Flat ℤ B := p28ii1331_pdTruncation_flat U N r
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  have hk : U.K ^ r ≤ RingHom.ker (q.comp ρP) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (p28ii1331_reduced_kernel_le (U := U)) _).trans
      (Q.object.dividedPowers.pow_le_pdFiltration _)
  let b := Ideal.Quotient.lift _ (q.comp ρP) hk
  let j := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  have hj : j.comp (U.polyJet r) = e.comp (q.comp ρP) := by
    apply RingHom.ext
    intro x
    change (1 : ℚ) ⊗ₜ[ℤ] b (Ideal.Quotient.mk _ x) = _
    rfl
  have heq : (e.comp q).comp ρ.hom = j.comp (U.eta N ch r) := by
    refine p28ii1331_hom_ext N ch _ _ ?_ ?_
    · refine RingHom.ext fun p => ?_
      have h1 : (e.comp q) (ρ.hom (algebraMap Pol F p)) = (e.comp (q.comp ρP)) p :=
        congrArg (e.comp q) (ρ.base p)
      refine h1.trans ?_
      have h2 : j (U.eta N ch r (algebraMap Pol F p)) = j (U.polyJet r p) :=
        congrArg j (U.tau_algebraMap N r p)
      exact (h2.trans (RingHom.congr_fun hj p)).symm
    · intro a ha
      have hu : IsUnit (U.eta N ch r (algebraMap A F a)) := by
        have h1 := U.polyJet_isUnit N r ⟨algebraMap A Pol a, a, ha, rfl⟩
        have h2 : U.eta N ch r (algebraMap A F a) = U.polyJet r (algebraMap A Pol a) := by
          rw [← U.tau_algebraMap N r]
          exact congrArg (U.tau N r)
            (IsScalarTower.algebraMap_apply A Pol
              (Localization (Algebra.algebraMapSubmonoid Pol N.denoms)) a)
        rw [h2]
        exact h1
      exact (hu.map j).isRegular.left
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  show ρ.hom x ∈ H
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  exact (RingHom.congr_fun heq x).trans ((congrArg j (RingHom.mem_ker.mp hx)).trans
    ((map_zero j).trans (map_zero e).symm))

end Upper

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 4 and 7). Weighted form of the filtration
inclusion: the image of the factorial ideal `Gᵣ = bᵣ Mᵣ` lies in `ρ(bᵣ) 𝒥^{[r]}`. -/
theorem Reduction.weighted_map_le (ρ : U.Reduction N ch) (r : ℕ) :
    (U.weighted N ch r).map ρ.hom ≤
      Ideal.span {ρ.hom (algebraMap A F (N.b r))} *
        U.pdEnvelope.object.dividedPowers.pdFiltration r := by
  unfold Presentation.weighted weightedKernel
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  exact Ideal.mul_mono_right (ρ.order_map_le N ch r)

section Discrete

open CategoryTheory.Limits

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). The derived reduction
`F ⊗ᴸ_A A₀` of the uncompleted Adams algebra is concentrated in degree zero. -/
theorem derivedFibre_homology_isZero (ρ : U.Reduction N ch) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A F)))) := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  have i1 : DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0 ≅
      CochainComplex.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0 ⋙ DerivedCategory.Q :=
    (SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{u} (A ⧸ G.I)))
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
        (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object))) := by
    refine IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
      (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object) n hn) ?_
    exact ((DerivedCategory.homologyFunctor _ n).mapIso
      (i1.app (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object))).trans
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (A ⧸ G.I)) n).app
        ((CochainComplex.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
          (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object)))
  exact IsZero.of_iso hz ((DerivedCategory.homologyFunctor _ n).mapIso (ρ.derivedFibre N ch))

end Discrete

end Presentation

end Reduction

section Natural

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {σ' : Type u}
  {U : Presentation G R σ} {U' : Presentation G R' σ'} (s : Substitution U U')

namespace Substitution

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The substitution `P → P'` of a
change of presentation, reduced modulo `I`: the `A₀`-algebra map `P₀ → P₀'` which sends the variable
`Tᵢ` to the reduction of the image of `Tᵢ`. -/
@[expose] def reducedHom : MvPolynomial σ (A ⧸ G.I) →+* MvPolynomial σ' (A ⧸ G.I) :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.map (Ideal.Quotient.mk G.I) (s.hom (MvPolynomial.X i)))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The reduced substitution acts as
the identity on the coefficients in `A₀`. -/
theorem reducedHom_C (a : A ⧸ G.I) :
    s.reducedHom (MvPolynomial.C a) = MvPolynomial.C a := by
  unfold reducedHom
  exact MvPolynomial.eval₂Hom_C _ _ _

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). Reducing coefficients modulo `I`
commutes with the substitution. -/
theorem reducedHom_map (p : MvPolynomial σ A) :
    s.reducedHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p) =
      MvPolynomial.map (Ideal.Quotient.mk G.I) (s.hom p) := by
  have h : s.reducedHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) =
      (MvPolynomial.map (Ideal.Quotient.mk G.I)).comp s.hom.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · have h1 : s.hom (MvPolynomial.C a) = MvPolynomial.C a := by
        rw [← MvPolynomial.algebraMap_eq]
        exact s.hom.commutes a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, reducedHom_C, h1]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_X, reducedHom, MvPolynomial.eval₂Hom_X']
  exact RingHom.congr_fun h p

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The reduced substitution carries
the ideal `K₀` of equations of the special fibre into the one of the new presentation. -/
theorem reducedHom_baseKernel {x : MvPolynomial σ (A ⧸ G.I)} (hx : x ∈ U.baseKernel) :
    s.reducedHom x ∈ U'.baseKernel := by
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective x
  have hp : p ∈ U.K := by
    rw [Presentation.K, RingHom.mem_ker, ← U.baseEval_map]
    exact hx
  rw [s.reducedHom_map]
  exact RingHom.mem_ker.mpr ((U'.baseEval_map _).trans (RingHom.mem_ker.mp (s.kernel hp)))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The divided power morphism between
the envelopes of the special fibres of the two presentations which extends the reduced substitution
exists. -/
theorem exists_pdMap :
    ∃ k : U.pdEnvelope.object →+* U'.pdEnvelope.object,
      k.comp U.pdEnvelope.algebraMap.toRingHom =
        U'.pdEnvelope.algebraMap.toRingHom.comp s.reducedHom ∧
      U.pdEnvelope.object.dividedPowers.IsDPMorphism U'.pdEnvelope.object.dividedPowers k := by
  refine p28ii1331_envelope_exists U.pdEnvelope U'.pdEnvelope.object
    (U'.pdEnvelope.algebraMap.toRingHom.comp s.reducedHom) ?_ (p28ii1331_isDPMorphism_bot _ _)
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  exact U'.pdEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (s.reducedHom_baseKernel hx))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The divided power map `D → D'`
between the envelopes of the special fibres induced by a substitution of presentations. -/
@[expose] def pdMap : U.pdEnvelope.object →+* U'.pdEnvelope.object := s.exists_pdMap.choose

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The map `pdMap` extends the reduced
substitution on `P₀`. -/
theorem pdMap_comp_algebraMap :
    s.pdMap.comp U.pdEnvelope.algebraMap.toRingHom =
      U'.pdEnvelope.algebraMap.toRingHom.comp s.reducedHom :=
  s.exists_pdMap.choose_spec.1

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The map `pdMap` is a divided power
morphism. -/
theorem pdMap_isDPMorphism :
    U.pdEnvelope.object.dividedPowers.IsDPMorphism U'.pdEnvelope.object.dividedPowers s.pdMap :=
  s.exists_pdMap.choose_spec.2

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The divided power map extending the
reduced substitution is unique. -/
theorem pdMap_unique (k : U.pdEnvelope.object →+* U'.pdEnvelope.object)
    (hk : U.pdEnvelope.object.dividedPowers.IsDPMorphism U'.pdEnvelope.object.dividedPowers k)
    (hc : k.comp U.pdEnvelope.algebraMap.toRingHom =
      U'.pdEnvelope.algebraMap.toRingHom.comp s.reducedHom) : k = s.pdMap :=
  p28ii1331_envelope_hom_ext U.pdEnvelope U'.pdEnvelope.object hk s.pdMap_isDPMorphism
    (hc.trans s.pdMap_comp_algebraMap.symm)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The map `pdMap` is compatible with
the structure maps from `A₀`, so it is a map of `A₀`-algebras. -/
theorem pdMap_structureMap (a : A ⧸ G.I) :
    s.pdMap (U.pdEnvelope.structureMap.toRingHom a) = U'.pdEnvelope.structureMap.toRingHom a := by
  have h₁ := RingHom.congr_fun U.pdEnvelope.algebraMap_comp a
  have h₂ := RingHom.congr_fun U'.pdEnvelope.algebraMap_comp a
  have h := RingHom.congr_fun s.pdMap_comp_algebraMap (MvPolynomial.C a)
  exact (congrArg s.pdMap h₁.symm).trans (h.trans ((congrArg U'.pdEnvelope.algebraMap.toRingHom
    (s.reducedHom_C a)).trans h₂))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The divided power map `D → D'`
bundled as a map of `A₀`-algebras, for the algebra structures through the structure maps of the two
envelopes. -/
@[expose] def pdHom :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
      U'.pdEnvelope.structureMap.toRingHom.toAlgebra
    U.pdEnvelope.object →ₐ[A ⧸ G.I] U'.pdEnvelope.object :=
  letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object := U'.pdEnvelope.structureMap.toRingHom.toAlgebra
  { s.pdMap with commutes' := fun a => s.pdMap_structureMap a }

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The underlying ring map of
`pdHom` is `pdMap`. -/
theorem pdHom_apply (x : U.pdEnvelope.object) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
      U'.pdEnvelope.structureMap.toRingHom.toAlgebra
    s.pdHom x = s.pdMap x := by rfl

end Substitution

section NaturalReduction

variable (N : Normalized G) (ch : Choice)
local notation "F₁" => adams N σ ch U.K
local notation "F₂" => adams N σ' ch U'.K
local notation "Pol₁" => MvPolynomial σ A
local notation "Pol₂" => MvPolynomial σ' A

namespace Substitution

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The substitution on the Adams
algebras restricts to the substitution on polynomials. -/
theorem map_algebraMap_poly (p : Pol₁) :
    s.map N ch (algebraMap Pol₁ F₁ p) = algebraMap Pol₂ F₂ (s.hom p) :=
  Subtype.ext (s.loc_algebraMap N.denoms p)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). Naturality of the reduction: for
any reductions `ρ` of `U` and `ρ'` of `U'`, the substitution `F → F'` of Adams algebras and the divided
power map `D → D'` of the envelopes of the special fibres commute with the reductions,
`ρ'(σ x) = σ₀(ρ x)`. This holds for both Adams algebras. -/
theorem pdMap_comp_reduction (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch) (x : F₁) :
    ρ'.hom (s.map N ch x) = s.pdMap (ρ.hom x) := by
  have h : (s.pdMap.comp ρ.hom) = ρ'.hom.comp (s.map N ch).toRingHom := by
    refine Presentation.p28ii1331_hom_ext N ch _ _ ?_ ?_
    · refine RingHom.ext fun p => ?_
      have h1 : s.pdMap (ρ.hom (algebraMap Pol₁ F₁ p)) =
          U'.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) (s.hom p)) := by
        rw [ρ.base p]
        exact (RingHom.congr_fun s.pdMap_comp_algebraMap _).trans
          (congrArg U'.pdEnvelope.algebraMap.toRingHom (s.reducedHom_map p))
      exact h1.trans ((ρ'.base (s.hom p)).symm.trans
        (congrArg ρ'.hom (s.map_algebraMap_poly N ch p).symm))
    · intro a ha
      have := Presentation.p28ii1331_denom_regular N ch ρ' a ha
      rwa [← (s.map N ch).commutes a] at this
  exact (RingHom.congr_fun h x).symm

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The identification `F/IF ≃ D` is
natural for substitutions of presentations: it sends the class of the image `σ x` to the image of
the class of `x` under the divided power map of the envelopes. -/
theorem fibreEquiv_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch) (x : F₁) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
      U'.pdEnvelope.structureMap.toRingHom.toAlgebra
    ρ'.fibreEquiv N ch (Ideal.Quotient.mk _ (s.map N ch x)) =
      s.pdHom (ρ.fibreEquiv N ch (Ideal.Quotient.mk _ x)) := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let _ : Algebra (A ⧸ G.I) U'.pdEnvelope.object := U'.pdEnvelope.structureMap.toRingHom.toAlgebra
  rw [ρ'.fibreEquiv_mk, ρ.fibreEquiv_mk]
  exact s.pdMap_comp_reduction N ch ρ ρ' x

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The identification
`A₀ ⊗_A F ≃ D` intertwines the extension of scalars of the substitution on the Adams algebras with
the divided power map of the envelopes. -/
theorem tensorEquiv_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
      U'.pdEnvelope.structureMap.toRingHom.toAlgebra
    let E := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)
    let k₁ : E.obj (ModuleCat.of A F₁) ⟶ ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object :=
      (ρ.tensorEquiv N ch).toLinearEquiv.toModuleIso.hom
    let k₂ : E.obj (ModuleCat.of A F₂) ⟶ ModuleCat.of (A ⧸ G.I) U'.pdEnvelope.object :=
      (ρ'.tensorEquiv N ch).toLinearEquiv.toModuleIso.hom
    E.map (ModuleCat.ofHom (s.map N ch).toLinearMap) ≫ k₂ =
      k₁ ≫ ModuleCat.ofHom s.pdHom.toLinearMap := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let _ : Algebra (A ⧸ G.I) U'.pdEnvelope.object := U'.pdEnvelope.structureMap.toRingHom.toAlgebra
  intro E k₁ k₂
  let q := Ideal.Quotient.mk G.I
  apply ((ModuleCat.extendRestrictScalarsAdj q).homEquiv
    (ModuleCat.of A F₁) (ModuleCat.of (A ⧸ G.I) U'.pdEnvelope.object)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  ext x
  change ρ'.tensorEquiv N ch (1 ⊗ₜ[A] s.map N ch x) = s.pdMap (ρ.tensorEquiv N ch (1 ⊗ₜ[A] x))
  rw [ρ'.tensorEquiv_one_tmul, ρ.tensorEquiv_one_tmul]
  exact s.pdMap_comp_reduction N ch ρ ρ' x

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 3 and 6). The identification
`F ⊗ᴸ_A A₀ ≃ D` in degree zero is natural in the derived category of `A₀`-modules for every
substitution of presentations: the derived extension of scalars of the substitution `F → F'` of
Adams algebras, followed by the identification for `U'`, is the identification for `U` followed by the
divided power map `D → D'`. This holds for both Adams algebras. -/
theorem derivedFibre_natural (ρ : U.Reduction N ch) (ρ' : U'.Reduction N ch) :
    letI : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
      U'.pdEnvelope.structureMap.toRingHom.toAlgebra
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
        (Ideal.Quotient.mk G.I)).functor.map
        (S.map (ModuleCat.ofHom (s.map N ch).toLinearMap)) ≫ (ρ'.derivedFibre N ch).hom =
      (ρ.derivedFibre N ch).hom ≫ T.map (ModuleCat.ofHom s.pdHom.toLinearMap) := by
  let _ : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  let _ : Algebra (A ⧸ G.I) U'.pdEnvelope.object := U'.pdEnvelope.structureMap.toRingHom.toAlgebra
  exact p28ii1331_lift_natural (G := G) (ModuleCat.ofHom (s.map N ch).toLinearMap)
    (ModuleCat.ofHom s.pdHom.toLinearMap)
    (ρ.tensorEquiv N ch).toLinearEquiv.toModuleIso.hom
    (ρ'.tensorEquiv N ch).toLinearEquiv.toModuleIso.hom
    (s.tensorEquiv_natural N ch ρ ρ')

end Substitution

end NaturalReduction

end Natural

section DerivedDiscrete

variable {A : Type u} [CommRing A] {G : Prism A} {R : Type u} [CommRing R]
  [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ) (N : Normalized G) (ch : Choice)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). The special fibre statement in derived
form for the Adams algebra `F` (respectively `F⁺`) of `ch`: the canonical comparison from the derived
to the ordinary extension of scalars along `A → A₀` is invertible at `F` in degree zero, `F ⊗ᴸ_A A₀`
is isomorphic in `D(A₀)` to the divided power envelope `D_{K₀}(P₀)` of the special fibre placed in
degree zero (an `A₀`-module through the structure map of the envelope), and its homology vanishes
outside degree zero. -/
@[expose] def Presentation.DerivedFibreDiscrete : Prop :=
  IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (adams N σ ch U.K)))) ∧
    (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
        U.pdEnvelope.structureMap.toRingHom.toAlgebra
     Nonempty ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
          (Ideal.Quotient.mk G.I)).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (adams N σ ch U.K))) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj
          (ModuleCat.of (A ⧸ G.I) U.pdEnvelope.object))) ∧
    ∀ n : ℤ, n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (A ⧸ G.I)) n).obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
          (Ideal.Quotient.mk G.I)).functor.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
            (ModuleCat.of A (adams N σ ch U.K)))))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145 (clauses 1 and 5). Every smooth presentation over a
normalized global prism has a discrete derived special fibre, for either Adams algebra. -/
theorem derivedFibreDiscrete : U.DerivedFibreDiscrete N ch := by
  obtain ⟨ρ⟩ := U.exists_reduction N ch
  exact ⟨Presentation.reductionComparison_isIso N ch, ⟨ρ.derivedFibre N ch⟩,
    fun n hn => Presentation.derivedFibre_homology_isZero N ch ρ n hn⟩

end DerivedDiscrete

section Clauses

variable {A : Type u} [CommRing A] {G : Prism A} {R : Type u} [CommRing R]
  [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ) (N : Normalized G)

namespace Presentation

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 1). Special fibre, derived form: the derived reduction `F ⊗ᴸ_A A₀` is concentrated in degree zero (the comparison with the ordinary extension of scalars is invertible, the homology vanishes outside degree zero) and is isomorphic in `D(A₀)` to the divided power envelope `D_{K₀}(P₀)` of the special fibre in degree zero. Here `Choice.primePower`
selects the prime-power Adams algebra `F` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c1 : U.DerivedFibreDiscrete N Choice.primePower := by
  exact derivedFibreDiscrete U N Choice.primePower

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 2). Special fibre in degree zero: there is exactly one isomorphism of `A₀`-algebras `F/IF ≃ D_{K₀}(P₀)` sending the class of a polynomial to the image of its reduction, and it sends the class of `x` modulo `I` to `ρ x` for the reduction `ρ`. Here `Choice.primePower`
selects the prime-power Adams algebra `F` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c2 :
    Nonempty (U.Reduction N Choice.primePower) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       ∃! e : (adams N σ Choice.primePower U.K ⧸
            G.I.map (algebraMap A (adams N σ Choice.primePower U.K))) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object,
          ∀ p : MvPolynomial σ A,
            e (Ideal.Quotient.mk _ (algebraMap (MvPolynomial σ A) (adams N σ Choice.primePower U.K) p)) =
              U.pdEnvelope.algebraMap.toRingHom
                (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       ∀ (ρ : U.Reduction N Choice.primePower) (x : adams N σ Choice.primePower U.K),
          ρ.fibreEquiv N Choice.primePower (Ideal.Quotient.mk _ x) = ρ.hom x) := by
  exact ⟨U.exists_reduction N Choice.primePower, existsUnique_fibreEquiv U N Choice.primePower,
    fun ρ x => ρ.fibreEquiv_mk N Choice.primePower x⟩

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 3). Naturality for substitutions of presentations (changes of positions and variables, refinements of charts): the substitution `F → F′` of Adams algebras and the divided power map `D → D′` of the envelopes commute with the reductions, with the degree-zero identifications, and with the derived identifications in `D(A₀)`. Here `Choice.primePower`
selects the prime-power Adams algebra `F` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c3 :
    ∀ {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {σ' : Type u}
      (U' : Presentation G R' σ') (s : Substitution U U')
      (ρ : U.Reduction N Choice.primePower) (ρ' : U'.Reduction N Choice.primePower),
      (∀ x : adams N σ Choice.primePower U.K, ρ'.hom (s.map N Choice.primePower x) = s.pdMap (ρ.hom x)) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
          U'.pdEnvelope.structureMap.toRingHom.toAlgebra
       (∀ x : adams N σ Choice.primePower U.K,
          ρ'.fibreEquiv N Choice.primePower (Ideal.Quotient.mk _ (s.map N Choice.primePower x)) =
            s.pdHom (ρ.fibreEquiv N Choice.primePower (Ideal.Quotient.mk _ x))) ∧
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
            (Ideal.Quotient.mk G.I)).functor.map
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
              (ModuleCat.ofHom (s.map N Choice.primePower).toLinearMap)) ≫
            (ρ'.derivedFibre N Choice.primePower).hom =
          (ρ.derivedFibre N Choice.primePower).hom ≫
            (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).map
              (ModuleCat.ofHom s.pdHom.toLinearMap)) := by
  intro R' _ _ σ' U' s ρ ρ'
  exact ⟨s.pdMap_comp_reduction N Choice.primePower ρ ρ', s.fibreEquiv_natural N Choice.primePower ρ ρ',
    s.derivedFibre_natural N Choice.primePower ρ ρ'⟩

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 4). Order filtration: `ρ(Mᵣ) ⊆ 𝒥^{[r]}` for every `r` (equation (II.1.3.3.2)), and consequently for the factorial ideals `Gᵣ = bᵣ Mᵣ`. Here `Choice.primePower`
selects the prime-power Adams algebra `F` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c4 :
    ∀ (ρ : U.Reduction N Choice.primePower) (r : ℕ),
      (U.order N Choice.primePower r).map ρ.hom ≤ U.pdEnvelope.object.dividedPowers.pdFiltration r ∧
      (U.weighted N Choice.primePower r).map ρ.hom ≤
        Ideal.span {ρ.hom (algebraMap A (adams N σ Choice.primePower U.K) (N.b r))} *
          U.pdEnvelope.object.dividedPowers.pdFiltration r := by
  intro ρ r
  exact ⟨ρ.order_map_le N Choice.primePower r, ρ.weighted_map_le N Choice.primePower r⟩

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 6). Naturality for `F⁺` under substitutions of presentations. Here `Choice.all`
selects the all-order Adams algebra `F⁺` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c6 :
    ∀ {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {σ' : Type u}
      (U' : Presentation G R' σ') (s : Substitution U U')
      (ρ : U.Reduction N Choice.all) (ρ' : U'.Reduction N Choice.all),
      (∀ x : adams N σ Choice.all U.K, ρ'.hom (s.map N Choice.all x) = s.pdMap (ρ.hom x)) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       letI : Algebra (A ⧸ G.I) U'.pdEnvelope.object :=
          U'.pdEnvelope.structureMap.toRingHom.toAlgebra
       (∀ x : adams N σ Choice.all U.K,
          ρ'.fibreEquiv N Choice.all (Ideal.Quotient.mk _ (s.map N Choice.all x)) =
            s.pdHom (ρ.fibreEquiv N Choice.all (Ideal.Quotient.mk _ x))) ∧
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
            (Ideal.Quotient.mk G.I)).functor.map
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
              (ModuleCat.ofHom (s.map N Choice.all).toLinearMap)) ≫
            (ρ'.derivedFibre N Choice.all).hom =
          (ρ.derivedFibre N Choice.all).hom ≫
            (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).map
              (ModuleCat.ofHom s.pdHom.toLinearMap)) := by
  intro R' _ _ σ' U' s ρ ρ'
  exact ⟨s.pdMap_comp_reduction N Choice.all ρ ρ', s.fibreEquiv_natural N Choice.all ρ ρ',
    s.derivedFibre_natural N Choice.all ρ ρ'⟩

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 7). Order filtration for `F⁺`: `ρ(Mᵣ⁺) ⊆ 𝒥^{[r]}` for every `r`, and for the weighted ideals. Here `Choice.all`
selects the all-order Adams algebra `F⁺` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c7 :
    ∀ (ρ : U.Reduction N Choice.all) (r : ℕ),
      (U.order N Choice.all r).map ρ.hom ≤ U.pdEnvelope.object.dividedPowers.pdFiltration r ∧
      (U.weighted N Choice.all r).map ρ.hom ≤
        Ideal.span {ρ.hom (algebraMap A (adams N σ Choice.all U.K) (N.b r))} *
          U.pdEnvelope.object.dividedPowers.pdFiltration r := by
  intro ρ r
  exact ⟨ρ.order_map_le N Choice.all r, ρ.weighted_map_le N Choice.all r⟩

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146 (clause 5). Special fibre of `F⁺`, in derived form and in degree zero: `F⁺ ⊗ᴸ_A A₀` is discrete and isomorphic to `D_{K₀}(P₀)`, and the isomorphism `F⁺/IF⁺ ≃ D_{K₀}(P₀)` of `A₀`-algebras is unique. Here `Choice.all`
selects the all-order Adams algebra `F⁺` over the uncompleted base `Masullo.ADIV.AllOrders.Prism`, for a normalized global
prism `N` and a smooth presentation `U`. -/
theorem diagFibre_c5 :
    U.DerivedFibreDiscrete N Choice.all ∧
    (Nonempty (U.Reduction N Choice.all) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       ∃! e : (adams N σ Choice.all U.K ⧸
            G.I.map (algebraMap A (adams N σ Choice.all U.K))) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object,
          ∀ p : MvPolynomial σ A,
            e (Ideal.Quotient.mk _ (algebraMap (MvPolynomial σ A) (adams N σ Choice.all U.K) p)) =
              U.pdEnvelope.algebraMap.toRingHom
                (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) ∧
      (letI : Algebra (A ⧸ G.I) U.pdEnvelope.object :=
          U.pdEnvelope.structureMap.toRingHom.toAlgebra
       ∀ (ρ : U.Reduction N Choice.all) (x : adams N σ Choice.all U.K),
          ρ.fibreEquiv N Choice.all (Ideal.Quotient.mk _ x) = ρ.hom x)) := by
  obtain ⟨ρ⟩ := U.exists_reduction N Choice.all
  exact ⟨derivedFibreDiscrete U N Choice.all, ⟨ρ⟩, existsUnique_fibreEquiv U N Choice.all,
    fun ρ x => ρ.fibreEquiv_mk N Choice.all x⟩

end Presentation

end Clauses

/-! ### Non-vacuity -/

section Witness

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146. Joint non-vacuity over the integral prism: for the
line presentation `ℤ[X, T] → ℤ[X]` (`X ↦ X`, `T ↦ X + 1`) of `intPrism`, with the normalization
`intNormalized`, and for either Adams algebra, a reduction exists and the derived reduction is
discrete (with homology vanishing outside degree zero), the filtration inclusion `ρ(Mᵣ) ⊆ 𝒥^{[r]}`
holds, and the identity substitution of the presentation is naturally compatible with the
reductions. All hypotheses are therefore jointly satisfiable. -/
theorem diagFibre_witness (ch : Choice) :
    ∃ ρ : (linePresentation intPrism).Reduction intNormalized ch,
      (linePresentation intPrism).DerivedFibreDiscrete intNormalized ch ∧
      (∀ r : ℕ, ((linePresentation intPrism).order intNormalized ch r).map ρ.hom ≤
        (linePresentation intPrism).pdEnvelope.object.dividedPowers.pdFiltration r) ∧
      ∃ s : Substitution (linePresentation intPrism) (linePresentation intPrism),
        ∀ x : adams intNormalized (Fin 2) ch (linePresentation intPrism).K,
          ρ.hom (s.map intNormalized ch x) = s.pdMap (ρ.hom x) := by
  obtain ⟨ρ⟩ := (linePresentation intPrism).exists_reduction intNormalized ch
  let s : Substitution (linePresentation intPrism) (linePresentation intPrism) :=
    Substitution.rename (AlgHom.id _ _) id (fun _ => rfl)
  exact ⟨ρ, derivedFibreDiscrete _ intNormalized ch,
    fun r => ρ.order_map_le intNormalized ch r, s, s.pdMap_comp_reduction intNormalized ch ρ ρ⟩

end Witness

end Basics

end Masullo.ADIV.AllOrders
