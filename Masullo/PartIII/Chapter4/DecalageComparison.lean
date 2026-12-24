module

public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
public import Masullo.PartIII.Chapter4.DecalageComparison.GeneralComparison
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon
public import Masullo.PartIII.Chapter4.DecalageComparison.Decalage
public import Masullo.PartIII.Chapter4.DecalageComparison.PlaceParameters
public import Masullo.PartIII.Chapter4.DecalageComparison.Parameters
public import Masullo.PartIII.Chapter4.DecalageComparison.WeightCohomology
import Masullo.PartIII.Chapter4.DecalageComparison_Imports

/-! Complete, Part III, Chapter 4, §III.4.5 ("Higher derivatives and décalage"), pp. 344–355.

This file covers §III.4.5.1 ("Which primes should we retain?", pp. 344–345), i.e.

* the two families of series and the two complexes of (III.4.5.1.2)–(III.4.5.1.3) (reusing
  `IntegralModel.framedDerivedComplex` for `C_{G,g}(R)` and `deformedDeRham` for `GΩ_R`),
* the comparison `ε_R : C_0(R) → Ω•_{R/B}` of (III.4.5.1.5) with ordinary differential forms,
  obtained from the ordinary crystalline comparison over general bases,
* the completion `M_w = LΛ_{(w,h)} M` at a place and
* **Theorem III.4.5.1.1** (`3lt:main`, "The local criterion for a functorial comparison",
  p. 344): the comparison morphisms `ρ_g : GΩ_R ⟶ C_{G,g}(R)` in `D(S)` inducing `ε_R` at
  `h = 0`, and the equivalence of the three conditions `F_v = ℚ_p`, "all completed comparisons
  are equivalences", "the completed framed complexes admit functorial pullbacks together with a
  natural morphism from the completed site theory".

Companion files carry the layers this one rests on and the remaining theorems of §III.4.5:

* `…DecalageComparison.SpecialFibre` — the special fibre `C_0(R)`, the de Rham complex `Ω•_{R/B}`
  and the smooth framed charts `(R, g)` (split off from this file so that the later submodules can
  use them);
* `…DecalageComparison.SpecialFibreEpsilon` — the comparison `ε_R` of (III.4.5.1.5) with the
  independently fixed identifications `δ` of the divided diagonal with `C_0(R)`;
* `…DecalageComparison.Parameters` — the numerical parameters `u_j, c, J, s, N, Δ_v` of
  §§III.4.5.2–III.4.5.5 and the minimal order `a_t` of Proposition III.4.5.5.2 as functions of
  `(p, e, f)`;
* `…DecalageComparison.PlaceParameters` — the same parameters indexed by a place, with the table
  of §III.4.5.3.2 and Examples III.4.5.2.2, III.4.5.5.3 and III.4.5.5.4;
* `…DecalageComparison.Decalage` — the décalage `η_a` and `Lη_a` of §III.4.5.3, stated in any
  `Λ`-linear abelian category with pullbacks, hence available for complexes of sheaves;
* `…DecalageComparison.CompletionAtPlace` — the completion `M_w = LΛ_{(w,h)} M` at a place and
  the notion of a morphism that becomes an equivalence after it;
* `…DecalageComparison.IntegralDecomposition` — the completion `R_0 = R̂_w`, the formally étale
  Frobenius-twist lifts `R_J`, **Theorem III.4.5.2.1** (p. 346) and **Example III.4.5.2.2**
  (p. 347);
* `…DecalageComparison.GeneralComparison` — the **affine lemmas** for **Theorem III.4.5.3.1**
  (p. 348), stated on smooth framed charts in `D(V)`, and the sheaf-level shapes `atX`
  (Theorem III.4.5.3.1) and `gradedAtX` (Theorem III.4.5.5.1, p. 354) on the small étale site of
  `formalSiteFibre w X`, with the actual sheaves `completedRamifiedCrisComplex`,
  `gradedLubinTatePiece` and the actual `h̄`-action; the global sheaves `Y, Y', Ω` and `𝒞_{G,g,w}`
  are not in the library (see that file's header and the task report);
* `…DecalageComparison.WeightCohomology` — **Proposition III.4.5.5.2** (pp. 354–355): the weight-`n`
  cycles, boundaries and `H¹` of the divided diagonal of the affine line and the map induced by the
  fixed `ε` (`placeWeightComparison_line`).

All standing hypotheses of §III.4.5 (`g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, `s : LocalGround g v w`, `hw : w.asIdeal.LiesOver v.asIdeal`,
`hϖ : Irreducible ϖ_w`, the étale frame `t : FrameTaylor f`) are passed as explicit arguments,
never as proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

/-! #### Arithmetic descent of the framed comparison

The following helpers carry out the limit and normalization steps of Complete
§III.4.6.1.3, p. 358, using the arithmetic descent theorem proved for changes of frame. -/

section FrameComparisonProof

open FormalGroupDerivativeAux CochainComplex.DerivedExtensionScalars
open scoped Pointwise

section LiftedTerms

variable {B : Type} [CommRing B] (t : B)

private theorem frame_lift_mem_pow (V : ModuleCat.{0} B) (n : ℕ)
    (x : (moduleCatLift B).obj V) :
    x ∈ (Ideal.span {ULift.up t} ^ n • ⊤ : Submodule (ULift.{1} B) ((moduleCatLift B).obj V)) ↔
      x.down ∈ (Ideal.span {t} ^ n • ⊤ : Submodule B V) := by
  rw [mem_principal_pow, mem_principal_pow]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.down, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨ULift.up y, ULift.ext hy⟩

private theorem frame_lift_complete (V : ModuleCat.{0} B)
    (h : IsAdicComplete (Ideal.span {t}) V) :
    IsAdicComplete (Ideal.span {ULift.up t}) ((moduleCatLift B).obj V) := by
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · apply ULift.ext
    apply h.toIsHausdorff.haus
    intro n
    apply SModEq.zero.mpr
    exact (frame_lift_mem_pow t V n x).mp (SModEq.zero.mp (hx n))
  · have hc (m n : ℕ) (hmn : m ≤ n) :
        (f m).down ≡ (f n).down [SMOD (Ideal.span {t} ^ m • ⊤ : Submodule B V)] :=
      SModEq.sub_mem.mpr ((frame_lift_mem_pow t V m (f m - f n)).mp
        (SModEq.sub_mem.mp (hf hmn)))
    obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec (f := fun n => (f n).down)
      (fun {m n} hmn => hc m n hmn)
    let l : (moduleCatLift B).obj V := ULift.up L
    refine ⟨l, fun n => SModEq.sub_mem.mpr ?_⟩
    exact (frame_lift_mem_pow t V n (f n - l)).mpr
      (SModEq.sub_mem.mp (hL n))

private theorem frame_lift_regular (V : ModuleCat.{0} B) (h : IsSMulRegular V t) :
    IsSMulRegular ((moduleCatLift B).obj V) (ULift.up t) := by
  intro x y he
  exact ULift.ext (h (congrArg ULift.down he))

private theorem frame_lift_saturation (V : ModuleCat.{0} B) (n : ℕ) (m : ℕ)
    (h : IsSMulRegular (V ⧸ (Ideal.span {t} ^ n • ⊤ : Submodule B V)) (m : B)) :
    IsSMulRegular (((moduleCatLift B).obj V) ⧸
      (Ideal.span {ULift.up t} ^ n • ⊤ : Submodule (ULift.{1} B) ((moduleCatLift B).obj V)))
      (m : ULift.{1} B) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h ⊢
  intro x hx
  apply (frame_lift_mem_pow t V n x).mpr
  exact h x.down ((frame_lift_mem_pow t V n ((m : ULift.{1} B) • x)).mp hx)

end LiftedTerms

section ConstantTerm

variable (B : Type) [CommRing B]

private theorem frame_lift_q_surjective :
    Function.Surjective (uliftRingHom (PowerSeries.constantCoeff (R := B))) :=
  fun x => ⟨ULift.up (PowerSeries.C x.down), ULift.ext (PowerSeries.constantCoeff_C _)⟩

private theorem frame_lift_q_kernel :
    RingHom.ker (uliftRingHom (PowerSeries.constantCoeff (R := B))) =
      Ideal.span {ULift.up (PowerSeries.X (R := B))} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr (congrArg ULift.down hx)
    exact ⟨ULift.up y, ULift.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply ULift.ext
    change PowerSeries.constantCoeff (PowerSeries.X * y.down) = 0
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

private theorem frame_lift_h_regular :
    IsRegular (ULift.up (PowerSeries.X (R := B)) : ULift.{1} (PowerSeries B)) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  exact ULift.ext (PowerSeries.X_mul_cancel (congrArg ULift.down h))

/-- The map between the ordinary quotients of a module and its universe lift is
bijective when its adjoint is the lifted quotient unit. -/
private theorem frame_lift_reduction_bijective (N : ModuleCat.{0} (PowerSeries B))
    (f : (ModuleCat.extendScalars.{1,1,1}
        (uliftRingHom (PowerSeries.constantCoeff (R := B)))).obj
          ((moduleCatLift (PowerSeries B)).obj N) ⟶
      (moduleCatLift B).obj ((ModuleCat.extendScalars.{0,0,0} (PowerSeries.constantCoeff (R := B))).obj N))
    (hf : (ModuleCat.extendRestrictScalarsAdj.{1,1,1}
        (uliftRingHom (PowerSeries.constantCoeff (R := B)))).homEquiv _ _ f =
      (moduleCatLift (PowerSeries B)).map
        ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} (PowerSeries.constantCoeff (R := B))).unit.app N)) :
    Function.Bijective f := by
  let q := PowerSeries.constantCoeff (R := B)
  let q' := uliftRingHom q
  let A := ModuleCat.extendRestrictScalarsAdj.{0,0,0} q
  let A' := ModuleCat.extendRestrictScalarsAdj.{1,1,1} q'
  let N' := (moduleCatLift (PowerSeries B)).obj N
  have h₁ := fibre_unit_exact q (PowerSeries.X (R := B))
    (fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C _⟩)
    (by ext x; exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm) N
  have h₂ := fibre_unit_exact q' (ULift.up (PowerSeries.X (R := B)))
    (frame_lift_q_surjective B) (frame_lift_q_kernel B) N'
  have hcomm (x : N') : f (A'.unit.app N' x) = ULift.up (A.unit.app N x.down) :=
    congrArg (fun g => g x) hf
  constructor
  · intro x y hxy
    obtain ⟨x', rfl⟩ := h₂.2 x
    obtain ⟨y', rfl⟩ := h₂.2 y
    have hxy' := (hcomm x').symm.trans (hxy.trans (hcomm y'))
    have hzero : A.unit.app N ((x' - y').down) = 0 := by
      change A.unit.app N (x'.down - y'.down) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg ULift.down hxy'
    obtain ⟨z, hz⟩ := (h₁.1 _).mp hzero
    have hz' : (ULift.up (PowerSeries.X (R := B)) : ULift.{1} (PowerSeries B)) •
        (ULift.up z : N') = x' - y' := ULift.ext hz
    have he := (h₂.1 (x' - y')).mpr ⟨ULift.up z, hz'⟩
    change A'.unit.app N' (x' - y') = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact he
  · intro y
    obtain ⟨x, hx⟩ := h₁.2 y.down
    let x' : N' := ULift.up x
    exact ⟨A'.unit.app N' x', (hcomm x').trans (ULift.ext hx)⟩

end ConstantTerm

section FrameTerms

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S₀" => PowerSeries (𝓞 H)

private def frameComplexModel (ch : FramedChart H) : CochainComplex (ModuleCat.{0} S₀) ℤ :=
  (M.framedComplex ch.frame).extend ComplexShape.embeddingUpNat

private def liftedFrameComplexModel (ch : FramedChart H) :
    CochainComplex (ModuleCat.{1} (ULift.{1} S₀)) ℤ :=
  ((moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj (frameComplexModel M ch)

local notation "K" => frameComplexModel M
local notation "L" => liftedFrameComplexModel M

private theorem frame_term_complete (ch : FramedChart H) (i : ℤ) :
    IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) ((K ch).X i) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) (PowerSeries ch.ring.obj) := by
      rw [← IsAdicComplete.map_algebraMap_iff (S := PowerSeries ch.ring.obj), Ideal.map_span,
        Set.image_singleton]
      rw [show algebraMap S₀ (PowerSeries ch.ring.obj) PowerSeries.X = PowerSeries.X from
        PowerSeries.map_X _]
      infer_instance
    have : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) ((M.framedComplex ch.frame).X n) := by
      classical
      exact @IsAdicComplete.pi S₀ _ (Ideal.span {PowerSeries.X})
        (Fin n ↪o Fin ch.dim) (fun _ ↦ PowerSeries ch.ring.obj) _ _ (by infer_instance) (fun _ ↦ h)
    exact IsAdicComplete.of_linearEquiv ((M.framedComplex ch.frame).extendXIso
      ComplexShape.embeddingUpNat (i := n) rfl).toLinearEquiv.symm
  · have : Subsingleton ((K ch).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex ch.frame).isZero_extend_X
        ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    infer_instance

private theorem frame_term_regular (ch : FramedChart H) (i : ℤ) :
    IsSMulRegular ((K ch).X i) (PowerSeries.X (R := 𝓞 H)) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    apply (((M.framedComplex ch.frame).extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl).toLinearEquiv.isSMulRegular_congr _).mpr
    change IsSMulRegular ((Fin n ↪o Fin ch.dim) → PowerSeries ch.ring.obj)
      (PowerSeries.X (R := 𝓞 H))
    intro a b hab
    funext I
    have h : PowerSeries.map (algebraMap (𝓞 H) ch.ring.obj) PowerSeries.X * a I =
        PowerSeries.map (algebraMap (𝓞 H) ch.ring.obj) PowerSeries.X * b I := congrFun hab I
    rw [PowerSeries.map_X] at h
    exact PowerSeries.X_mul_cancel h
  · have : Subsingleton ((K ch).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex ch.frame).isZero_extend_X
        ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    exact Function.injective_of_subsingleton _

private theorem frame_quotient_regular (ch : FramedChart H) (i : ℤ) (n m : ℕ) (hm : m ≠ 0) :
    IsSMulRegular (((K ch).X i) ⧸
      (Ideal.span {PowerSeries.X (R := 𝓞 H)} ^ n • ⊤ : Submodule S₀ ((K ch).X i))) (m : S₀) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  apply framed_term_div M ch.frame (m : S₀) _ i n
  rw [map_natCast, map_natCast]
  have : Module.Flat (𝓞 H) ch.ring.obj := inferInstance
  have hreg : IsSMulRegular ch.ring.obj (m : 𝓞 H) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hm))
  intro x y he
  apply hreg
  change (m : 𝓞 H) • x = (m : 𝓞 H) • y
  rw [Algebra.smul_def, Algebra.smul_def, map_natCast]
  exact he

private theorem frame_lifted_term_complete (ch : FramedChart H) (i : ℤ) :
    IsAdicComplete (Ideal.span {ULift.up (PowerSeries.X (R := 𝓞 H))}) ((L ch).X i) :=
  frame_lift_complete _ _ (frame_term_complete M ch i)

private theorem frame_lifted_term_regular (ch : FramedChart H) (i : ℤ) :
    IsSMulRegular ((L ch).X i) (ULift.up (PowerSeries.X (R := 𝓞 H))) :=
  frame_lift_regular _ _ (frame_term_regular M ch i)

private theorem frame_lifted_quotient_regular (ch : FramedChart H) (i : ℤ) (n m : ℕ) (hm : m ≠ 0) :
    IsSMulRegular (((L ch).X i) ⧸
      (Ideal.span {ULift.up (PowerSeries.X (R := 𝓞 H))} ^ n • ⊤ :
        Submodule (ULift.{1} S₀) ((L ch).X i))) (m : ULift.{1} S₀) :=
  frame_lift_saturation _ _ n m (frame_quotient_regular M ch i n m hm)

private def frameModelIso (ch : FramedChart H) :
    DerivedCategory.Q.obj (L ch) ≅ chartFramedComplex M ch :=
  ((moduleCatLift S₀).mapDerivedCategoryFactors.app (K ch)).symm

private theorem frame_normalization_comp {D : Type*} [Category* D]
    {X X' Y Z Z' W V V' : D}
    (j : X ≅ X') (k : X ⟶ Y) (a : Y ⟶ Z) (a' : Y ⟶ V)
    (c : X' ⟶ Z') (b : Z' ⟶ W) (e : Z ⟶ W)
    (d : Z ⟶ V) (g : W ⟶ V') (v : V ⟶ V')
    (hκ : k ≫ a ≫ e = j.hom ≫ c ≫ b) (hnat : d ≫ v = e ≫ g)
    (hcomp : a' = a ≫ d) :
    c ≫ b ≫ g = j.inv ≫ (k ≫ a') ≫ v := by
  simp only [hcomp, Category.assoc, hnat]
  rw [← Category.assoc a e g, ← Category.assoc k (a ≫ e) g, hκ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The ordinary reduction of the lifted framed cochain model, compatible with the
specified derived reduction. This uses the adjunction-unit normalization of the
universe-lift comparison. -/
private theorem frame_reduction_model (ch : FramedChart H) :
    ∃ e : (modHCochain (𝓞 H)).obj (L ch) ≅
      ((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend
          ComplexShape.embeddingUpNat),
      (derivedModHData (𝓞 H)).comparison.app (L ch) ≫ DerivedCategory.Q.map e.hom =
        (derivedModHLift (𝓞 H)).map (frameModelIso M ch).hom ≫
          liftedFramedReductionHom M ch.frame ≫
            ((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app
              ((KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend
                ComplexShape.embeddingUpNat)).hom := by
  let B := 𝓞 H
  let q := PowerSeries.constantCoeff (R := B)
  let q' := uliftRingHom q
  let T := totalDerivedExtensionScalars.{0,0,0} q
  let T' := totalDerivedExtensionScalars.{1,1,0} q'
  let E := (ModuleCat.extendScalars.{0,0,0} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let U := (moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := (moduleCatLift B).mapHomologicalComplex (ComplexShape.up ℤ)
  let C := K ch
  let O := (KaehlerDifferential.deRhamComplex B ch.ring.obj).extend ComplexShape.embeddingUpNat
  obtain ⟨b, hb, hκ⟩ := derivedModHLiftIso_normalized B C
  have hb' (i : ℤ) : Function.Bijective (b.f i) :=
    frame_lift_reduction_bijective B (C.X i) (b.f i) (hb i)
  have (i : ℤ) : IsIso (b.f i) := (ConcreteCategory.isIso_iff_bijective _).2 (hb' i)
  have hbiso : IsIso b := HomologicalComplex.Hom.isIso_of_components b
  have he₀ := M.framedComplexReductionHom_isIso ch.frame
  let e₀ : E.obj C ≅ O :=
    (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} q)
      (M.framedComplex ch.frame) ComplexShape.embeddingUpNat).symm ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
        (asIso (M.framedComplexReductionHom ch.frame))
  refine ⟨@asIso _ _ _ _ b hbiso ≪≫ W.mapIso e₀, ?_⟩
  let WQ := (moduleCatLift B).mapDerivedCategory
  let j := (moduleCatLift S₀).mapDerivedCategoryFactors.app C
  let jE := (moduleCatLift B).mapDerivedCategoryFactors.app (E.obj C)
  let jO := (moduleCatLift B).mapDerivedCategoryFactors.app O
  have he₀' : M.framedDerivedReductionHom ch.frame =
      T.comparison.app C ≫ DerivedCategory.Q.map e₀.hom := by
    let f := (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars.{0,0,0} q)
          (M.framedComplex ch.frame) ComplexShape.embeddingUpNat).inv
    let g := HomologicalComplex.extendMap (M.framedComplexReductionHom ch.frame)
            ComplexShape.embeddingUpNat
    have hmap : DerivedCategory.Q.map e₀.hom = DerivedCategory.Q.map f ≫ DerivedCategory.Q.map g :=
      DerivedCategory.Q.map_comp f g
    exact (congrArg (fun v : DerivedCategory.Q.obj (E.obj C) ⟶ DerivedCategory.Q.obj O =>
      T.comparison.app C ≫ v) hmap).symm
  have hnat : WQ.map (DerivedCategory.Q.map e₀.hom) ≫ jO.hom =
      jE.hom ≫ DerivedCategory.Q.map (W.map e₀.hom) :=
    (moduleCatLift B).mapDerivedCategoryFactors.hom.naturality e₀.hom
  have hκ' : (derivedModHLiftIso B (DerivedCategory.Q.obj C)).hom ≫
      WQ.map (T.comparison.app C) ≫ jE.hom =
        T'.functor.map j.hom ≫ T'.comparison.app (U.obj C) ≫ DerivedCategory.Q.map b := hκ
  change T'.comparison.app (U.obj C) ≫ DerivedCategory.Q.map (b ≫ W.map e₀.hom) =
      T'.functor.map j.inv ≫ ((derivedModHLiftIso B (DerivedCategory.Q.obj C)).hom ≫
        WQ.map (M.framedDerivedReductionHom ch.frame)) ≫ jO.hom
  have hM : WQ.map (M.framedDerivedReductionHom ch.frame) =
      WQ.map (T.comparison.app C) ≫ WQ.map (DerivedCategory.Q.map e₀.hom) :=
    (congrArg WQ.map he₀').trans (WQ.map_comp _ _)
  have hcompose := frame_normalization_comp (T'.functor.mapIso j)
    (derivedModHLiftIso B (DerivedCategory.Q.obj C)).hom
    (WQ.map (T.comparison.app C)) (WQ.map (M.framedDerivedReductionHom ch.frame))
    (T'.comparison.app (U.obj C)) (DerivedCategory.Q.map b) jE.hom
    (WQ.map (DerivedCategory.Q.map e₀.hom)) (DerivedCategory.Q.map (W.map e₀.hom)) jO.hom
    hκ' hnat hM
  have hmap := congrArg (fun f => T'.comparison.app (U.obj C) ≫ f)
    (DerivedCategory.Q.map_comp b (W.map e₀.hom))
  exact hmap.trans hcompose

end FrameTerms

section Transport

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "S₀" => PowerSeries (𝓞 H)

private theorem frame_transport {D E : Type*} [Category* D] [Category* E]
    (r : D ⥤ E) {X X' Y : D} {Z : E} (e : X' ≅ X)
    (d : r.obj Y ⟶ Z) (ε : r.obj X ⟶ Z) (φ : X' ⟶ Y)
    (hφ : r.map φ ≫ d = r.map e.hom ≫ ε) :
    ∃ ρ : X ⟶ Y, r.map ρ ≫ d = ε := by
  refine ⟨e.inv ≫ φ, ?_⟩
  rw [Functor.map_comp, Category.assoc, hφ, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, r.map_id, Category.id_comp]

/-- Transport a comparison on the fixed common presentation to the site complex using the
second anchoring equation of the canonical divided-diagonal identification. -/
private theorem frame_of_presentation (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (hψ : IsLinearPartMap M ch ψ)
    (φ : DerivedCategory.Q.obj (presentationModel M (chosenSiteModel M)
      (chartPresentation M (chosenSiteModel M) ch).P) ⟶ chartFramedComplex M ch)
    (hφ : (derivedModHLift (𝓞 H)).map φ ≫ liftedFramedReductionHom M ch.frame =
      (chartPresentation M (chosenSiteModel M) ch).toFrame ≫ derivedLinearPart M ch ψ) :
    ∃ ρ : chartDeformedDeRham M ch ⟶ chartFramedComplex M ch,
      (derivedModHLift (𝓞 H)).map ρ ≫ liftedFramedReductionHom M ch.frame =
        specialFibreDeRhamComparison M ch.ring := by
  let G := chosenSiteModel M
  let cp := chartPresentation M G ch
  let r := derivedModHLift (𝓞 H)
  let L := (moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)
  let a := (ChainAlgebra.evaluation (CommRingCat.of S₀)).map (G.toGlobal.app cp.P)
  have ha : QuasiIso a := G.global_qi cp.P
  have ha' : QuasiIso (L.map a) := HomologicalComplex.quasiIso_map_of_preservesHomology a _
  let b : DerivedCategory.Q.obj (presentationModel M G cp.P) ⟶ (siteOnAffines M G).obj cp.P.ring :=
    DerivedCategory.Q.map (L.map a)
  have hb : IsIso b := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha'
  let e : DerivedCategory.Q.obj (presentationModel M G cp.P) ≅ deformedDeRham M (smoothAffineBScheme ch.ring) :=
    asIso b ≪≫ siteOnAffinesIso M G cp.P.ring ≪≫
      eqToIso (congrArg (fun R ↦ deformedDeRham M (smoothAffineBScheme R)) cp.ring_eq)
  let ε : r.obj (deformedDeRham M (smoothAffineBScheme ch.ring)) ⟶
      (formsOnAffines (H := H)).obj ch.ring := specialFibreDeRhamComparison M ch.ring
  let d : r.obj (chartFramedComplex M ch) ⟶ (formsOnAffines (H := H)).obj ch.ring :=
    liftedFramedReductionHom M ch.frame
  change ∃ ρ : deformedDeRham M (smoothAffineBScheme ch.ring) ⟶ chartFramedComplex M ch,
    r.map ρ ≫ d = ε
  apply frame_transport r e d ε φ
  have he : r.map e.hom =
      presentationToFibre M G cp.P ≫ eqToHom (congrArg (deformedSpecialFibre M) cp.ring_eq) := by
    have hmap : r.map b = presentationToSite M G cp.P := rfl
    have hcast : r.map (eqToHom (congrArg
        (fun R ↦ deformedDeRham M (smoothAffineBScheme R)) cp.ring_eq)) =
          eqToHom (congrArg (deformedSpecialFibre M) cp.ring_eq) := by
      rw [eqToHom_map]
      rfl
    have he' : e.hom = b ≫ (siteOnAffinesIso M G cp.P.ring).hom ≫
        eqToHom (congrArg (fun R ↦ deformedDeRham M (smoothAffineBScheme R)) cp.ring_eq) := rfl
    rw [he', r.map_comp, r.map_comp, hmap, hcast, presentationToFibre_def]
    exact (Category.assoc (presentationToSite M G cp.P)
      (r.map (siteOnAffinesIso M G cp.P.ring).hom)
      (eqToHom (congrArg (deformedSpecialFibre M) cp.ring_eq))).symm
  have hanchor : cp.toFrame ≫ (canonicalDiagonal M G ch).hom = r.map e.hom :=
    ((isCanonicalDiagonal_def M G _).mp (canonicalDiagonal_spec M G)).2.1 ch |>.trans he.symm
  have hlin : (canonicalDiagonal M G ch).hom ≫ ε =
      derivedLinearPart M ch ψ := specialFibreDeRhamComparison_linearPart M ch ψ hψ
  have hlin' := congrArg (fun f : frameSpecialFibre M ch ⟶ (formsOnAffines (H := H)).obj ch.ring =>
    cp.toFrame ≫ f) hlin.symm
  have hcomp := congrArg (fun f : presentationSpecialFibre M G cp.P ⟶
    deformedSpecialFibre M ch.ring => f ≫ ε) hanchor
  exact hφ.trans (hlin'.trans ((Category.assoc _ _ _).symm.trans hcomp))

end Transport

section ReductionDiagram

private theorem frame_map_normalized {C D : Type*} [Category* C] [Category* D]
    (Q : C ⥤ D) {X Y Z V W : C} (s : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ W)
    (e : V ≅ W) :
    Q.map (s ≫ (a ≫ b ≫ e.inv)) ≫ Q.map e.hom = Q.map s ≫ Q.map a ≫ Q.map b := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← Q.map_comp, Iso.inv_hom_id, Q.map_id, Category.comp_id]

private theorem frame_source_normalized {D : Type*} [Category* D]
    {X X' A B C C' V W : D} (t : X ⟶ X') (a : X ⟶ A) (b : X' ⟶ B)
    (f : A ⟶ B) (g : B ⟶ C) (p : C' ≅ C) (q : V ≅ W) (u : C' ⟶ V)
    (v : C ⟶ W)
    (h : t ≫ b = a ≫ f) (hu : u ≫ q.hom = p.hom ≫ v) :
    a ≫ f ≫ g ≫ v = t ≫ (b ≫ g ≫ p.inv) ≫ u ≫ q.hom := by
  simp only [Category.assoc, hu, Iso.inv_hom_id_assoc]
  rw [← Category.assoc t b, h, Category.assoc]

private theorem frame_glued_normalized {C D : Type*} [Category* C] [Category* D] (r : C ⥤ D)
    {P K L Y : C} (s : P ≅ K) (j : L ≅ Y) (φ : P ⟶ L)
    {A B W V : D} (a : r.obj P ⟶ A) (b : r.obj L ⟶ B) (f : A ⟶ B)
    (e : B ⟶ W) (q : V ≅ W) (d : r.obj Y ⟶ V) (ε : r.obj K ⟶ V)
    (hφ : r.map φ ≫ b = a ≫ f)
    (he : b ≫ e = r.map j.hom ≫ d ≫ q.hom)
    (hf : a ≫ f ≫ e = r.map s.hom ≫ ε ≫ q.hom) :
    r.map (s.inv ≫ φ ≫ j.hom) ≫ d = ε := by
  apply (cancel_mono q.hom).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [← he, ← Category.assoc (r.map φ) b, hφ, Category.assoc, hf,
    ← r.map_comp_assoc, s.inv_hom_id, r.map_id, Category.id_comp]

end ReductionDiagram

section ArithmeticFrameComparison

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S₀" => PowerSeries (𝓞 H)
local notation "E₀" => modHCochain (𝓞 H)
local notation "D₀" => derivedModHData (𝓞 H)
local notation "r₀" => derivedModHLift (𝓞 H)

private def frameParameter : ULift.{1} S₀ := ULift.up PowerSeries.X
local notation "h₀" => frameParameter (H := H)
local notation "L" => liftedFrameComplexModel M
local notation "W₀" => Functor.mapHomologicalComplex (moduleCatLift (𝓞 H)) (ComplexShape.up ℤ)

section PathOrigin

/-- The constant coefficient of the moment of order `r`. At the origin the
sequence `s_k` becomes `k = k.choose 1`, whose forward differences at zero
vanish except in order one. -/
private theorem frame_newton_origin (r : ℕ) :
    M.newtonCoeff 0 r = if r = 1 then 1 else 0 := by
  rw [← fwdDiff_iter_choose_zero (R := 𝓞 H) 1 r, fwdDiff_iter_eq_sum_shift,
    IntegralModel.newtonCoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff, (M.scalarQuotient_spec _).2]
  simp only [map_natCast, zero_add, smul_eq_mul, mul_one, Nat.choose_one_right,
    zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- Paper: Complete (III.4.6.1.1), p. 356. The value of the moment on
`z^(r+1)`, with the parameter left formal. -/
private def frame_moment {T : Type*} [CommRing T] [Algebra (𝓞 H) T]
    (x : T) (r : ℕ) : PowerSeries T :=
  PowerSeries.C x ^ r * PowerSeries.mk (fun j ↦ algebraMap (𝓞 H) T (M.newtonCoeff j (r+1)))

/-- The `j`-th scalar coefficient has polynomial degree at most `j+1` in the
step number, so its `(r+1)`-st difference vanishes for `j < r`. -/
private theorem frame_moment_order {T : Type*} [CommRing T] [Algebra (𝓞 H) T]
    (x : T) (r : ℕ) : PowerSeries.X ^ r ∣ frame_moment M x r := by
  apply dvd_mul_of_dvd_right
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  obtain ⟨p, hd, _, hp⟩ := M.newtonInterpolation j
  have he (k : ℕ) : p.eval (k : H) =
      algebraMap (𝓞 H) H (PowerSeries.coeff j (M.scalarQuotient k)) := (hp k).1
  have hz := congrFun
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hd.trans_lt (Nat.succ_lt_succ hj))) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at hz
  have hN : M.newtonCoeff j (r+1) = 0 := by
    apply RingOfIntegers.coe_injective
    rw [IntegralModel.newtonCoeff, map_sum, map_zero, ← hz]
    simp only [zero_add, Nat.smul_one_eq_cast, he, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, map_mul, map_pow, map_neg, map_one,
      map_natCast]
  rw [PowerSeries.coeff_mk, hN, map_zero]

variable {T : Type*} [CommRing T] [Algebra (𝓞 H) T] {a : ℕ}

/-- Paper: Complete (III.4.6.1.2), p. 356. The successive moments of a full
jet of increments with positive exponents. The index `ν j` encodes exponent
`ν j + 1`. At precision `n+1` only terms of total degree at most `a+n` contribute. -/
private def frame_path_series (x : Fin a → T) (z : (Fin a → ℕ) → PowerSeries T) :
    PowerSeries T :=
  PowerSeries.mk fun n ↦ ∑ ν ∈ (Finset.Iic (fun _ : Fin a ↦ n)).filter
    (fun ν ↦ ∑ j, ν j ≤ n), PowerSeries.coeff n (z ν * ∏ j, frame_moment M (x j) (ν j))

/-- Any finite truncation containing the terms through total degree `a+n`
gives the same coefficient of order `n`. This gives compatibility in the
parameter precision also for jets over a rational coefficient algebra. -/
private theorem frame_path_coeff (x : Fin a → T) (z : (Fin a → ℕ) → PowerSeries T)
    (n : ℕ) (s : Finset (Fin a → ℕ)) (hs : ∀ ν : Fin a → ℕ, ∑ j, ν j ≤ n → ν ∈ s) :
    PowerSeries.coeff n (frame_path_series M x z) =
      PowerSeries.coeff n (∑ ν ∈ s, z ν * ∏ j, frame_moment M (x j) (ν j)) := by
  rw [frame_path_series, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_subset (fun ν hν ↦ hs ν (Finset.mem_filter.mp hν).2) ?_
  intro ν _ hν
  have h : n < ∑ j, ν j := lt_of_not_ge fun e ↦ hν (Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr fun i ↦ (Finset.single_le_sum (f := ν)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans e, e⟩)
  refine PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right ?_ _) n h
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ ↦ frame_moment_order M (x i) (ν i))

private theorem frame_origin_moment_eq (x : Fin a → T) (z : (Fin a → ℕ) → PowerSeries T) :
    PowerSeries.constantCoeff (frame_path_series M x z) = PowerSeries.constantCoeff (z 0) := by
  have hs (ν : Fin a → ℕ) (h : ∑ j, ν j ≤ 0) : ν ∈ ({0} : Finset (Fin a → ℕ)) := by
    exact Finset.mem_singleton.mpr (funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := ν) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h))
  have h0 (i : Fin a) : PowerSeries.constantCoeff (frame_moment M (x i) 0) = 1 := by
    rw [frame_moment, pow_zero, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk, frame_newton_origin]
    exact map_one _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, frame_path_coeff M x z 0 _ hs,
    Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_prod]
  simp only [Pi.zero_apply, h0, Finset.prod_const_one, mul_one]

/-- Paper: Complete §III.4.6.1.3, p. 358. Test the special fibre on the path
formula for any jet with the specified linear coefficients on paths of
distinct coordinates. The other coefficients are immaterial at precision one.
This formulation does not require integral lifts of higher rational coefficients. -/
private def FramePathOrigin (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj) : Prop :=
  ∀ (a : ℕ) (u : dividedDiffCochains M ch.ring.obj ch.dim a)
    (z : (Fin a → Fin ch.dim) → (Fin a → ℕ) → PowerSeries ch.ring.obj),
    (∀ I, Function.Injective I → PowerSeries.constantCoeff (z I 0) =
      dividedDiffCochainsCoeff M u (fun j ↦ unitIndex (I j))) →
    ψ.f a (eqToHom (frameDividedComplex_X M ch a).symm u) =
      ∑ I : Fin a → Fin ch.dim,
        PowerSeries.constantCoeff
          (frame_path_series M (fun j ↦ ch.pres (MvPolynomial.X (I j))) (z I)) •
          exteriorPower.ιMulti ch.ring.obj a (fun j ↦ KaehlerDifferential.D (𝓞 H) ch.ring.obj
            (ch.pres (MvPolynomial.X (I j))))

private theorem frame_path_origin (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (hψ : IsLinearPartMap M ch ψ) : FramePathOrigin M ch ψ := by
  intro a u z hz
  rw [(isLinearPartMap_def M ch ψ).mp hψ a u, linearPart_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : Function.Injective I
  · rw [frame_origin_moment_eq, hz I hI]
  · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hI
    have hw := (exteriorPower.ιMulti ch.ring.obj a).map_eq_zero_of_eq
      (fun k ↦ KaehlerDifferential.D (𝓞 H) ch.ring.obj (ch.pres (MvPolynomial.X (I k))))
      (i := i) (j := j) (by rw [he]) hij
    rw [hw, smul_zero, smul_zero]

end PathOrigin

/-- The common presentation computes the normalized cosimplicial cochains
on which the jet formula is evaluated. Both arrows are quasi-isomorphisms. -/
private def frame_concrete_iso (ch : FramedChart H) :
    let G := chosenSiteModel M
    let cp := chartPresentation M G ch
    DerivedCategory.Q.obj (presentationModel M G cp.P) ≅
      DerivedCategory.Q.obj (((moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RelativeAlgebra.cochains S₀).obj ((deformedPresentationRings M).obj cp.P)).extend
          ComplexShape.embeddingUpNat)) := by
  intro G cp
  let a := (ChainAlgebra.evaluation (CommRingCat.of S₀)).map (G.toConcrete.app cp.P)
  let b := (RelativeAlgebra.κ S₀).app ((deformedPresentationRings M).obj cp.P)
  have ha : QuasiIso a := G.concrete_qi cp.P
  have hb : QuasiIso b := deformedDeRham_concrete_comparison M cp.P
  have hab : QuasiIso (a ≫ b) := quasiIso_comp a b (hφ := ha) (hφ' := hb)
  let t := ((moduleCatLift S₀).mapHomologicalComplex (ComplexShape.up ℤ)).map (a ≫ b)
  have ht : QuasiIso t := HomologicalComplex.quasiIso_map_of_preservesHomology (a ≫ b) _
  have hi : IsIso (DerivedCategory.Q.map t) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ht
  exact @asIso _ _ _ _ (DerivedCategory.Q.map t) hi

/-- Paper: Complete §III.4.6.1.1–3, pp. 356–358. On the normalized cochains of the
concrete presentation, construct the finite derived arrows into the arithmetic
square from the rational path formula and the product of the local Taylor roofs.
Only consecutive precisions must agree in the derived category. At precision one,
pullback to the common presentation must give the path evaluation at the origin
under one normalized identification of the framed special fibre. -/
private theorem frame_derived_path_comparison (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (hψ : FramePathOrigin M ch ψ) :
    let cp := chartPresentation M (chosenSiteModel M) ch
    let O := (KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend ComplexShape.embeddingUpNat
    ∃ e : (E₀).obj (L ch) ≅ (W₀).obj O,
      (D₀).comparison.app (L ch) ≫ DerivedCategory.Q.map e.hom =
        (r₀).map (frameModelIso M ch).hom ≫ liftedFramedReductionHom M ch.frame ≫
          ((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app O).hom ∧
      FrameDescent.HasFiniteMaps (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
        h₀ (frame_concrete_iso M ch)
        ((cp.frameReduction ≫
          (W₀).map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) ≫ e.inv) ≫
          (E₀).map (FrameDescent.diagonal h₀ (L ch))) := by
  sorry

/-- Paper: Complete §III.4.6.1.1–3, pp. 356–358. Finite-precision arithmetic descent data on
the chosen common presentation. At each parameter precision, the rational jet formula
(III.4.6.1.2) and the local Taylor comparisons through the roofs (III.4.6.1.4) are to give a
map into the arithmetic cocone of (III.4.6.1.6). The maps are compatible with the
precision transitions and with a single rational arrow. The source replacement
and strict cochain equations record the representatives needed for arithmetic descent. At precision one the cochain
reduction is the prescribed linear-part map composed with the fixed
`ChartPresentation.frameReduction` and the normalized identification of the framed model. -/
private theorem frame_finite_arithmetic_comparison (ch : FramedChart H)
    (ψ : frameDividedComplex M ch ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj)
    (hψ : IsLinearPartMap M ch ψ)
    (e : (E₀).obj (L ch) ≅ (W₀).obj ((KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend
      ComplexShape.embeddingUpNat))
    (he : (D₀).comparison.app (L ch) ≫ DerivedCategory.Q.map e.hom =
      (r₀).map (frameModelIso M ch).hom ≫ liftedFramedReductionHom M ch.frame ≫
        ((moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app
          ((KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend
            ComplexShape.embeddingUpNat)).hom) :
    let G := chosenSiteModel M
    let cp := chartPresentation M G ch
    let K := presentationModel M G cp.P
    let I := Ideal.span {h₀}
    let W := arithmeticCocone h₀ (L ch)
    let α := cp.frameReduction ≫
      (W₀).map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) ≫ e.inv
    ∃ (P : CochainComplex (ModuleCat.{1} (ULift.{1} S₀)) ℤ) (s : P ⟶ K)
      (aQ : P ⟶ arithmeticRational h₀ (L ch))
      (a : ∀ n : ℕ, P ⟶ powQuotientComplex I n W),
      QuasiIso s ∧
      (∀ m n (hmn : m ≤ n), a n ≫ powQuotientComplexTransition I hmn W = a m) ∧
      (∀ n, a n ≫ powQuotientComplexMap I n (arithmeticCoconeRationalProjection h₀ (L ch)) =
        aQ ≫ powQuotientComplexUnit I n (arithmeticRational h₀ (L ch))) ∧
      (E₀).map (a 1) = ((E₀).map s ≫ α) ≫
        (E₀).map (arithmeticCoconeUnit h₀ (L ch) ≫ powQuotientComplexUnit I 1 W) := by
  intro G cp K I W α
  obtain ⟨e', he', ha⟩ := frame_derived_path_comparison M ch ψ (frame_path_origin M ch ψ hψ)
  have hi : IsIso ((D₀).comparison.app (L ch)) :=
    fibre_quotient_comparison_isIso (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
      h₀ (frame_lift_q_surjective _) (frame_lift_q_kernel _) (L ch)
        (frame_lifted_term_regular M ch) (frame_lift_h_regular _)
  have heq : DerivedCategory.Q.map e'.hom = DerivedCategory.Q.map e.hom :=
    (cancel_epi ((D₀).comparison.app (L ch))).mp (he'.trans he.symm)
  have hinv : DerivedCategory.Q.map e'.inv = DerivedCategory.Q.map e.inv := by
    apply (cancel_mono (DerivedCategory.Q.map e.hom)).mp
    rw [← DerivedCategory.Q.map_comp e.inv, e.inv_hom_id, ← heq, ← DerivedCategory.Q.map_comp,
      e'.inv_hom_id]
  apply FrameDescent.finite_arithmetic (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
    h₀ (frame_lift_q_surjective _) (frame_lift_q_kernel _) (frame_lifted_term_complete M ch)
      (frame_lifted_term_regular M ch) (frame_lifted_quotient_regular M ch)
        (frame_concrete_iso M ch) α
  have hα : DerivedCategory.Q.map ((cp.frameReduction ≫
      (W₀).map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) ≫ e'.inv) ≫
        (E₀).map (FrameDescent.diagonal h₀ (L ch))) =
      DerivedCategory.Q.map (α ≫ (E₀).map (FrameDescent.diagonal h₀ (L ch))) := by
    simp only [α, Functor.map_comp, hinv]
  exact FrameDescent.HasFiniteMaps.congr _ _ ha hα

private theorem frame_comparison_from_finite (ch : FramedChart H) :
    ∃ ρ : chartDeformedDeRham M ch ⟶ chartFramedComplex M ch,
      (r₀).map ρ ≫ liftedFramedReductionHom M ch.frame = specialFibreDeRhamComparison M ch.ring := by
  obtain ⟨ψ, hψ⟩ := exists_linearPartMap M ch
  obtain ⟨e, he⟩ := frame_reduction_model M ch
  obtain ⟨P, s, aQ, a, hs, ha, hQ, hred⟩ := frame_finite_arithmetic_comparison M ch ψ hψ e he
  let G := chosenSiteModel M
  let cp := chartPresentation M G ch
  let K := presentationModel M G cp.P
  let j := frameModelIso M ch
  let ψ₀ := (W₀).map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)
  let α := cp.frameReduction ≫ ψ₀ ≫ e.inv
  obtain ⟨φ, hφ, _⟩ := derived_arithmetic_glue_of_finite
    (q := uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))) (param := h₀)
    (frame_lift_q_surjective _) (frame_lift_q_kernel _) (frame_lift_h_regular _)
    (frame_lifted_term_complete M ch) (frame_lifted_term_regular M ch)
    (frame_lifted_quotient_regular M ch) ((E₀).map s ≫ α) a ha aQ hQ hred
  let u : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K :=
    @asIso _ _ _ _ (DerivedCategory.Q.map s) ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hs)
  let φ' : DerivedCategory.Q.obj K ⟶ chartFramedComplex M ch := u.inv ≫ φ ≫ j.hom
  apply frame_of_presentation M ch ψ hψ φ'
  let O := (KaehlerDifferential.deRhamComplex (𝓞 H) ch.ring.obj).extend ComplexShape.embeddingUpNat
  let V := (frameDividedComplex M ch).extend ComplexShape.embeddingUpNat
  let o := (moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app O
  let p := (moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.app V
  have hnat : derivedLinearPart M ch ψ ≫ o.hom = p.hom ≫ DerivedCategory.Q.map ψ₀ :=
    (moduleCatLift (𝓞 H)).mapDerivedCategoryFactors.hom.naturality
      (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)
  have hs' : (r₀).map u.hom ≫ (D₀).comparison.app K =
      (D₀).comparison.app P ≫ DerivedCategory.Q.map ((E₀).map s) :=
    (D₀).comparison.naturality s
  have hsource : (D₀).comparison.app P ≫ DerivedCategory.Q.map ((E₀).map s ≫ α) ≫
      DerivedCategory.Q.map e.hom =
        (r₀).map u.hom ≫ (cp.toFrame ≫ derivedLinearPart M ch ψ) ≫ o.hom := by
    have hm := frame_map_normalized DerivedCategory.Q ((E₀).map s) cp.frameReduction ψ₀ e
    have hcomp := frame_source_normalized ((r₀).map u.hom) ((D₀).comparison.app P)
      ((D₀).comparison.app K) (DerivedCategory.Q.map ((E₀).map s))
      (DerivedCategory.Q.map cp.frameReduction) p o (derivedLinearPart M ch ψ)
      (DerivedCategory.Q.map ψ₀) hs' hnat
    have hlast := congrArg (fun f => (r₀).map u.hom ≫ f)
      (Category.assoc cp.toFrame (derivedLinearPart M ch ψ) o.hom).symm
    exact (congrArg (fun f => (D₀).comparison.app P ≫ f) hm).trans (hcomp.trans hlast)
  exact frame_glued_normalized r₀ u j φ ((D₀).comparison.app P) ((D₀).comparison.app (L ch))
    (DerivedCategory.Q.map ((E₀).map s ≫ α)) (DerivedCategory.Q.map e.hom) o
    (liftedFramedReductionHom M ch.frame) (cp.toFrame ≫ derivedLinearPart M ch ψ) hφ he hsource

end ArithmeticFrameComparison

end FrameComparisonProof

/-! ### §III.4.5.1: the two complexes, the comparison `ε_R`, and completion at a place -/

section LocalCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

/-! #### Smooth framed charts and the comparison `ρ_g` of Theorem III.4.5.1.1 (charts: `SpecialFibre`) -/

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. There is a comparison morphism
`ρ_g : GΩ_R ⟶ C_{G,g}(R)` in `D(S)` for every smooth framed chart `(R, g)`, inducing `ε_R` of
(III.4.5.1.5) at `h = 0`: derived reduction modulo `h` followed by the identification
`C_{G,g}(R) ⊗ᴸ_S B ≃ Ω•_{R/B}` of Theorem III.4.1.2.1 recovers the crystalline comparison.

Forward proof: §III.4.6 (the construction of `ρ_g` from the integral decompositions of
Theorem III.4.5.2.1; not yet digested). -/
theorem exists_frameComparison :
    ∃ ρ : ∀ ch : FramedChart H, chartDeformedDeRham M ch ⟶ chartFramedComplex M ch,
      ∀ ch : FramedChart H,
        (derivedModHLift (𝓞 H)).map (ρ ch) ≫ liftedFramedReductionHom M ch.frame =
          specialFibreDeRhamComparison M ch.ring := by
  classical
  exact ⟨fun ch ↦ (frame_comparison_from_finite M ch).choose,
    fun ch ↦ (frame_comparison_from_finite M ch).choose_spec⟩

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. The chosen comparison `ρ_g`. -/
@[expose] def frameComparison (ch : FramedChart H) :
    chartDeformedDeRham M ch ⟶ chartFramedComplex M ch :=
  (exists_frameComparison M).choose ch

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. `ρ_g` induces `ε_R` at `h = 0`. -/
theorem frameComparison_reduction (ch : FramedChart H) :
    (derivedModHLift (𝓞 H)).map (frameComparison M ch) ≫ liftedFramedReductionHom M ch.frame =
      specialFibreDeRhamComparison M ch.ring :=
  (exists_frameComparison M).choose_spec ch

/-! #### Completion at a place `w ∣ v` and Theorem III.4.5.1.1 -/

section Completion

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {π : w.adicCompletionIntegers H}

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The local comparison
`localComparison G C r Ω red ε`: for a functor `G : J ⥤ D` (the completed site theory), objects
`C X ∈ D` (the completed framed complexes), a reduction functor `r : D ⥤ E`, a functor
`Ω : J ⥤ E` (completed ordinary forms), identifications `red X : r(C X) ≅ Ω X` (the fixed
reductions) and a natural transformation `ε : G ⋙ r ⟶ Ω` (the completed `ε`), there are
* functorial pullbacks `P : J ⥤ D` on the framed complexes (`i X : P X ≅ C X`),
* a natural morphism `θ : G ⟶ P` from the completed site theory,
such that the pullbacks `(i X)⁻¹ ≫ P u ≫ i Y` reduce to the **ordinary pullback of forms**
`Ω u` under `red`, and `θ` reduces to the completed `ε`. All data sit in the *fixed*
reductions `red` and `ε`. Conjugating `P` and `θ` by objectwise automorphisms of `C X` which reduce
to the identity (for example the scalar unit `1 + h`) gives another valid choice; only conjugations
which change the reductions are excluded. -/
def localComparison {J D E : Type*} [Category* J] [Category* D] [Category* E] (G : J ⥤ D)
    (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) : Prop :=
  ∃ (P : J ⥤ D) (i : ∀ X, P.obj X ≅ C X) (θ : G ⟶ P),
    (∀ {X Y : J} (u : X ⟶ Y),
      r.map ((i X).inv ≫ P.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u) ∧
    ∀ X, r.map (θ.app X ≫ (i X).hom) ≫ (red X).hom = ε.app X

/-- Characterizing equation for `localComparison`. -/
theorem localComparison_def {J D E : Type*} [Category* J] [Category* D] [Category* E]
    (G : J ⥤ D) (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) :
    localComparison G C r Ω red ε ↔
      ∃ (P : J ⥤ D) (i : ∀ X, P.obj X ≅ C X) (θ : G ⟶ P),
        (∀ {X Y : J} (u : X ⟶ Y),
          r.map ((i X).inv ≫ P.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u) ∧
        ∀ X, r.map (θ.app X ≫ (i X).hom) ≫ (red X).hom = ε.app X := by
  rfl

/-! #### Cochain-level change of scalars used by the completion calculus -/

/-- Paper: Complete §III.4.5.1.1, p. 344. Termwise extension of scalars `S = B⟦h⟧ → D = V⟦h⟧` on
cochain complexes (flat, by `formalSite_scalarChange_exact`). -/
@[expose] def discCochain (w : HeightOneSpectrum (𝓞 H)) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) ℤ :=
  (scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Characterizing equation for `discCochain`. -/
theorem discCochain_def (w : HeightOneSpectrum (𝓞 H)) :
    discCochain w = (scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ) := by rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. Termwise extension of scalars `B → V = 𝒪_{H_w}` on cochain
complexes, the flat change of rings used by `completedAtPlaceB`. -/
@[expose] def scalarChangeBToV (w : HeightOneSpectrum (𝓞 H)) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ℤ :=
  (ModuleCat.extendScalars.{1, 1, 1}
    (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
      (ComplexShape.up ℤ)

/-- Characterizing equation for `scalarChangeBToV`. -/
theorem scalarChangeBToV_def (w : HeightOneSpectrum (𝓞 H)) :
    scalarChangeBToV w = (ModuleCat.extendScalars.{1, 1, 1}
      (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
        (ComplexShape.up ℤ) := by rfl

/-- Paper: Complete §III.4.5.1.1, p. 344. The two routes `S → D → V` and `S → B → V` from
`S = B⟦h⟧` to `V = 𝒪_{H_w}` (reduce `h` after completing the coefficients, or complete the
coefficients after reducing `h`) are the same ring homomorphism. -/
theorem uliftModH_comp_disc (w : HeightOneSpectrum (𝓞 H)) :
    (uliftRingHom (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H))).comp
        (uliftRingHom (localDiscMap w)) =
      (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H))).comp
        (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))) := by
  refine RingHom.ext fun x => ?_
  apply ULift.ext
  show PowerSeries.constantCoeff (PowerSeries.map (algebraMap (𝓞 H)
      (w.adicCompletionIntegers H)) x.down) =
    algebraMap (𝓞 H) (w.adicCompletionIntegers H) (PowerSeries.constantCoeff x.down)
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

/-- Paper: Complete §III.4.5.1.1, p. 344 (the completion convention). The completion calculus at a place `w`: the derived
completions `LΛ_{(w,h)} : D(S) ⥤ D(V⟦h⟧)` and `LΛ_w : D(B) ⥤ D(V)` as functors, determined on
the images of cochain maps (`Λ_map`: the functor `Λ` agrees with the termwise completion
`completedAtPlace` of cochain models), and the base change of completion, i.e. the identification
`(LΛ_{(w,h)} Z) ⊗ᴸ_{V⟦h⟧} V ≅ LΛ_w (Z ⊗ᴸ_S B)` (`reduce`), natural in `Z`. The library has the
completions only on cochain models, so the derived functors are recorded as data. -/
structure CompletionCalculus (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H) where
  /-- `LΛ_{(w,h)} : D(S) ⥤ D(V⟦h⟧)`. -/
  Λ : DerivedCategory (ModuleCat.{1} (ULift.{1} S)) ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))
  /-- `LΛ_w : D(B) ⥤ D(V)`. -/
  ΛB : DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))
  /-- On a cochain model `K` the object `Λ(Q K)` is the termwise completion. -/
  Λ_obj : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    Λ.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (completedAtPlace w ϖ_w K)
  /-- On the image of a cochain map `ψ` the functor `Λ` is the completed map. -/
  Λ_map : ∀ {K L : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ} (ψ : K ⟶ L),
    Λ.map (DerivedCategory.Q.map ψ) ≫ (Λ_obj L).hom =
      (Λ_obj K).hom ≫ DerivedCategory.Q.map (completedAtPlaceMap w ϖ_w ψ)
  /-- On a cochain model `K` of `B`-modules the object `ΛB(Q K)` is the completion at `w`. -/
  ΛB_obj : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ,
    ΛB.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (completedAtPlaceB w ϖ_w K)
  /-- On the image of a cochain map `ψ` of `B`-modules the functor `ΛB` is the completed map
  (`derivedElemCompletionMapF` of the base change of `ψ` to `V`): only `Λ` had a map equation, and
  without this one the identifications `ΛB_obj` of different models could differ by a sign. -/
  ΛB_map : ∀ {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ} (ψ : K ⟶ L),
    ΛB.map (DerivedCategory.Q.map ψ) ≫ (ΛB_obj L).hom =
      (ΛB_obj K).hom ≫ DerivedCategory.Q.map (derivedElemCompletionMapF (ULift.up ϖ_w)
        (((ModuleCat.extendScalars.{1, 1, 1}
          (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ψ))
  /-- Derived reduction modulo `h` of the completion is the completion of the reduction. It is
  **normalized** by `reduce_unit` below: naturality alone would leave `−reduce` (which changes the
  canonical identification `V → V` on `K = S` in degree `0` from `+1` to `−1`). -/
  reduce : Λ ⋙ derivedModHLift (w.adicCompletionIntegers H) ≅ derivedModHLift (𝓞 H) ⋙ ΛB
  /-- The ordinary tensor identification `(K ⊗_S D) ⊗_D V ≅ (K ⊗_S B) ⊗_B V` of the two routes
  from `S = B⟦h⟧` to `V` (`uliftModH_comp_disc`), termwise on cochain models. -/
  discModH : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    (modHCochain (w.adicCompletionIntegers H)).obj ((discCochain w).obj K) ≅
      (scalarChangeBToV w).obj ((modHCochain (𝓞 H)).obj K)
  /-- `discModH` is the *canonical* identification: in each degree it carries `(x ⊗ 1) ⊗ 1` to
  `(x ⊗ 1) ⊗ 1`, i.e. it commutes with the two composites of adjunction units out of `K^n`. Without
  this, `−discModH` would be allowed and the normalization `reduce_unit` would carry no sign
  information. -/
  discModH_unit : ∀ (K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ) (n : ℤ),
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1}
          (uliftRingHom (localDiscMap w))).unit.app (K.X n) ≫
        (ModuleCat.restrictScalars (uliftRingHom (localDiscMap w))).map
          ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom
            (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)))).unit.app
              (((scalarChangeToDisc w).obj (K.X n)))) ≫
        (ModuleCat.restrictScalarsComp'App (uliftRingHom (localDiscMap w))
          (uliftRingHom (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)))
          ((uliftRingHom (PowerSeries.constantCoeff
              (R := w.adicCompletionIntegers H))).comp (uliftRingHom (localDiscMap w)))
          rfl _).inv ≫
        (ModuleCat.restrictScalars ((uliftRingHom (PowerSeries.constantCoeff
          (R := w.adicCompletionIntegers H))).comp
            (uliftRingHom (localDiscMap w)))).map ((discModH K).hom.f n) =
      (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1}
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).unit.app (K.X n) ≫
        (ModuleCat.restrictScalars
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).map
            ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom
              (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).unit.app
                ((ModuleCat.extendScalars.{1, 1, 1}
                  (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).obj (K.X n))) ≫
        (ModuleCat.restrictScalarsComp'App
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
          (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))
          ((uliftRingHom (PowerSeries.constantCoeff
              (R := w.adicCompletionIntegers H))).comp (uliftRingHom (localDiscMap w)))
          (uliftModH_comp_disc w) _).inv
  /-- **Normalization of `reduce`.** Both sides are maps from the derived reduction modulo `h` of
  `K ⊗_S D` to the completion at `w` of the ordinary reduction `K ⊗_S B`. The first route completes
  first (the completion unit `derivedPairCompletionMap` of the `(ϖ_w, h)`-completion, transported
  along `Λ_obj`), then reduces and applies `reduce`, then reads `ΛB` on the cochain model along
  `ΛB_obj`. The second route reduces first (the comparison of `derivedModHLift` with the ordinary
  reduction), identifies the two tensor routes (`discModH`) and then completes (the completion unit
  `derivedElemCompletionMap` of the `ϖ_w`-completion). Requiring the two to agree pins `reduce` to
  *the* base-change comparison of completion; naturality of `reduce` alone does not imply it. -/
  reduce_unit : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    (derivedModHLift (w.adicCompletionIntegers H)).map
          (DerivedCategory.Q.map (derivedPairCompletionMap (ULift.up (PowerSeries.C ϖ_w))
            (ULift.up PowerSeries.X) ((discCochain w).obj K)) ≫ (Λ_obj K).inv) ≫
        reduce.hom.app (DerivedCategory.Q.obj K) ≫
        ΛB.map ((derivedModHData (𝓞 H)).comparison.app K) ≫
        (ΛB_obj ((modHCochain (𝓞 H)).obj K)).hom =
      (derivedModHData (w.adicCompletionIntegers H)).comparison.app ((discCochain w).obj K) ≫
        DerivedCategory.Q.map ((discModH K).hom ≫
          derivedElemCompletionMap (ULift.up ϖ_w)
            ((scalarChangeBToV w).obj ((modHCochain (𝓞 H)).obj K)))

/-- Paper: Complete §III.4.5.1.1, p. 344. The completion calculus exists: derived completion
preserves quasi-isomorphisms, hence descends to `D(S)` and `D(B)`, and commutes with derived base
change along `S → B`. -/
theorem exists_completionCalculus (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) :
    Nonempty (CompletionCalculus w ϖ_w) := by
  sorry

/-- Paper: Complete §III.4.5.1, p. 344. The category of smooth framed charts, with arbitrary
algebra homomorphisms `R → R'` between the underlying algebras as morphisms (also between
different frames of the same algebra and the identity of an algebra between two frames). -/
instance instCategoryFramedChart : Category.{0, 1} (FramedChart H) where
  Hom X Y := X.ring ⟶ Y.ring
  id X := 𝟙 X.ring
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- The underlying smooth algebra of a framed chart, as a functor. -/
@[expose] def chartRingFunctor : FramedChart H ⥤ (smoothBAlgebras H).FullSubcategory where
  obj ch := ch.ring
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial algebras `P_d = B[x_1, …, x_d]` as smooth `B`-algebras. -/
@[expose] def polynomialAlgebraFunctor :
    PolynomialAlg (𝓞 H) ⥤ (smoothBAlgebras H).FullSubcategory where
  obj P := (polynomialChart H P.dim).ring
  map f := ObjectProperty.homMk (CommAlgCat.ofHom f)
  map_id _ := by rfl
  map_comp _ _ := by rfl

section CompletedData

variable {J : Type*} [Category* J] {w : HeightOneSpectrum (𝓞 H)}
  {ϖ_w : w.adicCompletionIntegers H}

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed site functor
`X ↦ LΛ_{(w,h)} GΩ_X` on a category of smooth algebras `ι`. -/
@[expose] def completedSiteFunctor (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    J ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) :=
  ι ⋙ siteOnAffines M (chosenSiteModel M) ⋙ cc.Λ

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes
`LΛ_{(w,h)} C_{G,g}(R)` of the charts. -/
@[expose] def completedFramedObj (cc : CompletionCalculus w ϖ_w) (chart : J → FramedChart H)
    (j : J) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) :=
  cc.Λ.obj (chartFramedComplex M (chart j))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed ordinary forms
`X ↦ LΛ_w Ω•_{X/B}` with the ordinary pullback of differential forms. -/
@[expose] def completedFormsFunctor (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    J ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) :=
  ι ⋙ formsOnAffines ⋙ cc.ΛB

/-- The reduction modulo `h` of the completed framed complex is an isomorphism with the completed
ordinary forms: Theorem III.4.1.2.1 (`liftedFramedReductionHom`) for the frame, completed. -/
theorem liftedFramedReductionHom_isIso {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (liftedFramedReductionHom M t) := by
  rw [liftedFramedReductionHom_def]
  have h := M.framedDerivedReductionHom_isIso t
  exact IsIso.comp_isIso' (Iso.isIso_hom (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)))
    ((moduleCatLift (𝓞 H)).mapDerivedCategory.map_isIso (M.framedDerivedReductionHom t))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The fixed reductions
`(LΛ_{(w,h)} C_{G,g}(R)) ⊗ᴸ_V ≅ LΛ_w Ω•_{R/B}`: the base change of completion followed by the
completion of the reduction `C_{G,g}(R) ⊗ᴸ B ≅ Ω•_{R/B}` of Theorem III.4.1.2.1. -/
@[expose] def completedReduction (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) (j : J) :
    (derivedModHLift (w.adicCompletionIntegers H)).obj (completedFramedObj M cc chart j) ≅
      (completedFormsFunctor cc ι).obj j :=
  cc.reduce.app (chartFramedComplex M (chart j)) ≪≫
    cc.ΛB.mapIso (@asIso _ _ _ _ (liftedFramedReductionHom M (chart j).frame)
      (liftedFramedReductionHom_isIso M (chart j).frame) ≪≫
      eqToIso (congrArg (formsOnAffines (H := H)).obj (hι j)))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed `ε`: the completion of
the comparison `ε` of (III.4.5.1.5) (`exists_specialFibre_deRham_comparison`), transported along
the base change of completion `reduce`. -/
@[expose] def completedEpsilon (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    completedSiteFunctor M cc ι ⋙ derivedModHLift (w.adicCompletionIntegers H) ⟶
      completedFormsFunctor cc ι :=
  Functor.whiskerLeft ι
    (Functor.whiskerLeft (siteOnAffines M (chosenSiteModel M)) cc.reduce.hom ≫
      Functor.whiskerRight
        (exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose cc.ΛB)

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes
admit functorial pullbacks together with a natural morphism from the completed site theory, with
the fixed reductions (`localComparison`): over the category `J` of smooth algebras `ι` with their
frames `chart`. -/
def FunctorialCompletedComparison (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) : Prop :=
  localComparison (completedSiteFunctor M cc ι) (completedFramedObj M cc chart)
    (derivedModHLift (w.adicCompletionIntegers H)) (completedFormsFunctor cc ι)
    (completedReduction M cc ι chart hι) (completedEpsilon M cc ι)

/-- Characterizing equation for `FunctorialCompletedComparison`. -/
theorem functorialCompletedComparison_def (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) :
    FunctorialCompletedComparison M cc ι chart hι ↔
      localComparison (completedSiteFunctor M cc ι) (completedFramedObj M cc chart)
        (derivedModHLift (w.adicCompletionIntegers H)) (completedFormsFunctor cc ι)
        (completedReduction M cc ι chart hι) (completedEpsilon M cc ι) := by
  rfl

end CompletedData

/-! #### Theorem III.4.5.1.1: the local criterion -/

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes admit
functorial pullbacks together with a natural morphism from the completed site theory, with the
fixed reductions of (III.4.5.1.5)–(III.4.5.1.6), for **polynomial algebras** (it suffices to ask
for these): `FunctorialCompletedComparison` on the category `PolynomialAlg B` with its standard
frames. -/
def HasFunctorialCompletedComparison {ϖ_w : w.adicCompletionIntegers H}
    (cc : CompletionCalculus w ϖ_w) : Prop :=
  FunctorialCompletedComparison M cc polynomialAlgebraFunctor
    (fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim) (fun _ ↦ rfl)

/-- Characterizing equation for `HasFunctorialCompletedComparison`. -/
theorem hasFunctorialCompletedComparison_def {ϖ_w : w.adicCompletionIntegers H}
    (cc : CompletionCalculus w ϖ_w) :
    HasFunctorialCompletedComparison M cc ↔
      FunctorialCompletedComparison M cc polynomialAlgebraFunctor
        (fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim) (fun _ ↦ rfl) := by
  rfl

/-- Paper: Complete Theorem III.4.5.1.1 ("The local criterion for a functorial comparison"),
p. 344. For `w ∣ v` the following three conditions are equivalent:

1. `F_v = ℚ_p`, i.e. `e_v = f_v = 1`;
2. the completed comparisons `(ρ_g)_w = LΛ_{(w,h)} ρ_g` are equivalences for every smooth framed
   chart `(R, g)`;
3. the completed framed complexes admit functorial pullbacks and a natural morphism from the
   completed site theory with the fixed reductions (`HasFunctorialCompletedComparison`, for which
   polynomial algebras suffice).

The completion calculus `cc` (the functors `LΛ_{(w,h)}`, `LΛ_w` and the base change) is an
argument of clause (3). The theorem holds for every calculus (`exists_completionCalculus`).

Forward proof: §III.4.6 (`3lt:fun`, `3lt:set`, `3lt:inert`, p. 356 ff.; not yet digested). -/
theorem completedFrameComparison_criterion (sg : LocalGround g v w)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) (cc : CompletionCalculus w ϖ_w) :
    ((v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1) ↔
        ∀ ch : FramedChart H, IsCompletedEquivalenceAtPlace w ϖ_w (frameComparison M ch)) ∧
      ((v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1) ↔
        HasFunctorialCompletedComparison M cc) := by
  sorry

/-- Paper: Complete Theorem III.4.5.1.1 (positive case), p. 344. The pullbacks of the completed
framed complexes **given by the specified comparisons** `ρ_g = frameComparison M ch`: there are
identifications `i ch : LΛ_{(w,h)} GΩ_R ≅ LΛ_{(w,h)} C_{G,g}(R)` which are the completions of
`ρ_g` (transported along `siteOnAffinesIso`), compatible with the fixed reductions and the completed
`ε`, and for which the transported maps `(i X)⁻¹ ≫ G u ≫ i Y` reduce, for **every** algebra map `u`
of smooth framed charts (also between two frames of the same algebra), to the ordinary pullback of
forms `Ω u`. Merely asserting *some* functorial pullbacks `P`, `i`, `θ` (`FunctorialCompletedComparison`)
does not mention `frameComparison`: conjugating by the scalar unit `1 + h` at one chart keeps both
reductions, yet changes the change-of-frame maps by that unit. -/
@[expose] def fixedRho (cc : CompletionCalculus w π) : Prop :=
  let G := completedSiteFunctor M cc chartRingFunctor
  let C := completedFramedObj M cc (fun ch : FramedChart H ↦ ch)
  let r := derivedModHLift (w.adicCompletionIntegers H)
  let red := completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl)
  let Ω := completedFormsFunctor cc chartRingFunctor
  ∃ i : ∀ ch, G.obj ch ≅ C ch,
    (∀ ch, (i ch).hom = cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫
      frameComparison M ch)) ∧
    (∀ ch, r.map (i ch).hom ≫ (red ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch) ∧
    ∀ {X Y : FramedChart H} (u : X ⟶ Y),
      r.map ((i X).inv ≫ G.map u ≫ (i Y).hom) ≫ (red Y).hom =
        (red X).hom ≫ Ω.map u

section CompletedPullbacks

private theorem sw340_n00_map_isIso (cc : CompletionCalculus w π)
    {X Y : DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))))} {φ : X ⟶ Y}
    (h : IsCompletedEquivalenceAtPlace w π φ) : IsIso (cc.Λ.map φ) := by
  obtain ⟨K, L, ψ, eK, eL, hψ, hi⟩ := h
  have hQ : IsIso (cc.Λ.map (DerivedCategory.Q.map ψ)) := by
    rw [← isIso_comp_right_iff _ (cc.Λ_obj L).hom, cc.Λ_map]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) hi
  rw [← isIso_comp_left_iff (cc.Λ.map eK.hom), ← cc.Λ.map_comp, ← hψ, cc.Λ.map_comp]
  exact IsIso.comp_isIso' hQ (cc.Λ.map_isIso _)

private theorem sw340_n00_transport {J D E : Type*} [Category* J] [Category* D] [Category* E]
    (G : J ⥤ D) (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) (i : ∀ X, G.obj X ≅ C X)
    (h : ∀ X, r.map (i X).hom ≫ (red X).hom = ε.app X) {X Y : J} (u : X ⟶ Y) :
    r.map ((i X).inv ≫ G.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u := by
  have hn := ε.naturality u
  rw [Functor.comp_map] at hn
  rw [r.map_comp, r.map_comp, Category.assoc, Category.assoc, h Y, hn, ← h X,
    Category.assoc, ← Category.assoc, ← r.map_comp, Iso.inv_hom_id, r.map_id, Category.id_comp]

private theorem sw340_n00_cancel_site {D E : Type*} [Category* D] [Category* E]
    (r : D ⥤ E) {A B C : D} {T : E} (e : A ≅ B) (ρ : B ⟶ C)
    (d : r.obj C ⟶ T) (ε : r.obj A ⟶ T) (h : r.map ρ ≫ d = r.map e.inv ≫ ε) :
    r.map (e.hom ≫ ρ) ≫ (d ≫ 𝟙 T) = ε := by
  rw [Category.comp_id, r.map_comp, Category.assoc, h, ← Category.assoc, ← r.map_comp,
    Iso.hom_inv_id, r.map_id, Category.id_comp]

private theorem sw340_n00_base_change {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    (L : A ⥤ D) (N : B ⥤ E) (r : A ⥤ B) (s : D ⥤ E) (a : L ⋙ s ≅ r ⋙ N)
    {X Y : A} {Z : B} (f : X ⟶ Y) (d : r.obj Y ⟶ Z) (ε : r.obj X ⟶ Z)
    (h : r.map f ≫ d = ε) :
    s.map (L.map f) ≫ a.hom.app Y ≫ N.map d = a.hom.app X ≫ N.map ε := by
  have hn := a.hom.naturality f
  rw [Functor.comp_map, Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc, ← N.map_comp, h]

private theorem sw340_n00_reduction (cc : CompletionCalculus w π) (ch : FramedChart H) :
    (derivedModHLift (w.adicCompletionIntegers H)).map
      (cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch)) ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch := by
  exact sw340_n00_base_change cc.Λ cc.ΛB (derivedModHLift (𝓞 H))
    (derivedModHLift (w.adicCompletionIntegers H)) cc.reduce _ _ _
    (sw340_n00_cancel_site (derivedModHLift (𝓞 H))
      (siteOnAffinesIso M (chosenSiteModel M) ch.ring) (frameComparison M ch)
      (liftedFramedReductionHom M ch.frame)
      ((exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose.app ch.ring)
      (frameComparison_reduction M ch))

end CompletedPullbacks

/-- Paper: Complete Theorem III.4.5.1.1 (positive case), p. 344. If `F_v = ℚ_p`, the completed
equivalences `ρ_g` give pullbacks compatible with composition and with **changes of frame**: on
the category of *all* smooth framed charts, with arbitrary algebra homomorphisms (including the
identity of an algebra between two frames) as morphisms, the pullbacks `(ρ X)⁻¹ ≫ G u ≫ ρ Y` given
by the specified comparisons `frameComparison` reduce to the ordinary pullback of forms
(`fixedRho`).

Forward proof: §III.4.6 (`3lt:fun`), not yet digested. -/
theorem completedFrameComparison_pullbacks (sg : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    fixedRho M cc := by
  have h := (completedFrameComparison_criterion M sg π hπ cc).1.mp ⟨he, hf⟩
  let i (ch : FramedChart H) :=
    cc.Λ.mapIso (siteOnAffinesIso M (chosenSiteModel M) ch.ring) ≪≫
      @asIso _ _ _ _ (cc.Λ.map (frameComparison M ch)) (sw340_n00_map_isIso cc (h ch))
  have hi (ch : FramedChart H) : (i ch).hom =
      cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch) :=
    (cc.Λ.map_comp _ _).symm
  have hr (ch : FramedChart H) :
      (derivedModHLift (w.adicCompletionIntegers H)).map (i ch).hom ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch := by
    rw [hi]
    exact sw340_n00_reduction M cc ch
  exact ⟨i, hi, hr, fun u ↦ sw340_n00_transport (completedSiteFunctor M cc chartRingFunctor)
    (completedFramedObj M cc (fun ch ↦ ch)) _ (completedFormsFunctor cc chartRingFunctor)
    (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl))
    (completedEpsilon M cc chartRingFunctor) i hr u⟩

/-- Paper: Complete Theorem III.4.5.1.1 (final assertion), p. 344. The same assertion holds
simultaneously at any set `T` of places of local degree one: for **all** pairs `(v, w)` with
`v ∈ T` and `w ∣ v` (not a chosen `w` per `v`), one and the same family of comparisons `ρ_g`
becomes an equivalence after completion at every pair at once. The uniformizers `ϖ_{(v,w)}` of
the `V = 𝒪_{H_w}` are one per pair.

Forward proof: §III.4.6 (`3lt:set`), not yet digested. -/
theorem completedFrameComparison_simultaneous (T : Set (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1)
    (sg : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      LocalGround g pr.1.val pr.2.val)
    (ϖ : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      pr.2.val.adicCompletionIntegers H)
    (hϖ : ∀ pr, Irreducible (ϖ pr)) (ch : FramedChart H) :
    ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      IsCompletedEquivalenceAtPlace pr.2.val (ϖ pr) (frameComparison M ch) := by
  intro pr
  obtain ⟨cc⟩ := exists_completionCalculus pr.2.val (ϖ pr) (hϖ pr)
  exact (completedFrameComparison_criterion M (sg pr) (ϖ pr) (hϖ pr) cc).1.mp
    (hT pr.1.val pr.1.property) ch

/-- Paper: Complete Theorem III.4.5.1.1 (final assertion), p. 344. The simultaneous version of the
pullbacks at all pairs `(v, w)`, `v ∈ T`, `w ∣ v`: for every pair the pullbacks are given by the
same specified comparisons `ρ_g = frameComparison` (`fixedRho M (cc pr)`), so that the family over
all pairs is the product action on the simultaneous completion (the formula used in `3lt:set`).

Forward proof: §III.4.6 (`3lt:set`), not yet digested. -/
theorem completedFrameComparison_simultaneous_pullbacks (T : Set (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1)
    (sg : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      LocalGround g pr.1.val pr.2.val)
    (ϖ : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      pr.2.val.adicCompletionIntegers H)
    (hϖ : ∀ pr, Irreducible (ϖ pr))
    (cc : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      CompletionCalculus pr.2.val (ϖ pr)) :
    ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      fixedRho M (cc pr) := by
  intro pr
  obtain ⟨he, hf⟩ := hT pr.1.val pr.1.property
  exact completedFrameComparison_pullbacks M (sg pr) (ϖ pr) (hϖ pr) (cc pr) he hf

end Completion

end LocalCriterion

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

section WitnessHelpers

private theorem sw340_n00_zero_cone {D : Type*} [Category* D] [Abelian D]
    {K : CochainComplex D ℤ} (f : K ⟶ K) (h : IsZero K) :
    IsZero (CochainComplex.mappingCone f) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have hX (j : ℤ) : IsZero (K.X j) := (HomologicalComplex.eval _ _ j).map_isZero h
  exact ((CochainComplex.mappingCone.isZero_X_iff f i).mpr ⟨hX _, hX _⟩).eq_of_src _ _

private theorem sw340_n00_zero_completion {R : Type*} [CommRing R] {D : Type*}
    [Category* D] [Abelian D] [Linear R D] [HasProductsOfShape ℕ D]
    (t : R) {K : CochainComplex D ℤ} (h : IsZero K) : IsZero (derivedElemCompletion t K) := by
  have hs (n : ℕ) : IsZero (derivedElemStage t K n) :=
    sw340_n00_zero_cone ((t ^ (n + 1)) • 𝟙 K) h
  have hp : IsZero (∏ᶜ derivedElemStage t K) := by
    rw [IsZero.iff_id_eq_zero]
    exact Limits.Pi.hom_ext _ _ fun n ↦ (hs n).eq_of_tgt _ _
  exact (shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map_isZero
    (sw340_n00_zero_cone (derivedElemOneMinusShift t K) hp)

variable {H : Type} [Field H] [NumberField H] {w : HeightOneSpectrum (𝓞 H)}
    {π : w.adicCompletionIntegers H}

open scoped ZeroObject in
private theorem sw340_n00_preserves_zero (cc : CompletionCalculus w π) :
    cc.ΛB.PreservesZeroMorphisms := by
  let K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ := 0
  have hK : IsZero K := isZero_zero _
  have hz : IsZero (completedAtPlaceB w π K) := by
    rw [completedAtPlaceB_def]
    exact sw340_n00_zero_completion _ (Functor.map_isZero _ hK)
  exact Functor.preservesZeroMorphisms_of_map_zero_object
    (cc.ΛB.mapIso (DerivedCategory.Q.map_isZero hK).isoZero.symm ≪≫
      cc.ΛB_obj K ≪≫ (DerivedCategory.Q.map_isZero hz).isoZero)

private theorem sw340_n00_nonzero_of_iso {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    [HasZeroMorphisms B] [HasZeroMorphisms E]
    (L : A ⥤ D) (N : B ⥤ E) (r : A ⥤ B) (s : D ⥤ E) (a : L ⋙ s ≅ r ⋙ N)
    [N.PreservesZeroMorphisms] {X Y : A} {Z : B} (f : X ⟶ Y) (d : r.obj Y ⟶ Z)
    (ε : r.obj X ⟶ Z) (h : r.map f ≫ d = ε) (hf : IsIso (L.map f)) (hd : IsIso d)
    {W : E} (e : N.obj Z ≅ W) (hne : 𝟙 W ≠ 0) : ε ≠ 0 := by
  have hi : IsIso (N.map ε) :=
    IsIso.of_isIso_fac_left (sw340_n00_base_change L N r s a f d ε h).symm
  intro hε
  apply hne
  apply (cancel_epi (N.map ε ≫ e.hom)).mp
  rw [hε, N.map_zero, zero_comp, zero_comp, zero_comp]

private theorem sw340_n00_self_lies_over (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.LiesOver v.asIdeal := by
  constructor
  rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]

-- Nonvanishing can be tested at any degree-one completion where the ordinary forms
-- are nonzero. Only the forms, independent of the integral model, enter from the witness.
private theorem sw340_n00_epsilon_ne_zero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (p : ℕ) (hp : Nat.Prime p) :
    specialFibreDeRhamComparison M (polynomialChart ℚ 1).ring ≠ 0 := by
  obtain ⟨_, _, _, v, _, ϖ, _, _, _, _, _, _, _, _, _, _, _, _, Ωw, hϖ, _, he, hf,
      _, _, _, _, _, hΩ, _, _, hne, _⟩ := generalComparison_nonvacuity_witness p hp
  obtain ⟨K, ⟨eK⟩, ⟨eΩ⟩⟩ := (isCompletedAtPlace_def _ _ _ _).mp hΩ
  obtain ⟨cc⟩ := exists_completionCalculus v ϖ hϖ
  have hz := sw340_n00_preserves_zero cc
  let sg := (localGround_nonempty g (sw340_n00_self_lies_over v)).some
  have hρ := (completedFrameComparison_criterion M sg ϖ hϖ cc).1.mp ⟨he, hf⟩ (polynomialChart ℚ 1)
  exact sw340_n00_nonzero_of_iso cc.Λ cc.ΛB (derivedModHLift (𝓞 ℚ))
    (derivedModHLift (v.adicCompletionIntegers ℚ)) cc.reduce _ _ _
    (frameComparison_reduction M (polynomialChart ℚ 1)) (sw340_n00_map_isIso cc hρ)
    (liftedFramedReductionHom_isIso M (polynomialChart ℚ 1).frame)
    (cc.ΛB.mapIso eK.symm ≪≫ cc.ΛB_obj K ≪≫ eΩ) hne

end WitnessHelpers

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.5.1: over `F = H = ℚ` at
any rational prime `p` we jointly construct the canonical multiplicative model `M`, the place
`v = w` above `p` with uniformizer `ϖ_w ∈ ℤ_p`, and the standard framed chart of the affine line
`P_1 = (𝓞 ℚ)[x]`. There `e_v = f_v = 1`, so all four parameters `(J, s, N, Δ_v)` of
§§III.4.5.2–III.4.5.5 vanish, the comparison `ρ_g` of Theorem III.4.5.1.1 is non-zero, it is a
completed equivalence at `w`, the functorial criterion of clause (3) holds, and the pullbacks are
those given by `frameComparison` on **all** smooth framed charts (`fixedRho`), also for the
simultaneous specialization at the nonempty singleton set `{v}` of places. The comparison
`ε_R` of (III.4.5.1.5) is non-zero on this chart as well, so none of the hypotheses is vacuous
and none of the conclusions is trivially satisfied by zero objects. -/
theorem decalageComparison_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : LocalGround g v v)
      (ϖ_w : v.adicCompletionIntegers ℚ),
      Irreducible ϖ_w ∧
      residueChar v = p ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧
      (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) = (0, 0, 0, 0) ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      frameComparison M (polynomialChart ℚ 1) ≠ 0 ∧
      specialFibreDeRhamComparison M (polynomialChart ℚ 1).ring ≠ 0 ∧
      IsCompletedEquivalenceAtPlace v ϖ_w (frameComparison M (polynomialChart ℚ 1)) ∧
      (∃ cc : CompletionCalculus v ϖ_w, HasFunctorialCompletedComparison M cc ∧ fixedRho M cc) ∧
      Nonempty (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
        {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}) ∧
      ∃ (ϖ' : ∀ pr : (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
          {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}),
          pr.2.val.adicCompletionIntegers ℚ)
        (cc' : ∀ pr : (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
          {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}),
          CompletionCalculus pr.2.val (ϖ' pr)),
        (∀ pr, Irreducible (ϖ' pr)) ∧ ∀ pr, fixedRho M (cc' pr) := by
  obtain ⟨g, c, v, sg, M, ϖ, hϖ, _, hv, hn, he, _, hd, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := by
    have h := absNorm_eq_residueChar_pow_inertiaDeg v
    rw [hn, hv] at h
    exact Nat.pow_right_injective hp.two_le (h.symm.trans (pow_one p).symm)
  obtain ⟨cc⟩ := exists_completionCalculus v ϖ hϖ
  have hc := completedFrameComparison_criterion M sg ϖ hϖ cc
  have hε := sw340_n00_epsilon_ne_zero M p hp
  refine ⟨g, c, M, v, sg, ϖ, hϖ, hv, he, hf, placeParameters_of_localDegree_one v he hf,
    hd, ?_, hε, hc.1.mp ⟨he, hf⟩ _, ⟨cc, hc.2.mp ⟨he, hf⟩,
      completedFrameComparison_pullbacks M sg ϖ hϖ cc he hf⟩,
    ⟨⟨⟨v, Set.mem_singleton v⟩, ⟨v, sw340_n00_self_lies_over v⟩⟩⟩, ?_⟩
  · intro hρ
    have ha : (derivedModHLift (𝓞 ℚ)).Additive := (derivedModHData (𝓞 ℚ)).additive
    have h := frameComparison_reduction M (polynomialChart ℚ 1)
    rw [hρ, Functor.map_zero] at h
    exact hε (h.symm.trans Limits.zero_comp)
  · let T : Set (HeightOneSpectrum (𝓞 ℚ)) := {v}
    let P := Σ u : T, {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}
    let π (pr : P) := algebraMap (𝓞 ℚ) (pr.2.val.adicCompletionIntegers ℚ) (c.pi pr.1.val)
    have hπ (pr : P) : Irreducible (π pr) := primeGenerator_uniformizer c pr.2.property
    let C (pr : P) := (exists_completionCalculus pr.2.val (π pr) (hπ pr)).some
    refine ⟨π, C, hπ, completedFrameComparison_simultaneous_pullbacks M T ?_
      (fun pr ↦ (localGround_nonempty g pr.2.property).some) π hπ C⟩
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨he, hf⟩

end NonVacuityWitness


end Masullo.ADIII
