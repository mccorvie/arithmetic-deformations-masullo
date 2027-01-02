module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rational
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Sections

/-!
# Sections of a localized sheaf on a quasi-compact object

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. Let `F` be a sheaf of rings with a global
section `s` which is a nonzerodivisor on every object, and let `F[1/s]` be the sheafification of
`U ↦ F(U)[1/s]`.

* `toAwaySheaf_injective`: the map `F ⟶ F[1/s]` is injective on sections.
* `away_exists_denominator`: a section of `F[1/s]` over a quasi-compact object becomes a section of `F`
  after multiplication by a power of `s`.
* `awayToSheaf_bijective`: over a quasi-compact object `U` the sections of `F[1/s]` are `F(U)[1/s]`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits Opposite AnalyticASRoot
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech (ring_separated)
open scoped nonZeroDivisors

variable {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E} [HasSheafify J CommRingCat.{1}]
  [J.WEqualsLocallyBijective CommRingCat.{1}]
  (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj)

private theorem nat {P Q : Eᵒᵖ ⥤ CommRingCat.{1}} (α : P ⟶ Q) {X Y : Eᵒᵖ} (f : X ⟶ Y) (x : P.obj X) :
    (Q.map f).hom ((α.app X).hom x) = (α.app Y).hom ((P.map f).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (α.naturality f).symm) x

private theorem map_comp_apply (P : Eᵒᵖ ⥤ CommRingCat.{1}) {U V W : E} (g : V ⟶ U) (h : W ⟶ V)
    (x : P.obj (op U)) :
    (P.map (h ≫ g).op).hom x = (P.map h.op).hom ((P.map g.op).hom x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (P.map_comp g.op h.op)) x

private theorem awayToSheaf_injective (hs : ∀ X, s.val X ∈ (F.obj.obj X)⁰) (U : E) :
    Function.Injective ((awayToSheaf F s).app (op U)).hom := by
  have hi (V : E) : Function.Injective
      (algebraMap (F.obj.obj (op V)) (Localization.Away (s.val (op V)))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (hs (op V)))
  let u : Localization.Away (s.val (op U)) →+* (awaySheaf F s).obj.obj (op U) :=
    ((awayToSheaf F s).app (op U)).hom
  let i := algebraMap (F.obj.obj (op U)) (Localization.Away (s.val (op U)))
  change Function.Injective u
  refine (injective_iff_map_eq_zero u).mpr fun w hw ↦ ?_
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (s.val (op U)) w
  have hu : IsUnit (i (s.val (op U)) ^ n) := (IsLocalization.Away.algebraMap_isUnit _).pow n
  have hr : w * i (s.val (op U)) ^ n = i r := hr
  have hz : u (i r) = 0 := by rw [← hr, map_mul, hw, zero_mul]
  have : Presheaf.IsLocallyInjective J (awayToSheaf F s) :=
    Presheaf.isLocallyInjective_toSheafify' _ _
  have hc := Presheaf.equalizerSieve_mem J (awayToSheaf F s) (i r)
    (0 : Localization.Away (s.val (op U))) (hz.trans (map_zero u).symm)
  have h0 : r = 0 := by
    refine ring_separated F hc fun V g hg ↦ hi V ?_
    have h : awayMap F.obj s g.op (algebraMap _ _ r) = awayMap F.obj s g.op 0 := hg
    rw [awayMap_algebraMap, map_zero (awayMap F.obj s g.op)] at h
    exact h.trans ((congrArg _ (map_zero (F.obj.map g.op).hom)).trans (map_zero _)).symm
  rw [h0, map_zero] at hr
  exact (hu.mul_left_eq_zero).mp hr

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103. If `s` is a nonzerodivisor on all sections, the map
`F ⟶ F[1/s]` is injective on sections. -/
theorem toAwaySheaf_injective (hs : ∀ X, s.val X ∈ (F.obj.obj X)⁰) (U : E) :
    Function.Injective ((toAwaySheaf F s).hom.app (op U)).hom :=
  (awayToSheaf_injective F s hs U).comp (IsLocalization.injective
    (Localization.Away (s.val (op U))) (Submonoid.powers_le.mpr (hs (op U))))

/-- A section of `F[1/s]` is locally a section of `F` divided by a power of `s`. -/
private theorem exists_local {U : E} (z : (awaySheaf F s).obj.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : E⦄ (g : V ⟶ U), R g → ∃ (N : ℕ) (x : F.obj.obj (op V)),
      ((toAwaySheaf F s).hom.app (op V)).hom x = ((awaySheaf F s).obj.map g.op).hom z *
        ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ N := by
  have : Presheaf.IsLocallySurjective J (awayToSheaf F s) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  refine ⟨_, Presheaf.imageSieve_mem J (awayToSheaf F s) z, ?_⟩
  rintro V g ⟨w, hw⟩
  change Localization.Away (s.val (op V)) at w
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (s.val (op V)) w
  refine ⟨n, r, ?_⟩
  let u : Localization.Away (s.val (op V)) →+* (awaySheaf F s).obj.obj (op V) :=
    ((awayToSheaf F s).app (op V)).hom
  have h := congrArg u hr
  have hw : u w = ((awaySheaf F s).obj.map g.op).hom z := hw
  rw [map_mul, map_pow, hw] at h
  exact h.symm

/-- Multiplication by further powers of `s` preserves the sections which come from `F`. -/
private theorem raise {V : E} {z : (awaySheaf F s).obj.obj (op V)} {n N : ℕ} (hN : n ≤ N)
    (h : ∃ x : F.obj.obj (op V), ((toAwaySheaf F s).hom.app (op V)).hom x =
      z * ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ n) :
    ∃ x : F.obj.obj (op V), ((toAwaySheaf F s).hom.app (op V)).hom x =
      z * ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ N := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x * s.val (op V) ^ (N - n), ?_⟩
  rw [map_mul, map_pow, hx, mul_assoc, ← pow_add, Nat.add_sub_cancel' hN]

/-- The restriction of `z s ^ N`. -/
private theorem restrict {U V : E} (g : V ⟶ U) (z : (awaySheaf F s).obj.obj (op U)) (N : ℕ) :
    ((awaySheaf F s).obj.map g.op).hom
        (z * ((toAwaySheaf F s).hom.app (op U)).hom (s.val (op U)) ^ N) =
      ((awaySheaf F s).obj.map g.op).hom z *
        ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ N := by
  rw [map_mul, map_pow, nat, s.map_val]

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. **Denominators over a quasi-compact
object.** If `s` is a nonzerodivisor on all sections and `U` is quasi-compact, then for every section
`z` of `F[1/s]` over `U` some `z s ^ N` is the image of a section of `F` over `U`. -/
theorem away_exists_denominator (hs : ∀ X, s.val X ∈ (F.obj.obj X)⁰) {U : E}
    (hU : J.IsQuasiCompactObject U) (z : (awaySheaf F s).obj.obj (op U)) :
    ∃ (N : ℕ) (x : F.obj.obj (op U)), ((toAwaySheaf F s).hom.app (op U)).hom x =
      z * ((toAwaySheaf F s).hom.app (op U)).hom (s.val (op U)) ^ N := by
  obtain ⟨R, hR, hl⟩ := exists_local F s z
  let A : PreZeroHypercover.{1} U :=
    ⟨Σ V : E, {g : V ⟶ U // R g}, fun i ↦ i.1, fun i ↦ i.2.1⟩
  have hA : A.sieve₀ ∈ J U := by
    refine J.superset_covering (fun V g hg ↦ ?_) hR
    exact (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨V, g, hg⟩, 𝟙 V, (Category.id_comp g).symm⟩
  choose N hN using fun i : A.I₀ ↦ hl i.2.1 i.2.2
  obtain ⟨B, φ, hB, hf⟩ := hU A hA
  obtain ⟨M, hM⟩ := (hf.image N).bddAbove
  have key ⦃V : E⦄ (g : V ⟶ U) (hg : B.sieve₀ g) : ∃ x : F.obj.obj (op V),
      ((toAwaySheaf F s).hom.app (op V)).hom x = ((awaySheaf F s).obj.map g.op).hom z *
        ((toAwaySheaf F s).hom.app (op V)).hom (s.val (op V)) ^ M := by
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
    have hle : N (φ.s₀ i) ≤ M := hM (Set.mem_image_of_mem N (Set.mem_range_self i))
    obtain ⟨x, hx⟩ := raise F s hle (hN (φ.s₀ i))
    refine ⟨(F.obj.map (a ≫ φ.h₀ i).op).hom x, ?_⟩
    have e : a ≫ B.f i = (a ≫ φ.h₀ i) ≫ A.f (φ.s₀ i) := by rw [Category.assoc, φ.w₀]
    have hx : ((toAwaySheaf F s).hom.app (op (A.X (φ.s₀ i)))).hom x =
      ((awaySheaf F s).obj.map (A.f (φ.s₀ i)).op).hom z *
        ((toAwaySheaf F s).hom.app (op (A.X (φ.s₀ i)))).hom (s.val (op (A.X (φ.s₀ i)))) ^ M := hx
    rw [← nat, hx, restrict, ← map_comp_apply, ← e]
  choose x hx using key
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp F.property)
  have hc : Presieve.FamilyOfElements.Compatible
      (P := F.obj ⋙ forget CommRingCat) (R := B.sieve₀.arrows) (fun V g hg ↦ x g hg) := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    refine toAwaySheaf_injective F s hs W ?_
    change ((toAwaySheaf F s).hom.app (op W)).hom ((F.obj.map g₁.op).hom (x f₁ h₁)) =
      ((toAwaySheaf F s).hom.app (op W)).hom ((F.obj.map g₂.op).hom (x f₂ h₂))
    rw [← nat, ← nat, hx, hx, restrict, restrict, ← map_comp_apply, ← map_comp_apply, e]
  obtain ⟨y, hy, -⟩ := hsh B.sieve₀ hB _ hc
  refine ⟨M, y, ring_separated (awaySheaf F s) hB fun V g hg ↦ ?_⟩
  have h : (F.obj.map g.op).hom y = x g hg := hy g hg
  refine (nat (toAwaySheaf F s).hom g.op y).trans ?_
  rw [h, hx]
  exact (restrict F s g z M).symm

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. **Sections of the localized sheaf over a
quasi-compact object.** If `s` is a nonzerodivisor on all sections and `U` is quasi-compact, the sections
of `F[1/s]` over `U` are the elements of `F(U)[1/s]`. -/
theorem awayToSheaf_bijective (hs : ∀ X, s.val X ∈ (F.obj.obj X)⁰) {U : E}
    (hU : J.IsQuasiCompactObject U) :
    Function.Bijective ((awayToSheaf F s).app (op U)).hom := by
  refine ⟨awayToSheaf_injective F s hs U, fun z ↦ ?_⟩
  obtain ⟨N, x, hx⟩ := away_exists_denominator F s hs hU z
  let u : Localization.Away (s.val (op U)) →+* (awaySheaf F s).obj.obj (op U) :=
    ((awayToSheaf F s).app (op U)).hom
  let i := algebraMap (F.obj.obj (op U)) (Localization.Away (s.val (op U)))
  have hu : IsUnit (i (s.val (op U)) ^ N) := (IsLocalization.Away.algebraMap_isUnit _).pow N
  have hx : u (i x) = z * u (i (s.val (op U))) ^ N := hx
  refine ⟨i x * hu.unit⁻¹.val, (hu.map u).mul_left_injective ?_⟩
  change u (i x * hu.unit⁻¹.val) * u (i (s.val (op U)) ^ N) = z * u (i (s.val (op U)) ^ N)
  rw [← map_mul, mul_assoc, hu.val_inv_mul, mul_one, map_pow]
  exact hx

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
