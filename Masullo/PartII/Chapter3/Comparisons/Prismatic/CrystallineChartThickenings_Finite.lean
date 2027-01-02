module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Affine

/-!
# Diagrams of affine thickenings at a finite precision

Complete, Theorem II.3.8.2.1, pp. 208–209.

When `pⁿ⁺¹ = 0` on all rings of an affine family, its thickenings are objects of the small
crystalline site at precision `n+1`. The inclusion of this site sends them to the thickenings over
the full base.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DividedPowerScheme

universe v w u

variable {D : Type u} [CommRing D] {p : Nat.Primes}

local instance finiteFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}

variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

local notation "base" => DividedPowerRing.of D P γ
local notation "cf" => (g ≫ Iso.inv (specClosedFiberIso base))
local notation "nilp" => fibre_nilpotent p g (Ideal.mem_span_singleton_self _)
local notation:max "level" n:arg => pAdicLevelRing P γ p.val (valid p γ n)
local notation:max "proj" n:arg => pAdicLevelProj P γ p.val (valid p γ n)

/-- A divided power ring over the base with `pⁿ⁺¹ = 0` receives a unique map from the base at
precision `n+1`. -/
theorem finiteBase_exists {R : DividedPowerRing.{u}} (b : base ⟶ R) (n : ℕ)
    (h : (p.val : R) ^ (n+1) = 0) : ∃! l : level n ⟶ R, proj n ≫ l = b := by
  let l : D ⧸ P ^ (n+1) →+* R := Ideal.Quotient.lift _ (show D →+* R from b.toRingHom) (by
    intro x hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [map_mul, map_pow, map_natCast, h, zero_mul])
  have hl : l.comp (proj n).toRingHom = b.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  have hd : ((base).dividedPowers).IsDPMorphism R.dividedPowers (l.comp (proj n).toRingHom) :=
    hl ▸ b.isDPMorphism
  let φ : level n ⟶ R := DividedPowers.DPMorphism.mk' (f := l)
    (DividedPowers.IsDPMorphism.of_comp _ _ _ (proj n).toRingHom _ rfl (proj n).isDPMorphism hd)
  refine ⟨φ, DividedPowers.DPMorphism.ext (funext fun x => RingHom.congr_fun hl x), ?_⟩
  intro ψ hψ
  refine DividedPowers.DPMorphism.ext (funext fun z => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have e₁ := congrArg (fun t : base ⟶ R => t.toRingHom x) hψ
  exact e₁.trans (RingHom.congr_fun hl x).symm

section Change

variable {U V : GlobalCrystallineSituation.{u}} {b : U.S ⟶ V.S} {c : U.X ⟶ V.X}
  [IsOpenImmersion c]

private theorem over_lift (hm : Mono b.hom)
    (h : U.toClosedFiber ≫ closedFiberMap b = c ≫ V.toClosedFiber) (Z : Thickening V)
    (t : Z.thickening.target ⟶ U.S) (ht : t ≫ b = Z.toBase)
    (x : Z.thickening.source ⟶ U.X) (hx : x ≫ c = Z.toX) :
    Z.thickening.immersion ≫ t.hom = x ≫ sourceToBase U := by
  rw [← cancel_mono b.hom, Category.assoc, ← DividedPowerScheme.Hom.comp_hom, ht, Z.over_base,
    sourceToBase, sourceToBase, Category.assoc, Category.assoc,
    ← closedFiberMap_comp_closedFiberι, ← Category.assoc U.toClosedFiber, h,
    Category.assoc, ← Category.assoc x, hx]

/-- Two thickenings with the same underlying scheme and compatible structure maps are identified
by a change of base. -/
private def changeIso (h : U.toClosedFiber ≫ closedFiberMap b = c ≫ V.toClosedFiber)
    (E : SchemeThickening.{u}) (t : E.target ⟶ U.S) (x : E.source ⟶ U.X)
    (o : E.immersion ≫ t.hom = x ≫ sourceToBase U) (j : IsOpenImmersion x)
    (t' : E.target ⟶ V.S) (x' : E.source ⟶ V.X)
    (o' : E.immersion ≫ t'.hom = x' ≫ sourceToBase V) (j' : IsOpenImmersion x')
    (ht : t ≫ b = t') (hx : x ≫ c = x') :
    (smallChangeBase U V b c h).obj ⟨⟨E, t, x, o⟩, j⟩ ≅ (⟨⟨E, t', x', o'⟩, j'⟩ :
      CrystallineThickening V) where
  hom := ObjectProperty.homMk
    { sourceHom := 𝟙 E.source
      targetHom := 𝟙 E.target
      immersion_naturality := (Category.comp_id _).trans (Category.id_comp _).symm
      base_naturality := (Category.id_comp _).trans ht.symm
      toX_naturality := (Category.id_comp _).trans hx.symm }
  inv := ObjectProperty.homMk
    { sourceHom := 𝟙 E.source
      targetHom := 𝟙 E.target
      immersion_naturality := (Category.comp_id _).trans (Category.id_comp _).symm
      base_naturality := (Category.id_comp _).trans ht
      toX_naturality := (Category.id_comp _).trans hx }
  hom_inv_id := ObjectProperty.hom_ext _
    (Thickening.Hom.ext (Category.comp_id _) (Category.comp_id _))
  inv_hom_id := ObjectProperty.hom_ext _
    (Thickening.Hom.ext (Category.comp_id _) (Category.comp_id _))

private theorem changeIso_natural (h : U.toClosedFiber ≫ closedFiberMap b = c ≫ V.toClosedFiber)
    {E E₁ : SchemeThickening.{u}} {t : E.target ⟶ U.S} {x : E.source ⟶ U.X}
    {o : E.immersion ≫ t.hom = x ≫ sourceToBase U} {j : IsOpenImmersion x}
    {t' : E.target ⟶ V.S} {x' : E.source ⟶ V.X}
    {o' : E.immersion ≫ t'.hom = x' ≫ sourceToBase V} {j' : IsOpenImmersion x'}
    {ht : t ≫ b = t'} {hx : x ≫ c = x'}
    {t₁ : E₁.target ⟶ U.S} {x₁ : E₁.source ⟶ U.X}
    {o₁ : E₁.immersion ≫ t₁.hom = x₁ ≫ sourceToBase U} {j₁ : IsOpenImmersion x₁}
    {t₁' : E₁.target ⟶ V.S} {x₁' : E₁.source ⟶ V.X}
    {o₁' : E₁.immersion ≫ t₁'.hom = x₁' ≫ sourceToBase V} {j₁' : IsOpenImmersion x₁'}
    {ht₁ : t₁ ≫ b = t₁'} {hx₁ : x₁ ≫ c = x₁'}
    (m : (⟨⟨E, t, x, o⟩, j⟩ : CrystallineThickening U) ⟶ ⟨⟨E₁, t₁, x₁, o₁⟩, j₁⟩)
    (m' : (⟨⟨E, t', x', o'⟩, j'⟩ : CrystallineThickening V) ⟶ ⟨⟨E₁, t₁', x₁', o₁'⟩, j₁'⟩)
    (hs : m.hom.sourceHom = m'.hom.sourceHom) (hm : m.hom.targetHom = m'.hom.targetHom) :
    m' ≫ (changeIso h E₁ t₁ x₁ o₁ j₁ t₁' x₁' o₁' j₁' ht₁ hx₁).inv =
      (changeIso h E t x o j t' x' o' j' ht hx).inv ≫ (smallChangeBase U V b c h).map m := by
  refine ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ?_)
  · exact (Category.comp_id _).trans (hs.symm.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (hm.symm.trans (Category.id_comp _).symm)

end Change

namespace AffineFamily

variable {K : Type w} [Category.{v} K] (F : AffineFamily p γ g K) (n : ℕ)

/-- The structure over the base at precision `n+1`. -/
def finiteBase (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    level n ⟶ F.ring.obj k := (finiteBase_exists (F.toRing k) n (h k)).choose

theorem finiteBase_proj (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    proj n ≫ F.finiteBase n h k = F.toRing k :=
  (finiteBase_exists (F.toRing k) n (h k)).choose_spec.1

theorem finiteBase_map (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) {k l : K} (t : k ⟶ l) :
    F.finiteBase n h k ≫ F.ring.map t = F.finiteBase n h l := by
  refine (finiteBase_exists (F.toRing l) n (h l)).unique ?_ (F.finiteBase_proj n h l)
  rw [← Category.assoc, finiteBase_proj, F.toRing_map]

/-- On spectra it factors the structure over the full base. -/
theorem finiteBase_scheme (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    specDividedPowerMap (F.finiteBase n h k) ≫
      pAdicLevelSchemeProj P γ p.val (valid p γ n) = specDividedPowerMap (F.toRing k) :=
  (specDividedPowerMap_comp _ _).symm.trans
    (congrArg specDividedPowerMap (F.finiteBase_proj n h k))

/-- The thickening lies over the base at precision `n+1`. -/
theorem finite_over (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    specQuotientImmersion (F.ring.obj k) ≫
      (specDividedPowerMap (F.finiteBase n h k)).hom =
        F.point k ≫ sourceToBase (finiteSite p γ g n) :=
  have hm : Mono (pAdicLevelSchemeProj P γ p.val (valid p γ n)).hom := inferInstance
  over_lift (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := specSituation P γ p.val Y cf nilp)
    (b := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (c := 𝟙 Y) hm
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    (F.object k).obj (specDividedPowerMap (F.finiteBase n h k)) (F.finiteBase_scheme n h k)
    (F.point k) (Category.comp_id _)

/-- The thickening as an object of the small crystalline site at precision `n+1`. -/
@[expose] def finiteObject (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    CrystallineThickening (finiteSite p γ g n) :=
  ⟨⟨specSchemeThickening (F.ring.obj k) (nilpotent_ideal p (F.nilpotent k)),
    specDividedPowerMap (F.finiteBase n h k), F.point k, F.finite_over n h k⟩, F.point_open k⟩

/-- The diagram of thickenings in the small crystalline site at precision `n+1`. -/
@[expose] def finiteFunctor (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) :
    K ⥤ (CrystallineThickening (finiteSite p γ g n))ᵒᵖ where
  obj k := op (F.finiteObject n h k)
  map {k l} t := Quiver.Hom.op (ObjectProperty.homMk
    { sourceHom := closedSpecMap (F.ring.map t)
      targetHom := specDividedPowerMap (F.ring.map t)
      immersion_naturality := closedSpecMap_immersion (F.ring.map t)
      base_naturality := (specDividedPowerMap_comp _ _).symm.trans
        (congrArg specDividedPowerMap (F.finiteBase_map n h t))
      toX_naturality := F.point_map t } : F.finiteObject n h l ⟶ F.finiteObject n h k)
  map_id k := by
    refine congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ?_))
    · exact (congrArg closedSpecMap (F.ring.map_id k)).trans (closedSpecMap_id _)
    · exact (congrArg specDividedPowerMap (F.ring.map_id k)).trans (specDividedPowerMap_id _)
  map_comp t t' := by
    refine congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ?_))
    · exact (congrArg closedSpecMap (F.ring.map_comp t t')).trans (closedSpecMap_comp _ _)
    · exact (congrArg specDividedPowerMap (F.ring.map_comp t t')).trans
        (specDividedPowerMap_comp _ _)

/-- The inclusion of the site at precision `n+1` gives back the thickening over the full base.
The underlying maps of schemes are identities. -/
def finiteObjectIso (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    (inclusion p γ g n).obj (F.finiteObject n h k) ≅ F.object k :=
  changeIso (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := specSituation P γ p.val Y cf nilp)
    (b := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (c := 𝟙 Y)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    (specSchemeThickening (F.ring.obj k) (nilpotent_ideal p (F.nilpotent k)))
    (specDividedPowerMap (F.finiteBase n h k)) (F.point k) (F.finite_over n h k) (F.point_open k)
    (specDividedPowerMap (F.toRing k)) (F.point k) (F.object k).obj.over_base (F.point_open k)
    (F.finiteBase_scheme n h k) (Category.comp_id _)

private theorem finiteObjectIso_target_aux (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    (F.finiteObjectIso n h k).hom.hom.targetHom =
      𝟙 (specDividedPowerScheme (F.ring.obj k)) := rfl

/-- The identification is the identity of the underlying scheme. -/
theorem finiteObjectIso_target (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    (F.finiteObjectIso n h k).hom.hom.targetHom =
      𝟙 (specDividedPowerScheme (F.ring.obj k)) := finiteObjectIso_target_aux F n h k

theorem finiteObjectIso_natural (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) {k l : K}
    (t : k ⟶ l) :
    (F.functor.map t).unop ≫ (F.finiteObjectIso n h k).inv =
      (F.finiteObjectIso n h l).inv ≫ (inclusion p γ g n).map ((F.finiteFunctor n h).map t).unop :=
  changeIso_natural (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := specSituation P γ p.val Y cf nilp)
    (b := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (c := 𝟙 Y)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    ((F.finiteFunctor n h).map t).unop (F.arrow t) rfl rfl

/-- The two diagrams of thickenings agree, naturally in the index category. -/
@[expose] def finiteIso (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) :
    F.finiteFunctor n h ⋙ (inclusion p γ g n).op ≅ F.functor :=
  NatIso.ofComponents (fun k => (F.finiteObjectIso n h k).symm.op) fun t =>
    congrArg Quiver.Hom.op (F.finiteObjectIso_natural n h t).symm

end AffineFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
