module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Finite
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.CechEnvelopeProducts

/-!
# Maps from a thickening to an affine thickening

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `V` be an object of the small crystalline site at precision `n+1` over `(D, pD, γ)`. Its ring of
functions is a divided power ring over `D` in which `pⁿ⁺¹ = 0`. A map from `V` to the affine
thickening of a ring `R` of an affine family is the same as a morphism of divided power rings from
`R` to the functions on `V` over `D`, which induces on the closed fibres a map over `Y`. No
condition on `V` is needed.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DividedPowerScheme

universe v w u

variable {D : Type u} [CommRing D] {p : Nat.Primes}

local instance mapsFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}

variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

local notation "base" => DividedPowerRing.of D P γ
local notation:max "level" n:arg => pAdicLevelRing P γ p.val (valid p γ n)
local notation:max "proj" n:arg => pAdicLevelProj P γ p.val (valid p γ n)

section Functions

variable {n : ℕ} (V : CrystallineThickening (finiteSite p γ g n))

/-- The functions on a thickening, with the divided powers on the functions which vanish on the
closed fibre. -/
@[expose] def functionRing : DividedPowerRing.{u} :=
  V.obj.thickening.target.dividedPowers.toDividedPowerRing (op ⊤)

/-- The restriction of functions to the closed fibre. -/
@[expose] def toFibreFunctions : functionRing V →+* Γ(V.obj.thickening.source, ⊤) :=
  V.obj.thickening.immersion.appTop.hom

/-- The divided power ideal consists of the functions which vanish on the closed fibre. -/
theorem ker_toFibreFunctions : RingHom.ker (toFibreFunctions V) = (functionRing V).ideal :=
  (SchemeThickening.sectionsIdeal_eq_ker_appTop V.obj.thickening).symm

/-- On an affine thickening every function on the closed fibre lifts. -/
theorem toFibreFunctions_surjective [IsAffine V.obj.thickening.target.scheme] :
    Function.Surjective (toFibreFunctions V) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine V.obj.thickening.immersion).2

/-- The structure over the base at precision `n+1`. -/
@[expose] def levelStructure : level n ⟶ functionRing V :=
  specDividedPowerHomEquiv V.obj.thickening.target (level n) V.obj.toBase

/-- The structure of the functions over the full base. -/
@[expose] def functionStructure : base ⟶ functionRing V := proj n ≫ levelStructure V

/-- The prime satisfies `pⁿ⁺¹ = 0` in the functions on a thickening at precision `n+1`. -/
theorem function_prime_pow : (p.val : functionRing V) ^ (n+1) = 0 := by
  have h : ((p.val : D) ^ (n+1)) ∈ P ^ (n+1) :=
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have e : (functionStructure V).toRingHom ((p.val : D) ^ (n+1)) = 0 :=
    (congrArg (levelStructure V).toRingHom (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero _)
  exact ((congrArg (· ^ (n+1)) (map_natCast (functionStructure V).toRingHom p.val)).symm.trans
    (map_pow (functionStructure V).toRingHom _ _).symm).trans e

/-- On the closed fibre the structure over the base is reduction modulo `p` followed by the
structure of `Y`. -/
theorem functionStructure_fibre (s : D) :
    toFibreFunctions V ((functionStructure V).toRingHom s) =
      (V.obj.toX ≫ g).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P))).inv (Ideal.Quotient.mk P s)) := by
  let q := (pAdicLevelSchemeProj P γ p.val (valid p γ n)).hom
  have h₁ : V.obj.thickening.immersion ≫ V.obj.toBase.hom ≫ q =
      (V.obj.toX ≫ g) ≫ specQuotientImmersion base := by
    have h := ((inclusion p γ g n).obj V).obj.over_base
    refine h.trans ?_
    refine (congrArg (· ≫ sourceToBase (site p γ g)) (Category.comp_id V.obj.toX)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (V.obj.toX ≫ ·) ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (specClosedFiberIso_inv_closedFiberι base))
  have h₂ := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop h₁)
    ((Scheme.ΓSpecIso (CommRingCat.of D)).inv s)
  have h₃ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (proj n).toRingHom)) s
  have h₄ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Ideal.Quotient.mk P))) s
  refine (congrArg (fun x => toFibreFunctions V (V.obj.toBase.hom.appTop.hom x)) h₃).trans ?_
  exact h₂.trans (congrArg (V.obj.toX ≫ g).appTop.hom h₄).symm

variable {V} {W : CrystallineThickening (finiteSite p γ g n)}

/-- The pullback of functions along a map of thickenings. -/
@[expose] def functionMap (k : V ⟶ W) : functionRing W ⟶ functionRing V :=
  globalSectionsDPMorphism k.hom.targetHom

/-- Pullback of functions is compatible with the structure over the base. -/
theorem functionStructure_map (k : V ⟶ W) :
    functionStructure W ≫ functionMap k = functionStructure V := by
  refine (Category.assoc _ _ _).trans (congrArg (proj n ≫ ·) ?_)
  exact congrArg (specDividedPowerHomEquiv V.obj.thickening.target (level n)) k.hom.base_naturality

/-- Pullback of functions commutes with restriction to the closed fibres. -/
theorem toFibreFunctions_map (k : V ⟶ W) (x : functionRing W) :
    toFibreFunctions V ((functionMap k).toRingHom x) =
      k.hom.sourceHom.appTop.hom (toFibreFunctions W x) :=
  ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop k.hom.immersion_naturality) x

theorem functionMap_comp {W' : CrystallineThickening (finiteSite p γ g n)} (k : V ⟶ W)
    (k' : W ⟶ W') : functionMap (k ≫ k') = functionMap k' ≫ functionMap k :=
  (globalSectionsDPMorphism_comp k.hom.targetHom k'.hom.targetHom).symm

theorem functionMap_id : functionMap (𝟙 V) = 𝟙 (functionRing V) :=
  globalSectionsDPMorphism_id V.obj.thickening.target

end Functions

namespace AffineFamily

variable {K : Type w} [Category.{v} K] (F : AffineFamily p γ g K) {n : ℕ} {k : K}
  {V : CrystallineThickening (finiteSite p γ g n)}

/-- The functions on the thickening of a ring of the family. -/
@[expose] def ringUnit (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    F.ring.obj k ⟶ functionRing (F.finiteObject n h k) :=
  specDividedPowerSchemeUnit (F.ring.obj k)

/-- On the closed fibre a function on the spectrum of `R` is its class modulo the divided power
ideal. -/
theorem ringUnit_fibre (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K)
    (x : F.ring.obj k) :
    toFibreFunctions (F.finiteObject n h k) ((F.ringUnit h k).toRingHom x) =
      (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k ⧸ (F.ring.obj k).ideal))).inv
        (Ideal.Quotient.mk (F.ring.obj k).ideal x) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Ideal.Quotient.mk (F.ring.obj k).ideal))) x).symm

/-- The structure of a ring of the family over the base is the structure of its thickening. -/
theorem ringUnit_structure (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0) (k : K) :
    F.toRing k ≫ F.ringUnit h k = functionStructure (F.finiteObject n h k) := by
  have e : F.finiteBase n h k ≫ F.ringUnit h k = levelStructure (F.finiteObject n h k) :=
    DividedPowers.DPMorphism.ext (funext fun x => ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (F.finiteBase n h k).toRingHom)) x)
  exact (congrArg (· ≫ F.ringUnit h k) (F.finiteBase_proj n h k).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (proj n ≫ ·) e))

/-- The morphism of divided power rings defined by a map to the thickening of `R`. -/
@[expose] def pull (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    (t : V ⟶ F.finiteObject n h k) : F.ring.obj k ⟶ functionRing V :=
  F.ringUnit h k ≫ functionMap t

/-- It is a morphism over the base. -/
theorem pull_structure (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    (t : V ⟶ F.finiteObject n h k) :
    F.toRing k ≫ F.pull h t = functionStructure V :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ functionMap t) (F.ringUnit_structure h k)).trans
    (functionStructure_map t))

/-- On the closed fibres it is pullback along the map of closed fibres. -/
theorem pull_fibre (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    (t : V ⟶ F.finiteObject n h k) (x : F.ring.obj k) :
    toFibreFunctions V ((F.pull h t).toRingHom x) =
      t.hom.sourceHom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k ⧸ (F.ring.obj k).ideal))).inv
          (Ideal.Quotient.mk (F.ring.obj k).ideal x)) :=
  (toFibreFunctions_map t _).trans (congrArg t.hom.sourceHom.appTop.hom (F.ringUnit_fibre h k x))

/-- The construction is natural in the source. -/
theorem pull_comp (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    {W : CrystallineThickening (finiteSite p γ g n)} (s : W ⟶ V)
    (t : V ⟶ F.finiteObject n h k) : F.pull h (s ≫ t) = F.pull h t ≫ functionMap s :=
  (congrArg (F.ringUnit h k ≫ ·) (functionMap_comp s t)).trans (Category.assoc _ _ _).symm

/-- The construction is natural in the family. -/
theorem pull_map (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    {l : K} (a : k ⟶ l) (t : V ⟶ F.finiteObject n h l) :
    F.pull h (t ≫ ((F.finiteFunctor n h).map a).unop) = F.ring.map a ≫ F.pull h t := by
  have e : F.ringUnit h k ≫ functionMap ((F.finiteFunctor n h).map a).unop =
      F.ring.map a ≫ F.ringUnit h l :=
    DividedPowers.DPMorphism.ext (funext fun x => (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (F.ring.map a).toRingHom)) x).symm)
  refine (F.pull_comp h t _).trans ?_
  exact (congrArg (· ≫ functionMap t) e).trans (Category.assoc _ _ _)

/-- A map to the thickening of `R` is determined by the map of rings. -/
theorem pull_injective (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    {t t' : V ⟶ F.finiteObject n h k} (e : F.pull h t = F.pull h t') : t = t' := by
  have ht : t.hom.targetHom = t'.hom.targetHom := by
    refine toSpecDividedPowerScheme_hom_ext (RingHom.ext fun x => ?_)
    exact congrArg (fun a : F.ring.obj k ⟶ functionRing V => a.toRingHom x) e
  refine ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ht)
  refine (cancel_mono (F.finiteObject n h k).obj.thickening.immersion).mp ?_
  exact t.hom.immersion_naturality.symm.trans
    ((congrArg (fun a => V.obj.thickening.immersion ≫ DividedPowerScheme.Hom.hom a) ht).trans
      t'.hom.immersion_naturality)

/-- A morphism of divided power rings over the base, with a compatible map of closed fibres over
`Y`, comes from a map of thickenings. -/
theorem pull_exists (h : ∀ k, (p.val : F.ring.obj k) ^ (n+1) = 0)
    (φ : F.ring.obj k ⟶ functionRing V) (hφ : F.toRing k ≫ φ = functionStructure V)
    (s : V.obj.thickening.source ⟶ closedSpec (F.ring.obj k)) (hs : s ≫ F.point k = V.obj.toX)
    (e : ∀ x, toFibreFunctions V (φ.toRingHom x) = s.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k ⧸ (F.ring.obj k).ideal))).inv
        (Ideal.Quotient.mk (F.ring.obj k).ideal x))) :
    ∃ t : V ⟶ F.finiteObject n h k, F.pull h t = φ := by
  let τ := toSpecDividedPowerScheme V.obj.thickening.target (F.ring.obj k) φ
  have hτ (x : F.ring.obj k) : τ.hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).inv x) = φ.toRingHom x :=
    RingHom.congr_fun (toSpecDividedPowerScheme_appTop V.obj.thickening.target (F.ring.obj k) φ) x
  have h₁ : V.obj.thickening.immersion ≫ τ.hom = s ≫ specQuotientImmersion (F.ring.obj k) := by
    refine ext_to_Spec (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    refine (congrArg V.obj.thickening.immersion.appTop.hom (hτ x)).trans ((e x).trans ?_)
    exact congrArg s.appTop.hom (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk (F.ring.obj k).ideal))) x)
  have h₂ : F.finiteBase n h k ≫ φ = levelStructure V := by
    refine DividedPowers.DPMorphism.ext (funext fun z => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have a := congrArg (fun a : base ⟶ functionRing V => a.toRingHom x)
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ φ) (F.finiteBase_proj n h k))).trans hφ)
    exact a
  have h₃ : τ ≫ specDividedPowerMap (F.finiteBase n h k) = V.obj.toBase := by
    refine toSpecDividedPowerScheme_hom_ext (RingHom.ext fun x => ?_)
    refine (congrArg τ.hom.appTop.hom (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (F.finiteBase n h k).toRingHom)) x).symm).trans ?_
    exact (hτ _).trans (congrArg (fun a : level n ⟶ functionRing V => a.toRingHom x) h₂)
  refine ⟨ObjectProperty.homMk ⟨s, τ, h₁, h₃, hs⟩, ?_⟩
  exact DividedPowers.DPMorphism.ext (funext hτ)

end AffineFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
