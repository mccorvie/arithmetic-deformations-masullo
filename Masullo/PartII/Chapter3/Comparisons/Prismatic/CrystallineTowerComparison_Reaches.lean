module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Evaluation
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.RestrictionCalculus
import StacksFrontier.AlgebraicGeometry.Pushout.ThickeningPushout

/-!
# Thickenings on which a power of `p` vanishes

Complete, Theorem II.3.8.2.1, pp. 208–209.

A thickening in the small crystalline site over `D` on which `pⁿ⁺¹` is zero has an arrow to an
object of the finite site `Tₙ` (`reaches_of_power`). Hence a diagram `T` of thickenings satisfies
the condition `Reaches` if its tower of functions is killed by `pⁿ⁺¹` at the level `n`. It
suffices that this tower is isomorphic to a tower with this property (`reaches_of_iso`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory AlgebraicGeometry Opposite Crystalline DividedPowerScheme
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance reachesFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

section Lifting

attribute [local implicit_reducible] DividedPowerScheme.specDividedPowerScheme

private theorem lift_spec {U : DividedPowerScheme.{u}}
    (b : U ⟶ specBase (Ideal.span {(p.val : D)}) γ)
    (n : ℕ) (h : (p.val : Γ(U.scheme, ⊤)) ^ (n+1) = 0) :
    ∃ a : U ⟶ pAdicLevelScheme (Ideal.span {(p.val : D)}) γ p.val (valid p γ n),
      a ≫ pAdicLevelSchemeProj (Ideal.span {(p.val : D)}) γ p.val (valid p γ n) = b := by
  let A := DividedPowerRing.of D (Ideal.span {(p.val : D)}) γ
  let q := pAdicLevelProj (Ideal.span {(p.val : D)}) γ p.val (valid p γ n)
  let t := specDividedPowerHomEquiv U A b
  let l : D ⧸ (Ideal.span {(p.val : D)}) ^ (n+1) →+* Γ(U.scheme, ⊤) :=
    Ideal.Quotient.lift _ (show D →+* Γ(U.scheme, ⊤) from t.toRingHom) (by
      intro x hx
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [map_mul, map_pow, map_natCast, h, zero_mul])
  have hl : l.comp q.toRingHom = t.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  let φ : pAdicLevelRing (Ideal.span {(p.val : D)}) γ p.val (valid p γ n) ⟶
      U.dividedPowers.toDividedPowerRing (op ⊤) :=
    DividedPowers.DPMorphism.mk' (f := l)
      (DividedPowers.IsDPMorphism.of_comp _ _ _ q.toRingHom _ rfl q.isDPMorphism
        (isDPMorphism_of_eq hl.symm t.isDPMorphism))
  refine ⟨toSpecDividedPowerScheme U _ φ, ?_⟩
  apply toSpecDividedPowerScheme_hom_ext
  change ((toSpecDividedPowerScheme U _ φ ≫ specDividedPowerMap q).hom.appTop.hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = t.toRingHom
  rw [DividedPowerScheme.Hom.comp_hom, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_assoc, specDividedPowerMap_hom]
  have e := congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q.toRingHom))
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at e
  rw [← e, ← RingHom.comp_assoc, toSpecDividedPowerScheme_appTop]
  exact hl

private theorem rebase {U W : GlobalCrystallineSituation.{u}}
    {f : U.S ⟶ W.S} {b : U.X ⟶ W.X} [IsOpenImmersion b] (hm : Mono f.hom)
    (h : U.toClosedFiber ≫ closedFiberMap f = b ≫ W.toClosedFiber)
    (V : CrystallineThickening W)
    (a : V.obj.thickening.target ⟶ U.S) (ha : a ≫ f = V.obj.toBase)
    (j : V.obj.thickening.source ⟶ U.X) (hj' : IsOpenImmersion j) (hj : j ≫ b = V.obj.toX) :
    ∃ A, Nonempty (V ⟶ (smallChangeBase U W f b h).obj A) := by
  let Z : Thickening U :=
    { thickening := V.obj.thickening
      toBase := a
      toX := j
      over_base := by
        rw [← cancel_mono f.hom, Category.assoc, ← DividedPowerScheme.Hom.comp_hom,
          ha, V.obj.over_base, sourceToBase, sourceToBase, Category.assoc, Category.assoc,
          ← closedFiberMap_comp_closedFiberι, ← Category.assoc U.toClosedFiber, h,
          Category.assoc, ← Category.assoc j, hj] }
  refine ⟨⟨Z, hj'⟩, ⟨ObjectProperty.homMk
    { sourceHom := 𝟙 _
      targetHom := 𝟙 _
      immersion_naturality := (Category.comp_id V.obj.thickening.immersion).trans
        (Category.id_comp _).symm
      toX_naturality := (Category.id_comp (j ≫ b)).trans hj
      base_naturality := (Category.id_comp (a ≫ f)).trans ha }⟩⟩

variable {p γ g} in
/-- A thickening on which `pⁿ⁺¹` is zero has an arrow to an object of the finite site `Tₙ`. -/
theorem reaches_of_power (V : CrystallineThickening (site p γ g)) (n : ℕ)
    (h : (p.val : Γ(V.obj.thickening.target.scheme, ⊤)) ^ (n+1) = 0) :
    ∃ A, Nonempty (V ⟶ (inclusion p γ g n).obj A) := by
  have hg := fibre_nilpotent p g (Ideal.mem_span_singleton_self _)
  let c := g ≫ (specClosedFiberIso (DividedPowerRing.of D (Ideal.span {(p.val : D)}) γ)).inv
  obtain ⟨a, ha⟩ := lift_spec p γ V.obj.toBase n h
  have hj : @IsOpenImmersion V.obj.thickening.source
      (pAdicLevelSituation _ γ p.val (valid p γ n) Y c hg).X V.obj.toX := V.property
  have hm : Mono (pAdicLevelSchemeProj _ γ p.val (valid p γ n)).hom := inferInstance
  have hi : @IsOpenImmersion (pAdicLevelSituation _ γ p.val (valid p γ n) Y c hg).X
      (specSituation _ γ p.val Y c hg).X (𝟙 Y) := inferInstanceAs (IsOpenImmersion (𝟙 Y))
  exact rebase (U := pAdicLevelSituation _ γ p.val (valid p γ n) Y c hg)
    (W := specSituation _ γ p.val Y c hg)
    (f := pAdicLevelSchemeProj _ γ p.val (valid p γ n)) (b := 𝟙 Y)
    hm (pAdicLevelSituation_changeBase_condition _ γ p.val (valid p γ n) Y c hg)
    V a ha V.obj.toX hj (Category.comp_id _)

end Lifting

section Diagrams

variable {p γ g} {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ}

/-- If `pⁿ⁺¹` kills the functions at the level `n`, then `T` satisfies `Reaches`. -/
theorem reaches_of_torsion (h : ∀ (n : ℕ) (c : C) (x : ((functionTower T).obj (op n)).obj c),
    (p.val : D) ^ (n+1) • x = 0) : Reaches T := fun n c => by
  refine reaches_of_power _ n ?_
  have h₁ : scalarsAt p γ g (T.obj (op n, c)) ((p.val : D) ^ (n+1)) *
      (1 : (structurePresheaf (site p γ g)).obj (T.obj (op n, c))) = 0 :=
    h n c (show ((functionTower T).obj (op n)).obj c from
      (1 : (structurePresheaf (site p γ g)).obj (T.obj (op n, c))))
  rw [mul_one, map_pow, map_natCast] at h₁
  exact h₁

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. If the tower of functions on `T` is isomorphic to a
tower `F` whose level `n` is killed by `pⁿ⁺¹`, then `T` satisfies `Reaches`. -/
theorem reaches_of_iso {F : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} D} (e : functionTower T ≅ F)
    (h : ∀ (n : ℕ) (c : C) (x : (F.obj (op n)).obj c), (p.val : D) ^ (n+1) • x = 0) :
    Reaches T := reaches_of_torsion fun n c x => by
  let i := (e.app (op n)).app c
  have hi : i.inv.hom (i.hom.hom x) = x := ConcreteCategory.congr_hom i.hom_inv_id x
  rw [← hi, ← map_smul, h, map_zero]

end Diagrams

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
