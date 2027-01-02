module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Affine
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Semilinearity on the derived limit itself

The derived limit of the restricted PD diagram identifies with restriction
of the derived limit. We prove this using the completion cone on the
ordinary PD diagram, independently of the marked family.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline TauCeti
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

attribute [local instance] crystallineBaseFactPrime

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" TT:arg => Ideal.span {(p.val : TT)}
local notation "Index" => DiagonalChart f × SimplexCategory

open Opposite Coherent
attribute [local instance] HasDerivedCategory.standard

variable [Smooth f]
local notation "U" => ModuleCat.restrictScalars (basePhi p N)
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)

open DerivedCategory
open CategoryTheory.Limits MarkedFamily

local notation "TT" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "E" => completedModules p N f
local notation "L" => largeLimit Index S
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)

section Cone
variable (f)

/-- Reduction from the completed modules to one positive precision. -/
@[expose] def pdLeg (n : ℕ) : E ⟶ (TT).obj (op n) where
  app i := ModuleCat.ofHom (X := ↑((E).obj i)) (Y := ↑(((TT).obj (op n)).obj i))
    { toFun := projectPD p N i.1 i.2.len (n+1)
      map_add' := map_add _
      map_smul' := fun r x => by
        let D := completedPD p N i.1 i.2.len
        let k := projectPD p N i.1 i.2.len (n+1)
        exact (congrArg k (Algebra.smul_def (A := D) r x)).trans
          ((map_mul k _ _).trans (congrArg (· * k x) (projectPD_scalar p N i.1 i.2.len (n+1) r))) }
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x => (projectPD_natural p N _ g x).symm)

/-- The ordinary completion cone on the entire tower. -/
@[expose] def pdCone : (Functor.const ℕᵒᵖ).obj (E) ⟶ TT :=
  precisionCone (pdPrecision p N f) (pdLeg p N f) fun n =>
    NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (pdReduction_apply p f N (Nat.le_succ (n+1)) i _).trans
        (projectPD_step p N (Nat.le_succ (n+1)) i.1 i.2.len x)))

/-- Restrict the cone term by term, including its source. -/
@[expose] def pdTwistedCone : (Functor.const ℕᵒᵖ).obj (E ⋙ U) ⟶ TT ⋙ W :=
  Functor.whiskerRight (pdCone p N f) (W)

theorem pdCone_phi :
    pdCone p N f ≫ pdPositivePhi p N f =
      (Functor.const ℕᵒᵖ).map (completedPhi p N f) ≫ pdTwistedCone p N f :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (finitePhi_project p N i.1 i.2.len (n.unop+1)))))

end Cone

section Exact

private theorem separated (i : Index) (x : completedPD p N i.1 i.2.len)
    (h : ∀ n : ℕ, projectPD p N i.1 i.2.len (n+1) x = 0) : x = 0 := by
  refine complete_separated (p := p) (T := completedPD p N i.1 i.2.len)
    (completedPD_complete p i.1 i.2.len) x fun n => ?_
  let e := precisionEquiv p N i.1 i.2.len (n+1)
  have he : e (projectPD p N i.1 i.2.len (n+1) x) = primePowerClass p (n+1) _ x := by
    exact (e.apply_symm_apply _)
  exact he.symm.trans ((congrArg e (h n)).trans (map_zero e))

private theorem glue (i : Index) (y : ∀ n : ℕ, ((finitePDQuotientDiagram p N f (n+1)).obj i))
    (h : ∀ n, (pdReduction p f N (Nat.le_succ (n+1))).app i (y (n+1)) = y n) :
    ∃ x : completedPD p N i.1 i.2.len, ∀ n, projectPD p N i.1 i.2.len (n+1) x = y n := by
  let D := completedPD p N i.1 i.2.len
  let e := fun n => precisionEquiv p N i.1 i.2.len (n+1)
  have he (n : ℕ) (x : D) :
      e n (projectPD p N i.1 i.2.len (n+1) x) = primePowerClass p (n+1) D x :=
    (e n).apply_symm_apply _
  have hc (n : ℕ) :
      primePowerStep p (Nat.le_succ (n+1)) D (e (n+1) (y (n+1))) = e n (y n) := by
    refine Eq.trans ?_ (congrArg (e n) ((pdReduction_apply p f N (Nat.le_succ (n+1)) i _).symm.trans (h n)))
    generalize y (n+1) = z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  obtain ⟨x, hx⟩ := complete_glue (p := p) (T := D) (completedPD_complete p i.1 i.2.len)
    (fun n => e n (y n)) hc
  exact ⟨x, fun n => (e n).injective ((he n x).trans (hx n))⟩

variable (f)

theorem pdCone_exact : (ShortComplex.mk _ _ (constant_zero (pdCone p N f))).ShortExact :=
  precision_shortExact (pdPrecision p N f) (pdCone p N f)
    (fun n i z => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk (pI (ordinaryPDAlgebra i.1 i.2.len) ^ (n+1+1)) y,
        pdReduction_apply p f N (Nat.le_succ (n+1)) i _⟩)
    (separated p N) (glue p N)

theorem pdTwistedCone_exact :
    (ShortComplex.mk _ _ (constant_zero (pdTwistedCone p N f))).ShortExact := by
  let a := pdTwistedCone p N f
  refine (tower_shortExact (Y := fun n => (TT ⋙ W).obj (op n))
    (fun n => (TT ⋙ W).map (stepDown n)) (fun n => a.app (op n))
    (fun n => (a.naturality (stepDown n)).symm.trans (Category.id_comp _))
    ?_ (fun i x h => separated p N i x h) (fun i y h => glue p N i y h)).choose_spec
  intro n i z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk (pI (ordinaryPDAlgebra i.1 i.2.len) ^ (n+1+1)) y,
    pdReduction_apply p f N (Nat.le_succ (n+1)) i _⟩

end Exact

section Limit

variable (f)

/-- The canonical identification of derived sections with the PD limit. -/
@[expose] def pdSectionsIso (K : InjectiveResolution (E)) (I : InjectiveResolution (TT)) :
    largeSections K ≅ coherentLimit I :=
  (largeLimitIso K).symm ≪≫
    derivedLimitComparison (L) (pdCone p N f) (pdCone_exact p N f) K I

/-- Resolve the twisted cone separately. Its limit is the restriction of the
derived sections of the completed diagram. -/
@[expose] def pdRestrictedIso (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (H : InjectiveResolution (TT ⋙ W)) :
    coherentLimit H ≅ (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.obj (largeSections K) :=
  (derivedLimitComparison (L) (pdTwistedCone p N f) (pdTwistedCone_exact p N f) J H).symm ≪≫
    restrictedLevelIso (basePhi p N) J K

/-- Paper: Complete II.3.8.2.1, p. 208. The semilinear action on the PD limit itself.
The comparison of targets uses only the completion cones and restriction of scalars. -/
@[expose] def pdLimitFrobenius (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT)) (H : InjectiveResolution (TT ⋙ W)) :
    coherentLimit I ⟶ (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.obj (coherentLimit I) :=
  pdLimitPhi p N f I H ≫ (pdRestrictedIso p N f K J H).hom ≫
      (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map (pdSectionsIso p N f K I).hom

private theorem paste {D : Type*} [Category* D] {x y z w v r : D} (a : x ≅ y) (b : x ≅ z)
    (c : w ≅ v) (d : w ≅ r) (g : x ⟶ w) (t : z ⟶ v) (s : y ⟶ r)
    (ht : b.hom ≫ t = g ≫ c.hom) (hs : g ≫ d.hom = a.hom ≫ s) :
    (a.inv ≫ b.hom) ≫ t ≫ c.inv ≫ d.hom = s := by
  rw [Category.assoc, ← Category.assoc b.hom, ht, Category.assoc g, c.hom_inv_id_assoc,
    hs, a.inv_hom_id_assoc]

/-- The whole derived-limit map agrees with the semilinear map of derived
sections of the completed diagram. No detection by projections is needed. -/
theorem pdSectionsIso_phi (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT)) (H : InjectiveResolution (TT ⋙ W)) :
    (pdSectionsIso p N f K I).hom ≫ pdLimitFrobenius p N f K J I H =
      largeProjection (basePhi p N) (completedPhi p N f) K K ≫
      (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map (pdSectionsIso p N f K I).hom := by
  have h := paste (largeLimitIso K)
    (derivedLimitComparison (L) (pdCone p N f) (pdCone_exact p N f) K I)
    (derivedLimitComparison (L) (pdTwistedCone p N f) (pdTwistedCone_exact p N f) J H)
    (restrictedLevelIso (basePhi p N) J K) _ _ _
    (derivedLimitComparison_natural (L) (pdCone p N f) (pdTwistedCone p N f)
      (pdCone_exact p N f) (pdTwistedCone_exact p N f) (completedPhi p N f)
      (pdPositivePhi p N f) (pdCone_phi p N f) K I J H)
    (restrictedLevelIso_projection (basePhi p N) (completedPhi p N f) K J K)
  have e : (pdSectionsIso p N f K I).hom ≫ pdLimitPhi p N f I H ≫
      (pdRestrictedIso p N f K J H).hom =
      largeProjection (basePhi p N) (completedPhi p N f) K K := h
  rw [pdLimitFrobenius, ← Category.assoc (pdLimitPhi p N f I H), ← Category.assoc, e]

private theorem appendSquare {D : Type*} [Category* D] {x y z w v : D}
    {a : x ⟶ y} {b : y ⟶ w} {c : x ⟶ z} {d : z ⟶ w} (h : a ≫ b = c ≫ d) (g : w ⟶ v) :
    a ≫ b ≫ g = c ≫ d ≫ g := by
  rw [← Category.assoc, h, Category.assoc]

end Limit

variable {p N}

/-- Paper: Complete II.3.8.2.1, p. 208. From the marked limit to the scalar restriction
of the PD limit, one may either apply the actual marked Frobenius and then compare the
restricted diagrams, or compare the original diagrams and apply PD Frobenius. -/
theorem MarkedFamily.limitIso_frobenius
    (M : MarkedFamily p N f) (A₁ : InjectiveResolution M.precision.positiveTower)
    (A₂ : InjectiveResolution (M.precision.positiveTower ⋙ W))
    (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT)) (H : InjectiveResolution (TT ⋙ W)) :
    coherentLimitMap M.markedPositivePhi A₁ A₂ ≫ (M.twistedLimitIso A₂ H).hom ≫
        (pdRestrictedIso p N f K J H).hom ≫
        (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map
          (pdSectionsIso p N f K I).hom =
      (M.limitIso A₁ I).hom ≫ pdLimitFrobenius p N f K J I H := by
  exact appendSquare (M.limitIso_phi A₁ A₂ I H) ((pdRestrictedIso p N f K J H).hom ≫
    (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map (pdSectionsIso p N f K I).hom)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
