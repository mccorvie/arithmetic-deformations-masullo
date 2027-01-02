module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Detection

/-!
# From a comparison of towers to crystalline sections

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `f : X → Spec (A/I)` be smooth and let `special` be its fibre modulo `p` over `S`. Let `R` be a
resolution of the structure sheaf on the small crystalline site of `special`, and `J'` a resolution
of the tower of the ordinary PD quotients on all charts and simplices.

* An isomorphism `e : coherentPlus J' ≅ siteTower R` of the derived category of towers identifies
  the derived sections of every marked family with `crystallineSections` (`crystallineIso`). The
  projection to each precision is computed by the level of `e`, for all resolutions
  (`crystallineIso_leg`). No Milnor triangle enters, hence no choice of a map of cones.
* A map between these two towers, in either direction, gives such an isomorphism once its levels
  are isomorphisms (`comparisonOfMap`, `comparisonOfSiteMap`).

Scope: `e` is an argument. It is not constructed here, and its existence is not asserted. The
isomorphisms of the single levels in `pdSectionCrystallineIso` do not supply it.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))

variable (p N f) in
/-- Resolutions of the structure sheaf on the small crystalline site of the special fibre, for the
canonical divided powers on `pS`. -/
@[expose] def FibreResolution : Type (u+2) :=
  letI := crystallineBaseAlgebra p N
  SiteResolution p γ special

/-- The tower of the small crystalline site of the special fibre, over `S`. -/
@[expose] def fibreTower (R : FibreResolution p N f) :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} S) :=
  letI := crystallineBaseAlgebra p N
  siteTower R

variable (J' : InjectiveResolution (pdPrecision p N f).positiveTower) (R : FibreResolution p N f)

section Level

/-- The level `n` of a map from the coherent sections of the PD quotients to the tower of the
crystalline site, as a map from the derived sections of `PD (n+1)` to the finite crystalline
term. -/
@[expose] def mapLevel (φ : coherentPlus J' ⟶ fibreTower R) (n : ℕ)
    (H : InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    (res (red (n+1))).obj (pdLevel p f N n H) ⟶ level p γ special n :=
  letI := crystallineBaseAlgebra p N
  (pdLevelIso J' n H).inv ≫
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).map (Plus.ι.map φ)).app (op n) ≫
      (siteLevelIso R n).hom

private theorem isIso_middle {C : Type*} [Category* C] {x y z w : C} (i : x ≅ y) (a : x ⟶ z)
    (k : z ≅ w) (h : IsIso (i.inv ≫ a ≫ k.hom)) : IsIso a := by
  have e : a = i.hom ≫ (i.inv ≫ a ≫ k.hom) ≫ k.inv := by simp
  rw [e]
  infer_instance

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A map from the coherent sections of the ordinary PD
quotients to the tower of the crystalline site is an isomorphism if its levels are isomorphisms,
for one choice of resolutions of the levels. -/
theorem isIso_of_mapLevel (φ : coherentPlus J' ⟶ fibreTower R)
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (h : ∀ n, IsIso (mapLevel J' R φ n (H n))) :
    IsIso φ :=
  isIso_plus_of_underlying φ fun n =>
    letI := crystallineBaseAlgebra p N
    isIso_middle (pdLevelIso J' n.unop (H n.unop)) _ (siteLevelIso R n.unop) (h n.unop)

/-- The isomorphism of towers given by a map whose levels are isomorphisms. -/
@[expose] def comparisonOfMap (φ : coherentPlus J' ⟶ fibreTower R)
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (h : ∀ n, IsIso (mapLevel J' R φ n (H n))) :
    coherentPlus J' ≅ fibreTower R :=
  letI := isIso_of_mapLevel J' R φ H h
  asIso φ

/-- The isomorphism has the given underlying map. -/
theorem comparisonOfMap_hom (φ : coherentPlus J' ⟶ fibreTower R)
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (h : ∀ n, IsIso (mapLevel J' R φ n (H n))) :
    (comparisonOfMap J' R φ H h).hom = φ := rfl

/-- The level `n` of a map from the tower of the crystalline site to the coherent sections of the PD
quotients. Evaluation of sections at thickenings gives maps in this direction. -/
@[expose] def siteMapLevel (ψ : fibreTower R ⟶ coherentPlus J') (n : ℕ)
    (H : InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    level p γ special n ⟶ (res (red (n+1))).obj (pdLevel p f N n H) :=
  letI := crystallineBaseAlgebra p N
  (siteLevelIso R n).inv ≫
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).map (Plus.ι.map ψ)).app (op n) ≫ (pdLevelIso J' n H).hom

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A map from the tower of the crystalline site to the
coherent sections of the ordinary PD quotients is an isomorphism if its levels are isomorphisms. -/
theorem isIso_of_siteMapLevel (ψ : fibreTower R ⟶ coherentPlus J')
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, IsIso (siteMapLevel J' R ψ n (H n))) : IsIso ψ :=
  isIso_plus_of_underlying ψ fun n =>
    letI := crystallineBaseAlgebra p N
    isIso_middle (siteLevelIso R n.unop) _ (pdLevelIso J' n.unop (H n.unop)) (h n.unop)

/-- The isomorphism of towers inverse to a map from the tower of the crystalline site whose levels
are isomorphisms. -/
@[expose] def comparisonOfSiteMap (ψ : fibreTower R ⟶ coherentPlus J')
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, IsIso (siteMapLevel J' R ψ n (H n))) : coherentPlus J' ≅ fibreTower R :=
  letI := isIso_of_siteMapLevel J' R ψ H h
  (asIso ψ).symm

/-- The inverse of this isomorphism is the given map. -/
theorem comparisonOfSiteMap_inv (ψ : fibreTower R ⟶ coherentPlus J')
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, IsIso (siteMapLevel J' R ψ n (H n))) :
    (comparisonOfSiteMap J' R ψ H h).inv = ψ := rfl

end Level

namespace MarkedFamily

variable [Smooth f] {M M' : MarkedFamily p N f} (K : InjectiveResolution M.fibreModules)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. An isomorphism `e` of towers identifies the derived
sections of the marked terms with the crystalline sections of the special fibre. -/
@[expose] def crystallineIso (e : coherentPlus J' ≅ fibreTower R) :
    letI := crystallineBaseAlgebra p N
    M.sections K ≅ crystallineSections p γ special (Ideal.mem_span_singleton_self _) :=
  letI := crystallineBaseAlgebra p N
  M.sectionsTransfer K J' e ≪≫ (siteLimitIso R).symm

private theorem paste_leg {C : Type*} [Category* C] {a b c l d : C} {t : a ⟶ b} (s : c ≅ b)
    {q : b ⟶ l} {k : l ⟶ d} {r : c ⟶ d} (h : s.hom ≫ q ≫ k = r) :
    (t ≫ s.inv) ≫ r = (t ≫ q) ≫ k := by
  subst h
  simp

private theorem paste_level {C : Type*} [Category* C] {a b c d e g : C} {x : a ⟶ e} {s : a ⟶ b}
    {t : b ⟶ c} {i : c ⟶ d} {w : d ⟶ e} (k : e ⟶ g) (h : x = s ≫ t ≫ i ≫ w) :
    x ≫ k = s ≫ t ≫ i ≫ w ≫ k := by
  subst h
  simp

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The projection of the comparison to the precision
`n+1` is the reduction of the marked terms, the identification with the PD quotients and the
level `n` of `e`. All resolutions are arbitrary. -/
theorem crystallineIso_leg (e : coherentPlus J' ≅ fibreTower R) (n : ℕ)
    (L : InjectiveResolution (M.quotientModules (n+1))) (H : InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    (crystallineIso J' R K e).hom ≫ leg p γ special n =
      M.sectionLeg n K L ≫ (res (red (n+1))).map (M.levelSectionIso n L H).hom ≫
        mapLevel J' R e.hom n H := by
  let := crystallineBaseAlgebra p N
  exact (paste_leg (siteLimitIso R)
    (siteLimitIso_leg R n)).trans
      (paste_level _ (M.sectionsTransfer_leg K J' e n L H))

/-- The comparison is natural in the marked family, for any extension of the change of family to
the resolutions. -/
theorem crystallineIso_natural (e : coherentPlus J' ≅ fibreTower R)
    {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    {K' : InjectiveResolution M'.fibreModules}
    (x : InjectiveResolution.Hom K K' (fibreModuleMap a)) :
    largeMap x ≫ (crystallineIso J' R K' e).hom = (crystallineIso J' R K e).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (sectionsTransfer_natural K J' e ha x))

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
