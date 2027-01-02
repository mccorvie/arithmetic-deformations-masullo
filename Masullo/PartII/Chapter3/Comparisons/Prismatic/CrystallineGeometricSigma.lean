module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Affine
public import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusMorphism
import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.Limits

/-!
# Geometric Frobenius on the crystalline tower

Complete, Theorem II.3.8.2.1, p. 208. The Frobenius functor of the big
site changes both structure maps by postcomposition. A lift therefore
maps the changed object to the original one. Pullback on functions goes
from the original object to the changed one.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Opposite Crystalline Stacks.Frobenius
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DividedPowerScheme

universe u

section Base

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance geometricPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))
  (σ : D →+* D)

local notation "base" => DividedPowerRing.of D P γ

private theorem specPrimeMem :
    (p.val : Γ((specDividedPowerScheme base).scheme, ⊤)) ∈
      (specDividedPowerScheme base).ideal.obj (op ⊤) := by
  let e := specDividedPowerSchemeUnit base
  refine (map_natCast e.toRingHom p.val) ▸ ?_
  exact e.isDPMorphism.ideal_comp
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

private theorem specLift (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y)
    (x : Γ(Spec (CommRingCat.of D), ⊤)) :
    ∃ y, (Spec.map (CommRingCat.ofHom σ)).appTop x - x ^ p.val = p.val * y := by
  let e := Scheme.ΓSpecIso (CommRingCat.of D)
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).2 x
  obtain ⟨y, hy⟩ := h z
  refine ⟨e.inv y, ?_⟩
  have he : (Spec.map (CommRingCat.ofHom σ)).appTop (e.inv z) = e.inv (σ z) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)) z).symm
  rw [he, ← map_pow, ← map_sub, hy, map_mul, map_natCast]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Equip the ordinary crystalline
site with the divided power Frobenius lift on its affine base. -/
@[expose] def geometricSituation (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) : FCrystalSituation.{u} where
  global := site p γ g
  affine := inferInstanceAs (IsAffine (Spec (CommRingCat.of D)))
  prime_mem := by exact specPrimeMem p γ
  sigma := globalSectionsDPMorphism (specDividedPowerMap
    (DividedPowers.DPMorphism.mk' hσ : base ⟶ base))
  sigma_mod_prime := by exact specLift p σ h

local notation "T" => geometricSituation p γ g σ

/-- The base endomorphism is the spectrum of the original divided power map. -/
theorem geometricSituation_specSigma (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) :
    (T hσ h).specSigma = specDividedPowerMap
      (DividedPowers.DPMorphism.mk' hσ : base ⟶ base) := by
  apply DividedPowerScheme.Hom.ext
  apply ext_of_isAffine
  exact (T hσ h).specSigma_appTop

/-- On underlying schemes the lift is exactly `Spec σ`. -/
theorem geometricSituation_specSigma_hom (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) :
    (T hσ h).specSigma.hom = Spec.map (CommRingCat.ofHom σ) :=
  congrArg DividedPowerScheme.Hom.hom (geometricSituation_specSigma p γ g σ hσ h)

/-- On the original base scalars the pullback is restriction along σ. -/
theorem geometricSituation_scalars (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) :
    (T hσ h).specSigma.hom.appTop.hom.comp (scalars p γ g) = (scalars p γ g).comp σ := by
  rw [geometricSituation_specSigma]
  exact congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)).symm

/-- The corresponding equation for the bundled endomorphism of global sections. -/
theorem geometricSituation_sigma_scalars (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) :
    (T hσ h).sigma.toRingHom.comp (scalars p γ g) = (scalars p γ g).comp σ := by
  have he := geometricSituation_scalars p γ g σ hσ h
  rw [(T hσ h).specSigma_appTop] at he
  exact he

/-- The change of base square for the actual closed-fibre map of the tower. -/
theorem geometricSituation_closedFiber (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y) :
    (site p γ g).toClosedFiber ≫ closedFiberMap (specDividedPowerMap
      (DividedPowers.DPMorphism.mk' hσ : base ⟶ base)) =
      (T hσ h).frobenius ≫ (site p γ g).toClosedFiber := by
  rw [← geometricSituation_specSigma p γ g σ hσ h]
  exact (T hσ h).toClosedFiber_comp_closedFiberMap_specSigma

end Base

section Lifts

variable (T : FCrystalSituation.{u})
local notation "i" => CrystallineThickening.ι T.global

/-- Absolute Frobenius on the marked open of a small thickening. -/
@[expose] def markedFrobenius (A : CrystallineThickening T.global) :
    A.obj.thickening.source ⟶ A.obj.thickening.source :=
  absoluteFrobenius _ T.global.p (isInCharacteristic_of_hom A.obj.toX _ T.isInCharacteristic)

/-- Naturality of absolute Frobenius on the marking. -/
theorem markedFrobenius_toX (A : CrystallineThickening T.global) :
    markedFrobenius T A ≫ A.obj.toX = A.obj.toX ≫ T.frobenius :=
  absoluteFrobenius_naturality A.obj.toX T.global.p _ T.isInCharacteristic

/-- A divided power lift of Frobenius on one thickening over the chosen base lift. -/
structure GeometricLift (A : CrystallineThickening T.global) where
  /-- The lift on the ambient divided power scheme. -/
  ambient : A.obj.thickening.target ⟶ A.obj.thickening.target
  closed : A.obj.thickening.immersion ≫ ambient.hom =
    markedFrobenius T A ≫ A.obj.thickening.immersion
  over : ambient ≫ A.obj.toBase = A.obj.toBase ≫ T.specSigma

namespace GeometricLift

variable {T} {A B : CrystallineThickening T.global}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The geometric Frobenius arrow in
the big site. Change of base postcomposes both structure maps, so its image is
the domain of the arrow inducing pullback on sections. -/
@[expose] def hom (L : GeometricLift T A) : T.frobeniusChangeBase.obj ((i).obj A) ⟶ (i).obj A where
  sourceHom := markedFrobenius T A
  targetHom := L.ambient
  immersion_naturality := L.closed
  base_naturality := L.over
  toX_naturality := markedFrobenius_toX T A

/-- The map on the open is absolute Frobenius. -/
theorem hom_source (L : GeometricLift T A) :
    L.hom.sourceHom = markedFrobenius T A := rfl

/-- The map on the thickening is the given divided power lift. -/
theorem hom_target (L : GeometricLift T A) : L.hom.targetHom = L.ambient := rfl

/-- Commutation with restrictions follows from commutation of the ambient lifts. -/
theorem natural (L : GeometricLift T A) (M : GeometricLift T B) (k : A ⟶ B)
    (h : L.ambient ≫ k.hom.targetHom = k.hom.targetHom ≫ M.ambient) :
    L.hom ≫ (i).map k = T.frobeniusChangeBase.map ((i).map k) ≫ M.hom := by
  refine Thickening.Hom.ext ?_ h
  exact absoluteFrobenius_naturality k.hom.sourceHom T.global.p
    (isInCharacteristic_of_hom A.obj.toX _ T.isInCharacteristic)
    (isInCharacteristic_of_hom B.obj.toX _ T.isInCharacteristic)

/-- The pullback on the big crystalline structure sheaf is the ambient pullback. -/
theorem structureMap (L : GeometricLift T A) :
    (GlobalCrystallineSituation.structureSheaf T.global).map L.hom.op =
      L.ambient.hom.appTop := rfl

end GeometricLift

/-- Any arrow in the other direction would give a section of Frobenius
on the marked open, since the marking is a monomorphism. -/
theorem markedFrobenius_section (A : CrystallineThickening T.global)
    (k : (i).obj A ⟶ T.frobeniusChangeBase.obj ((i).obj A)) :
    k.sourceHom ≫ markedFrobenius T A = 𝟙 A.obj.thickening.source := by
  have : IsOpenImmersion A.obj.toX := A.property
  apply (cancel_mono A.obj.toX).mp
  let f : A.obj.thickening.source ⟶ A.obj.thickening.source := k.sourceHom
  exact (Category.assoc f (markedFrobenius T A) A.obj.toX).trans
    ((congrArg (f ≫ ·) (markedFrobenius_toX T A)).trans
      (k.toX_naturality.trans (Category.id_comp A.obj.toX).symm))

end Lifts

section Direction

variable (T : FCrystalSituation.{u})

private theorem noPolynomialSection {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime]
    (hc : IsInCharacteristic (Spec (CommRingCat.of (Polynomial K))) p)
    (f : Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of (Polynomial K)))
    (hf : f ≫ absoluteFrobenius _ p hc = 𝟙 _) : False := by
  let e := Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))
  let x := e.inv Polynomial.X
  have he : f.appTop (x ^ p) = x := by
    have h := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hf) x
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply] at h
    exact (congrArg f.appTop (absoluteFrobenius_app_apply _ p hc ⊤ x).symm).trans h
  have hx : e.hom x = Polynomial.X := ConcreteCategory.congr_hom e.inv_hom_id _
  have hd := congrArg Polynomial.natDegree ((congrArg e.hom he).trans hx)
  rw [map_pow, map_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
  exact hp.out.not_dvd_one ⟨_, hd.symm⟩

private theorem sourceSquare :
    T.frobenius ≫ sourceToBase T.global = sourceToBase T.global ≫ T.specSigma.hom := by
  rw [sourceToBase, ← Category.assoc, ← T.toClosedFiber_comp_closedFiberMap_specSigma,
    Category.assoc, closedFiberMap_comp_closedFiberι, Category.assoc]

/-- Even the identity thickening of an affine line has a compatible divided
power lift but admits no arrow from itself to its change of base. -/
theorem affineLine_obstruction {K : Type u} [Field K]
    (j : Spec (CommRingCat.of (Polynomial K)) ⟶ T.global.X) [IsOpenImmersion j] :
    ∃ A : CrystallineThickening T.global, Nonempty (GeometricLift T A) ∧
      IsEmpty (A.obj ⟶ T.frobeniusChangeBase.obj A.obj) := by
  let A : CrystallineThickening T.global := ⟨trivialThickening T.global j,
    show IsOpenImmersion j from inferInstance⟩
  let F := absoluteFrobenius _ T.global.p
    (isInCharacteristic_of_hom j T.global.p T.isInCharacteristic)
  refine ⟨A, ⟨⟨⟨F, isDPMorphism_trivial_trivial F⟩, ?_, ?_⟩⟩, ⟨fun k => ?_⟩⟩
  · exact (Category.id_comp F).trans (Category.comp_id F).symm
  · apply DividedPowerScheme.Hom.ext
    change F ≫ j ≫ sourceToBase T.global = (j ≫ sourceToBase T.global) ≫ T.specSigma.hom
    have hn : F ≫ j = j ≫ T.frobenius := markedFrobenius_toX T A
    rw [← Category.assoc, hn, Category.assoc, sourceSquare, Category.assoc j (sourceToBase T.global)]
  · exact noPolynomialSection (K := K) T.global.p
      (isInCharacteristic_of_hom j T.global.p T.isInCharacteristic)
      k.sourceHom (markedFrobenius_section T A k)

end Direction

section Affine

open ChartThickening

private theorem specPower {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    (hc : IsInCharacteristic (Spec (CommRingCat.of R)) p)
    (φ : R →+* R) (h : ∀ x, φ x = x ^ p) :
    Spec.map (CommRingCat.ofHom φ) = absoluteFrobenius _ p hc := by
  refine ext_to_Spec ((Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm.trans ?_)
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  exact (congrArg e (h x)).trans ((map_pow e.hom x p).trans
    (absoluteFrobenius_app_apply _ p hc ⊤ (e x)).symm)

private theorem closedPower (R : DividedPowerRing.{u}) (p : ℕ)
    {E : Type u} [CommRing E] (q : R →+* E) (hq : RingHom.ker q = R.ideal)
    (φ : R ⟶ R) (h : ∀ x, q (φ.toRingHom x) = q x ^ p) (z : R ⧸ R.ideal) :
    DividedPowerRing.quotientRingHom φ z = z ^ p := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [DividedPowerRing.quotientRingHom_mk, ← map_pow, Ideal.Quotient.eq, ← hq,
    RingHom.mem_ker, map_sub, map_pow]
  exact sub_eq_zero.mpr (h x)

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance geometricAffinePrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}
  {K : Type*} [Category* K] (F : AffineFamily p γ g K) (k : K)
  {σ : D →+* D}

/-- Pullback along the geometric lift acts by σ on scalars on each thickening. -/
theorem GeometricLift.sectionScalars_map (hσ : γ.IsDPMorphism γ σ)
    (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y)
    {A : CrystallineThickening (site p γ g)}
    (L : GeometricLift (geometricSituation p γ g σ hσ h) A) (d : D) :
    (GlobalCrystallineSituation.structureSheaf (site p γ g)).map L.hom.op
        (sectionScalars p γ g (op A) d) = sectionScalars p γ g (op A) (σ d) := by
  have e := congrArg (fun a => (DividedPowerScheme.Hom.hom a).appTop) L.over
  exact (ConcreteCategory.congr_hom e (scalars p γ g d)).trans
    (congrArg A.obj.toBase.hom.appTop
      (RingHom.congr_fun (geometricSituation_scalars p γ g σ hσ h) d))

local notation "R" => F.ring.obj k
local notation "T" => geometricSituation p γ g σ

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Construct the geometric lift
from a ring endomorphism preserving divided powers, inducing the power map
under the augmentation, and acting by σ on base scalars. -/
@[expose] def affineLift (hσ : γ.IsDPMorphism γ σ) (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y)
    {E : Type u} [CommRing E] (q : R →+* E) (hq : RingHom.ker q = (R).ideal)
    (φ : R →+* R) (hdp : (R).dividedPowers.IsDPMorphism (R).dividedPowers φ)
    (hc : ∀ x, q (φ x) = q x ^ p.val) (hb : ∀ d, φ ((F.toRing k).toRingHom d) =
      (F.toRing k).toRingHom (σ d)) :
    GeometricLift (T hσ h) (F.object k) where
  ambient := specDividedPowerMap (DividedPowers.DPMorphism.mk' hdp : R ⟶ R)
  closed := by
    let t : R ⟶ R := DividedPowers.DPMorphism.mk' hdp
    refine (closedSpecMap_immersion t).trans (congrArg (· ≫ specQuotientImmersion R) ?_)
    exact specPower p.val (isInCharacteristic_of_hom (F.point k) p.val
      (T hσ h).isInCharacteristic) _ (closedPower R p.val q hq t hc)
  over := by
    rw [geometricSituation_specSigma]
    let t : R ⟶ R := DividedPowers.DPMorphism.mk' hdp
    let s : DividedPowerRing.of D (Ideal.span {(p.val : D)}) γ ⟶
        DividedPowerRing.of D (Ideal.span {(p.val : D)}) γ := DividedPowers.DPMorphism.mk' hσ
    have hs : F.toRing k ≫ t = s ≫ F.toRing k := DividedPowers.DPMorphism.ext (funext hb)
    exact (specDividedPowerMap_comp (F.toRing k) t).symm.trans
      ((congrArg specDividedPowerMap hs).trans (specDividedPowerMap_comp s (F.toRing k)))

/-- Under the chart family's identification of sections, the pullback is φ. -/
theorem affineLift_sections (hσ : γ.IsDPMorphism γ σ) (h : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y)
    {E : Type u} [CommRing E] (q : R →+* E) (hq : RingHom.ker q = (R).ideal)
    (φ : R →+* R) (hdp : (R).dividedPowers.IsDPMorphism (R).dividedPowers φ)
    (hc : ∀ x, q (φ x) = q x ^ p.val) (hb : ∀ d, φ ((F.toRing k).toRingHom d) =
      (F.toRing k).toRingHom (σ d)) (x : R) :
    (GlobalCrystallineSituation.structureSheaf (site p γ g)).map
        (affineLift F k hσ h q hq φ hdp hc hb).hom.op (F.structureIso.hom.app k x) =
      F.structureIso.hom.app k (φ x) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) x).symm

/-- Commuting ring lifts yield a commuting square of divided power spectra. -/
theorem affineLift_restriction {l : K} (t : k ⟶ l) (φ : R ⟶ R)
    (ψ : F.ring.obj l ⟶ F.ring.obj l)
    (ht : ∀ x, (F.ring.map t).toRingHom (φ.toRingHom x) =
      ψ.toRingHom ((F.ring.map t).toRingHom x)) :
    specDividedPowerMap ψ ≫ (F.arrow t).hom.targetHom =
      (F.arrow t).hom.targetHom ≫ specDividedPowerMap φ := by
  have he : φ ≫ F.ring.map t = F.ring.map t ≫ ψ := DividedPowers.DPMorphism.ext (funext ht)
  exact (specDividedPowerMap_comp (F.ring.map t) ψ).symm.trans
    ((congrArg specDividedPowerMap he.symm).trans (specDividedPowerMap_comp φ (F.ring.map t)))

end Affine

end Masullo.ADIV.PrimeComparison.CrystallineTower
