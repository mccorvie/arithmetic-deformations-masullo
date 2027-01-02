module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Localization
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Points
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge

/-!
# The sheaf-level fixed points on affine charts

Complete, Theorem II.3.8.4.1, p. 211. We evaluate `fixedPresheaf P X r` on a map from the formal
target of `Spec R` to `X` and compare with the complex of the affine formula, which is built from
a Čech–Alexander diagram of `R` with the Frobenius orbit of a generator inverted.

The base is any bounded prism with an orientation and bijective Frobenius.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti AlgebraicTopology
open ComplexShape HomologicalComplex NearbyCech
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (x : target P R ⟶ X)
  (D : RelativeCech p R)

local notation "A" => P.obj.carrier

/-- An affine formal model over `X`. -/
@[expose] def affineModel : AsSmall.{u+1} (Over X) := ULift.up (Over.mk x)

/-- The nerve of the Čech–Alexander diagram, in the variance of the site. -/
@[expose] def siteNerve : SimplexCategory ⥤ (Site P (ULift.down (affineModel x)).left)ᵒᵖ :=
  BoundedPoints.nerve P D ⋙ (opOpEquivalence (Pointed P R)).inverse

theorem siteNerve_isNerve : ChaoticNerve.IsNerve (siteNerve x D) where
  weak c := ((BoundedPoints.nerve_isNerve P D).weak c.unop.unop).map fun s => s.op.op
  glue n c v := by
    obtain ⟨g, hg, hu⟩ := (BoundedPoints.nerve_isNerve P D).glue n c.unop.unop
      fun i => (v i).unop.unop
    refine ⟨g.op.op, fun i => ?_, fun g' hg' => ?_⟩
    · exact congrArg (fun f => f.op.op) (hg i)
    · exact congrArg (fun f => f.op.op) (hu g'.unop.unop fun i =>
        congrArg (fun f => f.unop.unop) (hg' i))

section Orbit

variable {D} {e : P.obj.carrier} (E : RelativeLaurent D e)

/-- The Frobenius orbit of a generator, in the universe of the coefficients. -/
@[expose] def orbit (e : P.obj.carrier) : Submonoid (ULift.{u+1} P.obj.carrier) :=
  (Submonoid.closure (Set.range fun n : ℕ => (DeltaRing.frobenius p.val P.obj.carrier)^[n] e)).comap
    (ULift.ringEquiv (R := P.obj.carrier))

/-- The lifted base acting on a Čech–Alexander ring. -/
@[expose] def baseMap (a : SimplexCategory) : ULift.{u+1} P.obj.carrier →+* D.rings.obj a :=
  (algebraMap P.obj.carrier (D.rings.obj a)).comp (ULift.ringEquiv (R := P.obj.carrier)).toRingHom

theorem isFraction (a : SimplexCategory) : IsFraction (orbit e) (baseMap (D := D) a) (E.loc a) := by
  let F₀ := Submonoid.closure (Set.range fun n : ℕ => (DeltaRing.frobenius p.val P.obj.carrier)^[n] e)
  have hc : Submonoid.closure (Set.range fun n : ℕ => algebraMap P.obj.carrier (D.rings.obj a)
      ((DeltaRing.frobenius p.val P.obj.carrier)^[n] e)) =
      F₀.map (algebraMap P.obj.carrier (D.rings.obj a)) := by
    rw [MonoidHom.map_mclosure, ← Set.range_comp]
    rfl
  let W := F₀.map (algebraMap P.obj.carrier (D.rings.obj a))
  let _ := (E.loc a).toAlgebra
  have hl : IsLocalization W (E.rings.obj a) := by
    have h := E.localizes a
    rw [hc] at h
    exact h
  refine ⟨fun y => ?_, fun z hz => ?_, fun s => ?_⟩
  · obtain ⟨⟨z, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj W y
    exact ⟨z, ⟨ULift.up s, hs⟩, (mul_comm _ _).trans h⟩
  · obtain ⟨⟨_, s, hs, rfl⟩, h⟩ := IsLocalization.exists_of_eq (M := W) (S := E.rings.obj a) (x := z) (y := 0)
      (hz.trans (map_zero (E.loc a)).symm)
    exact ⟨⟨ULift.up s, hs⟩, h.trans (mul_zero _)⟩
  · exact IsLocalization.map_units (E.rings.obj a) (⟨_, s.val.down, s.2, rfl⟩ : W)

theorem orbit_le (o : P.obj.prism.Orientation) : orbit o.gen ≤ denominators P := by
  have h : Submonoid.closure (Set.range fun n : ℕ =>
      (DeltaRing.frobenius p.val P.obj.carrier)^[n] o.gen) ≤ finiteDenoms P.obj.prism := by
    rw [Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact gen_mem_finiteDenoms P.obj.prism o
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      exact frob_mem_finiteDenoms P.obj.prism ih
  exact fun s hs => h hs

theorem frob_orbit (s : ULift.{u+1} P.obj.carrier) (hs : s ∈ orbit e) :
    liftedFrobenius P s ∈ orbit e := by
  have h : Submonoid.closure (Set.range fun n : ℕ =>
      (DeltaRing.frobenius p.val P.obj.carrier)^[n] e) ≤
      (Submonoid.closure (Set.range fun n : ℕ =>
        (DeltaRing.frobenius p.val P.obj.carrier)^[n] e)).comap
          (DeltaRing.frobenius p.val P.obj.carrier) := by
    rw [Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    exact Submonoid.subset_closure ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  exact h hs

/-- Every finite denominator is invertible in the Laurent rings modulo `m`, if `p` is nilpotent
modulo `m`. -/
theorem denominator_inverse {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)
    (a : SimplexCategory) (r : ℕ) (s : ULift.{u+1} P.obj.carrier) (hs : s ∈ denominators P) :
    ∃ t c : E.rings.obj a, E.loc a (baseMap a s) * t = 1 + ((p.val ^ r : ℕ) : E.rings.obj a) * c := by
  let I : Ideal (E.rings.obj a) := Ideal.span {((p.val ^ r : ℕ) : E.rings.obj a)}
  let q := Ideal.Quotient.mk I
  have hp : IsNilpotent ((p.val : ℕ) : E.rings.obj a ⧸ I) := by
    refine ⟨r, ?_⟩
    have h : q ((p.val ^ r : ℕ) : E.rings.obj a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rwa [map_natCast, Nat.cast_pow] at h
  have hg : IsUnit ((q.comp ((E.loc a).comp (algebraMap A (D.rings.obj a)))) o.gen) :=
    ((isFraction E a).isUnit ⟨ULift.up o.gen, Submonoid.subset_closure ⟨0, rfl⟩⟩).map q
  have hu : IsUnit (q (E.loc a (baseMap a s))) :=
    hs (E.rings.obj a ⧸ I) (q.comp ((E.loc a).comp (algebraMap A (D.rings.obj a)))) hp o hg
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  have h : q (E.loc a (baseMap a s) * t - 1) = 0 := by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact ht
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨t, c, by rw [mul_comm _ c, hc]; ring⟩

end Orbit

section Diagram

/-- The tests of the Čech–Alexander diagram, as tests of `X`. -/
@[expose] def nerveTests : SimplexCategory ⥤ (Site P X)ᵒᵖ :=
  siteNerve x D ⋙ modelTests P X (affineModel x)

/-- The underlying group of a Čech–Alexander ring in the structure presheaf. -/
@[expose] def structureEquiv (a : SimplexCategory) :
    D.rings.obj a ≃+ (deltaPre P X).obj ((nerveTests x D).obj a) :=
  (AddEquiv.ulift : ULift.{u+1} (D.rings.obj a) ≃+ D.rings.obj a).symm

theorem structureEquiv_smul (a : SimplexCategory) (s : ULift.{u+1} P.obj.carrier) (y : D.rings.obj a) :
    structureEquiv x D a (baseMap a s * y) = s • structureEquiv x D a y := by
  rfl

/-- The localized structure presheaf on the nerve. -/
@[expose] def preDiagram : SimplexCategory ⥤ AddCommGrpCat.{u+1} :=
  (nerveTests x D ⋙ deltaPre P X) ⋙ additiveLocalization (denominators P)

/-- Frobenius on the localized structure presheaf. -/
@[expose] def preDiagramFrob : preDiagram x D ⟶ preDiagram x D :=
  Functor.whiskerRight (Functor.whiskerLeft (nerveTests x D) (deltaPreFrob P X))
      (additiveLocalization (denominators P)) ≫
    Functor.whiskerLeft (nerveTests x D ⋙ deltaPre P X) (laurentUntwist P)

/-- The localized structure sheaf on the nerve. -/
@[expose] def sheafDiagram : SimplexCategory ⥤ AddCommGrpCat.{u+1} :=
  (nerveTests x D ⋙ (deltaO P X).obj) ⋙ additiveLocalization (denominators P)

/-- Frobenius on the localized structure sheaf. -/
@[expose] def sheafDiagramFrob : sheafDiagram x D ⟶ sheafDiagram x D :=
  Functor.whiskerRight (Functor.whiskerLeft (nerveTests x D) (deltaOFrob P X).hom)
      (additiveLocalization (denominators P)) ≫
    Functor.whiskerLeft (nerveTests x D ⋙ (deltaO P X).obj) (laurentUntwist P)

/-- The unit of sheafification on the nerve. -/
@[expose] def diagramUnit : preDiagram x D ⟶ sheafDiagram x D :=
  Functor.whiskerRight (Functor.whiskerLeft (nerveTests x D)
    (toSheafify (flatTopology P X) (deltaPre P X))) (additiveLocalization (denominators P))

theorem diagramUnit_isIso : IsIso (diagramUnit x D) := by
  have := isIso_toSheafify (flatTopology P X) (bs_3_12_sheaf_and_acyclic P X).1
  have h (a) : IsIso ((diagramUnit x D).app a) := by
    have h₁ : IsIso ((toSheafify (flatTopology P X) (deltaPre P X)).app ((nerveTests x D).obj a)) :=
      inferInstance
    exact (additiveLocalization (denominators P)).map_isIso _
  exact NatIso.isIso_of_isIso_app _

theorem diagramUnit_frob :
    preDiagramFrob x D ≫ diagramUnit x D = diagramUnit x D ≫ sheafDiagramFrob x D := by
  refine NatTrans.ext (funext fun a => ?_)
  let L := additiveLocalization (denominators P)
  let c := (nerveTests x D).obj a
  let u := (toSheafify (flatTopology P X) (deltaPre P X)).app c
  have h := congrArg (fun z => z.app c) (toSheafify_sheafifyLift (flatTopology P X)
    (deltaPreFrob P X ≫ Functor.whiskerRight (toSheafify (flatTopology P X) (deltaPre P X))
      (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)))
    ((sheafCompose (flatTopology P X)
      (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P))).obj (deltaO P X)).property)
  have n := (laurentUntwist P).naturality u
  change (L.map ((deltaPreFrob P X).app c) ≫ (laurentUntwist P).app _) ≫ L.map u =
    L.map u ≫ L.map ((deltaOFrob P X).hom.app c) ≫ (laurentUntwist P).app _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.symm).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (L.map_comp _ _).symm.trans ((congrArg L.map h.symm).trans (L.map_comp _ _))

variable {D} {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)

/-- The additive groups of the Laurent rings, in the universe of the site. -/
@[expose] def laurentGroups : SimplexCategory ⥤ AddCommGrpCat.{u+1} :=
  (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) ⋙
    AddCommGrpCat.uliftFunctor.{u+1, u}

/-- Frobenius on the Laurent groups. -/
@[expose] def laurentGroupsFrob : laurentGroups E ⟶ laurentGroups E :=
  Functor.whiskerRight (Functor.whiskerRight E.frob
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}))
      AddCommGrpCat.uliftFunctor.{u+1, u}

/-- The comparison of fractions in one degree. -/
def laurentFraction (a : SimplexCategory) :
    E.rings.obj a →+ LocalizedModule (denominators P) ((deltaPre P X).obj ((nerveTests x D).obj a)) :=
  fraction (orbit_le o) (structureEquiv x D a) (isFraction E a) (structureEquiv_smul x D a)

theorem laurentFraction_eq (a : SimplexCategory) {y : E.rings.obj a} {z : D.rings.obj a}
    (s : orbit o.gen) (h : E.loc a (baseMap a s) * y = E.loc a z) :
    laurentFraction x E a y = LocalizedModule.mk (structureEquiv x D a z)
      (⟨s, orbit_le o s.2⟩ : denominators P) :=
  fraction_eq (orbit_le o) (structureEquiv x D a) (isFraction E a) (structureEquiv_smul x D a) s h

/-- The comparison of localizations is exact modulo every power of the prime. -/
theorem laurentFraction_exact (a : SimplexCategory) (r : ℕ) :
    (∀ y, ∃ b z, y = laurentFraction x E a b + (p.val ^ r) • z) ∧
    (∀ b y, laurentFraction x E a b + (p.val ^ r) • y = 0 →
      ∃ s, (p.val ^ r) • s = -b ∧ laurentFraction x E a s = y) ∧
    (∀ b : E.rings.obj a, (p.val ^ r) • b = 0 → laurentFraction x E a b = 0 → b = 0) :=
  fraction_exact (orbit_le o) (structureEquiv x D a) (isFraction E a)
    (structureEquiv_smul x D a) (p.val ^ r) fun s hs => denominator_inverse E a r s hs

theorem laurentFraction_natural {a b : SimplexCategory} (θ : a ⟶ b) (y : E.rings.obj a) :
    laurentFraction x E b ((E.rings.map θ).hom y) = (preDiagram x D).map θ (laurentFraction x E a y) := by
  obtain ⟨z, s, h⟩ := (isFraction E a).surj y
  have hb : (D.rings.map θ).hom (baseMap a s) = baseMap b s := (D.rings.map θ).hom.commutes _
  have h' : E.loc b (baseMap b s) * (E.rings.map θ).hom y = E.loc b ((D.rings.map θ).hom z) := by
    rw [← hb, ← E.natural, ← E.natural, ← map_mul, h]
  rw [laurentFraction_eq x E a s h, laurentFraction_eq x E b s h']
  exact (additiveLocalization_mk (denominators P) ((deltaPre P X).map ((nerveTests x D).map θ))
    (structureEquiv x D a z) _).symm

theorem laurentFraction_frob (a : SimplexCategory) (y : E.rings.obj a) :
    laurentFraction x E a ((E.frob.app a).hom y) =
      (preDiagramFrob x D).app a (laurentFraction x E a y) := by
  obtain ⟨z, s, h⟩ := (isFraction E a).surj y
  let φ := @DeltaRing.frobenius p.val _ _ _ (D.point a).delta
  have hb : φ (baseMap a s) = baseMap a (liftedFrobenius P s) :=
    ((testOf P (D.point a)).hom.hom.map_frobenius s.val.down).symm
  have h' : E.loc a (baseMap a (liftedFrobenius P s)) * (E.frob.app a).hom y = E.loc a (φ z) := by
    rw [← hb, ← E.frob_loc, ← E.frob_loc, ← map_mul, h]
  rw [laurentFraction_eq x E a s h, laurentFraction_eq x E a ⟨_, frob_orbit _ s.2⟩ h']
  have h₁ := additiveLocalization_mk (denominators P) ((deltaPreFrob P X).app ((nerveTests x D).obj a))
    (structureEquiv x D a z) ⟨s, orbit_le o s.2⟩
  exact (congrArg ((laurentUntwist P).app _) h₁).symm

end Diagram

end Masullo.Foundations.PrismaticSite.NearbyLaurent
