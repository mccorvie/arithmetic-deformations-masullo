module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDense
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Unit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Affine
import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge

/-!
# Evaluation at a marked prism

Complete II.3.8.4.1, p. 211. A single test yields a map from the
orbit localization into the actual Laurent structure sheaf. We use the
same fraction comparison as for the affine Čech–Alexander diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

namespace Marked

open Masullo.ADIV.Interpolation.NearbyCycles Descent Descent.Choices
open NearbyLaurent NearbyCech NearbyRoof

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {B : CommAlgCat.{u} P.obj.carrier} (x : target P R ⟶ X)
  (Z : RelativeMark p R B) (o : P.obj.prism.Orientation)

local notation "L" => Localization (Completed.orbit p o.gen B)
local notation "λ₀" => Realization.loc (canonical Z o.gen)
local notation "φ₀" => Realization.frob (canonical Z o.gen)

/-- The constant diagram on the marked test, in the variance of the site. -/
@[expose] def nerve : SimplexCategory ⥤ (Site P (ULift.down (affineModel x)).left)ᵒᵖ :=
  (Functor.const _).obj (op (op (markedPoint P Z)))

include o in
/-- For a perfect residue presentation, this constant diagram is a nerve. -/
theorem isNerve (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) :
    ChaoticNerve.IsNerve (nerve x Z) := by
  obtain ⟨i⟩ := markedPoint_initial Z o hp hz hm
  exact {
    weak := fun c => ⟨(i.to c.unop.unop).op.op⟩
    glue := fun n c v => ⟨(i.to c.unop.unop).op.op,
      fun j => congrArg (fun f => f.op.op) (i.hom_ext
        ((nerve x Z).map (ChaoticNerve.vertex n j) ≫ (i.to c.unop.unop).op.op).unop.unop (v j).unop.unop),
      fun g _ => congrArg (fun f => f.op.op) (i.hom_ext g.unop.unop (i.to c.unop.unop))⟩ }

/-- The same marked prism considered over the given target. -/
@[expose] def test : (Site P X)ᵒᵖ :=
  (modelTests P X (affineModel x)).obj (op (op (markedPoint P Z)))

variable (B) in
/-- The lifted base acting on the prism. -/
@[expose] def base : ULift.{u+1} A →+* B :=
  (algebraMap A B).comp (ULift.ringEquiv (R := A)).toRingHom

theorem isFraction : IsFraction (orbit o.gen) (base B) (λ₀) := by
  let F₀ := Submonoid.closure (Set.range fun n : ℕ => (DeltaRing.frobenius p.val P.obj.carrier)^[n] o.gen)
  have hc : Submonoid.closure (Set.range fun n : ℕ => algebraMap P.obj.carrier (B)
      ((DeltaRing.frobenius p.val P.obj.carrier)^[n] o.gen)) =
      F₀.map (algebraMap P.obj.carrier (B)) := by
    rw [MonoidHom.map_mclosure, ← Set.range_comp]
    rfl
  let W := F₀.map (algebraMap P.obj.carrier (B))
  have hl : IsLocalization W (L) := by
    rw [show W = Completed.orbit p o.gen B from hc.symm]
    infer_instance
  refine ⟨fun y => ?_, fun z hz => ?_, fun s => ?_⟩
  · obtain ⟨⟨z, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj W y
    exact ⟨z, ⟨ULift.up s, hs⟩, (mul_comm _ _).trans h⟩
  · obtain ⟨⟨_, s, hs, rfl⟩, h⟩ := IsLocalization.exists_of_eq (M := W) (S := L) (x := z) (y := 0)
      (hz.trans (map_zero (λ₀)).symm)
    exact ⟨⟨ULift.up s, hs⟩, h.trans (mul_zero _)⟩
  · exact IsLocalization.map_units (L) (⟨_, s.val.down, s.2, rfl⟩ : W)

private theorem denominator_inverse (r : ℕ) (s : ULift.{u+1} P.obj.carrier) (hs : s ∈ denominators P) :
    ∃ t c : L, λ₀ (base B s) * t = 1 + ((p.val ^ r : ℕ) : L) * c := by
  let I : Ideal (L) := Ideal.span {((p.val ^ r : ℕ) : L)}
  let q := Ideal.Quotient.mk I
  have hp : IsNilpotent ((p.val : ℕ) : L ⧸ I) := by
    refine ⟨r, ?_⟩
    have h : q ((p.val ^ r : ℕ) : L) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rwa [map_natCast, Nat.cast_pow] at h
  have hg : IsUnit ((q.comp ((λ₀).comp (algebraMap A (B)))) o.gen) :=
    ((isFraction Z o).isUnit ⟨ULift.up o.gen, Submonoid.subset_closure ⟨0, rfl⟩⟩).map q
  have hu : IsUnit (q (λ₀ (base B s))) :=
    hs (L ⧸ I) (q.comp ((λ₀).comp (algebraMap A (B)))) hp o hg
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  have h : q (λ₀ (base B s) * t - 1) = 0 := by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact ht
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨t, c, by rw [mul_comm _ c, hc]; ring⟩

/-- The underlying group of the prism in the structure presheaf. -/
@[expose] def structureEquiv :
    B ≃+ (deltaPre P X).obj (test x Z) :=
  (AddEquiv.ulift : ULift.{u+1} (B) ≃+ B).symm

theorem structureEquiv_smul (s : ULift.{u+1} P.obj.carrier) (y : B) :
    structureEquiv x Z (base B s * y) = s • structureEquiv x Z y := by
  rfl

/-- The lifted orbit localization. -/
@[expose] def group (B : CommAlgCat.{u} P.obj.carrier) : AddCommGrpCat.{u+1} :=
  AddCommGrpCat.of (ULift.{u+1} (Localization (Completed.orbit p o.gen B)))

/-- The semilinear operator on the orbit localization. -/
@[expose] def frob : group o B ⟶ group o B :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((φ₀).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

local notation "F" => additiveLocalization (denominators P)
local notation "D" => Functor.obj (deltaPre P X) (test x Z)

/-- The induced operator on the localization of the structure presheaf. -/
@[expose] def preFrob : (F).obj D ⟶ (F).obj D :=
  (F).map ((deltaPreFrob P X).app (test x Z)) ≫ (laurentUntwist P).app _

/-- The comparison of the two localizations. -/
@[expose] def toPre :
    L →+ LocalizedModule (denominators P) ((deltaPre P X).obj (test x Z)) :=
  fraction (orbit_le o) (structureEquiv x Z) (isFraction Z o) (structureEquiv_smul x Z)

theorem toPre_eq {y : L} {z : B}
    (s : orbit o.gen) (h : λ₀ (base B s) * y = λ₀ z) :
    toPre x Z o y = LocalizedModule.mk (structureEquiv x Z z)
      (⟨s, orbit_le o s.2⟩ : denominators P) :=
  fraction_eq (orbit_le o) (structureEquiv x Z) (isFraction Z o) (structureEquiv_smul x Z) s h

/-- The comparison of localizations is exact modulo every power of the prime. -/
theorem toPre_exact (r : ℕ) :
    (∀ y, ∃ b z, y = toPre x Z o b + (p.val ^ r) • z) ∧
    (∀ b y, toPre x Z o b + (p.val ^ r) • y = 0 →
      ∃ s, (p.val ^ r) • s = -b ∧ toPre x Z o s = y) ∧
    (∀ b : L, (p.val ^ r) • b = 0 → toPre x Z o b = 0 → b = 0) :=
  fraction_exact (orbit_le o) (structureEquiv x Z) (isFraction Z o)
    (structureEquiv_smul x Z) (p.val ^ r) fun s hs => denominator_inverse Z o r s hs

theorem toPre_frob (y : L) :
    toPre x Z o (φ₀ y) =
      preFrob x Z (toPre x Z o y) := by
  obtain ⟨z, s, h⟩ := (isFraction Z o).surj y
  let φ := @DeltaRing.frobenius p.val _ _ _ Z.delta
  have hb : φ (base B s) = base B (liftedFrobenius P s) :=
    ((testOf P Z).hom.hom.map_frobenius s.val.down).symm
  have h' : λ₀ (base B (liftedFrobenius P s)) * φ₀ y = λ₀ (φ z) := by
    rw [← hb, ← (canonical Z o.gen).comm, ← (canonical Z o.gen).comm, ← map_mul, h]
  rw [toPre_eq x Z o s h, toPre_eq x Z o ⟨_, frob_orbit _ s.2⟩ h']
  have h₁ := additiveLocalization_mk (denominators P) ((deltaPreFrob P X).app (test x Z))
    (structureEquiv x Z z) ⟨s, orbit_le o s.2⟩
  exact (congrArg ((laurentUntwist P).app _) h₁).symm


/-- The structure sheaf map on the localized value. -/
@[expose] def sheafUnit : (F).obj D ⟶ (F).obj ((deltaO P X).obj.obj (test x Z)) :=
  (F).map ((toSheafify (flatTopology P X) (deltaPre P X)).app (test x Z))

theorem sheafUnit_isIso : IsIso (sheafUnit x Z) := by
  have := isIso_toSheafify (flatTopology P X) (bs_3_12_sheaf_and_acyclic P X).1
  exact (F).map_isIso ((toSheafify (flatTopology P X) (deltaPre P X)).app (test x Z))

/-- Frobenius on the localized value of the structure sheaf. -/
@[expose] def sheafFrob : (F).obj ((deltaO P X).obj.obj (test x Z)) ⟶ (F).obj ((deltaO P X).obj.obj (test x Z)) :=
  (F).map ((deltaOFrob P X).hom.app (test x Z)) ≫ (laurentUntwist P).app _

theorem sheafUnit_frob :
    preFrob x Z ≫ sheafUnit x Z = sheafUnit x Z ≫ sheafFrob x Z := by
  let F₀ := additiveLocalization (denominators P)
  let c := test x Z
  let u := (toSheafify (flatTopology P X) (deltaPre P X)).app c
  have h := congrArg (fun z => z.app c) (toSheafify_sheafifyLift (flatTopology P X)
    (deltaPreFrob P X ≫ Functor.whiskerRight (toSheafify (flatTopology P X) (deltaPre P X))
      (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)))
    ((sheafCompose (flatTopology P X)
      (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P))).obj (deltaO P X)).property)
  have n := (laurentUntwist P).naturality u
  change (F₀.map ((deltaPreFrob P X).app c) ≫ (laurentUntwist P).app _) ≫ F₀.map u =
    F₀.map u ≫ F₀.map ((deltaOFrob P X).hom.app c) ≫ (laurentUntwist P).app _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.symm).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (F₀.map_comp _ _).symm.trans ((congrArg F₀.map h.symm).trans (F₀.map_comp _ _))

/-- The comparison of orbit fractions with the actual sheaf value. -/
@[expose] def toSheaf : group o B ⟶ (F).obj ((deltaO P X).obj.obj (test x Z)) :=
  AddCommGrpCat.ofHom (Y := (F).obj D)
    ((toPre x Z o).comp (AddEquiv.ulift : ULift.{u+1} L ≃+ _).toAddMonoidHom) ≫ sheafUnit x Z

theorem toSheaf_frob : frob Z o ≫ toSheaf x Z o = toSheaf x Z o ≫ sheafFrob x Z := by
  refine AddCommGrpCat.ext fun y => ?_
  exact (congrArg (sheafUnit x Z) (toPre_frob x Z o y.down)).trans
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (sheafUnit_frob x Z)) (toPre x Z o y.down))

private theorem exactMod_iso {G H H' : AddCommGrpCat.{u}} (m : ℕ) (g : G ⟶ H) (e : H ⟶ H') [IsIso e]
    (h : exactMod m g) : exactMod m (g ≫ e) := by
  have hi (z : H') : e (inv e z) = z := by
    rw [← AddCommGrpCat.comp_apply, IsIso.inv_hom_id]
    rfl
  have hj (z : H) : inv e (e z) = z := by
    rw [← AddCommGrpCat.comp_apply, IsIso.hom_inv_id]
    rfl
  refine ⟨fun y => ?_, fun b z hz => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 (inv e y)
    refine ⟨b, e z, ?_⟩
    rw [← hi y, hz, map_add, map_nsmul]
    rfl
  · obtain ⟨s, hs, hs'⟩ := h.2.1 b (inv e z) (by
      have h' := congrArg (inv e) hz
      rw [map_add, map_nsmul, map_zero] at h'
      refine Eq.trans ?_ h'
      exact congrArg (· + _) (hj (g b)).symm)
    exact ⟨s, hs, (congrArg e hs').trans (hi z)⟩
  · refine h.2.2 b hb ?_
    have h' := congrArg (inv e) h0
    rw [map_zero] at h'
    exact (hj (g b)).symm.trans h'

theorem toSheaf_exact (r : ℕ) :
    exactMod (p.val ^ r) (toSheaf x Z o) := by
  have hu := sheafUnit_isIso x Z
  have h := toPre_exact x Z o r
  unfold toSheaf
  refine exactMod_iso _ _ _ ⟨fun y => ?_, fun b z hz => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 y
    exact ⟨ULift.up b, z, hz⟩
  · obtain ⟨s, hs, hs'⟩ := h.2.1 b.down z hz
    exact ⟨ULift.up s, congrArg ULift.up hs, hs'⟩
  · exact congrArg ULift.up (h.2.2 b.down (congrArg ULift.down hb) h0)

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
