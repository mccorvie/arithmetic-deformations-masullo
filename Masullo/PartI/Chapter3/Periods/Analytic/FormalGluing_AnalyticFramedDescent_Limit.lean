module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent_Galois
import StacksFrontier.RingTheory.Henselian.Pair.Limits
import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Continuity

/-!
# Étale cohomology of the completed Kummer tower of a very small frame

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. Let `B∞⁺` be the `p`-adic completion of the union of the integral
Kummer tower of a very small frame.

* `awayColimit`: inverting `p` commutes with colimits of sequences of rings.
* `etaleColimit_of_approx`: let `Aₙ` be a sequence of rings which are henselian along `p`, and let `B` be henselian
  along `p`. Suppose that the union of the images of the `Aₙ` is dense in `B` and that divisibility by powers of `p` can
  be tested in `B`. Then the étale cohomology of `B[1/p]` with coefficients `ℤ/r` is the colimit of that of `Aₙ[1/p]`.
* `frameEtaleColimit`: the étale cohomology of `B∞⁺[1/p]` is the colimit of that of the levels `Kₙ`.

The maps of the sequence are not assumed to be injective.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport Support
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.EtaleKummerTower
open Masullo.Foundations.PrismaticSite.EnlargedKummer
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open KummerCircle
open scoped KummerTorus NormedField Valued
open KummerTorus (stage transition)
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit
  Cyclo.adic

section General
variable (p : ℕ) {A : ℕ ⥤ CommRingCat.{0}}

/-- The map from a member of a sequence of rings to the vertex of a cocone. -/
@[expose] def memberMap (s : Cocone A) (n : ℕ) : A.obj n ⟶ s.pt := s.ι.app n

/-- Two maps out of a localization agree if they agree on the ring. -/
private theorem away_ext {S T : CommRingCat.{0}} {f g : (away p).obj S ⟶ T}
    (h : (toAway p).app S ≫ f = (toAway p).app S ≫ g) : f = g :=
  have := ArcSupport.epi p S
  (cancel_epi ((toAway p).app S)).mp h

/-- A map to a ring in which `p` is invertible extends to the localization. -/
private theorem away_exists {S T : CommRingCat.{0}} (f : S ⟶ T) (h : IsUnit (p : T)) :
    ∃ g : (away p).obj S ⟶ T, (toAway p).app S ≫ g = f := by
  have h' : IsUnit (f.hom (p : S)) := by rwa [map_natCast]
  refine ⟨CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away (p : S)) (p : S) h'),
    CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)⟩
  exact IsLocalization.Away.lift_eq (S := Localization.Away (p : S)) (p : S) h' x

private theorem away_unit {S T : CommRingCat.{0}} (f : (away p).obj S ⟶ T) : IsUnit (p : T) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : S)) (p : S)).map
    (show Localization.Away (p : S) →+* T from f.hom)
  rwa [map_natCast, map_natCast] at h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Inverting `p` commutes with the colimit of a sequence of rings. -/
def awayColimit {c : Cocone A} (hc : IsColimit c) : IsColimit ((away p).mapCocone c) := by
  have key (s : Cocone (A ⋙ away p)) : ∃ g : (away p).obj c.pt ⟶ s.pt,
      (toAway p).app c.pt ≫ g = hc.desc ((Cocone.precompose (Functor.whiskerLeft A (toAway p))).obj s) :=
    away_exists p _ (away_unit p (s.ι.app 0))
  refine ⟨fun s ↦ (key s).choose, fun s n ↦ away_ext p ?_, fun s m hm ↦ away_ext p ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((toAway p).naturality (c.ι.app n)).symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (c.ι.app n ≫ ·) (key s).choose_spec).trans ?_)
    exact hc.fac _ n
  · refine Eq.trans (hc.hom_ext fun n ↦ ?_) (key s).choose_spec.symm
    refine Eq.trans ?_ (hc.fac ((Cocone.precompose (Functor.whiskerLeft A (toAway p))).obj s) n).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) ((toAway p).naturality (c.ι.app n))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg ((toAway p).app (A.obj n) ≫ ·) (hm n))

private theorem map_span {S T : CommRingCat.{0}} (f : S ⟶ T) :
    (Ideal.span {(p : S)}).map f.hom = Ideal.span {(p : T)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The colimit of a sequence of rings which are henselian along `p` is henselian along `p`. -/
theorem colimit_henselian {c : Cocone A} (hc : IsColimit c)
    (h : ∀ n, HenselianPair (A.obj n) (Ideal.span {(p : A.obj n)})) :
    HenselianPair c.pt (Ideal.span {(p : c.pt)}) := by
  have h' := henselianPair_colimit.{0, 0} A (fun n ↦ Ideal.span {(p : A.obj n)})
    (fun m n f ↦ (map_span p (A.map f)).le) c hc h
  have e : (⨆ n, (Ideal.span {(p : A.obj n)}).map (memberMap c n).hom) = Ideal.span {(p : c.pt)} :=
    (iSup_congr fun n ↦ map_span p (memberMap c n)).trans iSup_const
  have h'' : HenselianPair c.pt (⨆ n, (Ideal.span {(p : A.obj n)}).map (memberMap c n).hom) := h'
  exact e ▸ h''

/-- Every element of the colimit of a sequence of rings comes from a member of the sequence. -/
private theorem exists_member {c : Cocone A} (hc : IsColimit c) (x : c.pt) :
    ∃ (n : ℕ) (y : A.obj n), memberMap c n y = x :=
  have : PreservesColimitsOfShape ℕ (forget CommRingCat.{0}) :=
    ⟨fun {G} ↦ preservesColimit_of_preserves_colimit_cocone
      (CommRingCat.FilteredColimits.colimitCoconeIsColimit.{0, 0} G)
      (Types.TypeMax.colimitCoconeIsColimit (G ⋙ forget CommRingCat))⟩
  Concrete.isColimit_exists_rep _ hc x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The map from the colimit of a sequence of rings to a ring in
which the sequence is dense, and in which divisibility by powers of `p` can be tested, is an isomorphism modulo all
powers of `p`. -/
theorem colimit_iso_mod {c : Cocone A} (hc : IsColimit c) (s : Cocone A)
    (hd : ∀ (n k : ℕ) (x : A.obj n), (p : s.pt) ^ k ∣ memberMap s n x → (p : A.obj n) ^ k ∣ x)
    (ha : ∀ (k : ℕ) (y : s.pt), ∃ (n : ℕ) (x : A.obj n), (p : s.pt) ^ k ∣ y - memberMap s n x) :
    IsoModPowers p (hc.desc s) := by
  have e (n : ℕ) (x : A.obj n) : (hc.desc s).hom (memberMap c n x) = memberMap s n x :=
    ConcreteCategory.congr_hom (hc.fac s n) x
  refine ⟨fun k x h ↦ ?_, fun k y ↦ ?_⟩
  · obtain ⟨n, x, rfl⟩ := exists_member hc x
    rw [e] at h
    have h' := map_dvd (memberMap c n).hom (hd n k x h)
    rwa [map_pow, map_natCast] at h'
  · obtain ⟨n, x, h⟩ := ha k y
    exact ⟨memberMap c n x, (e n x).symm ▸ h⟩

/-- Extending a colimit by an isomorphism. -/
private def extendColimit {J C : Type*} [Category* J] [Category* C] {F : J ⥤ C} {c c' : Cocone F}
    (hc : IsColimit c) (f : c.pt ⟶ c'.pt) (h : ∀ j, c.ι.app j ≫ f = c'.ι.app j) [IsIso f] : IsColimit c' :=
  hc.ofIsoColimit (Cocone.ext (asIso f) h)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **Étale continuity for a dense sequence.** Let `Aₙ` be a
sequence of rings which are henselian along `p`, with compatible maps to a ring `B` which is henselian along `p`.
Suppose that the images of the `Aₙ` are dense in `B` and that divisibility by powers of `p` can be tested in `B`. Then the
étale cohomology of `B[1/p]` with coefficients `ℤ/r` is the colimit of the étale cohomology of the rings `Aₙ[1/p]`. -/
theorem etaleColimit_of_approx (s : Cocone A) (h : ∀ n, HenselianPair (A.obj n) (Ideal.span {(p : A.obj n)}))
    (hs : HenselianPair s.pt (Ideal.span {(p : s.pt)}))
    (hd : ∀ (n k : ℕ) (x : A.obj n), (p : s.pt) ^ k ∣ memberMap s n x → (p : A.obj n) ^ k ∣ x)
    (ha : ∀ (k : ℕ) (y : s.pt), ∃ (n : ℕ) (x : A.obj n), (p : s.pt) ^ k ∣ y - memberMap s n x)
    (r : ℕ) [NeZero r] (n : ℕ) :
    Nonempty (IsColimit ((affineEtale r n).mapCocone ((away p).mapCocone s))) := by
  let hc := colimit.isColimit A
  let f := hc.desc s
  have hq : QuasiIso ((etale.{0} r).map ((away p).map f)) :=
    generic_quasiIso p r f (good_of_henselian p _ (colimit_henselian p hc h)) (good_of_henselian p _ hs)
      (colimit_iso_mod p hc s hd ha)
  have hi : IsIso (homologyMap ((etale.{0} r).map ((away p).map f)) (n + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  have hi' : IsIso ((affineEtale r n).map ((away p).map f)) := (NatIso.isIso_map_iff (bigSmallIso r n) _).mp
    (inferInstanceAs (IsIso (AddCommGrpCat.uliftFunctor.{2, 1}.map (homologyMap _ _))))
  obtain ⟨h₁⟩ := etale_continuity ((away p).mapCocone (colimit.cocone A)) (awayColimit p hc) r (n + 1)
  have h₂ := IsColimit.mapCoconeEquiv (bigSmallIso r n)
    (isColimitOfPreserves AddCommGrpCat.uliftFunctor.{2, 1} h₁)
  refine ⟨extendColimit h₂ ((affineEtale r n).map ((away p).map f)) fun j ↦ ?_⟩
  refine ((affineEtale r n).map_comp _ _).symm.trans (congrArg (affineEtale r n).map ?_)
  exact ((away p).map_comp _ _).symm.trans (congrArg (away p).map (hc.fac s j))

/-- A colimit can be transported along an isomorphism of diagrams. -/
private def transportColimit {J C E : Type*} [Category* J] [Category* C] [Category* E] {F G : J ⥤ C} (e : F ≅ G)
    (H : C ⥤ E) (c : Cocone F) (h : IsColimit (H.mapCocone c)) :
    IsColimit (H.mapCocone ((Cocone.precompose e.inv).obj c)) :=
  ((IsColimit.precomposeInvEquiv (Functor.isoWhiskerRight e H) (H.mapCocone c)).symm h).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (H.map_comp _ _).symm)

end General

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "X" n:max => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, n)
local notation "B∞" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)

/-- Paper: BS Theorem 17.2, p. 118. The integral levels of the Kummer tower of a very small frame. -/
@[expose] def integralRings : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (S n)
  map f := CommRingCat.ofHom (advance c b U (leOfHom f))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ advance_id c b U x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x ↦ (advance_comp c b U (leOfHom f) (leOfHom g) x).symm)

/-- The rings of the Kummer tower arise from the integral levels by inverting `p`. -/
def integralRingsAway : integralRings c F ⋙ away q ≅ frameRings c F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {m n} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine CommRingCat.hom_ext (generic_ext q (B := S m) fun x ↦ ?_)
    exact (loc_eq q (advance c b U (leOfHom f)) x).trans (transitionK_apply c b U (leOfHom f) x).symm

/-- Paper: BS Theorem 17.2, p. 118. The map from an integral level to the completed union `B∞⁺`. -/
@[expose] def integralToLimit (n : ℕ) : S n →+* B∞ :=
  (intoLimit c F.d F.torus n).comp (frameEquiv c F n).symm.toRingHom

theorem integralToLimit_apply (n : ℕ) (x : X n) :
    integralToLimit c F n (frameEquiv c F n x) = intoLimit c F.d F.torus n x :=
  congrArg (intoLimit c F.d F.torus n) ((frameEquiv c F n).symm_apply_apply x)

theorem integralToLimit_advance {m n : ℕ} (h : m ≤ n) (x : S m) :
    integralToLimit c F n (advance c b U h x) = integralToLimit c F m x := by
  obtain ⟨x, rfl⟩ := (frameEquiv c F m).surjective x
  rw [← frameEquiv_step, integralToLimit_apply, integralToLimit_apply, into_step]

/-- The integral levels with their maps to the completed union. -/
@[expose] def integralCocone : Cocone (integralRings c F) where
  pt := CommRingCat.of B∞
  ι :=
    { app n := CommRingCat.ofHom (integralToLimit c F n)
      naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x ↦ integralToLimit_advance c F (leOfHom f) x) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The levels `Kₙ` of the Kummer tower with their maps to
`B∞⁺[1/p]`. -/
@[expose] def frameCocone : Cocone (frameRings c F) :=
  (Cocone.precompose (integralRingsAway c F).inv).obj ((away q).mapCocone (integralCocone c F))

theorem frameCocone_pt : (frameCocone c F).pt = CommRingCat.of (Localization.Away (q : B∞)) := rfl

/-- On the integral levels the maps to `B∞⁺[1/p]` are the maps to `B∞⁺`. -/
theorem frameCocone_apply (n : ℕ) (x : S n) :
    (show K n →+* Localization.Away (q : B∞) from ((frameCocone c F).ι.app n).hom) (algebraMap (S n) (K n) x) =
      algebraMap B∞ (Localization.Away (q : B∞)) (integralToLimit c F n x) :=
  loc_eq q (integralToLimit c F n) x

private theorem pair_of_complete (T : Type) [CommRing T] (h : IsAdicComplete (Ideal.span {(q : T)}) T) :
    HenselianPair T (Ideal.span {(q : T)}) := henselianPair_of_henselianRing _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **Étale continuity for the Kummer tower.** The étale cohomology of
`B∞⁺[1/p]` with coefficients `ℤ/r` is the colimit of the étale cohomology of the levels `Kₙ`, in every degree. -/
theorem frameEtaleColimit (r : ℕ) [NeZero r] (n : ℕ) :
    Nonempty (IsColimit ((affineEtale r n).mapCocone (frameCocone c F))) := by
  have hd (n k : ℕ) (x : S n) (h : (q : B∞) ^ k ∣ integralToLimit c F n x) : (q : S n) ^ k ∣ x := by
    obtain ⟨x, rfl⟩ := (frameEquiv c F n).surjective x
    have h' : (q : B∞) ^ k ∣ intoLimit c F.d F.torus n x := (integralToLimit_apply c F n x) ▸ h
    have h'' := map_dvd (frameEquiv c F n) (into_dvd c F.d F.torus F.torus_etale n k x h')
    rwa [map_pow, map_natCast] at h''
  have ha (k : ℕ) (y : B∞) : ∃ (n : ℕ) (x : S n), (q : B∞) ^ k ∣ y - integralToLimit c F n x := by
    obtain ⟨n, x, h⟩ := frameApprox c F.d F.torus k y
    exact ⟨n, frameEquiv c F n x, (integralToLimit_apply c F n x).symm ▸ h⟩
  obtain ⟨h⟩ := etaleColimit_of_approx q (integralCocone c F) (fun n ↦ pair_of_complete (S n) inferInstance)
    (pair_of_complete B∞ inferInstance) hd ha r n
  exact ⟨transportColimit (integralRingsAway c F) (affineEtale r n) _ h⟩

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
