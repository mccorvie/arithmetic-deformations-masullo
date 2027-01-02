module
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Closure
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affine
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidClopens
public import StacksFrontier.RingTheory.Henselian.Pair
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Continuity
import StacksFrontier.RingTheory.Henselian.Pair.Limits
import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations

/-!
# The integral Kummer tower and étale continuity of its generic fibre

Paper: Complete Theorem I.3.5.3.2, p. 103. For the finite levels `Aₘ` of the Kummer torus, their
union `R∞` and the completed union `B∞⁺` we show

* `unionColimit`: `R∞` is the colimit of the rings `Aₘ`;
* `union_henselian`: `(R∞, (p))` is a henselian pair, as a filtered colimit of complete pairs;
* `union_iso_mod`: `R∞ → B∞⁺` is an isomorphism modulo all powers of `p`, so that
  `KummerTorus.completionLevels` identifies `B∞⁺` with the `p`-adic completion of `R∞`;
* `generic_quasiIso`: a map of henselian rings which is an isomorphism modulo all powers of `p`
  induces a quasi-isomorphism on étale cochains of the generic fibres;
* `limitEtaleColimit`: the étale cohomology of `B∞⁺[1/p]` is the colimit of the étale cohomology
  of the rings `Aₘ[1/p]`, along the maps induced by the inclusions of rings.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport RigidClopens Support
open Masullo.Foundations.PrismaticSite
open scoped KummerTorus
open KummerTorus (stage lattice transition toLimit levels toUnion)

section Rigidity
universe u

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A henselian pair `(R, (p))` satisfies the
idempotent lifting criterion on all integral algebras. -/
public theorem good_of_henselian (p : ℕ) (R : CommRingCat.{u})
    (h : HenselianPair R (Ideal.span {(p : R)})) : Good p R := by
  intro S _ f hf
  let := f.toAlgebra
  let : Algebra.IsIntegral R S := ⟨hf⟩
  have HH : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.IsIntegral R T],
      InducesBijectionOnIdempotents ((Ideal.span {(p : R)}).map (algebraMap R T)) :=
    ((henselianPair_tfae.{u,u} R (Ideal.span {(p : R)})).out 1 4).mp h
  have h := HH S
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

/-- A map which is an isomorphism modulo powers of p is an isomorphism modulo p. -/
private theorem mod_isIso (p : ℕ) {R S : CommRingCat.{u}} (f : R ⟶ S) (hf : IsoModPowers p f) :
    IsIso ((Sharp.modFunctor p).map f) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero ((Sharp.modFunctor p).map f).hom).mpr fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : f.hom x ∈ Ideal.span {(p : S)} := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have h2 := hf.1 1 x (by rw [pow_one]; exact Ideal.mem_span_singleton.mp h1)
    rw [pow_one] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h2)
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hf.2 1 y
    rw [pow_one] at hx
    exact ⟨Ideal.Quotient.mk _ x,
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)).symm⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A map of rings satisfying the idempotent lifting
criterion which is an isomorphism modulo powers of `p` induces a quasi-isomorphism on étale
cochains. Both sides agree with the cochains of the common reduction modulo `p`. -/
public theorem integral_quasiIso (p m : ℕ) [NeZero m] {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hR : Good p R) (hS : Good p S) (hf : IsoModPowers p f) :
    QuasiIso ((etale.{u} m).map f) := by
  have h1 := RigidDescent.special_withoutArc p m R hR
  have h2 := RigidDescent.special_withoutArc p m S hS
  have := mod_isIso p f hf
  have e : (etale.{u} m).map f ≫ (etale m).map ((reduction p).app S) =
      (etale m).map ((reduction p).app R) ≫ (etale m).map ((Sharp.modFunctor p).map f) :=
    ((etale m).map_comp _ _).symm.trans
      ((congrArg (etale m).map ((reduction p).naturality f)).trans ((etale m).map_comp _ _))
  have h3 : QuasiIso ((etale.{u} m).map f ≫ (etale m).map ((reduction p).app S)) := by
    rw [e]
    infer_instance
  exact (quasiIso_iff_comp_right _ ((etale m).map ((reduction p).app S))).mp h3

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A map of rings satisfying the idempotent lifting
criterion which is an isomorphism modulo powers of `p` induces a quasi-isomorphism on étale
cochains after inverting `p`. This compares the localization sequences for the special fibre. -/
public theorem generic_quasiIso (p m : ℕ) [NeZero m] {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hR : Good p R) (hS : Good p S) (hf : IsoModPowers p f) :
    QuasiIso ((etale.{u} m).map ((away p).map f)) := by
  have hs := supported_exact p (etale.{u} m) (etale_epi p m)
  have h (T : CommRingCat.{u}) :
      ((sequence p (etale.{u} m)).map ((evaluation _ _).obj T)).ShortExact :=
    hs.map_of_exact ((evaluation _ _).obj T)
  let φ : (sequence p (etale.{u} m)).map ((evaluation _ _).obj R) ⟶
      (sequence p (etale.{u} m)).map ((evaluation _ _).obj S) :=
    { τ₁ := (supported p (etale m)).map f
      τ₂ := (etale m).map f
      τ₃ := (etale m).map ((away p).map f)
      comm₁₂ := (kernel.ι (restriction p (etale m))).naturality f
      comm₂₃ := (restriction p (etale m)).naturality f }
  have h1 : QuasiIso φ.τ₁ := support_iso_mod p m f hf
  have h2 : QuasiIso φ.τ₂ := integral_quasiIso p m f hR hS hf
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ (h R) (h S) h1 h2

end Rigidity

section Union

/-- A cocone of rings over the natural numbers with injective legs that cover is a colimit. -/
private def unionIsColimit {F : ℕ ⥤ CommRingCat.{0}} (c : Cocone F)
    (hi : ∀ n, Function.Injective (c.ι.app n))
    (hs : ∀ x : c.pt, ∃ (n : ℕ) (y : F.obj n), c.ι.app n y = x) : IsColimit c := by
  refine isColimitOfReflects (forget CommRingCat.{0}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun n x y h ↦ ?_)
  · obtain ⟨n, y, h⟩ := hs x
    exact ⟨n, y, h.symm⟩
  · exact ⟨n, 𝟙 n, congrArg _ (hi n h)⟩

variable (p d : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The rings `Aₘ` of the integral Kummer tower, with
their transition maps. -/
@[expose] public def tower : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of Torus(p, R, stage p d n)
  map f := CommRingCat.ofHom (transition p d R f.le).toRingHom
  map_id n := CommRingCat.hom_ext (RingHom.ext fun x ↦ KummerTorus.transition_id p d R n x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x ↦
    (KummerTorus.transition_comp p d R f.le g.le x).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `R∞`, the union of the finite levels inside
the completed Kummer torus. -/
@[expose] public def unionRing : CommRingCat.{0} := CommRingCat.of (levels p d R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `B∞⁺`, the completed Kummer torus. -/
@[expose] public def limitRing : CommRingCat.{0} := CommRingCat.of Torus(p, R, lattice p d)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusions of the finite levels in `R∞`. -/
@[expose] public def unionCocone : Cocone (tower p d R) where
  pt := unionRing p d R
  ι :=
    { app n := CommRingCat.ofHom (toUnion p d R n)
      naturality m n f := CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext
        ((KummerTorus.toUnion_val p d R n _).trans
          ((KummerTorus.toLimit_transition p d R f.le x).trans
            (KummerTorus.toUnion_val p d R m x).symm))) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `R∞` is the colimit of the integral Kummer
tower. -/
public def unionColimit : IsColimit (unionCocone p d R) :=
  unionIsColimit _ (KummerTorus.toUnion_injective p d R) (KummerTorus.exists_level p d R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion of `R∞` in `B∞⁺`. -/
@[expose] public def unionToLimit : unionRing p d R ⟶ limitRing p d R :=
  CommRingCat.ofHom (levels p d R).val.toRingHom

/-- A ring complete along p is henselian along p. -/
private theorem pair_of_complete (S : Type) [CommRing S]
    (h : IsAdicComplete (Ideal.span {(p : S)}) S) : HenselianPair S (Ideal.span {(p : S)}) :=
  henselianPair_of_henselianRing _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every level `Aₘ` is henselian along `p`. -/
public theorem level_henselian (n : ℕ) :
    HenselianPair ((tower p d R).obj n) (Ideal.span {(p : (tower p d R).obj n)}) :=
  pair_of_complete p Torus(p, R, stage p d n) (KummerTorus.complete p _)

private theorem map_span {S T : CommRingCat.{0}} (f : S ⟶ T) :
    (Ideal.span {(p : S)}).map f.hom = Ideal.span {(p : T)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pair `(R∞, (p))` is henselian, as a filtered
colimit of `p`-complete pairs. It is not `p`-complete in general. -/
public theorem union_henselian :
    HenselianPair (unionRing p d R) (Ideal.span {(p : unionRing p d R)}) := by
  have h := henselianPair_colimit.{0,0} (tower p d R) (fun n ↦ Ideal.span {(p : (tower p d R).obj n)})
    (fun m n f ↦ (map_span p ((tower p d R).map f)).le) (unionCocone p d R) (unionColimit p d R)
    (level_henselian p d R)
  have e : (⨆ n, (Ideal.span {(p : (tower p d R).obj n)}).map
      ((unionCocone p d R).ι.app n).hom) = Ideal.span {(p : (unionCocone p d R).pt)} :=
    (iSup_congr fun n ↦ map_span p ((unionCocone p d R).ι.app n)).trans iSup_const
  have h' : HenselianPair (unionCocone p d R).pt
      (Ideal.span {(p : (unionCocone p d R).pt)}) := e ▸ h
  exact h'

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `B∞⁺` is henselian along `p`. -/
public theorem limit_henselian :
    HenselianPair (limitRing p d R) (Ideal.span {(p : limitRing p d R)}) :=
  pair_of_complete p Torus(p, R, lattice p d) (KummerTorus.complete p _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion of `R∞` in `B∞⁺` is an isomorphism
modulo every power of `p`. -/
public theorem union_iso_mod : IsoModPowers p (unionToLimit p d R) := by
  refine ⟨fun k x h ↦ KummerTorus.levels_dvd p d R k x h, fun k y ↦ ?_⟩
  obtain ⟨n, z, h⟩ := KummerTorus.levels_approx p d R k y
  refine ⟨toUnion p d R n z, ?_⟩
  exact (congrArg (fun w : Torus(p, R, lattice p d) ↦ (p : Torus(p, R, lattice p d)) ^ k ∣
    (show Torus(p, R, lattice p d) from y) - w) (KummerTorus.toUnion_val p d R n z)).mpr h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The `p`-adic completion of `R∞` is `B∞⁺`. -/
public def unionCompletion : (LiftConstants.completion p).obj (unionRing p d R) ≅ limitRing p d R :=
  RingEquiv.toCommRingCatIso (KummerTorus.completionLevels p d R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification of the completion of `R∞`
extends the inclusion of `R∞` in `B∞⁺`. -/
public theorem unit_unionCompletion :
    (LiftConstants.unit p).app (unionRing p d R) ≫ (unionCompletion p d R).hom = unionToLimit p d R :=
  CommRingCat.hom_ext (RingHom.ext fun x ↦ KummerTorus.completionLevels_of p d R x)

end Union

section Generic
variable (p d : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]

/-- Localization at p keeps injectivity, with no regularity hypothesis. -/
private theorem away_injective {S T : CommRingCat.{0}} (f : S ⟶ T)
    (hf : Function.Injective f) : Function.Injective ((away p).map f) := by
  refine (injective_iff_map_eq_zero ((away p).map f).hom).mpr fun x hx ↦ ?_
  change loc p f.hom x = 0 at hx
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := Localization.Away (p : S)) (p : S) x
  have h1 := (congrArg (loc p f.hom) ha).symm.trans
    ((map_mul (loc p f.hom) _ _).trans ((congrArg (· * _) hx).trans (zero_mul _)))
  rw [loc_eq] at h1
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : T))
    (Localization.Away (p : T)) (f.hom a)).mp h1
  have h2 : (p : S) ^ j * a = 0 := hf (by
    change f.hom _ = f.hom 0
    rw [map_mul, map_pow, map_natCast, map_zero]
    exact hj)
  have h3 : algebraMap S (Localization.Away (p : S)) a = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : S)) _ a).mpr ⟨⟨_, j, rfl⟩, h2⟩
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : S))
    (p : S)).pow k).mul_left_eq_zero.mp (ha.trans h3)

/-- The two descriptions of the map induced on generic fibres agree. -/
private theorem localMap_eq {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
    KummerTorus.localMap p (Localization.Away (p : S)) (Localization.Away (p : T)) f = loc p f :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : S)) (RingHom.ext fun x ↦
    (KummerTorus.localMap_apply p _ _ f x).trans (loc_eq p f x).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusions of the generic levels `Aₘ[1/p]` in
`R∞[1/p]`. -/
@[expose] public def genericCocone : Cocone (tower p d R ⋙ away p) :=
  (away p).mapCocone (unionCocone p d R)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring `R∞[1/p]` is the colimit of the rings
`Aₘ[1/p]`. -/
public def genericColimit : IsColimit (genericCocone p d R) :=
  unionIsColimit _ (fun n ↦ away_injective p _ (KummerTorus.toUnion_injective p d R n)) fun x ↦ by
    obtain ⟨n, y, h⟩ := KummerTorus.generic_union p d R x
    exact ⟨n, y, (RingHom.congr_fun (localMap_eq p (toUnion p d R n)) y).symm.trans h⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusions of the generic levels `Aₘ[1/p]` in
`B∞ = B∞⁺[1/p]`. -/
@[expose] public def limitCocone : Cocone (tower p d R ⋙ away p) :=
  (genericCocone p d R).extend ((away p).map (unionToLimit p d R))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The restriction from `B∞` to `R∞[1/p]` is an
isomorphism on étale cochains with coefficients `ℤ/m`. -/
public theorem union_limit_quasiIso (m : ℕ) [NeZero m] :
    QuasiIso ((etale.{0} m).map ((away p).map (unionToLimit p d R))) :=
  generic_quasiIso p m _ (good_of_henselian p _ (union_henselian p d R))
    (good_of_henselian p _ (limit_henselian p d R)) (union_iso_mod p d R)

/-- Extending a colimit by an isomorphism. -/
private def extendColimit {J C : Type*} [Category* J] [Category* C] {F : J ⥤ C} {c c' : Cocone F}
    (hc : IsColimit c) (f : c.pt ⟶ c'.pt) (h : ∀ j, c.ι.app j ≫ f = c'.ι.app j) [IsIso f] :
    IsColimit c' :=
  hc.ofIsoColimit (Cocone.ext (asIso f) h)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the étale cochains of `B∞` is the
colimit of the cohomology of the étale cochains of the generic levels, along the inclusions. -/
public theorem limitCochains (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((etale.{0} m ⋙ homologyFunctor _ (.up ℕ) n).mapCocone
      (limitCocone p d R))) := by
  obtain ⟨h⟩ := etale_continuity (genericCocone p d R) (genericColimit p d R) m n
  have hq := union_limit_quasiIso p d R m
  have hi : IsIso ((etale.{0} m ⋙ homologyFunctor _ (.up ℕ) n).map
      ((away p).map (unionToLimit p d R))) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
  exact ⟨@extendColimit _ _ _ _ _ _ _ h ((etale.{0} m ⋙ homologyFunctor _ (.up ℕ) n).map
    ((away p).map (unionToLimit p d R))) (fun j ↦
      ((etale.{0} m ⋙ homologyFunctor _ (.up ℕ) n).map_comp ((genericCocone p d R).ι.app j)
        ((away p).map (unionToLimit p d R))).symm) hi⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale cohomology of `Spec B∞` with coefficients
`ℤ/m` is the colimit of the étale cohomology of the generic levels `Spec Aₘ[1/p]`, in every degree.
The maps are the restrictions along the inclusions `Aₘ[1/p] → B∞`. -/
public theorem limitEtaleColimit (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((affineEtale m n).mapCocone (limitCocone p d R))) := by
  obtain ⟨h⟩ := limitCochains p d R m (n + 1)
  have h' := isColimitOfPreserves AddCommGrpCat.uliftFunctor.{2, 1} h
  exact ⟨IsColimit.mapCoconeEquiv (bigSmallIso m n) h'⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale cohomology of `Spec R∞[1/p]` with
coefficients `ℤ/m` is the colimit of the étale cohomology of the generic levels. -/
public theorem genericEtaleColimit (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((affineEtale m n).mapCocone (genericCocone p d R))) := by
  obtain ⟨h⟩ := etale_continuity (genericCocone p d R) (genericColimit p d R) m (n + 1)
  have h' := isColimitOfPreserves AddCommGrpCat.uliftFunctor.{2, 1} h
  exact ⟨IsColimit.mapCoconeEquiv (bigSmallIso m n) h'⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion `R∞[1/p] → B∞` induces isomorphisms
on étale cohomology of spectra with coefficients `ℤ/m`, in every degree. -/
public theorem union_limit_isIso (m : ℕ) [NeZero m] (n : ℕ) :
    IsIso ((affineEtale m n).map ((away p).map (unionToLimit p d R))) := by
  have hq := union_limit_quasiIso p d R m
  have hi : IsIso (homologyMap ((etale.{0} m).map ((away p).map (unionToLimit p d R))) (n + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
  exact (NatIso.isIso_map_iff (bigSmallIso m n) _).mp
    (inferInstanceAs (IsIso (AddCommGrpCat.uliftFunctor.{2, 1}.map (homologyMap _ _))))

end Generic

end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
