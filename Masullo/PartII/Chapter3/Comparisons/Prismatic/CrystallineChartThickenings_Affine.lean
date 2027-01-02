module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Sections
public import StacksFrontier.AlgebraicGeometry.Crystalline.SpecSchemeThickening

/-!
# Diagrams of affine thickenings in the small crystalline site

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `(D, pD, γ)` be a divided power base and let `g : Y → Spec (D/p)`. A diagram of divided power
rings over `(D, pD, γ)`, on which `p` is nilpotent, with a compatible diagram of open immersions of
the closed fibres to `Y`, gives a diagram of affine objects of the small crystalline site of `Y`.
The structure sheaf on this diagram is the given diagram of rings, and it is linear over `D`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DividedPowerScheme

universe v w v' w' u

variable {D : Type u} [CommRing D] (p : Nat.Primes)

local instance affineFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}

variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "base" => DividedPowerRing.of D P γ
local notation "cf" => (g ≫ Iso.inv (specClosedFiberIso base))

/-- The closed fibre of an affine divided power scheme. -/
@[expose] def closedSpec (R : DividedPowerRing.{u}) : Scheme.{u} :=
  Spec (CommRingCat.of (R ⧸ R.ideal))

/-- The map of closed fibres induced by a morphism of divided power rings. -/
@[expose] def closedSpecMap {R T : DividedPowerRing.{u}} (t : R ⟶ T) :
    closedSpec T ⟶ closedSpec R :=
  Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientRingHom t))

theorem closedSpecMap_immersion {R T : DividedPowerRing.{u}} (t : R ⟶ T) :
    specQuotientImmersion T ≫ (specDividedPowerMap t).hom =
      closedSpecMap t ≫ specQuotientImmersion R := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => rfl))

theorem closedSpecMap_id (R : DividedPowerRing.{u}) : closedSpecMap (𝟙 R) = 𝟙 (closedSpec R) := by
  refine Eq.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_)))
    (Spec.map_id _)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem closedSpecMap_comp {R T U : DividedPowerRing.{u}} (t : R ⟶ T) (t' : T ⟶ U) :
    closedSpecMap (t ≫ t') = closedSpecMap t' ≫ closedSpecMap t := by
  refine Eq.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_)))
    (Spec.map_comp _ _)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem specDividedPowerMap_id (R : DividedPowerRing.{u}) :
    specDividedPowerMap (𝟙 R) = 𝟙 (specDividedPowerScheme R) := by
  refine DividedPowerScheme.Hom.ext ?_
  exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => rfl))).trans (Spec.map_id _)

/-- A divided power ideal is locally nilpotent when `p` is nilpotent. -/
theorem nilpotent_ideal {R : DividedPowerRing.{u}} (h : IsNilpotent (p.val : R)) :
    R.ideal.LocallyNilpotent := by
  refine (DividedPowers.locallyNilpotent_iff_isNilpotent_natCast p.property
    R.dividedPowers ?_).mpr h
  have h := h.map (Ideal.Quotient.mk R.ideal)
  rwa [map_natCast] at h

/-- Data for a diagram of affine objects of the small crystalline site of `Y`. -/
structure AffineFamily (K : Type w) [Category.{v} K] where
  /-- The divided power rings. -/
  ring : K ⥤ DividedPowerRing.{u}
  /-- The structure over the base. -/
  toRing (k : K) : base ⟶ ring.obj k
  toRing_map {k l : K} (t : k ⟶ l) : toRing k ≫ ring.map t = toRing l
  nilpotent (k : K) : IsNilpotent (p.val : ring.obj k)
  /-- The open immersions of the closed fibres. -/
  point (k : K) : closedSpec (ring.obj k) ⟶ Y
  point_open (k : K) : IsOpenImmersion (point k)
  point_base (k : K) : point k ≫ g = closedSpecMap (toRing k)
  point_map {k l : K} (t : k ⟶ l) : closedSpecMap (ring.map t) ≫ point k = point l

namespace AffineFamily

variable {p γ g} {K : Type w} [Category.{v} K] (F : AffineFamily p γ g K)

/-- The affine thickening `Spec (R/J) → Spec R` at an object of the diagram. -/
@[expose] def object (k : K) : CrystallineThickening (site p γ g) where
  obj :=
    { thickening := specSchemeThickening (F.ring.obj k) (nilpotent_ideal p (F.nilpotent k))
      toBase := specDividedPowerMap (F.toRing k)
      toX := F.point k
      over_base := by
        refine (closedSpecMap_immersion (F.toRing k)).trans ?_
        refine (congrArg (· ≫ specQuotientImmersion base) (F.point_base k).symm).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg (F.point k ≫ ·) ?_)
        refine (congrArg (g ≫ ·) (specClosedFiberIso_inv_closedFiberι base).symm).trans ?_
        exact (Category.assoc _ _ _).symm }
  property := F.point_open k

/-- The target is the spectrum of the divided power ring. -/
theorem object_target (k : K) :
    (F.object k).obj.thickening.target = specDividedPowerScheme (F.ring.obj k) := rfl

theorem object_source_isAffine (k : K) : IsAffine (F.object k).obj.thickening.source :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (F.ring.obj k ⧸ (F.ring.obj k).ideal))))

theorem object_target_isAffine (k : K) : IsAffine (F.object k).obj.thickening.target.scheme :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (F.ring.obj k))))

/-- The map of thickenings induced by an arrow of the diagram. -/
@[expose] def arrow {k l : K} (t : k ⟶ l) : F.object l ⟶ F.object k :=
  ObjectProperty.homMk
    { sourceHom := closedSpecMap (F.ring.map t)
      targetHom := specDividedPowerMap (F.ring.map t)
      immersion_naturality := closedSpecMap_immersion (F.ring.map t)
      base_naturality := (specDividedPowerMap_comp _ _).symm.trans
        (congrArg specDividedPowerMap (F.toRing_map t))
      toX_naturality := F.point_map t }

/-- The diagram of affine thickenings. -/
@[expose] def functor : K ⥤ (CrystallineThickening (site p γ g))ᵒᵖ where
  obj k := op (F.object k)
  map t := (F.arrow t).op
  map_id k := by
    refine congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ?_))
    · exact (congrArg closedSpecMap (F.ring.map_id k)).trans (closedSpecMap_id _)
    · exact (congrArg specDividedPowerMap (F.ring.map_id k)).trans (specDividedPowerMap_id _)
  map_comp t t' := by
    refine congrArg Quiver.Hom.op (ObjectProperty.hom_ext _ (Thickening.Hom.ext ?_ ?_))
    · exact (congrArg closedSpecMap (F.ring.map_comp t t')).trans (closedSpecMap_comp _ _)
    · exact (congrArg specDividedPowerMap (F.ring.map_comp t t')).trans
        (specDividedPowerMap_comp _ _)

/-- Restriction of an affine family along a functor of index categories. -/
@[expose] def precomp {L : Type w'} [Category.{v'} L] (H : L ⥤ K) : AffineFamily p γ g L where
  ring := H ⋙ F.ring
  toRing l := F.toRing (H.obj l)
  toRing_map t := F.toRing_map (H.map t)
  nilpotent l := F.nilpotent (H.obj l)
  point l := F.point (H.obj l)
  point_open l := F.point_open (H.obj l)
  point_base l := F.point_base (H.obj l)
  point_map t := F.point_map (H.map t)

theorem precomp_functor {L : Type w'} [Category.{v'} L] (H : L ⥤ K) :
    (F.precomp H).functor = H ⋙ F.functor := rfl

/-- The underlying diagram of commutative rings. -/
@[expose] def rings : K ⥤ CommRingCat.{u} where
  obj k := CommRingCat.of (F.ring.obj k)
  map t := CommRingCat.ofHom (F.ring.map t).toRingHom
  map_id k := by rw [F.ring.map_id]; rfl
  map_comp t t' := by rw [F.ring.map_comp]; rfl

/-- The structure sheaf on the thickenings is the given diagram of rings. -/
@[expose] def structureIso :
    F.rings ≅ F.functor ⋙ SmallSite.structurePresheaf (site p γ g) :=
  NatIso.ofComponents (fun k => (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).symm)
    fun t => Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (F.ring.map t).toRingHom)

theorem structureIso_app (k : K) : F.structureIso.hom.app k =
    (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).inv := rfl

end AffineFamily

section Linear

/-- The action of the base on the functions on a thickening. -/
@[expose] def sectionScalars (V : (CrystallineThickening (site p γ g))ᵒᵖ) :
    D →+* (SmallSite.structurePresheaf (site p γ g)).obj V :=
  (V.unop.obj.toBase.hom.appTop).hom.comp (scalars p γ g)

theorem sectionScalars_map {V W : (CrystallineThickening (site p γ g))ᵒᵖ} (t : V ⟶ W) (d : D) :
    (SmallSite.structurePresheaf (site p γ g)).map t (sectionScalars p γ g V d) =
      sectionScalars p γ g W d := by
  have h := congrArg (fun a => (DividedPowerScheme.Hom.hom a).appTop) t.unop.hom.base_naturality
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h (scalars p γ g d))
  rfl

/-- The functions on thickenings as modules over the base. -/
@[expose] def sectionModules : (CrystallineThickening (site p γ g))ᵒᵖ ⥤ ModuleCat.{u} D where
  obj V := (ModuleCat.restrictScalars (sectionScalars p γ g V)).obj
    (ModuleCat.of ((SmallSite.structurePresheaf (site p γ g)).obj V)
      ((SmallSite.structurePresheaf (site p γ g)).obj V))
  map {V W} t := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (sectionScalars p γ g V)).obj
      (ModuleCat.of ((SmallSite.structurePresheaf (site p γ g)).obj V)
        ((SmallSite.structurePresheaf (site p γ g)).obj V)))
    (Y := (ModuleCat.restrictScalars (sectionScalars p γ g W)).obj
      (ModuleCat.of ((SmallSite.structurePresheaf (site p γ g)).obj W)
        ((SmallSite.structurePresheaf (site p γ g)).obj W)))
    { toFun := (SmallSite.structurePresheaf (site p γ g)).map t
      map_add' := map_add ((SmallSite.structurePresheaf (site p γ g)).map t).hom
      map_smul' := fun d x =>
        (map_mul ((SmallSite.structurePresheaf (site p γ g)).map t).hom
          (sectionScalars p γ g V d) x).trans
          (congrArg (· * (SmallSite.structurePresheaf (site p γ g)).map t x)
            (sectionScalars_map p γ g t d)) }
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((SmallSite.structurePresheaf (site p γ g)).map_id V) x)
  map_comp t t' := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((SmallSite.structurePresheaf (site p γ g)).map_comp t t') x)

theorem sectionModules_map {V W : (CrystallineThickening (site p γ g))ᵒᵖ} (t : V ⟶ W)
    (x : (sectionModules p γ g).obj V) : (sectionModules p γ g).map t x =
      (SmallSite.structurePresheaf (site p γ g)).map t x := rfl

end Linear

namespace AffineFamily

variable {p γ g} {K : Type w} [Category.{v} K] (F : AffineFamily p γ g K)

/-- The identification of sections is linear over the base. -/
theorem structureIso_scalars (k : K) (d : D) :
    F.structureIso.hom.app k ((F.toRing k).toRingHom d) =
      sectionScalars p γ g (F.functor.obj k) d :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (F.toRing k).toRingHom)) d

/-- The scalars from the base on a ring of the diagram. -/
@[expose] def baseScalars (k : K) : D →+* F.ring.obj k := (F.toRing k).toRingHom

/-- The diagram of rings as a diagram of modules over the base. -/
@[expose] def modules : K ⥤ ModuleCat.{u} D where
  obj k := (ModuleCat.restrictScalars (F.baseScalars k)).obj
    (ModuleCat.of (F.ring.obj k) (F.ring.obj k))
  map {k l} t := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (F.baseScalars k)).obj
      (ModuleCat.of (F.ring.obj k) (F.ring.obj k)))
    (Y := (ModuleCat.restrictScalars (F.baseScalars l)).obj
      (ModuleCat.of (F.ring.obj l) (F.ring.obj l)))
    { toFun := (F.ring.map t).toRingHom
      map_add' := map_add (F.ring.map t).toRingHom
      map_smul' := fun d x => (map_mul (F.ring.map t).toRingHom (F.baseScalars k d) x).trans
        (congrArg (· * (F.ring.map t).toRingHom x)
          (congrArg (fun a : base ⟶ F.ring.obj l => a.toRingHom d) (F.toRing_map t))) }
  map_id k := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun a : F.ring.obj k ⟶ F.ring.obj k => a.toRingHom x) (F.ring.map_id k))
  map_comp {k _ m} t t' := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun a : F.ring.obj k ⟶ F.ring.obj m => a.toRingHom x) (F.ring.map_comp t t'))

theorem moduleIso_bijective (k : K) :
    Function.Bijective (F.structureIso.hom.app k).hom :=
  (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).symm.commRingCatIsoToRingEquiv.bijective

/-- The identification of functions as a linear map over the base. -/
@[expose] def sectionMap (k : K) :
    F.modules.obj k →ₗ[D] (sectionModules p γ g).obj (F.functor.obj k) where
  toFun := (F.structureIso.hom.app k).hom
  map_add' := map_add (F.structureIso.hom.app k).hom
  map_smul' d x := (map_mul (F.structureIso.hom.app k).hom (F.baseScalars k d) x).trans
    (congrArg (· * (F.structureIso.hom.app k).hom x) (F.structureIso_scalars k d))

/-- The functions on the thickenings are the given diagram of rings, as modules over the base. -/
@[expose] def moduleIso : F.modules ≅ F.functor ⋙ sectionModules p γ g :=
  NatIso.ofComponents (fun k =>
      (LinearEquiv.ofBijective (F.sectionMap k) (F.moduleIso_bijective k)).toModuleIso)
    fun t => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (F.structureIso.hom.naturality t) x)

theorem moduleIso_apply (k : K) (x : F.ring.obj k) :
    F.moduleIso.hom.app k x = (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).inv x := rfl

/-- The functions on the thickenings: the structure sheaf of the small site on the diagram. -/
@[expose] def functions : K ⥤ CommRingCat.{u} :=
  F.functor ⋙ SmallSite.structurePresheaf (site p γ g)

/-- The identification of a ring of the diagram with the functions on its thickening. -/
@[expose] def sectionEquiv (k : K) : F.ring.obj k ≃+* F.functions.obj k :=
  (Scheme.ΓSpecIso (CommRingCat.of (F.ring.obj k))).symm.commRingCatIsoToRingEquiv

/-- An arrow of the index category acts on functions by the map of rings. -/
theorem sectionEquiv_natural {k l : K} (t : k ⟶ l) (z : F.ring.obj k) :
    F.functions.map t (F.sectionEquiv k z) = F.sectionEquiv l ((F.ring.map t).toRingHom z) :=
  (ConcreteCategory.congr_hom (F.structureIso.hom.naturality t) z).symm

/-- The identification is a map over the base. -/
theorem sectionEquiv_base (k : K) (d : D) : F.sectionEquiv k ((F.toRing k).toRingHom d) =
    sectionScalars p γ g (F.functor.obj k) d := F.structureIso_scalars k d

/-- A power of `p` which vanishes on a ring of the diagram vanishes on its thickening. -/
theorem section_prime_pow (k : K) (n : ℕ) (h : (p.val : F.ring.obj k) ^ n = 0) :
    (p.val : F.functions.obj k) ^ n = 0 := by
  rw [← map_natCast (F.sectionEquiv k), ← map_pow, h, map_zero]

theorem moduleIso_sectionEquiv (k : K) (x : F.ring.obj k) :
    F.moduleIso.hom.app k x = F.sectionEquiv k x := rfl

end AffineFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
