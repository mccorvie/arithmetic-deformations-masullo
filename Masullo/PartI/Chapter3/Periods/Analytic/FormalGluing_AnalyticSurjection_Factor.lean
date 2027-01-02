module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rational
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticSurjection_Slice

/-!
# Classes which factor through an almost acyclic integral sheaf

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemma 5.5; Sch1 Theorem 9.3. Let `α : F ⟶ G` be a map
of sheaves of rings in which the prime `p` is zero, and let `s` be a global section of `F` whose image
in `G` is a unit. The map `ℤ/p ⟶ G` is the composite `ℤ/p ⟶ F ⟶ G`.

* `additiveMap`, `multiply`: the map of additive sheaves given by `α`, and multiplication by `s`.
* `residues_additiveMap`: the factorization of `ℤ/p ⟶ G`.
* `multiply_additiveMap`: the square which expresses that `α` commutes with multiplication by `s`.
* `unit_class_eq_zero`: if multiplication by `s` is zero on the first cohomology of `F` over `V`, the map
  `H¹(V, ℤ/p) ⟶ H¹(V, G)` on the slice over `V` is zero.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open KummerCircle AnalyticASRoot AnalyticCoker
open Masullo.Foundations.PrismaticSite.AOmega (additiveSheaf objectCohomology)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {F G : Sheaf J CommRingCat.{1}}

/-- The map of additive sheaves given by a map of sheaves of rings. -/
@[expose] def additiveMap (α : F ⟶ G) : additiveSheaf F ⟶ additiveSheaf G :=
  ⟨Functor.whiskerRight α.hom (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)⟩

theorem additiveMap_apply (α : F ⟶ G) (U : Cᵒᵖ) (x : F.obj.obj U) :
    (show G.obj.obj U from (additiveMap α).hom.app U x) = (α.hom.app U).hom x := rfl

/-- Multiplication by a global section, as an endomorphism of the additive sheaf. -/
@[expose] def multiply (F : Sheaf J CommRingCat.{1}) (s : GlobalSection F.obj) :
    additiveSheaf F ⟶ additiveSheaf F where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (s.val U))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        change F.obj.obj U at x
        change s.val V * (F.obj.map f).hom x = (F.obj.map f).hom (s.val U * x)
        rw [map_mul, s.map_val] }

theorem multiply_apply (s : GlobalSection F.obj) (U : Cᵒᵖ) (x : F.obj.obj U) :
    (show F.obj.obj U from (multiply F s).hom.app U x) = s.val U * x := rfl

/-- The image of a global section under a map of sheaves of rings. -/
@[expose] def imageSection (α : F ⟶ G) (s : GlobalSection F.obj) : GlobalSection G.obj where
  val U := (α.hom.app U).hom (s.val U)
  map_val {U V} f := (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (α.hom.naturality f))
    (s.val U)).symm.trans (congrArg (α.hom.app V).hom (s.map_val f))

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103. A map of sheaves of rings commutes with the
multiplication by a global section and by its image. -/
theorem multiply_additiveMap (α : F ⟶ G) (s : GlobalSection F.obj) :
    multiply F s ≫ additiveMap α = additiveMap α ≫ multiply G (imageSection α s) := by
  apply Sheaf.hom_ext
  ext U x
  change F.obj.obj U at x
  exact map_mul (α.hom.app U).hom (s.val U) x

/-- Multiplication by a global section which is a unit on every object is invertible. -/
theorem multiply_isIso (s : GlobalSection F.obj) (hs : ∀ U, IsUnit (s.val U)) :
    IsIso (multiply F s) := by
  have h (U : Cᵒᵖ) : IsIso ((multiply F s).hom.app U) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact (hs U).unit.mulLeft_bijective
  have : IsIso (multiply F s).hom := NatIso.isIso_of_isIso_app _
  exact (isIso_iff_of_reflects_iso _ (sheafToPresheaf J Ab₁)).mp this

variable (p : ℕ) [hp : Fact p.Prime]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104. The map from the constant sheaf `ℤ/p` to a sheaf of
rings factors through every sheaf of rings over it in which `p` is zero. -/
theorem residues_additiveMap (α : F ⟶ G) (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0)
    (h' : ∀ U : Cᵒᵖ, (p : G.obj.obj U) = 0) :
    residues F p h ≫ additiveMap α = residues G p h' := by
  refine constantSheaf_hom_ext J _ _ fun U ↦ ?_
  apply ConcreteCategory.hom_ext
  rintro ⟨n⟩
  refine (congrArg (α.hom.app (op U)).hom (residues_section F p h U n)).trans
    (Eq.trans ?_ (residues_section G p h' U n).symm)
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
  rw [residueHom_intCast, residueHom_intCast, map_intCast]

variable (J) in
/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS Lemma 5.5(ii). **Classes which factor through an
almost acyclic sheaf.** Let `α : F ⟶ G` be a map of sheaves of rings in which `p` is zero, and `s` a global
section of `F` whose image in `G` is a unit. If multiplication by `s` is zero on the first derived functor
of the sections of `F` over `V`, then the map `H¹(V, ℤ/p) ⟶ H¹(V, G)` is zero. -/
theorem unit_class_eq_zero (V : C) (α : F ⟶ G) (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0)
    (h' : ∀ U : Cᵒᵖ, (p : G.obj.obj U) = 0) (s : GlobalSection F.obj)
    (hu : ∀ U, IsUnit ((α.hom.app U).hom (s.val U)))
    (hz : (objectCohomology J V 1).map (multiply F s) = 0)
    (y : Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj
      (AddCommGrpCat.of (ULift (ZMod p)) : (AddCommGrpCat : Type 2))) 1) :
    Sheaf.H.map.{2} (sliceUnit J V (residues G p h')) 1 y = 0 := by
  let R := siteRestrict (J.over V) J (Over.forget V)
  let z := Sheaf.H.map.{2} (sliceUnit J V (residues F p h)) 1 y
  have hfac : sliceUnit J V (residues G p h') =
      sliceUnit J V (residues F p h) ≫ R.map (additiveMap α) := by
    rw [← residues_additiveMap p α h h']
    exact (congrArg (_ ≫ ·) (R.map_comp _ _)).trans (Category.assoc _ _ _).symm
  rw [hfac, Sheaf.H.map_comp_apply]
  change Sheaf.H.map.{2} (R.map (additiveMap α)) 1 z = 0
  have hm := multiply_isIso (imageSection α s) hu
  have hi : Function.Injective
      (Sheaf.H.map.{2} (R.map (multiply G (imageSection α s))) 1) := by
    refine Function.LeftInverse.injective
      (g := Sheaf.H.map.{2} (inv (R.map (multiply G (imageSection α s)))) 1) fun x ↦ ?_
    rw [← Sheaf.H.map_comp_apply, IsIso.hom_inv_id, Sheaf.H.map_id_apply]
  refine hi ?_
  rw [map_zero, ← Sheaf.H.map_comp_apply, ← R.map_comp, ← multiply_additiveMap, R.map_comp,
    Sheaf.H.map_comp_apply, slice_map_eq_zero J V (multiply F s) hz z, map_zero]

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
