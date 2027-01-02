module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Change
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Charts
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-!
# A simultaneous choice of resolutions over the opens of X

Paper: Complete Theorem II.3.8.2.1, p. 208. Apply the universal property of each Čech–Alexander term, as in HodgeTateSpectral.Charts, to compare restrictions against arbitrary marked Adams diagrams.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry CrystallineTower.Marked CrystallineTower
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "T" => B ⧸ J
local notation "R₁" C:arg => Finite.sections C
local notation "Y" C:arg => adamsPullback G (R₁ C) p
local notation "coord" C:arg => pullbackCoordinate G (R₁ C) p
local notation "F" C:arg => cover p N C
local notation "res" g:arg => Finite.restriction g

variable {C D E : DiagonalChart f}

/-- Two such restrictions agree on the entire completed pullback. -/
private theorem pullback_ext (r s : Y C →ₐ[T] Y D)
    (h : ∀ x, r ((coord C) x) = s ((coord C) x)) : r = s := by
  have : IsAdicComplete (Ideal.span {(p.val : T)}) (Y D) := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := Y D), Ideal.map_span,
      Set.image_singleton, map_natCast]
    exact HodgeTateZero.pullback_complete (R₁ D) p
  exact AlgHom.ext fun x =>
    LinearMap.congr_fun (HodgeTateForms.functions_ext r.toLinearMap s.toLinearMap h) x

theorem Matches.unique {g : C ⟶ D} {a b : (F C).algebras ⟶ (F D).algebras}
    (ha : Matches g a) (hb : Matches g b) : a = b := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  have hrs : r = s := pullback_ext r s fun x => (hr x).trans (hs x).symm
  subst s
  apply NatTrans.ext
  funext t
  let Q : Marking (R := R₁ C) N p ((F D).algebras.obj t) :=
    { (F D).point t with
      mark := ((F D).point t).mark.comp r.toRingHom
      over := fun x => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, r.commutes]
        exact ((F D).point t).over x }
  exact (cover_spec p N C t _ Q (fun i => (a.app t).hom ((F C).lift t i)) (fun i =>
    ((ha t).2.1 _ _ ((F C).residue t i).symm).symm)).unique
      ⟨⟨(ha t).1, (ha t).2.1⟩, fun _ => rfl⟩
      ⟨⟨(hb t).1, (hb t).2.1⟩, fun i => ((hb t).2.2 i).trans ((ha t).2.2 i).symm⟩

theorem restriction_id (x : R₁ C) : (res (𝟙 C)) x = x := by
  change X.presheaf.map (𝟙 (Opposite.op C.U)) x = x
  rw [X.presheaf.map_id]
  rfl

theorem restriction_comp (g : C ⟶ D) (h : D ⟶ E) (x : R₁ C) :
    (res (g ≫ h)) x = (res h) ((res g) x) := by
  let b := (show C.Refines D from leOfHom g).subset
  let c := (show D.Refines E from leOfHom h).subset
  change X.presheaf.map ((homOfLE b).op ≫ (homOfLE c).op) x = _
  rw [X.presheaf.map_comp]
  rfl

theorem matches_id : Matches (N := N) (p := p) (𝟙 C) (𝟙 _) := by
  refine ⟨AlgHom.id _ _, fun x => congrArg (coord C) (restriction_id x).symm, fun t =>
    ⟨fun _ => rfl, fun _ _ hy => hy, fun i => ?_⟩⟩
  exact congrArg ((F C).lift t) (Prod.ext rfl (Subtype.ext (restriction_id _).symm))

theorem Matches.comp {g : C ⟶ D} {h : D ⟶ E}
    {a : (F C).algebras ⟶ (F D).algebras} {b : (F D).algebras ⟶ (F E).algebras}
    (ha : Matches g a) (hb : Matches h b) : Matches (g ≫ h) (a ≫ b) := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  refine ⟨s.comp r, fun x => by rw [AlgHom.comp_apply, hr, hs, restriction_comp], fun t => ?_⟩
  refine ⟨fun x => ?_, fun y z hy => (hb t).2.1 _ _ ((ha t).2.1 y z hy), fun i => ?_⟩
  · exact (congrArg (b.app t).hom ((ha t).1 x)).trans ((hb t).1 _)
  · exact (congrArg (b.app t).hom ((ha t).2.2 i)).trans
      (((hb t).2.2 _).trans (congrArg ((F E).lift t)
        (Prod.ext rfl (Subtype.ext (restriction_comp g h _).symm))))

variable (M : MarkedFamily p N f)

/-- All the Čech–Alexander algebras and their changes of chart. -/
@[expose] def resolution : DiagonalChart f ⥤ CosimplicialObject (CommAlgCat.{u} B) where
  obj C := (F C).algebras
  map g := changeCover M g
  map_id _ := (changeCover_matches M _).unique matches_id
  map_comp g h :=
    (changeCover_matches M _).unique ((changeCover_matches M g).comp (changeCover_matches M h))

/-- A map of coherent diagrams of cosimplicial algebras, before reduction. -/
@[expose] def evaluation : resolution M ⟶ M.charts where
  app C := evaluate M C
  naturality _ _ g := (changeCover_evaluation M g).symm

end Masullo.ADIV.PrimeComparison.MarkedDescent
