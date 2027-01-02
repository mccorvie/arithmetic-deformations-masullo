module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.TaylorNatural
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-!
# The multiplicative map on the common diagonal

Paper: Complete I.3.5.1.1, pp. 98–99. The component of the existing
Taylor comparison on a common diagonal is a map of rings over Taylor
expansion. The proof uses simultaneous representatives in one finite
generating set, even for a non-injective homomorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Hab.TaylorNatural
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)
local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "L" Y:max a:max => (Functor.obj (Hab.common habiroData Y) a : HA)
local notation "M" Y:max a:max => (Functor.obj (Affine.common Y) a : SA)


variable (Y : Sm) (a : SimplexCategory)

local notation "F" => Hab.stages habiroData Y
local notation "G" => Affine.stages Y
local notation "iH" V:max => NatTrans.app (colimit.ι F V) a
local notation "iS" V:max => NatTrans.app (colimit.ι G V) a
local notation "t" => NatTrans.app (taylorNerve Y) a

private theorem representative (x : L Y a) :
    ∃ (V : generatingSets Y.obj) (y : ((F).obj V).obj a), (iH V).hom y = x := by
  let := generatingSets_filtered Y
  exact Types.jointly_surjective _
    (isColimitOfPreserves (forget HA) (isColimitOfPreserves
      ((evaluation SimplexCategory HA).obj a) (colimit.isColimit F))) x

private theorem common_pair (x y : L Y a) :
    ∃ (V : generatingSets Y.obj) (u v : ((F).obj V).obj a),
      (iH V).hom u = x ∧ (iH V).hom v = y := by
  let := generatingSets_filtered Y
  obtain ⟨A, u, rfl⟩ := representative Y a x
  obtain ⟨B, v, rfl⟩ := representative Y a y
  obtain ⟨C, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs A B
  exact ⟨C, (((F).map f).app a).hom u, (((F).map g).app a).hom v,
    ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F f) a) u,
    ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F g) a) v⟩

private theorem finite_apply (V : generatingSets Y.obj) (x : ((F).obj V).obj a) :
    (t) ((iH V).hom x) =
      (iS V).hom ((Taylor.map ((stage Y V).blocks a.len)) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ι_taylorNerve Y V) a) x

private theorem one_apply : (t) (1 : L Y a) = (1 : M Y a) := by
  let := generatingSets_filtered Y
  obtain ⟨V, -, -⟩ := representative Y a 1
  have e := finite_apply Y a V 1
  erw [map_one (iH V).hom] at e
  exact e.trans ((congrArg (iS V).hom (Taylor.taylor_one ((stage Y V).blocks a.len))).trans
    (map_one (iS V).hom))

private theorem mul_apply (x y : L Y a) :
    (t) (x * y : L Y a) = (show M Y a from (t) x) * (show M Y a from (t) y) := by
  obtain ⟨V, u, v, rfl, rfl⟩ := common_pair Y a x y
  erw [← map_mul (iH V).hom u v, finite_apply, finite_apply, finite_apply]
  exact (congrArg (iS V).hom (Taylor.taylor_mul ((stage Y V).blocks a.len) u v)).trans
    (map_mul (iS V).hom _ _)

/-- The Taylor map on the common filtered colimit as a ring map. -/
def taylorRing : L Y a →+* M Y a where
  toFun := (t)
  map_one' := one_apply Y a
  map_zero' := map_zero (t).hom
  map_add' := map_add (t).hom
  map_mul' := mul_apply Y a

theorem taylorRing_apply (x : L Y a) : taylorRing Y a x = (t) x := by rfl

theorem taylorRing_scalar (z : Habiro) :
    taylorRing Y a (algebraMap Habiro (L Y a) z) = algebraMap Sh (M Y a) (taylor z) := by
  have e : taylorRing Y a (z • (1 : L Y a)) =
      (taylor z) • taylorRing Y a 1 := (t).hom.map_smul z (1 : L Y a)
  rw [Algebra.smul_def, mul_one, map_one, Algebra.smul_def, mul_one] at e
  exact e

end Masullo.Complete.EInfinity.AbsoluteTaylor
