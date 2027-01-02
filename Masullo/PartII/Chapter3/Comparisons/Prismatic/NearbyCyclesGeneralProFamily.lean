module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProPoint

/-!
# The cone of an ultrafilter point over subproducts
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {ι : Type u} {T : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [∀ i, TauCeti.IsCell p (T i)] {U : Ultrafilter ι}
    {W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} [TauCeti.IsCell p W]

variable {X : PadicFormalTarget P}
    {a : family T ⟶ W}

theorem parts_filtered (U : Ultrafilter ι) : IsCofiltered {s : Set ι // s ∈ U} where
  cone_objs s t := ⟨⟨s.val ∩ t.val, inter_mem s.property t.property⟩,
    homOfLE (show s.val ∩ t.val ⊆ s.val from Set.inter_subset_left),
    homOfLE (show s.val ∩ t.val ⊆ t.val from Set.inter_subset_right), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨Set.univ, univ_mem⟩⟩

/-- The cofiltered family of all large subproducts. -/
@[expose] def subproducts (U : Ultrafilter ι) (x : Sp (family T) ⟶ X) :
    {s : Set ι // s ∈ U} ⥤ AsSmall.{u+1} (Over X) where
  obj s := ULift.up (Over.mk (sp (proj T s.val) ≫ x))
  map {s t} f := ULift.up (Over.homMk (sp (cut T (show s.val ⊆ t.val from leOfHom f)))
    (sp_comp_assoc (proj T t.val) (cut T (leOfHom f)) x).symm)
  map_id s := ULift.ext (Over.OverMorphism.ext ((models P).map_id (op (part T s.val))))
  map_comp f g := ULift.ext (Over.OverMorphism.ext (sp_comp (cut T (leOfHom g))
    (cut T (leOfHom f))))

/-- A limit point is a cone over all the subproducts. -/
@[expose] def AtLimit.cone (ha : AtLimit (T := fun i => T i) p U a.hom.toRingHom)
    (x : Sp (family T) ⟶ X) : Cone (subproducts U x) where
  pt := ULift.up (Over.mk (sp a ≫ x))
  π :=
    { app := fun s => ULift.up (Over.homMk (sp (ha.part s.property).choose)
        ((sp_comp_assoc (proj T s.val) _ x).symm.trans
          (congrArg (fun z => sp z ≫ x) (ha.part s.property).choose_spec.1)))
      naturality := fun {s t} f => by
        refine (id_comp _).trans ?_
        apply ULift.ext
        apply Over.OverMorphism.ext
        have : Epi (proj T t.val) := proj_epi _ _
        have h : cut T (leOfHom f) ≫ (ha.part s.property).choose = (ha.part t.property).choose := by
          apply (cancel_epi (proj T t.val)).mp
          rw [← assoc, proj_cut, (ha.part s.property).choose_spec.1,
            (ha.part t.property).choose_spec.1]
        exact ((sp_comp _ _).symm.trans (congrArg (fun z => sp z) h)).symm }

theorem limit_algebra (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
    (U : Ultrafilter ι) :
    ∃ (W : CommAlgCat.{u} k) (_ : TauCeti.IsCell p W) (a : family T ⟶ W),
      AtLimit (T := fun i => T i) p U a.hom.toRingHom := by
  obtain ⟨R, hR, c, b, hb⟩ := exists_limit p (fun i => T i) U
  let := (b.comp (algebraMap k (family T))).toAlgebra
  exact ⟨CommAlgCat.of k R, c, CommAlgCat.ofHom { b with commutes' := fun _ => rfl }, hb⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
