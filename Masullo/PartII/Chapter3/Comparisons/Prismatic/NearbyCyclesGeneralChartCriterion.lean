module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProEval
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermDerived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSubcover

/-!
# Reduction of the analytic comparison to chart conditions at valuation rings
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

open ArcTopology GrothendieckTopology Point.ofIsCofiltered

variable {X : PadicFormalTarget P} {V : AsSmall.{u+1} (Over X)}

/-- Inclusion of the analytic charts in the large category of models. -/
@[expose] def inclusion (X : PadicFormalTarget P) :
    AdicEt (eta X) ⥤ AsSmall.{u+1} (Over X) := adicModel X ⋙ AsSmall.up

instance inclusionFaithful (X : PadicFormalTarget P) : (inclusion X).Faithful :=
  (adicModel_up_fullyFaithful X).2

instance inclusionFull (X : PadicFormalTarget P) : (inclusion X).Full :=
  (adicModel_up_fullyFaithful X).1

/-- Affine models as objects of the large site. -/
@[expose] def model {A : CommAlgCat.{u} k} (x : Sp A ⟶ X) : AsSmall.{u+1} (Over X) :=
  ULift.up (Over.mk x)

/-- Chart conditions tested on a single absolutely integrally closed valuation ring. -/
@[expose] def AtCells (X : PadicFormalTarget P) (V : AsSmall.{u+1} (Over X)) : Prop :=
  ∀ (W : CommAlgCat.{u} k) [TauCeti.IsCell p W] (w : Sp W ⟶ X),
    Refines (inclusion X) (model w) ∧ Lifts (inclusion X) (JAdic (eta X)) (model w) ∧
    Factors (inclusion X) (model w) V ∧ Equalizes (inclusion X) (model w) V

variable {D : AsSmall.{u+1} (Over X)} {S : Sieve D}

private theorem lift_patch (h : AtCells X V) (he : Separates (ULift.down V).hom)
    (H : ∀ Φ, Good (inclusion X) (JAdic (eta X)) V Φ → ∀ t : Φ.fiber.obj D,
      ∃ (Y : AsSmall.{u+1} (Over X)) (f : Y ⟶ D), S f ∧ ∃ u, Φ.fiber.map f u = t)
    {ι : Type u} (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)]
    (t : Sp (family T) ⟶ (ULift.down D).left) (U : Ultrafilter ι) :
    ∃ s ∈ U, S (overArrow X (sp (proj T s) ≫ t)) := by
  obtain ⟨W, c, a, ha⟩ := limit_algebra T U
  let x := t ≫ (ULift.down D).hom
  let d := subproducts U x
  have := parts_filtered U
  have : InitiallySmall.{u+1} {s : Set ι // s ∈ U} := initiallySmall_of_essentiallySmall _
  obtain ⟨h1, h2, h3, h4⟩ := h W (sp a ≫ x)
  have hg : Good (inclusion X) (JAdic (eta X)) V (rawPoint d) :=
    transfer (coneEval (ha.cone x)) h1 h2 h3 h4
      (fun Y => ⟨ha.inj (chart_neighbourhood Y).2, ha.surj (chart_neighbourhood Y).1⟩)
      (ha.inj he)
  let s : {s : Set ι // s ∈ U} := ⟨Set.univ, univ_mem⟩
  let l : d.obj s ⟶ D := ULift.up (Over.homMk (sp (proj T s.val) ≫ t) (assoc _ _ _))
  obtain ⟨Y, f, hf, u, hu⟩ := H _ hg (fiberMk.{u+1} (p := d) l)
  obtain ⟨r, g, rfl⟩ := fiberMk_jointly_surjective.{u+1} (p := d) u
  have a1 : r ⟶ s := homOfLE (show r ≤ s from Set.subset_univ _)
  have e := ((fiber_map_fiberMk.{u+1} d g f).symm.trans hu).trans (fiberMk_map_comp.{u+1} d a1 l).symm
  obtain ⟨z, b, eb⟩ := exists_of_fiberMk_eq_fiberMk.{u+1} e
  have hh : S (d.map (b ≫ a1) ≫ l) := by
    rw [d.map_comp, assoc, ← eb]
    exact S.downward_closed (S.downward_closed hf g) _
  exact ⟨z.val, z.property, overArrow_mem hh _ (𝟙 _) ((id_comp _).trans
    (sp_comp_assoc (proj T s.val) (cut T (leOfHom (b ≫ a1))) t).symm)⟩

theorem AtCells.charts (h : AtCells X V) (he : Separates (ULift.down V).hom) : Charts X V := by
  intro D S H
  rw [mem_nearbyArc_iff]
  intro A _ t
  obtain ⟨ι, T, c, g, hg⟩ := cell_cover A
  obtain ⟨J, inst, s, hs, hc⟩ := finite_patches _ (lift_patch h he H T (sp g ≫ t))
  refine ⟨J, inst, fun j => part T (s j), fun j => (part_plus T _).1,
    fun j => g ≫ proj T (s j), fun j => ?_, split_projections T g hg s hc⟩
  rw [sp_comp_assoc]
  exact hs j

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
