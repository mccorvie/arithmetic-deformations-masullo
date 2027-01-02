module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProFamily
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermTransfer

/-!
# Comparison of chart germs with maps from the separated limit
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

variable {X : PadicFormalTarget P} {x : (models P).obj (op (family T)) ⟶ X}
    {a : family T ⟶ W}


open GrothendieckTopology Point.ofIsCofiltered

local instance smallParts (U : Ultrafilter ι) :
    InitiallySmall.{u+1} {s : Set ι // s ∈ U} := initiallySmall_of_essentiallySmall _

attribute [local instance] parts_filtered

variable {V : AsSmall.{u+1} (Over X)}

theorem AtLimit.surj (ha : AtLimit (T := fun i => T i) p U a.hom.toRingHom)
    (h : Spreads (ULift.down V).hom) :
    Function.Surjective ((coneEval (ha.cone x)).app V) := by
  intro y
  have e : y.down.left ≫ (ULift.down V).hom = sp a ≫ x := Over.w y.down
  obtain ⟨s, hs, t, ht, he⟩ := h T U W a ha x y.down.left e
  let l : (subproducts U x).obj ⟨s, hs⟩ ⟶ V := ULift.up (Over.homMk t ht)
  refine ⟨fiberMk.{u+1} (p := subproducts U x) l, (coneEval_mk _ _).trans ?_⟩
  exact ULift.ext (Over.OverMorphism.ext (he _ (ha.part hs).choose_spec.1))

private theorem shrink_eq {s : Set ι} (t : Set s) (hr : Subtype.val '' t ⊆ s)
    {Y : PadicFormalTarget P} {f g : Sp (part T s) ⟶ Y}
    (e : sp (proj (fun i : s => T i.val) t) ≫ f = sp (proj (fun i : s => T i.val) t) ≫ g) :
    sp (cut T hr) ≫ f = sp (cut T hr) ≫ g := by
  have := proj_epi T s
  have ef : cut T hr = proj (fun i : s => T i.val) t ≫ flatten T s t :=
    (cancel_epi (proj T s)).mp (proj_flatten T s t).symm
  rw [ef]
  exact (sp_comp_assoc _ (flatten T s t) f).trans
    ((congrArg (sp (flatten T s t) ≫ ·) e).trans (sp_comp_assoc _ (flatten T s t) g).symm)

theorem AtLimit.inj (ha : AtLimit (T := fun i => T i) p U a.hom.toRingHom)
    (h : Separates (ULift.down V).hom) :
    Function.Injective ((coneEval (ha.cone x)).app V) := by
  apply coneEval_injective
  intro s f g e
  let b := (ha.part s.property).choose
  have he : sp b ≫ f.down.left = sp b ≫ g.down.left := congrArg (fun l => l.down.left) e
  obtain ⟨t, ht, hfg⟩ := h (fun i : s.val => T i.val) _ W b
    (ha.part s.property).choose_spec.2 f.down.left g.down.left
    ((Over.w g.down).trans (Over.w f.down).symm) he
  let r := Subtype.val '' t
  have hr : r ⊆ s.val := by rintro _ ⟨i, _, rfl⟩; exact i.property
  let z : {s : Set ι // s ∈ U} := ⟨r, (restrictFilter_mem s.property).mp ht⟩
  exact ⟨z, homOfLE (show z ≤ s from hr), ULift.ext (Over.OverMorphism.ext
    (shrink_eq (T := T) t hr (f := f.down.left) (g := g.down.left) hfg))⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
