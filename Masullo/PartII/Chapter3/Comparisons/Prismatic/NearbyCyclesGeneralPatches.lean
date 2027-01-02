module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSpread
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models

/-!
# Subproducts of families of integral points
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

section Products

variable {R : Type u} [CommRing R] {ι : Type u} (T : ι → CommAlgCat.{u} R)

@[expose] def family : CommAlgCat.{u} R := CommAlgCat.of R (∀ i, T i)

@[expose] def part (s : Set ι) : CommAlgCat.{u} R := family fun i : s => T i.val

@[expose] def proj (s : Set ι) : family T ⟶ part T s :=
  CommAlgCat.ofHom { projectSet (fun i => T i) s with commutes' := fun _ => rfl }

@[expose] def cut {s t : Set ι} (h : s ⊆ t) : part T t ⟶ part T s :=
  CommAlgCat.ofHom {
    RingHom.pi (fun i : s => Pi.evalRingHom (fun j : t => T j.val) ⟨i.val, h i.property⟩)
      with commutes' := fun _ => rfl }

theorem proj_cut {s t : Set ι} (h : s ⊆ t) : proj T t ≫ cut T h = proj T s := rfl

theorem proj_epi (s : Set ι) : Epi (proj T s) where
  left_cancellation f g e := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := projectSet_surjective (T := fun i => T i) s x
    exact congrArg (fun l => l.hom y) e

/-- Reindex a subproduct of a subproduct. -/
@[expose] def flatten (s : Set ι) (t : Set s) :
    part (fun i : s => T i.val) t ⟶ part T (Subtype.val '' t) :=
  let e (i : Subtype.val '' t) : t :=
    let h : i.val ∈ s := by obtain ⟨j, _, hj⟩ := i.property; exact hj ▸ j.property
    ⟨⟨i.val, h⟩, by
      obtain ⟨j, hj, he⟩ := i.property
      exact (Subtype.ext he : j = (⟨i.val, h⟩ : s)) ▸ hj⟩
  CommAlgCat.ofHom {
    RingHom.pi (fun i : Subtype.val '' t =>
      Pi.evalRingHom (fun j : t => T j.val.val) (e i)) with commutes' := fun _ => rfl }

theorem proj_flatten (s : Set ι) (t : Set s) :
    proj T s ≫ proj (fun i : s => T i.val) t ≫ flatten T s t = proj T (Subtype.val '' t) := rfl

theorem factor_hom {A B C : CommAlgCat.{u} R} (f : A ⟶ B) (x : A ⟶ C)
    (g : B →+* C) (h : g.comp f.hom.toRingHom = x.hom.toRingHom) :
    ∃ y : B ⟶ C, y.hom.toRingHom = g ∧ f ≫ y = x := by
  have hc (r : R) : g (algebraMap R B r) = algebraMap R C r := by
    rw [← f.hom.commutes]
    exact (RingHom.congr_fun h _).trans (x.hom.commutes _)
  exact ⟨CommAlgCat.ofHom { g with commutes' := hc }, rfl,
    CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun h))⟩

end Products

variable {ι : Type u} {T : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [∀ i, TauCeti.IsCell p (T i)] {U : Ultrafilter ι}
    {W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} [TauCeti.IsCell p W]

theorem AtLimit.part {a : family T ⟶ W} (ha : AtLimit (T := fun i => T i) p U a.hom.toRingHom)
    {s : Set ι} (hs : s ∈ U) :
    ∃ b : part T s ⟶ W, proj T s ≫ b = a ∧
      AtLimit (T := fun i : s => T i.val) p (restrictFilter U hs) b.hom.toRingHom := by
  obtain ⟨v, hv, he⟩ := ha.restrict hs
  obtain ⟨b, hb, h⟩ := factor_hom (proj T s) a v he
  exact ⟨b, h, hb.symm ▸ hv⟩

theorem part_plus (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)] (s : Set ι) :
    PlusRing p (part T s) := cell_product_plus (p := p) (fun i : s => T i.val)

theorem family_plus (T : ι → CommAlgCat.{u} k) [∀ i, TauCeti.IsCell p (T i)] :
    PlusRing p (family T) := cell_product_plus (p := p) (fun i => T i)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
