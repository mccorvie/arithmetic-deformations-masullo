module

public import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension

/-!
# Extending maps of open curves

Use the equivalence between rational and regular maps from a normal
curve to a proper variety. The restriction equality is on the original
open immersion.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.PlaneMap

local notation "pt(" k ")" => Spec (CommRingCat.of k)

variable {k : Type u} [Field k] {U X Y : Scheme.{u}}

/-- Extend a morphism on a nonempty open in a normal curve to a proper curve. -/
theorem extend (p : X ⟶ pt(k)) (q : Y ⟶ pt(k)) [IsCurve k p] [IsNormal X]
    [IsCurve k q] [IsProper q] (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]
    (g : U ⟶ Y) (e : g ≫ q = j ≫ p) :
    ∃ f : X ⟶ Y, f ≫ q = p ∧ j ≫ f = g := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have : IsProperVariety k q := ⟨⟩
  let a : X.PartialMap Y := ⟨j.opensRange, j.isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty _), j.isoOpensRange.inv ≫ g⟩
  have : a.IsOver p q := by
    constructor
    change (j.isoOpensRange.inv ≫ g) ≫ q = j.opensRange.ι ≫ p
    rw [Category.assoc, e, j.isoOpensRange_inv_comp_assoc]
  have : IsCurve k (Over.mk p).hom := inferInstanceAs (IsCurve k p)
  have : IsNormal (Over.mk p).left := inferInstanceAs (IsNormal X)
  have : IsProperVariety k (Over.mk q).hom := inferInstanceAs (IsProperVariety k q)
  obtain ⟨b, hb⟩ := (toRationalMap_bijective k (Over.mk p) (Over.mk q)).2
    ⟨a.toRationalMap, ⟨a, inferInstanceAs (a.IsOver p q), rfl⟩⟩
  let f : X ⟶ Y := b.left
  have h : f ≫ q = p := Over.w b
  have ha : a.equiv f.toPartialMap :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (congrArg Subtype.val hb.symm)
  have hr := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated p q h).mp ha
  change j.isoOpensRange.inv ≫ g = j.opensRange.ι ≫ f at hr
  exact ⟨f, h, by simpa only [j.isoOpensRange_hom_ι_assoc, Iso.hom_inv_id_assoc]
    using congrArg (j.isoOpensRange.hom ≫ ·) hr.symm⟩

end Masullo.PlaneMap
