module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Image
public import Masullo.Foundations.PrismaticSite.QCrystallineNerve

/-!
# Lifts on the image test

Paper: Complete I.3.5.3.1–2, pp. 102–104. The projection to a pointed retract preserves residue bijectivity and sends any family of lifts to lifts at exactly the same point.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open scoped Classical

open CategoryTheory Opposite TauCeti DeltaRing QCrys
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

local notation "Pts" E:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op E))
variable {E : smoothZ.FullSubcategory} {T U V : ((qPoints b).obj (op E)).Elements}
    {P Q : QPresentation b E} {m : SimplexCategory}

theorem point_map (f : T ⟶ U) (x : (qTarget b).obj E) :
    QTest.modJ b f.hom (qPointHom b (R := E) (E := T.obj) T.val x) =
      qPointHom b (R := E) (E := U.obj) U.val x :=
  by rw [← f.map_val]; rfl

theorem residue_split (g : T ⟶ U) (s : U ⟶ T) (hs : s ≫ g = 𝟙 U)
    (ht : Function.Bijective (qPointHom b (R := E) (E := T.obj) T.val)) :
    Function.Bijective (qPointHom b (R := E) (E := U.obj) U.val) := by
  constructor
  · intro x y h
    apply ht.1
    rw [← point_map s, ← point_map s, h]
  · intro z
    obtain ⟨x, hx⟩ := ht.2 (QTest.modJ b s.hom z)
    refine ⟨x, (point_map g _).symm.trans ?_⟩
    rw [hx]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := U.obj.J) z
    rw [QTest.modJ_mk, QTest.modJ_mk]
    apply congrArg
    refine (Prism.Hom.comp_apply g.hom.map.right.hom s.hom.map.right.hom a).symm.trans ?_
    exact (congrArg (fun v : U ⟶ U => v.hom.map.right.hom.toRingHom a) hs).trans
      (Prism.Hom.id_apply _ _)

/-- Send all the coordinates along the same pointed δ-map. -/
@[expose] def liftMap (f : T ⟶ U) (y : QLifts b E P m T) : QLifts b E P m U where
  x i j := f.hom.map.right.hom.toRingHom (y.x i j)
  delta i j := by
    rw [← f.hom.map.right.hom.isDeltaMap.map_delta, y.delta, map_zero]
  reduce i j := by rw [← QTest.modJ_mk, y.reduce, point_map]

theorem apply_comp (f : T ⟶ U) (g : U ⟶ V) (a : T.obj.U.right.obj.carrier) :
    (f ≫ g).hom.map.right.hom.toRingHom a =
      g.hom.map.right.hom.toRingHom (f.hom.map.right.hom.toRingHom a) :=
  Prism.Hom.comp_apply _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
