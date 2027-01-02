module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite
public import TauCeti.RingTheory.DeltaRing.Subring

/-!
# Splitting a pointed q-PD test

Paper: Complete I.3.5.3.1–2, pp. 102–104. Record the condition on a test needed to realize a split subring. The residue scalar map is induced by the actual projection.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open scoped Classical

open CategoryTheory Opposite TauCeti DeltaRing QCrys
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

/-- For any split δ-subring over the base the restricted ideal defines a
q-PD pair. We will prove this property for the completed period blocks. -/
@[expose] def Supports (T : QTest b) : Prop :=
  ∀ {A : Type} [CommRing A] [DeltaRing p.val A] (i : A →+* T.U.right.obj.carrier) (r : T.U.right.obj.carrier →+* A),
    IsDeltaMap p.val i → IsDeltaMap p.val r → Function.LeftInverse r i →
    i.comp (r.comp T.U.hom.hom.toRingHom) = T.U.hom.hom.toRingHom → T.J ≤ (T.J.comap i).comap r →
    ∃ (P : Prism p.val A) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP p.val) (r (T.U.hom.hom.toRingHom b.q)) (T.J.comap i)

/-- Bundle a δ-map over the base which respects the q-PD ideals. -/
@[expose] def toTest (T U : QTest b) (f : T.U.right.obj.carrier →+* U.U.right.obj.carrier)
    (hd : IsDeltaMap p.val f) (ha : f.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom)
    (hJ : T.J ≤ U.J.comap f) : T ⟶ U := by
  have hi : T.U.right.obj.prism.ideal.map f ≤ U.U.right.obj.prism.ideal := by
    rw [T.pair.prismIdeal, U.pair.prismIdeal, Ideal.map_span, Set.image_singleton,
      map_qInteger, ← RingHom.comp_apply, ha]
  let k : Prism.Hom T.U.right.obj.prism U.U.right.obj.prism := ⟨f, hd, hi⟩
  refine ⟨Under.homMk (ObjectProperty.homMk k) ?_, hJ⟩
  apply ObjectProperty.hom_ext
  apply Prism.Hom.ext
  exact (Prism.Hom.comp_toRingHom k T.U.hom.hom).trans ha

theorem toTest_ext {T U : QTest b} {f g : T ⟶ U}
    (he : f.map.right.hom.toRingHom = g.map.right.hom.toRingHom) : f = g := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

theorem toTest_over {T U : QTest b} (f : T ⟶ U) :
    f.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom f.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun g : b.P ⟶ U.U.right => g.hom.toRingHom) (Under.w f.map))


theorem splitOfRing (T : QTest b) (ht : Supports T)
    {A : Type} [CommRing A] [DeltaRing p.val A] (i : A →+* T.U.right.obj.carrier) (r : T.U.right.obj.carrier →+* A)
    (hi : IsDeltaMap p.val i) (hr : IsDeltaMap p.val r) (h : Function.LeftInverse r i)
    (ha : i.comp (r.comp T.U.hom.hom.toRingHom) = T.U.hom.hom.toRingHom) (hj : T.J ≤ (T.J.comap i).comap r) :
    ∃ (U : QTest b) (g : T ⟶ U) (s : U ⟶ T), s ≫ g = 𝟙 U ∧
      (g ≫ s).map.right.hom.toRingHom = i.comp r := by
  obtain ⟨P, hb, hp⟩ := ht i r hi hr h ha hj
  let a := r.comp T.U.hom.hom.toRingHom
  have he : P.ideal = Ideal.span {qInteger (a b.q) p.val} := hp.prismIdeal
  have hP : b.P.obj.prism.ideal.map a ≤ P.ideal := by
    rw [b.pair.prismIdeal, he, Ideal.map_span, Set.image_singleton, map_qInteger]
  let F : BP p.val := ⟨PrismCat.of P, hb⟩
  let f : Prism.Hom b.P.obj.prism P := ⟨a, hr.comp T.U.hom.hom.isDeltaMap, hP⟩
  let u : b.P ⟶ F := ObjectProperty.homMk f
  let U : QTest b := {
    U := Under.mk u
    J := T.J.comap i
    pair := hp
    over := fun _ hx => hj (T.over hx)
    scalar := (Ideal.quotientMap (T.J.comap i) r hj).comp T.scalar
    scalar_reduce := fun x => by rw [RingHom.comp_apply, T.scalar_reduce]; rfl }
  let g : T ⟶ U := toTest T U r hr rfl hj
  let s : U ⟶ T := toTest U T i hi ha le_rfl
  refine ⟨U, g, s, toTest_ext ?_, Prism.Hom.comp_toRingHom _ _⟩
  refine (Prism.Hom.comp_toRingHom g.map.right.hom s.map.right.hom).trans ?_
  apply RingHom.ext
  intro x
  exact (h x).trans (Prism.Hom.id_apply U.U.right.obj.prism x).symm

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
