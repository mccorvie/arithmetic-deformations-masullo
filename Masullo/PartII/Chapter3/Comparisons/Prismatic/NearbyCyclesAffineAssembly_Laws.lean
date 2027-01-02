module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Marked

/-! Complete II.3.8.4.1, p. 211. Composition of the restrictions on fixed families. -/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Coherent FixedNatural FixedRecovery FiniteFixed
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {D : RelativeCech p R} {E : RelativeCech p S} {F : RelativeCech p T}
    (g : target P S ⟶ target P R)
    (a : chart D ⟶ chart E ⋙ pullTests g)

local notation "red" => FiniteFixed.derivedReduction

section Laws

variable {e : P.obj.carrier} (k : target P T ⟶ target P S)
    (b : chart E ⟶ chart F ⋙ pullTests k)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (N : RelativeLaurent F e)

private def coherence : pullTests k ⋙ pullTests g ⟶ pullTests (k ≫ g) where
  app U := ⟨𝟙 U.ring, fun _ => rfl, by
    intro r x hx
    change (pullMark (k ≫ g) U.point).mark r = _
    rw [pullMark_comp]
    exact hx⟩
  naturality _ _ t := Subtype.ext ((comp_id t.val).trans (id_comp t.val).symm)

private def combined : chart D ⟶ chart F ⋙ pullTests (k ≫ g) :=
  a ≫ Functor.whiskerRight b (pullTests g) ≫ Functor.whiskerLeft (chart F) (coherence g k)

private theorem induced_congr {X Y : CosimplicialObject CommRingCat.{u}} {v : X ⟶ X} {w : Y ⟶ Y}
    {s t : X ⟶ Y} {hs : v ≫ s = s ≫ w} {ht : v ≫ t = t ≫ w} (k : s = t) :
    Choices.induced v w s hs = Choices.induced v w t ht := by
  subst t
  rfl

private theorem composeIso {C : Type*} [Category* C] {A B D X Y Z : C}
    (x : A ≅ X) (y : B ≅ Y) (z : D ≅ Z) {f : X ⟶ Y} {t : Y ⟶ Z} {w : X ⟶ Z}
    (q : w = f ≫ t) :
    (x.hom ≫ f ≫ y.inv) ≫ (y.hom ≫ t ≫ z.inv) = x.hom ≫ w ≫ z.inv := by
  rw [assoc, assoc, Iso.inv_hom_id_assoc, q, assoc f]

private theorem coherence_coeff (U : Test p T) :
    (Coherent.coefficients p R e).map ((coherence g k).app U) =
      𝟙 ((Coherent.coefficients p T e).obj U) :=
  (Coherent.coefficients p T e).map_id U

private theorem orbit_tail :
    Functor.whiskerRight
      (Functor.whiskerRight b (pullTests g) ≫ Functor.whiskerLeft (chart F) (coherence g k))
      (Coherent.coefficients p R e) =
    Functor.whiskerRight b (Coherent.coefficients p S e) := by
  rw [Functor.whiskerRight_comp]
  apply NatTrans.ext
  funext i
  exact (congrArg ((Coherent.coefficients p S e).map (b.app i) ≫ ·)
    (coherence_coeff (e := e) g k ((chart F).obj i))).trans (comp_id _)

private theorem orbit_comp :
    Functor.whiskerRight (combined g a k b) (Coherent.coefficients p R e) =
      Functor.whiskerRight a (Coherent.coefficients p R e) ≫
        Functor.whiskerRight b (Coherent.coefficients p S e) := by
  unfold combined
  rw [Functor.whiskerRight_comp, orbit_tail]
  rfl

private theorem laurent_comp :
    formalLaurent g a L K ≫ formalLaurent k b K N =
      formalLaurent (k ≫ g) (combined g a k b) L N :=
  composeIso (Global.orbitIso L) (Global.orbitIso K) (Global.orbitIso N)
    (orbit_comp (e := e) g a k b)

private theorem combined_eq :
    formalIntegral g a L K ≫ formalIntegral k b K N =
      formalIntegral (k ≫ g) (combined g a k b) L N := by
  unfold formalIntegral
  rw [Choices.induced_comp]
  exact induced_congr (laurent_comp g a k b L K N)

private def algebraLift (f : R ⟶ S) (c : chart D ⟶ chart E ⋙ forgetMark f) :
    chart D ⟶ chart E ⋙ pullTests ((models P).map f.op) where
  app i := ⟨(c.app i).val, (c.app i).property.1, by
    intro r x hx
    change (pullMark ((models P).map f.op) ((chart E).obj i).point).mark r = _
    rw [pullMark_algebra f _ (models_map_fst _)]
    exact (c.app i).property.2 r x hx⟩
  naturality i j θ := by
    have t := congrArg Subtype.val (c.naturality θ)
    exact Subtype.ext t

variable [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]

theorem formalMarked_algebra (f : R ⟶ S)
    (he : P.obj.prism.ideal = Ideal.span {e}) (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ) :
    formalMarked ((models P).map f.op) E he hp r =
      markedRestriction P.obj.prism f E he hp.bijective r := by
  let c := chartLift f D E
  have := toMarked_iso P.obj.prism he P.property hp.bijective L r
  apply (cancel_epi ((red (p.val ^ r)).map (toMarked he L))).mp
  rw [← formalToMarked _ (algebraLift f c) he hp L K,
    ← toMarked_natural P.obj.prism he hp.bijective f c L K]
  rfl

theorem formalMarked_id (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (L : RelativeLaurent D e) (r : ℕ) :
    formalMarked (𝟙 (target P R)) D he hp r = 𝟙 _ := by
  have q : (models P).map (𝟙 R).op = 𝟙 (target P R) := (models P).map_id _
  rw [← q, formalMarked_algebra _ he hp L L]
  exact markedRestriction_id P.obj.prism he P.property hp.bijective L r

theorem formalMarked_comp (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (N : RelativeLaurent F e) (r : ℕ) :
    formalMarked g E he hp r ≫ formalMarked k F he hp r =
      formalMarked (k ≫ g) F he hp r := by
  let c := formalLift g D E
  let d := formalLift k E F
  have := toMarked_iso P.obj.prism he P.property hp.bijective L r
  apply (cancel_epi ((red (p.val ^ r)).map (toMarked he L))).mp
  rw [← assoc, ← formalToMarked g c he hp L K, assoc, ← formalToMarked k d he hp K N,
    ← assoc, ← Functor.map_comp, combined_eq, formalToMarked]

/-- The same integral lift computes both levels of any coefficient square. -/
theorem formalMarked_coefficients (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e)
    {s r x y : ℕ} (q : p.val ^ s * y = x * p.val ^ r) :
    (derivedCoefficientMap q).app (ResidueFibre.fixed p R e) ≫ formalMarked g E he hp r =
      formalMarked g E he hp s ≫ (derivedCoefficientMap q).app (ResidueFibre.fixed p S e) := by
  let c := formalLift g D E
  have := toMarked_iso P.obj.prism he P.property hp.bijective L s
  apply (cancel_epi ((red (p.val ^ s)).map (toMarked he L))).mp
  rw [← assoc, (derivedCoefficientMap q).naturality (toMarked he L), assoc, ← formalToMarked g c he hp L K,
    ← assoc, ← (derivedCoefficientMap q).naturality (formalIntegral g c L K), assoc,
    ← (derivedCoefficientMap q).naturality (toMarked he K),
    ← assoc _ (formalMarked g E he hp s), ← formalToMarked g c he hp L K, assoc]

end Laws

end Masullo.Foundations.PrismaticSite.NearbyAssembly
