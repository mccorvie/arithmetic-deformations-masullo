module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNatural
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNatural
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial

/-!
# Affine comparison on étale Laurent charts

Complete, Theorem II.3.8.4.1, p. 211. We use the two maps out of tilted constants
to join the generic and fixed comparisons at every precision.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

section Cone

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K) (ψ : L ⟶ L)

private def changeCone {A : CochainComplex AddCommGrpCat.{u} ℤ} {x y : A ⟶ A}
    (hx : x = y) : (mappingCone x)⟦(-1 : ℤ)⟧ ≅ (mappingCone y)⟦(-1 : ℤ)⟧ :=
  eqToIso (congrArg (fun f => (mappingCone f)⟦(-1 : ℤ)⟧) hx)

private theorem coneSquare {A B : CochainComplex AddCommGrpCat.{u} ℤ}
    {x y : A ⟶ A} {z w : B ⟶ B} (hx : x = y) (hz : z = w)
    {a b : A ⟶ B} (ha : x ≫ a = a ≫ z) (hb : y ≫ b = b ≫ w) (h : a = b) :
    (mappingCone.map x z a a ha)⟦(-1 : ℤ)⟧' ≫
      (changeCone hz).hom =
    (changeCone hx).hom ≫
      (mappingCone.map y w b b hb)⟦(-1 : ℤ)⟧' := by
  subst y w b
  exact (comp_id _).trans (id_comp _).symm

private theorem reduce_sub (m : ℕ) :
    reduceMap m (𝟙 _ - φ) = 𝟙 _ - (FiniteFixed.reduction m).map φ := by
  change (FiniteFixed.reduction m).map (𝟙 K - φ) = _
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]

private def coneIso (m : ℕ) : finiteFibre m (𝟙 _ - φ) ≅ finiteFixedPoints K φ m :=
  changeCone (reduce_sub φ m)

private theorem cone_natural (m : ℕ) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    fibreSquare m f f (one_sub_square _ hf) ≫ (coneIso ψ m).hom =
      (coneIso φ m).hom ≫ fixedMap φ ψ m f hf := by
  unfold fibreSquare fixedMap fibreMap coneIso
  have h := (reduceMap_comp m _ _).symm.trans ((congrArg (reduceMap m)
    (one_sub_square _ hf)).trans (reduceMap_comp m _ _))
  have k : (FiniteFixed.reduction m).map φ ≫ (FiniteFixed.reduction m).map f =
      (FiniteFixed.reduction m).map f ≫ (FiniteFixed.reduction m).map ψ := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  exact coneSquare (reduce_sub φ m) (reduce_sub ψ m) h (one_sub_square _ k)
    (rfl : reduceMap m f = (FiniteFixed.reduction m).map f)

private theorem cone_step (p M m : ℕ) (hm : M = m * p) (h : M * 1 = p * m) :
    fibreStep p M m hm (𝟙 _ - φ) ≫ (coneIso φ m).hom =
      (coneIso φ M).hom ≫ FixedNatural.finiteCoefficient φ h := by
  subst M
  have e : coeffStep p m K = (coefficientMap h).app K := by
    dsimp only [coeffStep, coefficientMap]
    congr 1
    exact (one_smul ℕ (𝟙 K)).symm
  unfold fibreStep finiteFibreStep coneIso FixedNatural.finiteCoefficient fibreMap
  exact coneSquare (reduce_sub φ (m * p)) (reduce_sub φ m)
    (reduceMap_step p m (𝟙 K - φ)) (FiniteFixed.sub_comm _ _ _ ((coefficientMap h).naturality φ)) e

end Cone

section Values

open ArtinSchreier

private theorem valueMap_eq {A B : CosimplicialObject CommRingCat.{u}} (a : A ⟶ A) (b : B ⟶ B)
    (t : A ⟶ B) (h : a ≫ t = t ≫ b) (m : ℕ)
    (k : cochains.map a ≫ cochains.map t = cochains.map t ≫ cochains.map b) :
    FixedNatural.valueMap a b t h m =
      FiniteFixed.lift.map (fixedMap _ _ m _ k) := by
  apply (cancel_epi (FixedNatural.finiteIso (cochains.map a) m).hom).mp
  rw [← FixedNatural.value_natural, Choices.induced_eq a b t h k]
  exact FixedNatural.finite_natural _ _ _ k m

private theorem mapSquare {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B X Y : C} {a : A ⟶ B} {b : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y} (h : a ≫ g = f ≫ b) :
    G.map a ≫ G.map g = G.map f ≫ G.map b :=
  (G.map_comp a g).symm.trans ((congrArg G.map h).trans (G.map_comp f b))

end Values

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
    {o : P.obj.prism.Orientation}
    (V : EtaleLaurentChart X o)

local notation:max "η" A:arg => GenericNatural.fibre (Subtype.val p) (CommRingCat.of (LaurentChart.ring (EtaleLaurentChart.chart A)))
local notation:max "et" A:arg r:arg => EtaleCoefficients.value (η A) ((Subtype.val p) ^ r)
local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- The two marked comparisons agree by uniqueness under the tilted constants. -/
theorem fromGeneric_eq (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    FixedNatural.fromGeneric P.obj.prism V.chart.ring o.ideal_eq hp.bijective r =
      markedComparison P.obj.prism V.chart.ring o.ideal_eq hp.bijective r :=
  Iso.ext (spanComparison_unique _ _ _ _ (FixedNatural.fromGeneric_under _ _ _ _))

/-- The two orders of writing reduction of one minus Frobenius agree by additivity. -/
def valueIso (r : ℕ+) :
    Q.obj (affineValue V.chart.laurent r) ≅
      FixedNatural.value V.chart.laurent.frob (p.val ^ r.val) :=
  FiniteFixed.lift.mapIso (coneIso (affineLaurentFrobenius V.chart.laurent) _)

theorem valueIso_step (r : ℕ+) :
    Q.map (affineStep V.chart.laurent r) ≫ (valueIso V r).hom =
      (valueIso V (r + 1)).hom ≫ FiniteFixed.lift.map
        (FixedNatural.finiteCoefficient (ArtinSchreier.cochains.map V.chart.laurent.frob)
          (adjacent_powers p.val r.val)) := by
  have h := mapSquare FiniteFixed.lift.{u}
    (cone_step (affineLaurentFrobenius V.chart.laurent) p.val _ _ (pow_succ p.val r.val)
      (adjacent_powers p.val r.val))
  exact h

/-- Paper: Complete (II.3.8.4.4), p. 211. The map from étale cochains to finite Laurent fixed
points through the common marked generic sections. -/
@[expose] def etaleToValue (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    et V r ≅ FixedNatural.value V.chart.laurent.frob (p.val ^ r) :=
  have := V.smooth
  GenericNatural.etaleComparison P.obj.prism V.chart.ring hp.bijective r ≪≫
    FixedNatural.endpoint P.obj.prism o.ideal_eq P.property hp.bijective V.chart.laurent r

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The actual presheaf value on an étale
Laurent chart compared with the small étale cochains of its punctured completion. -/
@[expose] def comparison (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (presheafValues P X r).obj (op (affineModel V.chart.toTarget)) ≅ et V r.val :=
  (etaleComparisonNat X o hp r).app (op V) ≪≫ valueIso V r ≪≫ (etaleToValue V hp r.val).symm

section

variable {C : Type*} [Category* C] {A B D E F G H I : C}

private theorem paste {x : A ⟶ D} {y : B ⟶ E} {z : F ⟶ G}
    {a : A ⟶ B} {b : D ⟶ E} {c : B ⟶ F} {d : E ⟶ G}
    (h : x ≫ b = a ≫ y) (k : y ≫ d = c ≫ z) :
    x ≫ b ≫ d = (a ≫ c) ≫ z := by
  rw [← assoc, h, assoc, k, assoc]

private theorem assemble_iff {x : A ⟶ D} {y : B ⟶ E} {z : F ⟶ G}
    (a : A ≅ B) {b : D ⟶ E} (c : B ≅ F) {d : E ⟶ G} (i : H ≅ F) (j : I ≅ G) (w : H ⟶ I)
    (h : x ≫ b = a.hom ≫ y) (k : y ≫ d = c.hom ≫ z) :
    x ≫ b ≫ d ≫ j.inv = (a.hom ≫ c.hom ≫ i.inv) ≫ w ↔ w ≫ j.hom = i.hom ≫ z := by
  rw [← assoc b, ← assoc, paste h k, assoc, assoc, assoc, cancel_epi, assoc, cancel_epi,
    ← cancel_mono j.hom, assoc, Iso.inv_hom_id, comp_id, assoc, Iso.eq_inv_comp]
  exact eq_comm

end

theorem etaleToValue_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    EtaleCoefficients.transitionMap (η V) p.val (Nat.le_succ r) ≫ (etaleToValue V hp r).hom =
      (etaleToValue V hp (r + 1)).hom ≫ FiniteFixed.lift.map
        (FixedNatural.finiteCoefficient (ArtinSchreier.cochains.map V.chart.laurent.frob)
          (adjacent_powers p.val r)) := by
  have := V.smooth
  exact paste (GenericNatural.etaleComparison_step P.obj.prism V.chart.ring hp.bijective r)
    (FixedNatural.endpoint_coefficients P.obj.prism o.ideal_eq P.property hp.bijective
      V.chart.laurent (adjacent_powers p.val r))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Reduction of the actual presheaf
value corresponds to the small étale transition. -/
theorem comparison_step (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    Q.map (presheafStep P X (affineModel V.chart.toTarget) r) ≫ (comparison V hp r).hom =
      (comparison V hp (r + 1)).hom ≫
        EtaleCoefficients.transitionMap (η V) p.val (Nat.le_succ r.val) := by
  exact (assemble_iff (affineComparison V.chart.toTarget V.chart.laurent hp (r + 1))
    (valueIso V (r + 1)) (etaleToValue V hp (r.val + 1)) (etaleToValue V hp r.val) _
    (affineComparison_step V.chart.toTarget V.chart.laurent hp r) (valueIso_step V r)).mpr
      (etaleToValue_step V hp r.val)

section Maps

variable {W : EtaleLaurentChart X o}
    {g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget}
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op)

/-- Every lift of an arbitrary formal map gives the finite fixed map
on its actual Laurent diagram. -/
theorem valueIso_natural (r : ℕ+) :
    Q.map (affineValueRestriction α V.chart.laurent W.chart.laurent r) ≫ (valueIso W r).hom =
      (valueIso V r).hom ≫ FixedNatural.valueMap _ _ _
        (laurentChange_frob α V.chart.laurent W.chart.laurent) (p.val ^ r.val) := by
  have h := mapSquare FiniteFixed.lift.{u}
    (cone_natural _ _ (p.val ^ r.val) _ (affineRestriction_frob α V.chart.laurent W.chart.laurent))
  rw [valueMap_eq _ _ _ _ _ (by rw [← Functor.map_comp, laurentChange_frob, Functor.map_comp])]
  exact h

/-- Naturality of the comparison for a formal restriction is equivalent to one
square on the original Laurent cochains, for any choice of lift. -/
theorem comparison_natural_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (w : et V r.val ⟶ et W r.val) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ w ↔
    w ≫ (etaleToValue W hp r.val).hom = (etaleToValue V hp r.val).hom ≫
      FixedNatural.valueMap _ _ _ (laurentChange_frob α V.chart.laurent W.chart.laurent)
        (p.val ^ r.val) :=
  assemble_iff (affineComparison V.chart.toTarget V.chart.laurent hp r) (valueIso V r)
    (etaleToValue V hp r.val) (etaleToValue W hp r.val) w
    (affineComparison_natural α V.chart.laurent W.chart.laurent hp r)
    (valueIso_natural V α r)

end Maps

section Squares

variable {C : Type*} [Category* C] {A B D E F G H I : C}

private theorem compareSquare (i : A ≅ B) (j : D ≅ E) (k : B ≅ F) (l : E ≅ G)
    (m : F ≅ H) (n : G ≅ I) (x : A ⟶ D) (y : B ⟶ E) (z : F ⟶ G) (w : H ⟶ I)
    (hx : x ≫ j.hom = i.hom ≫ y) (hw : z ≫ n.hom = m.hom ≫ w) :
    x ≫ (j ≪≫ l ≪≫ n).hom = (i ≪≫ k ≪≫ m).hom ≫ w ↔
      y ≫ l.hom = k.hom ≫ z := by
  simp only [Iso.trans_hom, assoc, ← hw]
  rw [← assoc, hx, assoc, cancel_epi, ← assoc, ← assoc, cancel_mono]

private theorem underSpan (i : A ≅ B) (j : D ≅ E) (x : A ⟶ D) (y : B ⟶ E)
    (a : F ⟶ A) (b : G ⟶ D) (c : F ⟶ B) (d : G ⟶ E) (z : F ⟶ G)
    [Epi a] (ha : a ≫ i.hom = c) (hb : b ≫ j.hom = d) (hz : z ≫ b = a ≫ x) :
    x ≫ j.hom = i.hom ≫ y ↔ z ≫ d = c ≫ y := by
  rw [← cancel_epi a, ← assoc, ← hz, assoc, hb, ← assoc, ha]

end Squares

section Smooth

variable {W : EtaleLaurentChart X o} (f : V.chart.ring ⟶ W.chart.ring)
  (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ FixedNatural.forgetMark f)

/-- For genuine smooth algebra maps the remaining square is independent of the lift.
It compares the generic restriction on tilted constants with the fixed restriction
computed on the target Čech terms. -/
theorem smooth_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    GenericNatural.etaleMap P.obj.prism f r ≫ (etaleToValue W hp r).hom =
      (etaleToValue V hp r).hom ≫ FixedNatural.valueMap _ _ _
        (FixedNatural.laurent_comm f a V.chart.laurent W.chart.laurent) (p.val ^ r) ↔
    GenericNatural.constantsMap P.obj.prism o.ideal_eq hp.bijective f r ≫
        (red r).map (ResidueFibre.restriction p W.chart.ring o.gen) =
      (red r).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
        FixedNatural.markedRestriction P.obj.prism f W.chart.cech o.ideal_eq hp.bijective r := by
  have := V.smooth
  have := W.smooth
  have := GenericZero.lift_pow (B := V.chart.ring) P.obj.prism o.ideal_eq hp.bijective r
  refine (compareSquare _ _ _ _ _ _ _ _ _ _
    (GenericNatural.etaleComparison_natural P.obj.prism hp.bijective f r)
    (FixedNatural.affine_natural P.obj.prism o.ideal_eq P.property hp.bijective f a
      V.chart.laurent W.chart.laurent r)).trans ?_
  exact underSpan _ _ _ _ _ _ _ _ _
    (FixedNatural.fromGeneric_under P.obj.prism o.ideal_eq hp.bijective r)
    (FixedNatural.fromGeneric_under P.obj.prism o.ideal_eq hp.bijective r)
    (GenericNatural.constantsMap_lift P.obj.prism o.ideal_eq hp.bijective f r)

end Smooth

/-- The change from reduction of the difference to the difference of
reductions transports the strict section with its zero homotopy. -/
theorem valueIso_section (r : ℕ+) :
    let m := p.val ^ r.val
    let z := affineOne V.chart.laurent
    let φ := affineLaurentFrobenius V.chart.laurent
    ∃ h : (FiniteFixed.reduction m).map z ≫
        (𝟙 ((FiniteFixed.reduction m).obj (affineLaurentComplex V.chart.laurent)) - (FiniteFixed.reduction m).map φ) = 0,
      FiniteFixed.lift.map (finiteSection m z (𝟙 _ - φ) (affineOne_fixed V.chart.laurent)) ≫
        (valueIso V r).hom =
      FiniteFixed.lift.map (ResidueFibre.into (ShortComplex.mk _ _ h)) := by
  intro m z φ
  have hx : reduceMap m z ≫ reduceMap m (𝟙 _ - φ) = 0 :=
    ((FiniteFixed.reduction m).map_comp _ _).symm.trans
      ((congrArg (FiniteFixed.reduction m).map (affineOne_fixed V.chart.laurent)).trans
        ((FiniteFixed.reduction m).map_zero _ _))
  have aux {A B : CochainComplex AddCommGrpCat.{u} ℤ}
      {x y : A ⟶ A} (e : x = y) (s : B ⟶ A) (hs : s ≫ x = 0) :
      ResidueFibre.into (ShortComplex.mk s x hs) ≫ (changeCone e).hom =
        ResidueFibre.into (ShortComplex.mk s y (by rw [← e, hs])) := by
    subst y
    exact comp_id _
  refine ⟨(congrArg (reduceMap m z ≫ ·) (reduce_sub φ m).symm).trans hx, ?_⟩
  exact (FiniteFixed.lift.map_comp _ _).symm.trans
    (congrArg FiniteFixed.lift.map (aux (reduce_sub φ m) _ hx))

end Masullo.Foundations.PrismaticSite.NearbyAssembly
