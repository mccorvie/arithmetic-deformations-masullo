module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Unit

/-!
# The Laurent unit on the two cones

Complete II.3.8.4.1, p. 211. Compute the integral fixed section on the
vertex of the Laurent diagram and transport it through derived reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory HomologicalComplex AlgebraicTopology
open ComplexShape (embeddingUpNat)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

section

attribute [local implicit_reducible] mappingCocone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive]
local notation "H" => G.mapHomologicalComplex (ComplexShape.up ℤ)

private theorem into_f (S : ShortComplex (CochainComplex C ℤ)) (q : ℤ) :
    (ResidueFibre.into S).f q = S.f.f q ≫ (mappingCocone.inl S.g).v q q (add_zero q) := by
  rw [← comp_id ((ResidueFibre.into S).f q), ← mappingCocone.id_X S.g q (q + -1) rfl]
  simp [ResidueFibre.into, Preadditive.comp_add, ← assoc]

private theorem map_inl {K : CochainComplex C ℤ} (a : K ⟶ K) (q : ℤ) :
    G.map ((mappingCocone.inl a).v q q (add_zero q)) ≫ (FixedNatural.mapCone G a).hom.f q =
      (mappingCocone.inl ((H).map a)).v q q (add_zero q) := by
  have h : (FixedNatural.mapCone G a).hom.f q =
      (mappingCone.mapHomologicalComplexIso a G).hom.f (q + -1) := id_comp _
  rw [h]
  simp [mappingCocone.inl, HomComplex.Cochain.rightShift_v (n := -1) _ _ _ _ q _ _ (q + -1) rfl,
    Preadditive.comp_add, mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq a G (q + -1) q (by omega), ← G.map_comp_assoc]

private theorem into_row {K Z : CochainComplex C ℤ} {L W : CochainComplex D ℤ}
    {a : K ⟶ K} {b : L ⟶ L} {z : Z ⟶ K} {w : W ⟶ L}
    (hz : z ≫ a = 0) (hw : w ≫ b = 0) (s : W ⟶ (H).obj Z) (i : (H).obj K ⟶ L)
    (hi : (H).map a ≫ i = i ≫ b) (e : s ≫ (H).map z ≫ i = w) :
    s ≫ (H).map (ResidueFibre.into (ShortComplex.mk z a hz)) ≫
      (FixedNatural.mapCone G a).hom ≫ (mappingCone.map _ _ i i hi)⟦(-1 : ℤ)⟧' =
    ResidueFibre.into (ShortComplex.mk w b hw) := by
  let S := ShortComplex.mk ((H).map z) ((H).map a)
    (((H).map_comp z a).symm.trans ((congrArg (H).map hz).trans ((H).map_zero _ _)))
  have hs : (H).map (ResidueFibre.into (ShortComplex.mk z a hz)) ≫
      (FixedNatural.mapCone G a).hom = ResidueFibre.into S := by
    refine hom_ext _ _ fun q => ?_
    change G.map ((ResidueFibre.into _).f q) ≫ _ = _
    rw [into_f, into_f, G.map_comp, assoc]
    exact congrArg (G.map (z.f q) ≫ ·) (map_inl G a q)
  let T := ShortComplex.mk w b hw
  let R := ShortComplex.mk (s ≫ (H).map z) ((H).map a)
    ((assoc _ _ _).trans ((congrArg (s ≫ ·) S.zero).trans comp_zero))
  have hr : s ≫ ResidueFibre.into S = ResidueFibre.into R := by
    refine hom_ext _ _ fun q => ?_
    rw [comp_f, into_f, into_f]
    exact (assoc _ _ _).symm
  let f : R ⟶ T := ShortComplex.homMk (𝟙 _) i i
    ((assoc _ _ _).trans (e.trans (id_comp w).symm)).symm hi.symm
  erw [← assoc _ (FixedNatural.mapCone G a).hom, hs, ← assoc, hr]
  exact (ResidueFibre.into_natural f).trans (id_comp _)

end

section

private theorem vertex (A : CommRingCat.{u}) :
    liftIntegers.hom ≫ AddCommGrpCat.uliftFunctor.{u+1,u}.map (sendOne (G := AddCommGrpCat.of A) (1 : A)) =
      FixedNatural.one A := by
  refine (eq_sendOne _).trans (Eq.trans (congrArg sendOne ?_) (eq_sendOne _).symm)
  refine Eq.trans ?_ (FixedNatural.one_value A).symm
  exact congrArg ULift.up (one_zsmul (1 : A))

private theorem row_section {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasCoproducts.{0} D] (G : C ⥤ D) [G.Additive] {Z : C} {W : D} (b : W ⟶ G.obj Z)
    {K : CochainComplex C ℕ} {L : CochainComplex D ℕ} (z : Z ⟶ K.X 0) (hz : z ≫ K.d 0 1 = 0)
    (w : (single₀ _).obj W ⟶ L)
    (i : (G.mapHomologicalComplex (.up ℤ)).obj (K.extend embeddingUpNat) ⟶ L.extend embeddingUpNat)
    (j : G.obj (K.X 0) ⟶ L.X 0) (e : embeddingUpNat.f 0 = (0 : ℤ))
    (hi : i.f 0 ≫ (L.extendXIso embeddingUpNat e).hom =
      G.map (K.extendXIso embeddingUpNat e).hom ≫ j)
    (h : b ≫ G.map z ≫ j = w.f 0) :
    (singleExt _).hom.app W ≫ (CochainComplex.singleFunctor _ 0).map b ≫
      (singleValue G Z).inv ≫ (G.mapHomologicalComplex (.up ℤ)).map (zeroSection K z hz) ≫ i =
      extendMap w embeddingUpNat := by
  apply (Iso.eq_inv_comp ((singleExt _).app W)).mp
  apply from_single_hom_ext
  have h₁ : (singleValue G Z).inv.f 0 =
      (singleObjXSelf (.up ℤ) 0 (G.obj Z)).hom ≫ G.map (singleObjXSelf (.up ℤ) 0 Z).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  have hw : w.f 0 ≫ L.d 0 1 = 0 := by
    erw [w.comm, HomologicalComplex.single_obj_d, zero_comp]
  erw [zeroSection_eq w hw, comp_f, comp_f, comp_f, single_map_f_self, h₁,
    Functor.mapHomologicalComplex_map_f, zeroSection_f z hz e, zeroSection_f _ _ e]
  rw [← cancel_mono (L.extendXIso embeddingUpNat e).hom]
  simp only [Functor.map_comp, assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id, hi]
  erw [← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, id_comp,
    ← G.map_comp_assoc (K.extendXIso embeddingUpNat e).inv, Iso.inv_hom_id, G.map_id, id_comp, id_comp, h]
  exact (id_comp _).symm

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (x : target P R ⟶ X)
  {D : RelativeCech p R} {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)

/-- The integral Laurent class, before applying the coefficient cone.
The comparison of universes sends its vertex to the fixed cocycle. -/
theorem fixedOne_eq_affine :
    FixedNatural.fixedOne E.frob =
      Q.map ((singleExt _).hom.app FixedNatural.integers.{u} ≫ (liftSingle x).hom) ≫
        FiniteFixed.lift.map (ResidueFibre.into (ShortComplex.mk _ _ (affineOne_fixed E))) := by
  let G := AddCommGrpCat.uliftFunctor.{u+1,u}
  let H := G.mapHomologicalComplex (.up ℤ)
  let s := (singleExt _).hom.app FixedNatural.integers.{u} ≫ (liftSingle x).hom
  obtain ⟨i, hi, h, hiQ⟩ := FixedNatural.universeIso_eq E.frob
  have hw : s ≫ H.map (affineOne E) ≫ i =
      extendMap (FixedNatural.cocycle E.rings) embeddingUpNat := by
    dsimp only [s, liftSingle, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    erw [assoc, assoc]
    refine row_section G liftIntegers.hom _ (one_cocycle E) (FixedNatural.cocycle E.rings)
      i (𝟙 _) rfl (hi.trans (comp_id _).symm) ?_
    erw [comp_id, FixedNatural.cocycle_zero]
    exact vertex _
  apply (cancel_mono (FixedNatural.universeIso E.frob).hom).mp
  rw [FixedNatural.fixedOne_eq, FixedNatural.sectionOf_eq, hiQ]
  dsimp only [FiniteFixed.lift, Functor.comp_map]
  erw [assoc, ← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (into_row G (affineOne_fixed E) _ s i h hw).symm

/-- Reduction of the integral section in the small coefficient universe,
followed by the inverse signed interchange of cones. -/
theorem valueOne_eq_affine (m : ℕ) :
    FixedNatural.valueOne E.frob m =
      (derivedReduction m).map
        (Q.map ((singleExt _).hom.app FixedNatural.integers.{u} ≫ (liftSingle x).hom)) ≫
      (FixedNatural.scalarIso AddCommGrpCat.uliftFunctor.{u+1,u} _ m).hom ≫
      FiniteFixed.lift.map ((FiniteFixed.reduction m).map
        (ResidueFibre.into (ShortComplex.mk _ _ (affineOne_fixed E)))) ≫
      FiniteFixed.lift.map (fibreIso (affineLaurentFrobenius E) m).inv := by
  have h := FixedNatural.scalar_map AddCommGrpCat.uliftFunctor.{u+1,u}
    (ResidueFibre.into (ShortComplex.mk _ _ (affineOne_fixed E))) m
  unfold FixedNatural.valueOne FixedNatural.finiteIso
  erw [fixedOne_eq_affine x E, Functor.map_comp, Iso.trans_hom, assoc,
    ← assoc _ (FixedNatural.scalarIso _ _ _).hom, h, assoc]
  rfl

end

section

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
    {o : P.obj.prism.Orientation} (V : EtaleLaurentChart X o)

/-- The affine unit in the same scalar coordinates as the integral section.
Here one first reduces the cocycle and then inserts it into the fibre. -/
theorem laurentOne_eq_affine (r : ℕ+) :
    let m := p.val ^ r.val
    let z := affineOne V.chart.laurent
    let φ := affineLaurentFrobenius V.chart.laurent
    ∃ h : (FiniteFixed.reduction m).map z ≫
        (𝟙 ((FiniteFixed.reduction m).obj (affineLaurentComplex V.chart.laurent)) -
          (FiniteFixed.reduction m).map φ) = 0,
      laurentOne V r =
        (derivedReduction m).map (Q.map ((singleExt _).hom.app FixedNatural.integers.{u} ≫
          (liftSingle V.chart.toTarget).hom)) ≫
        (FixedNatural.scalarIso AddCommGrpCat.uliftFunctor.{u+1,u} _ m).hom ≫
        FiniteFixed.lift.map (ResidueFibre.into (ShortComplex.mk _ _ h)) := by
  intro m z φ
  obtain ⟨h, e⟩ := valueIso_section V r
  refine ⟨h, ?_⟩
  let G := AddCommGrpCat.uliftFunctor.{u+1,u}
  let Z := (CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  have hs := FixedNatural.scalarIso_eq G Z m (scalarValue G m Z)
    (scalarValue_fst G m Z) (scalarValue_snd G m Z)
  have hn := (derivedReductionIso m).hom.naturality (liftSingle V.chart.toTarget).hom
  dsimp only [Functor.comp_map] at hn
  rw [laurentOne_eq]
  unfold affineValueOne
  erw [Q.map_comp, Q.map_comp, assoc, assoc, e]
  let t := (liftSingle V.chart.toTarget).hom
  let a := (singleExt _).hom.app FixedNatural.integers.{u}
  have w := (congrArg (derivedReduction m).map (Q.map_comp a t)).trans
    ((derivedReduction m).map_comp _ _)
  erw [hs, w, assoc, assoc,
    ← assoc ((derivedReduction m).map (Q.map t)) ((derivedReductionIso m).hom.app _), hn, assoc]
  rfl

end

section

variable {C : Type*} [Category* C] [Abelian C] {Z K : CochainComplex C ℤ}

private theorem into_exchange (φ : K ⟶ K) (z : Z ⟶ K) (hz : z ≫ (𝟙 _ - φ) = 0)
    (m : ℕ) (h : (FiniteFixed.reduction m).map z ≫ (𝟙 _ - (FiniteFixed.reduction m).map φ) = 0) :
    ResidueFibre.into (ShortComplex.mk _ _ h) ≫ (fibreIso φ m).hom =
      (FiniteFixed.reduction m).map (ResidueFibre.into (ShortComplex.mk _ _ hz)) := by
  refine hom_ext _ _ fun q => ?_
  have he := fibreIso_inclusions φ m q
  dsimp only at he
  rw [comp_f, into_f]
  apply (mappingCone.ext_from_iff (m • 𝟙 Z) (q+1) q rfl _ _).mpr
  simp [FiniteFixed.reduction, mappingCone.map, into_f]
  exact ⟨congrArg (z.f (q+1) ≫ ·) he.1, congrArg (z.f q ≫ ·) he.2⟩

end

/-- Paper: Complete II.3.8.4.1, p. 211. The actual Laurent presheaf unit
agrees with the reduction of the integral fixed section. -/
theorem hcone {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
    {o : P.obj.prism.Orientation} (V : EtaleLaurentChart X o) (r : ℕ+) :
    laurentOne V r = FixedNatural.valueOne V.chart.laurent.frob (p.val ^ r.val) := by
  obtain ⟨h, e⟩ := laurentOne_eq_affine V r
  have k := into_exchange _ _ (affineOne_fixed V.chart.laurent) (p.val ^ r.val) h
  erw [e, valueOne_eq_affine V.chart.toTarget V.chart.laurent]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← FiniteFixed.lift.map_comp]
  exact congrArg FiniteFixed.lift.map ((Iso.eq_comp_inv _).mpr k)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
