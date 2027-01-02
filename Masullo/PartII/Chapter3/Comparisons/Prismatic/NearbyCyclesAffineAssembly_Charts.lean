module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Constants
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Laws
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Nerve
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Unit
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# The two functors on the formal étale charts

Complete, Theorem II.3.8.4.1, p. 211. Restriction on the punctured completion
and restriction of markings use the same algebra map into a complete ring.
We also transport the local criterion for the actual descent arrow to the
induced topology on charts. Local bijectivity remains to be proved.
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

section Dense

open NearbyCriterion

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology D) (G : C ⥤ D) [G.Full] [G.Faithful] [G.IsCoverDense J]

private theorem dense_iff {A B : Dᵒᵖ ⥤ AddCommGrpCat.{u}} (t : A ⟶ B) :
    LocallyBijectiveOn J (fun U => ∃ V, G.obj V = U) t ↔
      LocallyBijectiveOn (G.inducedTopology J) (fun _ => True) (Functor.whiskerLeft G.op t) := by
  have lift {U : C} {S : Sieve (G.obj U)} (h : S ∈ J (G.obj U)) :
      S.functorPullback G ∈ G.inducedTopology J U :=
    (G.mem_inducedTopology_iff_of_isCoverDense J _).mpr
      (Functor.IsCoverDense.functorPullback_pushforward_covering ⟨_, h⟩)
  constructor
  · intro h
    constructor
    · intro U _ x hx
      obtain ⟨S, hS, h⟩ := h.injective _ ⟨U, rfl⟩ x hx
      exact ⟨_, lift hS, fun _ f hf => h (G.map f) hf⟩
    · intro U _ y
      obtain ⟨S, hS, h⟩ := h.surjective _ ⟨U, rfl⟩ y
      exact ⟨_, lift hS, fun _ f hf => h (G.map f) hf⟩
  · intro h
    constructor
    · rintro _ ⟨U, rfl⟩ x hx
      obtain ⟨S, hS, h⟩ := h.injective U trivial x hx
      refine ⟨_, (G.mem_inducedTopology_iff_of_isCoverDense J S).mp hS, ?_⟩
      rintro V _ ⟨W, f, g, hf, rfl⟩
      have e : A.map (G.map f).op x = 0 := h f hf
      rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, e, map_zero]
    · rintro _ ⟨U, rfl⟩ y
      obtain ⟨S, hS, h⟩ := h.surjective U trivial y
      refine ⟨_, (G.mem_inducedTopology_iff_of_isCoverDense J S).mp hS, ?_⟩
      rintro V _ ⟨W, f, g, hf, rfl⟩
      obtain ⟨x, hx⟩ := h f hf
      have e : t.app (op (G.obj W)) x = B.map (G.map f).op y := hx
      refine ⟨A.map g.op x, ?_⟩
      rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, ← e]
      exact ConcreteCategory.congr_hom (t.naturality g.op) x

end Dense

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

variable {X : PadicFormalTarget P} {o : P.obj.prism.Orientation}

variable (X o) in
/-- Étale cochains on punctured completions with pullback along every formal arrow. -/
@[expose] def etaleValues (r : ℕ) :
    (EtaleLaurentChart X o)ᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{u+1} where
  obj V := EtaleCoefficients.value
    (GenericNatural.fibre p.val (CommRingCat.of V.unop.chart.ring)) (p.val ^ r)
  map f := formalMap ((etaleCharts X o).map f.unop).left r
  map_id _ := formalMap_id r
  map_comp f g := formalMap_comp ((etaleCharts X o).map g.unop).left
    ((etaleCharts X o).map f.unop).left r

variable (X o) in
/-- Reduction commutes with restriction on the whole chart category. -/
def etaleStep (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    etaleValues X o (r + 1) ⟶ etaleValues X o r where
  app V := EtaleCoefficients.transitionMap
    (GenericNatural.fibre p.val (CommRingCat.of V.unop.chart.ring)) p.val (Nat.le_succ r)
  naturality _ _ f := (formalMap_transition hp ((etaleCharts X o).map f.unop).left _).symm

variable (X o) in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The local tests for the actual
descent arrow may use covers entirely within the Laurent chart category. -/
theorem fixedDescent_iff (hs : SmoothPadic P X) (r : ℕ+) :
    IsIso (fixedDescent P X hs r o) ↔ ∀ n : ℤ, NearbyCriterion.LocallyBijectiveOn
      ((etaleCharts X o).inducedTopology (JEt X)) (fun _ => True)
      (Functor.whiskerLeft (etaleCharts X o).op (Functor.whiskerLeft (formalModel X).op
        ((DerivedCategory.homologyFunctor _ n).map
          (descentPremap P X (Q.obj (fixedPresheaf P X r)))))) := by
  have := NearbyAffine.etaleCharts_coverDense X o hs
  have : (etaleCharts X o).Full := inferInstanceAs (inducedFunctor (EtaleLaurentChart.toEt (X := X) (o := o))).Full
  have : (etaleCharts X o).Faithful := inferInstanceAs (inducedFunctor (EtaleLaurentChart.toEt (X := X) (o := o))).Faithful
  rw [NearbyAffine.fixedDescent_isIso_iff_charts X o hs]
  exact forall_congr' fun n => dense_iff (JEt X) (etaleCharts X o) _

section Naturality

variable (V W : EtaleLaurentChart X o)

/-- A choice of lift on the formal side only has to satisfy the one square
on Laurent cochains. Equality there is equivalent to equality at every lift. -/
theorem formal_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ formalMap (R := V.chart.ring) (S := W.chart.ring) g.down.left r.val ↔
    formalMap (R := V.chart.ring) (S := W.chart.ring) g.down.left r.val ≫
        (etaleToValue W hp r.val).hom =
      (etaleToValue V hp r.val).hom ≫ FixedNatural.valueMap _ _ _
        (laurentChange_frob α V.chart.laurent W.chart.laurent) (p.val ^ r.val) :=
  comparison_natural_iff V α hp r _

/-- On a genuine map of the smooth algebras the étale map for the formal completion
is the original one. For every algebraic lift it remains to identify the two
restrictions from the tilted constants. -/
theorem completion_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ)
    (f : V.chart.ring ⟶ W.chart.ring)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ FixedNatural.forgetMark f) :
    formalMap ((models P).map f.op) r ≫ (etaleToValue W hp r).hom =
      (etaleToValue V hp r).hom ≫ FixedNatural.valueMap _ _ _
        (FixedNatural.laurent_comm f a V.chart.laurent W.chart.laurent) (p.val ^ r) ↔
    GenericNatural.constantsMap P.obj.prism o.ideal_eq hp.bijective f r ≫
        (derivedReduction (p.val ^ r)).map (ResidueFibre.restriction p W.chart.ring o.gen) =
      (derivedReduction (p.val ^ r)).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
        FixedNatural.markedRestriction P.obj.prism f W.chart.cech o.ideal_eq hp.bijective r := by
  rw [formalMap_algebra f]
  exact smooth_iff V f a hp r

/-- The actual constant map on the small étale site, as a natural section
of the functor on all formal arrows. -/
def etaleUnits (X : PadicFormalTarget P) (o : P.obj.prism.Orientation) (r : ℕ) :
    (Functor.const _).obj ((derivedReduction (p.val ^ r)).obj FixedNatural.scalar.{u}) ⟶
      etaleValues X o r where
  app U := GenericNatural.etaleOne P.obj.prism U.unop.chart.ring r
  naturality _ _ f := (id_comp _).trans
    (formalMap_one ((etaleCharts X o).map f.unop).left r).symm

/-- Sufficient unit equations, one on the finite scalar cone and one on the
integral comparisons after reduction. The conclusion uses the specified map
of constant cochains. -/
theorem comparison_unit_of (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) [NeZero (p.val ^ r.val)]
    (hcone : laurentOne V r = FixedNatural.valueOne V.chart.laurent.frob (p.val ^ r.val))
    (hmark : GenericNatural.constantsOne P.obj.prism V.chart.ring o.ideal_eq hp.bijective r.val ≫
      (derivedReduction (p.val ^ r.val)).map (ResidueFibre.restriction p V.chart.ring o.gen) =
      (derivedReduction (p.val ^ r.val)).map
        (FixedNatural.markedOne (FixedNatural.model p V.chart.ring o.gen))) :
    (evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategory.map (fixedUnit P X r) ≫
        (evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategoryFactors.hom.app _ ≫
          (comparison V hp r).hom =
      ((evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategorySingleFunctor 0).hom.app
          ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))) ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X (affineModel V.chart.toTarget))
          (p.val ^ r.val)).inv ≫ (scalarCone (p.val ^ r.val)).inv ≫
          GenericNatural.etaleOne P.obj.prism V.chart.ring r.val := by
  have := V.smooth
  apply (comparison_unit_iff V hp r).mpr
  refine hcone.trans (Eq.trans ?_ (etaleToValue_one V hp r.val).symm)
  exact (FixedNatural.affine_one P.obj.prism o.ideal_eq P.property hp.bijective
    V.chart.laurent r.val (FixedNatural.model p V.chart.ring o.gen)).symm.trans
    ((congrArg (· ≫ _) hmark.symm).trans (assoc _ _ _))

end Naturality

section Assembly

variable (V W : EtaleLaurentChart X o)

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- The path through the generic fibre equals the fixed restriction of constants. -/
theorem constantsIso_under (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ) :
    letI := V.smooth
    (constantsIso o hp V.chart.ring r).hom ≫ (etaleToValue V hp r).hom =
      (red r).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
        (FixedNatural.affine P.obj.prism o.ideal_eq P.property hp.bijective V.chart.laurent r).hom := by
  have := V.smooth
  rw [constantsIso, etaleToValue, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    assoc, Iso.inv_hom_id_assoc, asIso_hom]
  exact FixedNatural.endpoint_under P.obj.prism o.ideal_eq P.property hp.bijective V.chart.laurent r

/-- For every formal arrow and every lift, compatibility of the two assembled
comparisons reduces to the single square under the integral constants. -/
theorem formalMarked_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ) (g : target P W.chart.ring ⟶ target P V.chart.ring)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ pullTests g) :
    formalMap g r ≫ (etaleToValue W hp r).hom =
      (etaleToValue V hp r).hom ≫ FixedNatural.valueMap _ _ _
        (formalLaurent_comm g a V.chart.laurent W.chart.laurent) (p.val ^ r) ↔
    formalConstants o hp g r ≫
        (red r).map (ResidueFibre.restriction p W.chart.ring o.gen) =
      (red r).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
        formalMarked g W.chart.cech o.ideal_eq hp r := by
  have := V.smooth
  have := W.smooth
  have h := formalConstants_spec o hp g r
  rw [← cancel_epi (constantsIso o hp V.chart.ring r).hom, ← assoc, h, assoc,
    constantsIso_under W, ← assoc (constantsIso o hp V.chart.ring r).hom, constantsIso_under V,
    assoc, ← formalAffine g a o.ideal_eq hp V.chart.laurent W.chart.laurent r,
    ← assoc, ← assoc, cancel_mono]

private theorem value_congr {A B : CosimplicialObject CommRingCat.{u}} {a : A ⟶ A} {b : B ⟶ B}
    {s t : A ⟶ B} {hs : a ≫ s = s ≫ b} {ht : a ≫ t = t ≫ b} (h : s = t) (m : ℕ) :
    FixedNatural.valueMap _ _ _ hs m = FixedNatural.valueMap _ _ _ ht m := by
  subst t
  rfl

/-- To relate a site lift and a lift of marked charts it suffices to check the
latter on the unlocalized Čech rings. No choice of denominator enters the square. -/
theorem comparisonFormal_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (r : ℕ+)
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ pullTests g.down.left)
    (hl : ∀ i z, ((formalLaurent g.down.left a V.chart.laurent W.chart.laurent).app i).hom
        (V.chart.laurent.loc i z) = W.chart.laurent.loc i (ringChange α i z)) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ formalMap (R := V.chart.ring) (S := W.chart.ring) g.down.left r.val ↔
    formalConstants o hp g.down.left r.val ≫
        (red r.val).map (ResidueFibre.restriction p W.chart.ring o.gen) =
      (red r.val).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
        formalMarked g.down.left W.chart.cech o.ideal_eq hp r.val := by
  have h : laurentChange α V.chart.laurent W.chart.laurent =
      formalLaurent g.down.left a V.chart.laurent W.chart.laurent :=
    NatTrans.ext (funext fun i => CommRingCat.hom_ext
      (laurent_hom_ext V.chart.laurent i fun z =>
        (laurentMap_loc α V.chart.laurent W.chart.laurent i z).trans (hl i z).symm))
  rw [formal_iff V W hp r g α, value_congr (hs := laurentChange_frob α _ _)
    (ht := formalLaurent_comm g.down.left a _ _) h]
  exact formalMarked_iff V W hp r _ a

/-- The only localization formula needed from the orbit isomorphism is its
value on integral elements. The lift itself comes from the site map. -/
theorem siteLift_loc
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op)
    (hl : ∀ (U : EtaleLaurentChart X o) i z,
      ((Global.orbitIso U.chart.laurent).hom.app i).hom (U.chart.laurent.loc i z) =
        (Choices.canonical (U.chart.cech.point i) o.gen).loc z)
    (i : SimplexCategory) (z : V.chart.cech.rings.obj i) :
    ((formalLaurent g.down.left (siteLift α) V.chart.laurent W.chart.laurent).app i).hom
        (V.chart.laurent.loc i z) = W.chart.laurent.loc i (ringChange α i z) := by
  let F := Global.orbitIso V.chart.laurent
  let G := Global.orbitIso W.chart.laurent
  have h : formalLaurent g.down.left (siteLift α) V.chart.laurent W.chart.laurent ≫ G.hom =
      F.hom ≫ Functor.whiskerRight (siteLift α) (Coherent.coefficients p V.chart.ring o.gen) := by
    unfold formalLaurent
    erw [assoc, assoc, Iso.inv_hom_id, comp_id]
    rfl
  apply (ConcreteCategory.bijective_of_isIso (G.hom.app i)).injective
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h i) (V.chart.laurent.loc i z)
  simp only [NatTrans.comp_app, CommRingCat.comp_apply] at e
  refine e.trans ?_
  refine (congrArg (Choices.changeRing (p := p) o.gen ((siteLift α).app i).val)
    (hl V i z)).trans ?_
  refine (Choices.changeRing_loc (V.chart.cech.point i)
    (pullMark g.down.left (W.chart.cech.point i)) o.gen ((siteLift α).app i).val z).trans ?_
  exact (congrArg (Choices.canonical (W.chart.cech.point i) o.gen).loc
    (siteLift_apply α i z)).trans (hl W i _).symm

/-- For a map of the smooth algebras compare the presheaf square with the
algebraic square for *any* lift. The site lift and the algebra lift need
not have the same underlying maps. -/
theorem comparisonSmooth_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    (f : V.chart.ring ⟶ W.chart.ring)
    (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget)
    (hg : g.down.left = (models P).map f.op)
    (α : siteNerve V.chart.toTarget V.chart.cech ⟶
      siteNerve W.chart.toTarget W.chart.cech ⋙ (siteMap g.down.left).op)
    (a : Coherent.chart V.chart.cech ⟶ Coherent.chart W.chart.cech ⋙ FixedNatural.forgetMark f)
    (hl : ∀ (U : EtaleLaurentChart X o) i z,
      ((Global.orbitIso U.chart.laurent).hom.app i).hom (U.chart.laurent.loc i z) =
        (Choices.canonical (U.chart.cech.point i) o.gen).loc z) :
    Q.map (presheafRestriction P X g r) ≫ (comparison W hp r).hom =
      (comparison V hp r).hom ≫ GenericNatural.etaleMap P.obj.prism f r.val ↔
    GenericNatural.etaleMap P.obj.prism f r.val ≫ (etaleToValue W hp r.val).hom =
      (etaleToValue V hp r.val).hom ≫ FixedNatural.valueMap _ _ _
        (FixedNatural.laurent_comm f a V.chart.laurent W.chart.laurent) (p.val ^ r.val) := by
  have := V.smooth
  have q := comparisonFormal_iff V W hp r g α (siteLift α) (siteLift_loc V W g α hl)
  erw [hg, formalMap_algebra f, formalConstants_algebra o hp f,
    formalMarked_algebra f o.ideal_eq hp V.chart.laurent W.chart.laurent] at q
  exact q.trans (smooth_iff V f a hp r.val).symm

variable (X o) in
/-- Chartwise assembly as a natural isomorphism, conditional on the localization
and constants squares. One compatible pair of lifts per arrow suffices. -/
@[expose] def comparisonNat (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    (hl : ∀ (U : EtaleLaurentChart X o) i z,
      ((Global.orbitIso U.chart.laurent).hom.app i).hom (U.chart.laurent.loc i z) =
        (Choices.canonical (U.chart.cech.point i) o.gen).loc z)
    (hc : ∀ (V W : EtaleLaurentChart X o)
      (g : affineModel W.chart.toTarget ⟶ affineModel V.chart.toTarget),
      formalConstants o hp g.down.left r.val ≫
          (red r.val).map (ResidueFibre.restriction p W.chart.ring o.gen) =
        (red r.val).map (ResidueFibre.restriction p V.chart.ring o.gen) ≫
          formalMarked g.down.left W.chart.cech o.ideal_eq hp r.val) :
    (etaleCharts X o ⋙ formalModel X).op ⋙ presheafValues P X r ≅ etaleValues X o r.val :=
  NatIso.ofComponents (fun V => comparison V.unop hp r) (by
    intro U Z f
    let g : affineModel Z.unop.chart.toTarget ⟶ affineModel U.unop.chart.toTarget :=
      (formalModel X).map ((etaleCharts X o).map f.unop)
    let α := (nonempty_nerveMap (siteNerve_isNerve U.unop.chart.toTarget U.unop.chart.cech)
      (siteNerve Z.unop.chart.toTarget Z.unop.chart.cech ⋙ (siteMap g.down.left).op)).some
    exact (comparisonFormal_iff U.unop Z.unop hp r g α (siteLift α)
      (siteLift_loc U.unop Z.unop g α hl)).mpr (hc U.unop Z.unop g))

end Assembly

end Masullo.Foundations.PrismaticSite.NearbyAssembly

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

section

open CategoryTheory Opposite TauCeti NearbyCoverage
open Masullo.ADIV.PrimeComparison Masullo.ADIV.Interpolation.NearbyCycles.Descent
attribute [local instance] HasDerivedCategory.standard

universe u

/-- The component of reduction is the quotient on small étale sections. -/
theorem etaleStep_app {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ)
    (V : (EtaleLaurentChart X o)ᵒᵖ) :
    (etaleStep X o hp r).app V = EtaleCoefficients.transitionMap
      (GenericNatural.fibre p.val (CommRingCat.of V.unop.chart.ring)) p.val (Nat.le_succ r) := by
  rfl

end

end Masullo.Foundations.PrismaticSite.NearbyAssembly
