module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionVertices
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# The canonical projections of the uncompleted site

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, p. 202. The projections to the rings
`B^a_{U,V,r}`, their restriction squares for étale maps, and the reductions at the factorial order
`r = (m + 1) p` to joint `(p, I)`-precision `m`. The two cases for `I` are not separated and no
crystalline hypothesis on `I` is used.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u

section Projection

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The derived projection
`RΓ(𝒫_fac(X/A), O_fac) → B^a_{U,V,r}`, for all `(U, V, a, r)` obtained from the one canonical
comparison `precisionComparison` with the full diagram. -/
@[expose] def siteProjection (i : Index f) :
    DerivedCategory.Plus.ι.obj (siteCohomology f N k) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((levelModules f N k).obj i) :=
  precisionProjection (levelFunctor f N k) i

/-- The projections commute with substitutions of labels, simplicial operators and changes of the
factorial order. -/
theorem siteProjection_map {i j : Index f} (g : i ⟶ j) :
    siteProjection f N k i ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      ((levelModules f N k).map g) = siteProjection f N k j :=
  precisionProjection_map (levelFunctor f N k) g

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The projection carries the unit class of
the site to the structure map `A → B^a_{U,V,r}`. -/
theorem siteProjection_unit (i : Index f) :
    DerivedCategory.Plus.ι.map (chartUnitClass (levelFunctor f N k)) ≫ siteProjection f N k i =
      (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.app (ModuleCat.of A A) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
          (ModuleCat.ofHom (Y := (levelModules f N k).obj i)
            (Algebra.linearMap A ((levelFunctor f N k).obj i))) :=
  precisionProjection_unit (levelFunctor f N k) i

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The derived vertex square for an étale map
`π : Y ⟶ X`, at every presentation, simplicial degree and factorial order. -/
theorem siteProjection_restrict (i : Index (π ≫ f)) :
    siteProjection f N k ((restrictIndex π f).obj i) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
          ((levelModulesIso π f N k).inv.app i) =
      DerivedCategory.Plus.ι.map (siteRestriction π f N k) ≫ siteProjection (π ≫ f) N k i :=
  precisionProjection_reindex (restrictIndex π f) (levelFunctorIso N k π f) i

end Projection

section Raised

private theorem pcq_mapped {C D E F : Type*} [Category* C] [Category* D] [Category* E]
    [Category* F] {S : E ⥤ C} {T : F ⥤ D} {P : C ⥤ D} {Q : E ⥤ F}
    (e : S ⋙ P ⟶ Q ⋙ T) {i j : E} (r : i ⟶ j)
    {X Y : C} {x : X ⟶ S.obj i} {y : Y ⟶ S.obj j} {a : X ⟶ Y}
    (h : x ≫ S.map r = a ≫ y) :
    (P.map x ≫ e.app i) ≫ T.map (Q.map r) = P.map a ≫ P.map y ≫ e.app j := by
  have hh : P.map (S.map r) ≫ e.app j = e.app i ≫ T.map (Q.map r) := e.naturality r
  rw [Category.assoc, ← hh, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- The projection `siteProjection` with coefficients lifted to the next universe, as it is used in
`SiteRealization`. -/
@[expose] def raisedProjection (i : Index f) :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).obj
        ((projectionLift A).obj ((levelModules f N k).obj i)) :=
  (raise A).map (siteProjection f N k i) ≫
    ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app _

/-- The lifted projections commute with the arrows of the diagram. -/
theorem raisedProjection_map {i j : Index f} (g : i ⟶ j) :
    raisedProjection f N k i ≫ (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map
      ((projectionLift A).map ((levelModules f N k).map g)) = raisedProjection f N k j :=
  transport_projection ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom
    ((levelModules f N k).map g) (siteProjection_map f N k g)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The derived vertex square after the
universe lift. -/
theorem raisedProjection_restrict (i : Index (π ≫ f)) :
    raisedProjection f N k ((restrictIndex π f).obj i) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map
          ((projectionLift A).map ((levelModulesIso π f N k).inv.app i)) =
      (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫
        raisedProjection (π ≫ f) N k i :=
  pcq_mapped ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom
    ((levelModulesIso π f N k).inv.app i) (siteProjection_restrict π f N k i)

end Raised

section Finite

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J) (M' : MarkedCharts (π ≫ f) N k p J)

local notation "L" => Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory
local notation "v(" i ")" => Functor.obj (Functor.prod (restrictChart π f) (𝟭 SimplexCategory)) i
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "K(" i ")" => Masullo.PartII.Chapter2.Chart.kernel
  (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k K(i))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The necessary restriction square for the
finite reductions, at the factorial order `r = (m + 1) p` and joint precision `m`. -/
theorem raisedProjection_finite (i : L) (m : ℕ) :
    let r := OrderDual.toDual (chartOrder p m)
    let s := DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0
    let q := (chartReduction (π ≫ f) N k p J M' i m).q
    raisedProjection f N k (v(i), r) ≫
        s.map ((projectionLift A).map ((levelModulesIso π f N k).inv.app (i, r))) ≫ s.map q =
      (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫
        raisedProjection (π ≫ f) N k (i, r) ≫ s.map q := by
  intro r s q
  have h := raisedProjection_restrict π f N k (i, r)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.map q) h).trans (Category.assoc _ _ _))

private theorem pcq_transport (i : L) (m : ℕ) (K' : Ideal (MvPolynomial vars(i) A))
    (h : K' = K(i)) :
    let S := AllOrders.adams N vars(i) k K'
    let I := Ideal.map (algebraMap A S) (Ideal.span {(p.val : A)} ⊔ G.I)
    ∃ e : (projectionLift A).obj (ModuleCat.of A (S ⧸ I ^ m)) ≅
        (projectionLift A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)),
      ∀ (x : S) (y : F(i)), x.val = y.val →
        e.hom.hom (ULift.up (Ideal.Quotient.mk _ x)) = ULift.up (Ideal.Quotient.mk _ y) := by
  subst K'
  exact ⟨Iso.refl _, fun x y hxy =>
    congrArg (fun z => ULift.up (Ideal.Quotient.mk _ z)) (Subtype.ext hxy)⟩

private theorem pcq_element (i : L) (K' : Ideal (MvPolynomial vars(i) A)) (h : K' = K(i))
    (x : AllOrders.adams N vars(i) k K') : ∃ y : F(i), x.val = y.val := by
  subst K'
  exact ⟨x, rfl⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The restriction square with both finite
reductions. The quotients of the two Adams algebras of a presentation, formed over `X` and over
`Y`, are identified by the identity on the algebra of fractions, and the reductions of the two
projections at `r = (m + 1) p` correspond under restriction. -/
theorem raisedProjection_quotient (i : L) (m : ℕ) :
    let r := OrderDual.toDual (chartOrder p m)
    let s := DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0
    let q := (chartReduction f N k p J M v(i) m).q
    let q' := (chartReduction (π ≫ f) N k p J M' i m).q
    ∃ e : (projectionLift A).obj (ModuleCat.of A (F(v(i)) ⧸ H(v(i)) ^ m)) ≅
        (projectionLift A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)),
      (∀ (x : F(v(i))) (y : F(i)), x.val = y.val →
        e.hom.hom (ULift.up (Ideal.Quotient.mk _ x)) = ULift.up (Ideal.Quotient.mk _ y)) ∧
      (raisedProjection f N k (v(i), r) ≫ s.map q) ≫ s.map e.hom =
        (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫
          raisedProjection (π ≫ f) N k (i, r) ≫ s.map q' := by
  intro r s q q'
  obtain ⟨e, he⟩ := pcq_transport π f N k p i m K(v(i)) (restrictChart_kernel π f i.1 i.2.len)
  have hq : (projectionLift A).map ((levelModulesIso π f N k).inv.app (i, r)) ≫ q' =
      q ≫ e.hom := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z⟩ := z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hxy⟩ := pcq_element π f N k i K(v(i)) (restrictChart_kernel π f i.1 i.2.len) x
    have h := levelIso_mk N k π f i.1 i.2.len (chartOrder p m) x y hxy
    exact ((congrArg q'.hom (congrArg ULift.up h)).trans
      ((chartReduction (π ≫ f) N k p J M' i m).hq (Ideal.Quotient.mk _ y))).trans
        (((congrArg e.hom.hom ((chartReduction f N k p J M v(i) m).hq
          (Ideal.Quotient.mk _ x))).trans (he x y hxy)).symm)
  refine ⟨e, he, ?_⟩
  have h := raisedProjection_finite π f N k p J M' i m
  refine Eq.trans ?_ h
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((s.map_comp _ _).symm.trans
    ((congrArg s.map hq.symm).trans (s.map_comp _ _))))

end Finite

end Masullo.ADIV.PrimewiseComparisonUncompleted
