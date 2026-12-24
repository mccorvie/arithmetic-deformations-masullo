module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Examples
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Crystalline
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Nearby cycles and the prismatic étale comparison

Complete, Theorem II.3.8.4.1, pp. 210–211. BS, arXiv:1905.08229v4,
Theorem 9.1 and its proof, pp. 71–73.

The comparison starts with the unit on the analytic generic fibre. To extend it
to nearby cycles we isolate the descent of the *target* along the generic fibre.
The descent map is defined here independently of the comparison. In particular
it does not involve the finite constant sheaf or an identification with it.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

attribute [local instance] HasDerivedCategory.standard

universe u
variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Paper: BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, proof of
Theorem 9.1, pp. 71–73. The finite affine presentation of the **punctured** arc
topology on formal models over `X` (strictly finer than the unpunctured arc
topology of BS Definition 8.7). On each complete affine test `t : m(T) ⟶ U`, a
presieve `s` covers if there is a finite family of complete affine models
`m(T' i) ⟶ m(T)` whose composites with `t` factor through `s` and which jointly
lift every punctured rank-one complete `p`-adic valuation point `T ⟶ V` (`p ≠ 0`,
`¬ IsUnit p`) up to injective local extension. These tests are used for descent
only. -/
@[expose] def nearbyArc : GrothendieckTopology (AsSmall.{u+1} (Over X)) :=
  Precoverage.toGrothendieck {
    coverings := fun U => {s |
      ∀ (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)),
        IsAdicComplete (Ideal.span {(p : T)}) T →
        ∀ t : (models P).obj (op T) ⟶ (ULift.down U).left,
        ∃ (n : ℕ)
          (T' : Fin n → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
          (_ : ∀ i, IsAdicComplete (Ideal.span {(p : T' i)}) (T' i))
          (g : ∀ i, T ⟶ T' i),
          (∀ i, ∃ (D : AsSmall.{u+1} (Over X)) (f : D ⟶ U)
            (h : (models P).obj (op (T' i)) ⟶ (ULift.down D).left),
            s f ∧ h ≫ f.down.left = (models P).map (g i).op ≫ t) ∧
          ∀ (V : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
            [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
            (p : V) ≠ 0 → ¬IsUnit (p : V) → IsAdicComplete (Ideal.span {(p : V)}) V →
            ∀ x : T ⟶ V, ∃ (i : Fin n)
              (W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (_ : IsDomain W)
              (_ : ValuationRing W) (_ : Ring.KrullDimLE 1 W) (e : V ⟶ W)
              (y : T' i ⟶ W),
              Function.Injective e.hom ∧ IsLocalHom e.hom ∧
              IsAdicComplete (Ideal.span {(p : W)}) W ∧
              g i ≫ y = x ≫ e} }

/-- Derived arc sheafification followed by derived inclusion. -/
@[expose] def arcSections :=
  (presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory ⋙
    (sheafToPresheaf (nearbyArc X) AddCommGrpCat.{u+1}).rightDerivedFunctor

/-- First impose arc descent, then pass to the analytic étale site. -/
@[expose] def analyticRealization := arcSections X ⋙ (analyticPull X).mapDerivedCategory

/-- Both units in the restriction map. Its components on formal étales
measure descent from the entire analytic étale basis. -/
@[expose] def nearbyRestriction :
    (formalSheaf X).mapDerivedCategory ⟶ analyticRealization X ⋙ RmuStar X :=
  let e := derivedReflection (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})
  let g := derivedReflection (genericAdj X)
  Functor.whiskerRight (e.unit ≫ Functor.whiskerLeft (arcSections X) g.unit)
    (formalSheaf X).mapDerivedCategory

variable (P) (X : PadicFormalTarget P)

/-- The descent map of the fixed points, before any comparison with
constant coefficients. -/
@[expose] def fixedDescent (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    fixedAt P X hs r o ⟶
      (RmuStar X).obj ((analyticRealization X).obj (DerivedCategory.Q.obj (fixedPresheaf P X r))) :=
  (nearbyRestriction X).app (DerivedCategory.Q.obj (fixedPresheaf P X r))

/-- The unit from the constant analytic sheaf to the realization of the
fixed points. The first map is the unit of derived arc sheafification. -/
@[expose] def analyticUnit (r : ℕ+) :
    (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r.val))))) ⟶
    (analyticRealization X).obj (DerivedCategory.Q.obj (fixedPresheaf P X r)) :=
  let N := (modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ r.val)))
  let L := analyticPull X
  let e := derivedReflection (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})
  (L.mapDerivedCategorySingleFunctor 0).inv.app N ≫
    L.mapDerivedCategory.map (e.unit.app ((DerivedCategory.singleFunctor _ 0).obj N)) ≫
    (analyticRealization X).map (fixedUnit P X r)

-- TODO(later): needs §9 of BS for general descent of the Laurent fixed points.
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Comparison in the direction
of BS Theorem 9.1, pp. 71–72. Apply Rμ_* to the unit, then descend the
fixed points. The hypothesis concerns only restriction of the prismatic
target. No invertibility of the comparison is asserted.
Deviation: descent of the target remains an explicit hypothesis here.
It is discharged for crystalline bases by `fixedDescent_crystalline`. -/
@[expose] def bsNearbyMap (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X)
    (r : ℕ+) [IsIso (fixedDescent P X hs r o)] :
    Rpsi P hp X hs r ⟶ fixedAt P X hs r o :=
  let _ := hR
  (RmuStar X).map (analyticUnit P X r) ≫ inv (fixedDescent P X hs r o)

/-- The restriction square characterizes the descended comparison uniquely. -/
theorem bsNearbyMap_descend (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X)
    (r : ℕ+) [IsIso (fixedDescent P X hs r o)] :
    bsNearbyMap P hp hR o X hs r ≫ fixedDescent P X hs r o =
      (RmuStar X).map (analyticUnit P X r) := by
  dsimp only [bsNearbyMap]
  erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The comparison respects the transitions between the oriented charts. -/
theorem bsNearbyMap_transition (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o o' : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X)
    (r : ℕ+) [IsIso (fixedDescent P X hs r o)] [IsIso (fixedDescent P X hs r o')] :
    bsNearbyMap P hp hR o X hs r ≫ (fixedTransition P X hs r o o').hom =
      bsNearbyMap P hp hR o' X hs r := by
  exact Category.comp_id _

section Naturality

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (η : F ⟶ G) {A A' B B' : C} {S S' : D} (e : F.obj A ≅ S) (e' : F.obj A' ≅ S')

private theorem unit_square (u : A ⟶ B) (v : A' ⟶ B') (s : A ⟶ A') (t : B ⟶ B')
    (h : u ≫ t = s ≫ v) :
    (e.inv ≫ η.app A ≫ G.map u) ≫ G.map t =
      (e.inv ≫ F.map s ≫ e'.hom) ≫ e'.inv ≫ η.app A' ≫ G.map v := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← G.map_comp, h, G.map_comp, η.naturality_assoc]

end Naturality

/-- Reduction on the analytic constant sheaf via the canonical transport
from the two-term resolution of the model constants. -/
@[expose] def analyticStep (r : ℕ+) :
    (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ (r+1).val))))) ⟶
    (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r.val))))) :=
  let N := fun s : ℕ+ => (modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ s.val)))
  let L := analyticPull X
  (L.mapDerivedCategorySingleFunctor 0).inv.app (N (r+1)) ≫
    L.mapDerivedCategory.map (modelConstantStep P X r) ≫
    (L.mapDerivedCategorySingleFunctor 0).hom.app (N r)

theorem analyticUnit_step (r : ℕ+) :
    analyticUnit P X (r + 1) ≫
        (analyticRealization X).map (DerivedCategory.Q.map (fixedPresheafStep P X r)) =
      analyticStep P X r ≫ analyticUnit P X r := by
  let N := fun s : ℕ+ => (modelConstant P X).obj (AddCommGrpCat.of (ZMod (p ^ s.val)))
  let L := analyticPull X
  let e := derivedReflection (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})
  let η : L.mapDerivedCategory ⟶ analyticRealization X :=
    Functor.whiskerRight e.unit L.mapDerivedCategory
  exact unit_square η ((L.mapDerivedCategorySingleFunctor 0).app (N (r+1)))
    ((L.mapDerivedCategorySingleFunctor 0).app (N r)) _ _ _ _ (fixedUnit_step P X r)

/-- Nearby cycles under reduction of coefficients. -/
@[expose] def RpsiStep (hp : DeltaRing.IsPerfect p P.obj.carrier) (X : PadicFormalTarget P)
    (hs : SmoothPadic P X) (r : ℕ+) :
    Rpsi P hp X hs (r + 1) ⟶ Rpsi P hp X hs r :=
  (RmuStar X).map (analyticStep P X r)

/-- Sheafified reduction of the additive fixed points. -/
@[expose] def fixedStep (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    fixedAt P X hs (r + 1) o ⟶ fixedAt P X hs r o :=
  (formalSheaf X).mapDerivedCategory.map (DerivedCategory.Q.map (fixedPresheafStep P X r))

theorem fixedDescent_step (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    fixedStep P X hs r o ≫ fixedDescent P X hs r o =
      fixedDescent P X hs (r + 1) o ≫
        (RmuStar X).map ((analyticRealization X).map (DerivedCategory.Q.map
          (fixedPresheafStep P X r))) :=
  (nearbyRestriction X).naturality (DerivedCategory.Q.map (fixedPresheafStep P X r))

/-- Compatibility with reduction from pʳ⁺¹ to pʳ. -/
theorem bsNearbyMap_step (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hR : Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (X : PadicFormalTarget P) (hs : SmoothPadic P X)
    (r : ℕ+) [IsIso (fixedDescent P X hs (r + 1) o)] [IsIso (fixedDescent P X hs r o)] :
    bsNearbyMap P hp hR o X hs (r + 1) ≫ fixedStep P X hs r o =
      RpsiStep P hp X hs r ≫ bsNearbyMap P hp hR o X hs r := by
  apply (cancel_mono (fixedDescent P X hs r o)).mp
  rw [Category.assoc, Category.assoc, fixedDescent_step,
    ← Category.assoc, bsNearbyMap_descend, bsNearbyMap_descend]
  exact ((RmuStar X).map_comp _ _).symm.trans
    ((congrArg (RmuStar X).map (analyticUnit_step P X r)).trans ((RmuStar X).map_comp _ _))

/-- In the crystalline case the descent hypothesis follows directly from
the vanishing calculation, without an étale comparison theorem. -/
theorem fixedDescent_crystalline (hc : P.obj.prism.IsCrystalline)
    (hs : SmoothPadic P X) (r : ℕ+) (o : P.obj.prism.Orientation) :
    IsIso (fixedDescent P X hs r o) := by
  have : (analyticRealization X).Additive := by
    unfold analyticRealization arcSections
    have := (derivedReflection
      (sheafificationAdjunction (nearbyArc X) AddCommGrpCat.{u+1})).isRightAdjoint
    have : (sheafToPresheaf (nearbyArc X) AddCommGrpCat.{u+1}).rightDerivedFunctor.Additive :=
      Functor.additive_of_preserves_binary_products _
    infer_instance
  exact (fixedAt_crystalline X hc hs r o).isIso
    ((RmuStar X).map_isZero ((analyticRealization X).map_isZero
      (DerivedCategory.Q.map_isZero (fixedPresheaf_crystalline X hc r)))) _

/-- Joint witness at every prime and positive exponent. The p-adic integer
prism has nontrivial residue and smooth affine base. All hypotheses needed
to form the map, including descent, hold simultaneously. -/
theorem nearby_example (p : ℕ) [Fact p.Prime] (r : ℕ+) :
    ∃ (Q : BP.{0} p) (Y : PadicFormalTarget Q) (hs : SmoothPadic Q Y)
      (o : Q.obj.prism.Orientation),
      Nontrivial (Q.obj.carrier ⧸ Q.obj.prism.ideal) ∧ AffinePadic Q Y ∧
      DeltaRing.IsPerfect p Q.obj.carrier ∧
      Perfectoid.IsIntegralPerfectoid p (Q.obj.carrier ⧸ Q.obj.prism.ideal) ∧
      IsIso (fixedDescent Q Y hs r o) := by
  obtain ⟨Q, hc, hp, hn⟩ := exists_crystalline_base p
  exact ⟨Q, baseTarget Q, baseTarget_smooth Q, Prism.Orientation.crystalline hc,
    hn, baseTarget_affine Q, hp, crystalline_perfectoid hp hc,
    fixedDescent_crystalline Q _ hc _ r _⟩

end Masullo.Foundations.PrismaticSite
