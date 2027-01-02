module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Family
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Strings

/-!
# Reduction as a natural equivalence on regular diagrams

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Apply scalar extension and the comparison of limits simultaneously
to the entire full subcategory of diagrams satisfying the Cartier
condition. The comparison on algebras is constructed first.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {B : Type} [CommRing B] (H : Ideal B) (I : Type) [SmallCategory I]

local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "ex" => extend (q)
local notation "F" => cartierFibre H
local notation "A" T:max => TotalLoc.derivedAlgebras (CommRingCat.of T)
local notation "U" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "J" => (ULift SimplexCategory : Type 1)

/-- All diagrams of regular terms, with no restriction on the maps. -/
@[expose] def regular : ObjectProperty (I ⥤ CommAlgCat.{0} B) :=
  fun D => Fibre.Regular H (D ⋙ forgetMod B)

local notation "T" => ObjectProperty.FullSubcategory (regular H I)

@[expose] def beforeStrings : T ⥤ SimplexCategory ⥤ CommAlgCat.{0} B :=
  (regular H I).ι ⋙ smallReplacement I B

@[expose] def afterStrings : T ⥤ SimplexCategory ⥤ CommAlgCat.{0} S :=
  (regular H I).ι ⋙ (Functor.whiskeringRight _ _ _).obj (F) ⋙ smallReplacement I S

local notation "Z" => Functor.uncurry.obj (levels (R := CommRingCat.of B) (beforeStrings H I))
local notation "W" => Functor.uncurry.obj (levels (R := CommRingCat.of S) (afterStrings H I))
local notation "E" => (ModuleCat.extendScalars q : (ModuleCat B : Type 1) ⥤ (ModuleCat S : Type 1))

theorem natural_linear {i j : T × J} (f : i ⟶ j) :
    ((Z) ⋙ U B ⋙ E).map f ≫ (linear H j.1.obj j.1.property).hom.app j.2.down =
      (linear H i.1.obj i.1.property).hom.app i.2.down ≫ ((W) ⋙ U S).map f := by
  let g := f.1.hom
  let a := ((smallReplacement I B).map g).app i.2.down
  let b := ((smallReplacement I S).map (Functor.whiskerRight g (F))).app i.2.down
  have h : (U B ⋙ E).map a ≫ (linear H j.1.obj j.1.property).hom.app i.2.down =
      (linear H i.1.obj i.1.property).hom.app i.2.down ≫ (U S).map b := by
    have e := (fibreLinear H).inv.naturality a
    have d := NatTrans.congr_app (strictIso_natural H i.1.property j.1.property g) i.2.down
    have t := (U S).map_commSq (CommSq.mk d)
    exact ((CommSq.mk e).vert_comp t).w
  let u := (strings j.1.obj).map f.2
  let v := (strings (j.1.obj ⋙ F)).map f.2
  change (U B ⋙ E).map (a ≫ u) ≫ _ = _ ≫ (U S).map (b ≫ v)
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, ← Category.assoc _ ((U S).map b), ← h,
    Category.assoc]
  exact congrArg ((U B ⋙ E).map a ≫ ·)
    ((linear H j.1.obj j.1.property).hom.naturality f.2)

/-- The strict quotient diagram over all parameters and simplex levels. -/
@[expose] def allLevels :
    Ordinary (R := CommRingCat.of B) («S» := CommRingCat.of S) (q) (Z) (W) where
  project i := ((classMap H i.1.obj).app i.2.down).hom.toRingHom
  linear := NatIso.ofComponents (fun i => (linear H i.1.obj i.1.property).app i.2.down)
    (fun f => natural_linear H I f)
  unit i := linear_unit H i.1.obj i.1.property i.2.down

theorem allLevels_regular (i : T × J) :
    IsIso ((derived q).comparison.app ((degreeZero (CommRingCat.of B)).obj ((U B).obj ((Z).obj i)))) :=
  level_regular H i.1.obj i.1.property i.2

/-- The integral limits restricted from the fixed totalization functor. -/
@[expose] def beforeLimits : TotalFamily (R := CommRingCat.of B) (beforeStrings H I) :=
  CoherentNormalization.restrict (totalAlgebras B) (beforeStrings H I)

/-- The quotient limits restricted from the same construction over the new base. -/
@[expose] def afterLimits : TotalFamily (R := CommRingCat.of S) (afterStrings H I) :=
  CoherentNormalization.restrict (totalAlgebras (S)) (afterStrings H I)

theorem preserves_all (t : T) :
    IsLimitCone (((beforeLimits H I).cone ≫ evalAt (nerveEquiv.symm t) _) ≫ ex) :=
  preserves_strings H t.obj t.property _ (over_at (beforeLimits H I).over t)
    ((beforeLimits H I).isLimit_at t)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "ops(" f ")" => Arity.run (derivedArity (S)) (f)
local notation "src" => nerveMap (Z) ≫ toCAlg (CommRingCat.of B) ≫ ex
local notation "tgt" => nerveMap (W) ≫ toCAlg (CommRingCat.of S)
local notation "L" => beforeLimits H I
local notation "M" => afterLimits H I
local notation "c" => TotalFamily.cone (L) ≫ CategoryTheory.Functor.map (ihom (nerve T)) (ex)
local notation "d" => TotalFamily.cone (M)

/-- A single edge for all regular diagrams, with its formula in the
category of operators and its full comparison over the level diagrams. -/
structure FamilyComparison where
  levels : Edge pt(src) pt(tgt)
  levelsEquiv : levels.IsEquivalence
  operators : Edge pt(ops(src)) pt(ops(tgt))
  formula : homMk operators = ((allLevels H I).comparison (allLevels_regular H I)).hom
  path : (ihomEdgeEquiv _ _ levels).h ≫ Arity.includeSections (derivedArity (S)) =
    restrictedPath (𝟙 _) operators
  edge : Edge pt((L).functor ≫ ex) pt((M).functor)
  equiv : edge.IsEquivalence
  induced : ∃ (v : Edge pt(join.inr _ _ ≫ c) pt(join.inr _ _ ≫ d))
      (e : Edge ((c).app _ (joinApex (nerve J))) ((d).app _ (joinApex (nerve J)))),
      v.edge = (familyEdge levels).edge ∧ e.edge = edge.edge ∧ Induced (c) (d) v e

theorem family_exists : Nonempty (FamilyComparison H I) := by
  obtain ⟨b, hb, t, ht, hp⟩ := (allLevels H I).discrete_extension (allLevels_regular H I)
  obtain ⟨a, ha, hi⟩ := family_compare (q) (L) (M) (preserves_all H I) b hb
  exact ⟨b, hb, t, ht, hp, a, ha, hi⟩

local notation "funB" => TotalFamily.functor (totalAlgebras B)
local notation "funS" => TotalFamily.functor (totalAlgebras (S))
local notation "XB" => beforeStrings H I ⋙ diagram (funB)
local notation "XS" => afterStrings H I ⋙ diagram (funS)
local notation "extB" => mapHomotopyCategory (ex)

theorem before_eq : diagram ((L).functor ≫ ex) = (XB) ⋙ extB := by
  rw [diagram_post]
  have h : (L).functor = nerveMap (beforeStrings H I) ≫ (funB) :=
    CoherentNormalization.restrict_functor (totalAlgebras B) _
  rw [h, diagram_pre]

theorem after_eq : diagram (M).functor = (XS) := by
  have h : (M).functor = nerveMap (afterStrings H I) ≫ (funS) :=
    CoherentNormalization.restrict_functor (totalAlgebras (S)) _
  rw [h, diagram_pre]

/-- The isomorphism of ordinary diagrams induced by the coherent edge. -/
@[expose] def familyIso : (XB) ⋙ extB ≅ (XS) :=
  let a := (family_exists H I).some
  (eqToIso (before_eq H I)).symm ≪≫
    @asIso _ _ _ _ (diagramMap a.edge) (isIso_diagramMap a.edge a.equiv) ≪≫
      eqToIso (after_eq H I)

section Component
variable {I} (D : I ⥤ CommAlgCat.{0} B)
local notation "reg" => Fibre.Regular H (D ⋙ forgetMod B)
local notation "Z₀" => derivedAlgebra (strings D)
local notation "W₀" => derivedAlgebra (strings (D ⋙ F))

/-- Component of the coherent family at one regular diagram. -/
@[expose] def atStrings (h : reg) :
    HomotopyCategory.mk ((ex).app _ (Z₀)) ≅ .mk (W₀) :=
  (familyIso H I).app ⟨D, h⟩

theorem atStrings_edge (h : reg) :
    ∃ e : Edge ((ex).app _ (Z₀)) (W₀), e.IsEquivalence ∧ homMk e = (atStrings H D h).hom := by
  have := (A (S)).property
  obtain ⟨e, he⟩ := homMk_surjective (atStrings H D h).hom
  exact ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [he]; infer_instance), he⟩

end Component

end Masullo.ADIV.PrimeComparison.CrystallineExtended
