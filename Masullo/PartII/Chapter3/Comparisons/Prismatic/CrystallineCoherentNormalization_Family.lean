module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Indexed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Family
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Agreement

/-!
# The quotient comparison on individual members of the regular family
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory HomologicalComplex SSet SSet.HomotopyCategory TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open MonoidalClosed Holim.OrdinalResolution
open CAlgEndpoint DiscreteResolution AlgebraScalar SectionLimit AlgebraTotalization OperatorDescent
open CrystallineCoefficientAlgebras MarkedDescent CrystallineScalarAlgebra CoherentNormalization
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory modAdditive

variable {B : Type} [CommRing B] (H : Ideal B) (I : Type) [SmallCategory I]
local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "ex" => AlgebraScalar.extend (q)
local notation "F" => cartierFibre H
local notation "A" T:max => TotalLoc.derivedAlgebras (CommRingCat.of T)
local notation "U" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "T" => ObjectProperty.FullSubcategory (regular H I)
local notation "Zf" => levels (R := CommRingCat.of B) (beforeStrings H I)
local notation "Wf" => levels (R := CommRingCat.of S) (afterStrings H I)
local notation "E" => (ModuleCat.extendScalars q : (ModuleCat B : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "L" => beforeLimits H I
local notation "M" => afterLimits H I
local notation "c" => TotalFamily.cone (L) ≫ CategoryTheory.Functor.map (ihom (nerve T)) (ex)
local notation "d" => TotalFamily.cone (M)
local notation "full" => Nonempty.some (family_exists H I)
local notation "alg" V:max => toCAlg (CommRingCat.of V)
local notation "Zt" t:max => Functor.obj (beforeStrings H I) t
local notation "Wt" t:max => Functor.obj (afterStrings H I) t
local notation "ptt" t:max => nerveEquiv.symm t
local notation "k" t:max => fixed («J» := J) t
local notation "src" t:max => nerveMap (deltaIndex ⋙ Zt t) ≫ alg B ≫ ex
local notation "tgt" t:max => nerveMap (deltaIndex ⋙ Wt t) ≫ alg S
local notation "base" t:max => preArrow (nerveMap (k t)) (homMk (FamilyComparison.levels (full)))
local notation "apexAt" t:max => NatTrans.app (Iso.hom (familyIso H I)) t
local notation "srcCone" t:max => (TotalFamily.cone (totalAlgebras B) ≫ evalAt (ptt (Zt t)) _) ≫ ex
local notation "tgtCone" t:max => TotalFamily.cone (totalAlgebras (S)) ≫ evalAt (ptt (Wt t)) _

/-! ## Evaluating the crystalline family of limit comparisons -/

section Cones

theorem before_at (t : T) :
    (L).cone ≫ evalAt (ptt t) _ = (totalAlgebras B).cone ≫ evalAt (ptt (Zt t)) _ := by
  change ((totalAlgebras B).cone ≫ (pre (nerveMap (beforeStrings H I))).app _) ≫ _ = _
  erw [Category.assoc, pre_eval, nerveMap_app_nerveEquiv_symm]

theorem after_at (t : T) : (d) ≫ evalAt (ptt t) _ = tgtCone t := by
  change ((totalAlgebras (S)).cone ≫ (pre (nerveMap (afterStrings H I))).app _) ≫ _ = _
  erw [Category.assoc, pre_eval, nerveMap_app_nerveEquiv_symm]

theorem before_extended_at (t : T) : (c) ≫ evalAt (ptt t) _ = srcCone t := by
  erw [Category.assoc, CAlgEndpoint.evalAt_natural, ← Category.assoc, before_at]

theorem family_component (t : T) :
    Arrow.mk (apexAt t) = Arrow.mk ((mapHomotopyCategory (evalAt (ptt t) (A (S)).obj)).map
      (homMk (full).edge)) := by
  have := (A (S)).property
  change Arrow.mk ((eqToIso (before_eq H I)).inv.app t ≫
      (diagramMap (full).edge).app t ≫ (eqToIso (after_eq H I)).hom.app t) = _
  erw [eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_app, Arrow.arrow_mk_eqToHom_comp,
    Arrow.arrow_mk_comp_eqToHom, diagramMap_app, ← Holim.OrdinalResolution.read_edge]
  exact read_mk _ _

theorem family_realizes (t : T) :
    Realizes (srcCone t) (tgtCone t) (Arrow.mk (base t)) (Arrow.mk (apexAt t)) := by
  have := (A (S)).property
  have h := Realizes.of_induced («c» := c) («d» := d) (familyEdge (full).levels)
    (full).edge (full).induced
  have k₀ := h.post (evalAt (ptt t) (A (S)).obj)
  erw [before_extended_at, after_at] at k₀
  have m := family_at t («F» := Zf) (G := Wf) (l := alg B ≫ ex) («r» := alg S) (full).levels
  rw [family_component, ← m]
  exact k₀

end Cones

/-! ## The specified discrete quotient comparison on every string -/

section Levels

local notation "lin" t:max => linear H (ObjectProperty.FullSubcategory.obj t)
  (ObjectProperty.FullSubcategory.property t)
local notation "u" V:max => TotalLoc.underlying V
local notation "mod" => AlgebraScalar.modules (q)
local notation "ch" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℤ)
local notation "und" V:max => U V ⋙ degreeZero (CommRingCat.of V)
local notation "ptZ" t:max => deltaIndex ⋙ Zt t
local notation "ptW" t:max => deltaIndex ⋙ Wt t
local notation "left" t:max b:max => postArrow (u S) (homMk b) ≫
  preArrow (nerveMap (ptW t)) (Iso.hom (coordinate (S)))
local notation "right" t:max =>
  postArrow (mod) (preArrow (nerveMap (ptZ t)) (Iso.hom (coordinate B))) ≫
    preArrow (nerveMap ((ptZ t) ⋙ und B)) (onComplexes (q)) ≫
    homMk (mapTransformation (toSingleton (S)) (zeroLinear (q) (Zt t) (Wt t) (lin t)))

theorem zero_at (t : T) :
    Arrow.mk (Functor.whiskerLeft (k t) (zeroMap (allLevels H I))) =
      Arrow.mk (zeroLinear (q) (Zt t) (Wt t) (lin t)) := by
  have h := congrArg (fun G => (G ⋙ und B) ⋙ ch) (fixed_uncurry t (Zf))
  have h' := congrArg (fun G => G ⋙ und S) (fixed_uncurry t (Wf))
  refine arrow_nat h h' ?_
  intro j
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id]

theorem discrete_at (t : T) (b : Edge pt(src t) pt(tgt t))
    (h : Arrow.mk (homMk b) = Arrow.mk (base t)) :
    Arrow.mk (left t b) = Arrow.mk (right t) := by
  have := TotalLoc.quasicategory_singleton (S)
  have m := CoherentNormalization.discrete (allLevels H I) (allLevels_regular H I)
    (full).levels (full).operators (full).formula (full).path
  have p₀ := pre_congr (nerveMap (k t)) m
  refine Eq.trans (specialize_left (q) (Zt t) (Wt t) (k t) (fixed_uncurry t (Wf))
    (full).levels b h).symm (p₀.trans ?_)
  exact specialize_right (q) (Zt t) (Wt t) (k t) (fixed_uncurry t (Zf))
    (allLevels H I) (lin t) (zero_at H I t)

theorem crystalline_level (t : T) :
    ∃ b : Edge pt(src t) pt(tgt t), b.IsEquivalence ∧ Arrow.mk (homMk b) = Arrow.mk (base t) ∧
      Arrow.mk (left t b) = Arrow.mk (right t) := by
  have := (A (S)).property
  obtain ⟨b,hb,h⟩ := fixed_level t («F» := Zf) (G := Wf) (l := alg B ≫ ex) (r := alg S)
    (full).levels (full).levelsEquiv
  exact ⟨b,hb,h,discrete_at H I t b h⟩

end Levels

end Masullo.ADIV.PrimeComparison.CrystallineExtended
