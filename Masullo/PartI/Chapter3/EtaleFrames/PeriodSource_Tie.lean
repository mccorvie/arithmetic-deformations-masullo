module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Bridge
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Integral

/-!
# Comparing both sources with a fixed integral triangle

Paper: Complete I.3.5.3.1, pp. 102–103. The Habiro equivalence is the
algebra composite through the Taylor extension and the inverse of the
given inclusion. Thus the two equivalences refer to the same triangle.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)

open Principal.Tuple SSet SSet.HomotopyCategory CechLimit OperatorDescent Strings SectionLimit
open AlgebraRoof.Family

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => ULiftHom.down

open OperatorSingleton
local notation "readM" => Marked.readModules c
local notation "H" => L ⋙ habiroOverPeriod c
local notation "T" => L ⋙ taylorOverPeriod c
local notation "f₀" => Functor.whiskerLeft L (Iso.hom (firstComparison c))

section

private theorem module_square {X Y U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (f : Edge pt(X) pt(Y)) (g : Edge pt(Y) pt(V))
    (k : Edge pt(X) pt(U)) (i : Edge pt(U) pt(V))
    (h : homMk k ≫ homMk i = homMk f ≫ homMk g) :
    periodModules c k ≫ periodModules c i = periodModules c f ≫ periodModules c g := by
  have := (D₀).property
  let d := f.comp g
  have a := Rows.read_triangle k i d (h.trans (homMk_comp_homMk (f.compStruct g)))
  have b := Rows.read_triangle f g d (homMk_comp_homMk (f.compStruct g))
  exact (Functor.whiskerRight_comp _ _ (readM)).symm.trans
    ((congrArg (Functor.whiskerRight · (readM)) (a.trans b.symm)).trans
      (Functor.whiskerRight_comp _ _ (readM)))

end

/-- The equivalence to the preimage algebra is a specified algebra
composite. Its underlying equation is forced by the other two sides. -/
theorem tie_habiro {X Y U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
    (u : H ≅ read U ⋙ readM) (v : T ≅ read V ⋙ readM)
    (i : Edge pt(U) pt(V)) (hi : i.IsEquivalence)
    (hu : u.hom ≫ periodModules c i = f₀ ≫ v.hom)
    (f : Edge pt(X) pt(Y)) (hf : OverExpansion c x y f)
    (g : Edge pt(Y) pt(V)) (hg : y.hom ≫ periodModules c g = v.hom) :
    ∃ k : Edge pt(X) pt(U), k.IsEquivalence ∧ f.IsEquivalence ∧
      homMk k ≫ homMk i = homMk f ≫ homMk g ∧
      x.hom ≫ periodModules c k = u.hom ∧
      x.hom ≫ periodModules c f = f₀ ≫ y.hom := by
  have := (D₀).property
  obtain ⟨hf₀, hf₁⟩ := recognize_first c x y f hf
  have := hi.isIso_homotopyCategoryHomMk
  obtain ⟨k, hk⟩ := homMk_surjective (X := (ihom (nerve (ULiftHom.{1} smoothZ.FullSubcategory))).obj (D₀).obj)
    (x := pt(X)) (y := pt(U)) (homMk f ≫ homMk g ≫ inv (homMk i))
  have h : homMk k ≫ homMk i = homMk f ≫ homMk g := by
    rw [hk, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hm : x.hom ≫ periodModules c k = u.hom := by
    have := periodModules_iso c i hi
    apply (cancel_mono (periodModules c i)).mp
    erw [Category.assoc, module_square c f g k i h, ← Category.assoc, hf₁,
      Category.assoc, hg, hu]
    rfl
  have hm₀ : IsIso (x.hom ≫ periodModules c k) := by erw [hm]; exact u.isIso_hom
  exact ⟨k, detect_modules c k (IsIso.of_isIso_comp_left x.hom (periodModules c k)),
    hf₀, h, hm, hf₁⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
