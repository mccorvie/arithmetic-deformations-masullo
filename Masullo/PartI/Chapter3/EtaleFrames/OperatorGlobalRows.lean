module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalOrdinary
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalTransport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSite

/-!
# Strict comparison on the full category of tuples

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the sections
of the ambient cover with the raised, padded Kummer diagram. Prove the
equation of strict cochain maps before applying localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology
open Masullo.Complete.EInfinity
open Principal.Tuple hiding pull pull_comp pull_id
open AnalyticSite ProEtale PrincipalCech DerivedCech CoverRows
attribute [local instance] HasDerivedCategory.standard uliftCategory
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "alt" => alternatingCofaceMapComplex V
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V
local notation "K" => (alt ⋙ extZ)
local notation "M" A:max => siteAinfModules c (Atlas.base A)
local notation "P" A:max => chartFamily c A
local notation "Z" A:max => nerveModules (M A) (P A)

/-- Sections on all the selected ambient powers. -/
@[expose] def ambientRows (A : Atlas) : Idx A ⥤ CosimplicialObject V :=
  chooseRow A ⋙ (Z A).flip

/-- The strict ambient complexes, indexed by the tuples. -/
@[expose] def ambientComplexes (A : Atlas) : Idx A ⥤ CochainComplex V ℤ :=
  ambientRows c A ⋙ K

variable {A B : Atlas} (f : A ⟶ B)

/-- Restrict the Witt presheaf and then pull sections along the change of nerves. -/
@[expose] def modulesChange : Z A ⋙ ρ (parentRow f).op ⟶ Z B :=
  siteModulesChange (parentRow f) (M A) (M B) (P A) (P B) _
    (siteWittBase c f.ring) (chartFamilyChange c f)

/-- The selected cosimplicial change. -/
@[expose] def ambientRowsChange :
    pull f ⋙ ambientRows c A ⟶ ambientRows c B :=
  Functor.whiskerRight (rowIndex f) (Z A).flip ≫
    Functor.whiskerLeft (chooseRow B) ((flipFunctor _ _ _).map (modulesChange c f))

theorem ambientRowsChange_app (i : Idx B) :
    (ambientRowsChange c f).app i = (overChange f i).ambientChange c := by
  change (Z A).flip.map (𝟙 _) ≫ _ = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Alternating cochains and extension by zero on the selected change. -/
@[expose] def ambientArrow : pull f ⋙ ambientComplexes c A ⟶ ambientComplexes c B :=
  Functor.whiskerRight (ambientRowsChange c f) (K)

/-- Each local geometric complex is the alternating complex of the selected row. -/
@[expose] def geometricRows (h : ∀ T, Marked.CoverCriterion c T) (A : Atlas) :
    ambientRows c A ⋙ alt ≅ factors A ⋙ localCoefficients c h :=
  NatIso.ofComponents (fun i => @asIso _ _ _ _ _ ((X A i).toWitt_iso c h))
    (fun u => toWitt_map c h u)

theorem geometricRows_change (h : ∀ T, Marked.CoverCriterion c T) (i : Idx B) :
    (alt).map ((ambientRowsChange c f).app i) ≫ (geometricRows c h B).hom.app i =
      (geometricRows c h A).hom.app ((pull f).obj i) ≫
        (localCoefficients c h).map ((factorChange f).app i) := by
  rw [ambientRowsChange_app]
  exact toWitt_refine c h f i

/-- Comparison with the padded Kummer complexes over the large ring. -/
@[expose] def strictRows (h : ∀ T, Marked.CoverCriterion c T) (A : Atlas) :
    ambientComplexes c A ≅ factors A ⋙ raisedFactors c :=
  Functor.isoWhiskerRight (geometricRows c h A) (extZ) ≪≫
    Functor.isoWhiskerLeft (factors A) (raisedIso c h).symm

theorem strictRows_change (h : ∀ T, Marked.CoverCriterion c T) :
    ambientArrow c f ≫ (strictRows c h B).hom =
      Functor.whiskerLeft (pull f) (strictRows c h A).hom ≫
        Functor.whiskerRight (factorChange f) (raisedFactors c) := by
  apply NatTrans.ext
  funext i
  have u := congrArg (extZ).map (geometricRows_change c f h i)
  rw [(extZ).map_comp, (extZ).map_comp] at u
  have t := (raisedIso c h).inv.naturality ((factorChange f).app i)
  change (extZ).map ((alt).map ((ambientRowsChange c f).app i)) ≫
      (extZ).map ((geometricRows c h B).hom.app i) ≫ (raisedIso c h).inv.app _ =
    ((extZ).map ((geometricRows c h A).hom.app ((pull f).obj i)) ≫
      (raisedIso c h).inv.app _) ≫ (raisedFactors c).map ((factorChange f).app i)
  erw [← Category.assoc, u, Category.assoc, t]
  exact (Category.assoc _ _ _).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
