module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePathRead

/-!
# The pointwise value on any live intersection

Paper: Complete I.3.5.3.1, pp. 102–103. Identify the value of the
simultaneous q-site fraction with the integral Kummer comparison from
the normalized small envelope. The transport maps account for the
collapse of pieces with empty completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "B" => (QBase.period c)
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "D" => Functor.mapDerivedCategory U

section

private theorem pasteLive {C E H : Type*} [Category* C] [Category* E] [Category* H]
    (q : C ⥤ E) (d : E ⥤ H) (r : C ⥤ H) (t : q ⋙ d ≅ r)
    {a b x y : C} {z : E} {i j l : H}
    (v : i ⟶ j) (u : j ⟶ l) (w : l ⟶ d.obj z) (f : z ⟶ q.obj a)
    (g : a ⟶ b) (k : x ⟶ y) (m : q.obj b ⟶ q.obj x)
    (n : r.obj b ⟶ r.obj x) (h : t.hom.app b ≫ n = d.map m ≫ t.hom.app x)
    (p : z ⟶ q.obj y) (e : f ≫ q.map g ≫ m ≫ q.map k = p) :
    ((v ≫ u ≫ w ≫ d.map f ≫ t.hom.app a) ≫ r.map g ≫ n) ≫ r.map k ≫ t.inv.app y =
      v ≫ (u ≫ w) ≫ d.map p := by
  have hg : t.hom.app a ≫ r.map g = d.map (q.map g) ≫ t.hom.app b := (t.hom.naturality g).symm
  have hk : t.hom.app x ≫ r.map k = d.map (q.map k) ≫ t.hom.app y := (t.hom.naturality k).symm
  simp only [Category.assoc]
  erw [← Category.assoc (t.hom.app a), hg, Category.assoc, ← Category.assoc (t.hom.app b),
    h, Category.assoc, ← Category.assoc (t.hom.app x), hk, Category.assoc,
    t.hom_inv_id_app, Category.comp_id, ← d.map_comp, ← d.map_comp, ← d.map_comp, e]

end

namespace Tuple
open OperatorEmpty.Boundary AlgebraRoof.Family BEDecalage.Residue
open Masullo.ADI.Scholze Masullo.ADII.Scholze
local notation "tgt" => padded (Marked.edgePairs c)
local notation "φ" => Functor.mapDerivedCategoryFactors U
variable (X : Factor)

@[expose] def liveMark (hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj X))) :
    Marked c := ⟨Factor.rings.obj X, Factor.frames X, ⊥, hX⟩

variable [hX : Nontrivial ((qTarget (.period c)).obj (Factor.rings.obj X))]
local notation "m" => Functor.obj (Factor.charts c) X
local notation "R" => Functor.obj Factor.rings X
local notation "F" => Factor.frames X
local notation "Y" => liveMark c X hX
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "ε" => OperatorSingleton.forgetIso (CommRingCat.of (Ainf c))
local notation "Z" => smallNerve B R (framePolynomial B F)
local notation "eqv" => Factor.eval_live c X hX

attribute [local instance] Marked.good modelNonunit

/-- Identification with the noncollapsed pair complex. -/
@[expose] def livePairs :
    Q.obj ((AtlasOpens.kummerOnFactors c).obj X) ≅
      (D).obj (Q.obj ((Marked.edgePairs c).obj Y)) :=
  Q.mapIso ((T).mapIso ((tgt).mapIso (eqToIso eqv))) ≪≫
    ((φ).app ((Marked.edgePairs c).obj Y)).symm

theorem pointKummer_live :
    (pointKummer c).hom.app X ≫ (livePairs c X).hom =
      (qLowerComplexIso B).hom.app R ≫
        IntegralLift.toNormalized c F ≫ (D).map (Q.map (IntegralLift.kummer c (Marked.frame Y) (Marked.units Y))) := by
  have a :=
    Frames.atNode_live c Factor.allFrames X hX
  have g := vertexPath_transport c Y eqv
  erw [← a] at g
  exact pasteLive Q (D) ((T) ⋙ Q) (φ) ((qLowerComplexIso B).hom.app R)
    (smallRes B R (framePolynomial B F)) (normalizationLimit Z).inv
    ((Levels.sourceMark c F).hom ≫ (ε).hom.app ((Rel).obj Z)) ((Factor.toFactors c).app X)
    ((tgt).map (eqToHom eqv)) (vertexPath c m) ((pointDivided c).hom.app X)
    (pointDivided_read c X) (Q.map (IntegralLift.kummer c (Marked.frame Y) (Marked.units Y))) g

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
