module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Cochains

/-!
# The original completed cohomology of the factorial site

Paper: Complete II.3.7.1.2, pp. 202–203, equations (II.3.7.1.4)
and (II.3.7.1.8). Compare the completed ring diagram with the
prescribed derived completion by the unique isomorphism extending
the termwise completion map on the original site.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A


local notation "R" => rings f N k
local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "Y(" i ")" => (Functor.obj R i : CommAlgCat A)
local notation "joint(" i ")" => Ideal.map (algebraMap A Y(i)) base

local notation "Z(" i ")" => completedRing f N k p i
local notation "ι(" i ")" => completionUnit f N k p i
local notation "K(" i ")" => Ideal.map ι(i) joint(i)
local notation "α" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "β(" i ")" => RingHom.comp ι(i) (algebraMap A Y(i))

open StringCobar
local notation "MF" => markedCharts f N k p J
local notation "P" => MarkedCharts.test MF ⋙ PrismTest.rings (J.structureMap f) J.normalization p
local notation "C" => completedRings f N k p J
local notation "Ad" => algebraModules (toCompletedBase J.prism p) C
local notation "Res" => ModuleCat.restrictScalars (algebraMap A Â)
local notation "Orig" => origDiagram f N k
local notation "Co" => Ad ⋙ Res
local notation "TC" => total B

local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "U" => raise Â
local notation "FS" => siteAlgebra f N k p J
local notation "FT" => Functor.obj TC FS
local notation "M₀" => markedCochains f N k p J


/-- The underlying complex of the completed string algebra, in the original scalars. -/
@[expose] def strings :
    (stringTotal A).obj (chartStrings (Co)) ≅ (V).obj ((Rs).obj FT) :=
  restrictedStrings (algebraMap A Â) (Ad) ≪≫
    (V).mapIso (algebraTotal (toCompletedBase J.prism p) C)

/-- Entrywise completion on strings, composed with the identification of
the original site's sections with the cochains on its chart diagram. -/
@[expose] def fromSite :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj FT) :=
  (siteStrings f N k).hom ≫ (stringTotal A).map (stringMap (diagramUnit f N k p J)) ≫
    (strings f N k p J).hom

variable [Smooth f]

theorem marked_total :
    (algebraTotal (toCompletedBase J.prism p) C).hom ≫
      (Rs).map ((TC).map (M₀).hom) =
    (stringTotal Â).map (stringMap (adicComparison f N k p J)) ≫ (markedTotal f N k p J).hom :=
  algebraTotal_pull (toCompletedBase J.prism p) (T := C) (T' := P)
    (𝟭 L) (M₀).hom (adicComparison f N k p J)
    (fun n x s => markedCochains_apply f N k p J n x s)

theorem strings_marked :
    (strings f N k p J).hom ≫ (V).map ((Rs).map ((TC).map (M₀).hom)) =
      (stringTotal A).map (stringMap (Functor.whiskerRight (adicComparison f N k p J) Res)) ≫
        (markedValue f N k p J).hom := by
  have h := restrictedStrings_pull (algebraMap A Â) (D := Ad) (D' := markedAdic f N k p J MF)
    (𝟭 L) (adicComparison f N k p J)
  dsimp only [strings, markedValue, Iso.trans_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← Functor.map_comp, marked_total, Functor.map_comp, ← Category.assoc,
    h, Category.assoc]
  rfl

/-- Passing through the site algebra gives exactly the original marked comparison. -/
theorem fromSite_marked :
    fromSite f N k p J ≫ (V).map ((Rs).map ((TC).map (M₀).hom)) =
      (siteStrings f N k).hom ≫ (stringTotal A).map (stringMap (jointMap f N k p J MF)) ≫
        (markedValue f N k p J).hom := by
  have he : stringMap (diagramUnit f N k p J) ≫
      stringMap (Functor.whiskerRight (adicComparison f N k p J) Res) =
      stringMap (jointMap f N k p J MF) := by
    rw [← jointMap_factorization]
    rfl
  rw [fromSite, Category.assoc, Category.assoc, strings_marked]
  refine congrArg ((siteStrings f N k).hom ≫ ·) ?_
  erw [← Category.assoc, ← Functor.map_comp, he]
  rfl

/-- The identification of the site algebra with the specified p-completion is
characterized by extension of the map on the uncompleted factorial site. -/
theorem existsUnique_siteIso :
    ∃! e : (U).obj (Kp f N k p) ≅ (Rs).obj FT,
      siteToKp f N k p ≫ (V).map e.hom = fromSite f N k p J := by
  let b : (Rs).obj FT ≅ (Rs).obj (KpB f N k p J) := (Rs).mapIso ((TC).mapIso M₀)
  have h (e : (U).obj (Kp f N k p) ≅ (Rs).obj FT) :
      e ≪≫ b = canonicalUnderlying f N k p J ↔
        siteToKp f N k p ≫ (V).map e.hom = fromSite f N k p J := by
    refine (eq_canonicalUnderlying_iff f N k p J (e ≪≫ b)).trans ?_
    erw [Iso.trans_hom, Functor.map_comp, ← Category.assoc, ← fromSite_marked]
    exact cancel_mono ((V).map b.hom)
  refine ⟨canonicalUnderlying f N k p J ≪≫ b.symm, (h _).mp ?_, fun e he => ?_⟩
  · exact Iso.ext (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id])
  · rw [← (h e).mpr he]
    exact Iso.ext (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])

/-- Canonical identification, depending only on the site and its completion. -/
def siteIso : (U).obj (Kp f N k p) ≅ (Rs).obj FT :=
  (existsUnique_siteIso f N k p J).choose

theorem siteIso_unit :
    siteToKp f N k p ≫ (V).map (siteIso f N k p J).hom = fromSite f N k p J :=
  (existsUnique_siteIso f N k p J).choose_spec.1

theorem siteIso_marked :
    siteIso f N k p J ≪≫ (Rs).mapIso ((TC).mapIso M₀) = canonicalUnderlying f N k p J := by
  apply (eq_canonicalUnderlying_iff f N k p J _).mpr
  erw [Iso.trans_hom, Functor.map_comp, ← Category.assoc, siteIso_unit]
  exact fromSite_marked f N k p J

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
