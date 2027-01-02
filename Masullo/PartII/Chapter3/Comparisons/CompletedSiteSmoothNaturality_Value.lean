module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_AlphaCharts

/-!
# The comparison map on all smooth tests

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The joint map on strings of smooth tests, read in the
cochains of the completed envelopes, gives the map `smoothJoint` from the cohomology of the diagram of
factorial rings on all smooth tests to the cochains on smooth tests with values in the completed
envelopes. It is natural for an arbitrary map `g : Y ⟶ X`, and its restriction to the affine étale
charts is the map of the primewise comparison of Theorem II.3.7.1.2.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Paste

variable {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C)

private theorem value_square {Z Z' : C} {T T' E E' : D} (r : Z ⟶ V.obj T) (r' : Z' ⟶ V.obj T')
    (m : T ⟶ E) (m' : T' ⟶ E') (q : E ⟶ E') (s : T ⟶ T') (z : Z ⟶ Z') (h : m ≫ q = s ≫ m')
    (h' : r ≫ V.map s = z ≫ r') : (r ≫ V.map m) ≫ V.map q = z ≫ r' ≫ V.map m' := by
  rw [Category.assoc, ← V.map_comp, h, V.map_comp, reassoc_of% h']

end Paste

section Value

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (E : AdamsPresentations N k p J)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "R(" F ")" => PrismTest.rings (JointCompletion.structureMap J F)
  (JointCompletion.normalization J) p
local notation "TC" => total B
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "ψ" => toCompletedBase (JointCompletion.prism J) p
local notation "φ" => algebraMap A Â
local notation "Env(" F ")" => testEnvelopes (SmoothChart.toPresentation F) N k p J E

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Cochains on strings of smooth tests with values in the
modules of the completed envelopes are the underlying complex, over the original base, of the cochains
with values in the completed envelopes as `B`-algebras. -/
@[expose] def smoothValue : (stringTotal A).obj (chartStrings Env(f)) ≅
    (V).obj ((Rs).obj ((TC).obj (smoothAlgebra E f))) :=
  restrictedStrings φ (algebraModules ψ (smoothTests E f ⋙ R(f))) ≪≫
    (V).mapIso (algebraTotal ψ (smoothTests E f ⋙ R(f)))

variable {f} (g : Y ⟶ X)

local notation "post(" h ")" => Functor.prod (SmoothChart.postcompose g h) (𝟭 SimplexCategory)

private def value_pull (w : g ≫ f = f') : post(w) ⋙ algebraModules ψ (smoothTests E f ⋙ R(f)) ⟶
    algebraModules ψ (smoothTests E f' ⋙ R(f')) where
  app i := 𝟙 ((algebraModules ψ (smoothTests E f' ⋙ R(f'))).obj i)
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The identification `smoothValue` is natural for an
arbitrary map `g : Y ⟶ X`. -/
theorem smoothValue_push (w : g ≫ f = f') :
    (smoothValue N k p J E f).hom ≫ (V).map ((Rs).map ((TC).map (smoothAlgebraPull E g w))) =
      (stringTotal A).map (stringPull post(w) (testEnvelopesReindex (SmoothChart.toPresentation f)
        (SmoothChart.postcompose g w) N k p J E)) ≫ (smoothValue N k p J E f').hom := by
  have h := algebraTotal_pull ψ (T := smoothTests E f ⋙ R(f)) (T' := smoothTests E f' ⋙ R(f'))
    post(w) (smoothAlgebraPull E g w) (value_pull N k p J E g w) (fun _ _ _ => rfl)
  have h' := restrictedStrings_pull φ (D := algebraModules ψ (smoothTests E f ⋙ R(f)))
    (D' := algebraModules ψ (smoothTests E f' ⋙ R(f'))) post(w) (value_pull N k p J E g w)
  exact value_square (V) _ _ _ _ _ _ _ h h'

variable (f) [Smooth f] (M : MarkedCharts f N k p J)

local notation "c" => Functor.prod (SmoothChart.ofEtale f) (𝟭 SimplexCategory)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the affine étale charts the identification
`smoothValue` is the identification `markedValue` of the primewise comparison. -/
theorem smoothValue_charts :
    (smoothValue N k p J E f).hom ≫ (V).map ((Rs).map ((TC).map
        (smoothAlgebraCharts E f (markedCharts f N k p J)))) =
      (stringTotal A).map (stringPull c (envelopeCharts f N k p J E (markedCharts f N k p J))) ≫
        (markedValue f N k p J).hom := by
  let a : c ⋙ algebraModules ψ (smoothTests E f ⋙ R(f)) ⟶
      algebraModules ψ ((markedCharts f N k p J).test ⋙ R(f)) :=
    Functor.whiskerRight (chartTests E (markedCharts f N k p J)) (structureModules (J.structureMap f)
      J.normalization p ⋙ ModuleCat.restrictScalars ψ)
  have h := algebraTotal_pull ψ (T := smoothTests E f ⋙ R(f))
    (T' := (markedCharts f N k p J).test ⋙ R(f)) c
    (smoothAlgebraCharts E f (markedCharts f N k p J)) a (fun _ _ _ => rfl)
  have h' := restrictedStrings_pull φ (D := algebraModules ψ (smoothTests E f ⋙ R(f)))
    (D' := algebraModules ψ ((markedCharts f N k p J).test ⋙ R(f))) c a
  exact value_square (V) _ _ _ _ _ _ _ h h'

end Value

end Masullo.ADIV.CompletedEtaleComparison
