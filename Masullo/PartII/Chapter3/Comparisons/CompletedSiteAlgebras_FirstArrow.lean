module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Diagram
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Realization
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.RingTheory.Dualizing.DerivedHomBaseChange.Conservative
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama

/-!
# The first arrow as a map of cosimplicial algebras

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The completed étale rings
give a cosimplicial commutative algebra over `B`, with value at a string of charts the ring at its
last vertex. The maps of rings from the factorial site to the étale site give a map of cosimplicial
algebras. It is an isomorphism on total complexes, since both sides are complete and both
completion maps are isomorphisms on the joint fibre.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction StringCobar
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Replacement
variable {S : Type u} [CommRing S] {I : Type (u+1)} [Category.{u} I] {D D' : I ⥤ CommAlgCat.{u} S}

/-- A map of diagrams of algebras gives a map of cosimplicial replacements, by its value at the
last vertex of each string. -/
@[expose] def replacementMap (ρ : D ⟶ D') : replacement D ⟶ replacement D' where
  app a := CommAlgCat.ofHom (AlgHom.pi fun s =>
    (ρ.app (s.obj (Fin.last a.len))).hom.comp (Pi.evalAlgHom S _ s))
  naturality a a' θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom (ρ.naturality (s.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))) (x (θ.toOrderHom.toFunctor ⋙ s))

theorem replacementMap_apply (ρ : D ⟶ D') (a : SimplexCategory) (x : (replacement D).obj a)
    (s : Fin (a.len + 1) ⥤ I) :
    ((replacementMap ρ).app a).hom x s = (ρ.app (s.obj (Fin.last a.len))).hom (x s) := by rfl

end Replacement

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "L" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "E" => etaleRings f N k
local notation "b" => UncompletedSiteCompletion.generator N
local notation "ϖ" => ((Subtype.val p : ℕ) : A)
local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "ψ" => toCompletedBase J.prism p
local notation "φ" => algebraMap A Â
local notation "Res" => ModuleCat.restrictScalars φ
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "FS" => siteAlgebra f N k p J
local notation "CF" => completedRings f N k p J
local notation "CE" => etaleCompletedRings f N k p J
local notation "St" => stringTotal A

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The cosimplicial commutative algebra over
`B` of the completed étale site. -/
@[expose] def etaleSiteAlgebra : CosimplicialObject (CommAlgCat.{u+1} B) := replacement CE

local notation "FE" => etaleSiteAlgebra f N k p J

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The first arrow, as a
map of cosimplicial commutative algebras over `B`. -/
@[expose] def firstCochains : FS ⟶ FE := replacementMap (firstRings f N k p J)

/-- On the value of a cochain at a string, the first arrow is the map of rings at the last
vertex. -/
theorem firstCochains_apply (a : SimplexCategory) (x : (FS).obj a) (s : Fin (a.len + 1) ⥤ L) :
    ((firstCochains f N k p J).app a).hom x s =
      firstRing f N k p (s.obj (Fin.last a.len)) (x s) := by rfl

/-- The underlying complex of the étale algebra, in the original scalars. -/
@[expose] def etaleStrings :
    (St).obj (chartStrings (jointModules E N p J)) ≅ (V).obj ((Rs).obj ((TC).obj FE)) :=
  restrictedStrings φ (algebraModules ψ CE) ≪≫ (V).mapIso (algebraTotal ψ CE)

/-- The map from the cohomology of the factorial site to the étale algebra: on every string, the
map to the étale ring at the last vertex followed by its completion. -/
@[expose] def etaleFromSite :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj ((TC).obj FE)) :=
  (siteStrings f N k).hom ≫ (St).map (stringMap (etaleModuleUnit f N k)) ≫
    (St).map (stringMap (etaleCompletion f N k p J)) ≫ (etaleStrings f N k p J).hom

private theorem first_total :
    (algebraTotal ψ CF).hom ≫ (Rs).map ((TC).map (firstCochains f N k p J)) =
      (stringTotal Â).map (stringMap (firstModules f N k p J)) ≫ (algebraTotal ψ CE).hom :=
  algebraTotal_pull ψ (T := CF) (T' := CE) (𝟭 L) (firstCochains f N k p J)
    (firstModules f N k p J) (fun _ _ _ => rfl)

/-- The identification with string cochains carries the first arrow to the map of underlying
modules on every string. -/
theorem strings_first :
    (strings f N k p J).hom ≫ (V).map ((Rs).map ((TC).map (firstCochains f N k p J))) =
      (St).map (stringMap (Functor.whiskerRight (firstModules f N k p J) Res)) ≫
        (etaleStrings f N k p J).hom := by
  have h := restrictedStrings_pull φ (D := algebraModules ψ CF) (D' := algebraModules ψ CE)
    (𝟭 L) (firstModules f N k p J)
  dsimp only [strings, etaleStrings, Iso.trans_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← Functor.map_comp, first_total, Functor.map_comp, ← Category.assoc,
    h, Category.assoc]
  rfl

private theorem string_square :
    (St).map (stringMap (diagramUnit f N k p J)) ≫
        (St).map (stringMap (Functor.whiskerRight (firstModules f N k p J) Res)) =
      (St).map (stringMap (etaleModuleUnit f N k)) ≫
        (St).map (stringMap (etaleCompletion f N k p J)) := by
  refine ((St).map_comp _ _).symm.trans (Eq.trans ?_ ((St).map_comp _ _))
  exact congrArg (fun t => (St).map (stringMap t)) (firstModules_square f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The completion map of the factorial site
followed by the first arrow is the map to the completed étale algebra. -/
theorem fromSite_first :
    fromSite f N k p J ≫ (V).map ((Rs).map ((TC).map (firstCochains f N k p J))) =
      etaleFromSite f N k p J := by
  rw [fromSite, etaleFromSite, Category.assoc, Category.assoc, strings_first]
  refine congrArg ((siteStrings f N k).hom ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (string_square f N k p J)).trans ?_)
  exact Category.assoc _ _ _

private theorem ring_complete {S : Type u} [CommRing S] [Algebra B S] {K : Ideal S}
    (hc : IsAdicComplete K S) (h : ((base).map φ).map (ψ) = (base).map ((ψ).comp φ))
    (hK : ((base).map ((ψ).comp φ)).map (algebraMap B S) = K) :
    TauCeti.IsDerivedComplete (((base).map φ).map ψ) S := by
  apply TauCeti.IsDerivedComplete.of_map (S := S)
  rw [h, hK]
  exact TauCeti.IsDerivedComplete.of_isAdicComplete

private theorem site_complete (i : L) :
    TauCeti.IsDerivedComplete (((base).map φ).map ψ) ((CF).obj i) := by
  refine ring_complete (S := completedRing f N k p i) N p J (complete_joint f N k p i) (Ideal.map_map _ _) ?_
  rw [Ideal.map_map, ← base_image]
  exact congrArg (fun g => (base).map g) (scalars_base f N k p J i)

private theorem etale_complete (i : L) :
    TauCeti.IsDerivedComplete (((base).map φ).map ψ) ((CE).obj i) := by
  let := jointRingAlgebra E N p J i
  refine ring_complete (S := jointRing G E p i) N p J (jointRing_complete E N p i) (Ideal.map_map _ _) ?_
  rw [Ideal.map_map, ← jointIdeal_base]
  exact congrArg (fun g => (base).map g) (jointScalars_base E N p J i)

private theorem total_complete (D : L ⥤ CommAlgCat.{u} B)
    (h : ∀ i, TauCeti.IsDerivedComplete (((base).map φ).map ψ) (D.obj i)) :
    _root_.IsDerivedComplete base ((V).obj ((Rs).obj ((TC).obj (replacement D)))) :=
  (isDerivedComplete_restrictScalars_iff A Â φ base _).mpr
    (restricted_total_complete ψ ((base).map φ) (replacement D)
      (fun _ => TauCeti.IsDerivedComplete.pi fun _ => h _))

/-- The underlying complex of the factorial algebra is derived complete for `(p, I)`. -/
theorem siteAlgebra_complete :
    _root_.IsDerivedComplete base ((V).obj ((Rs).obj ((TC).obj FS))) :=
  total_complete f N p J CF (site_complete f N k p J)

/-- The underlying complex of the étale algebra is derived complete for `(p, I)`. -/
theorem etaleSiteAlgebra_complete :
    _root_.IsDerivedComplete base ((V).obj ((Rs).obj ((TC).obj FE))) :=
  total_complete f N p J CE (etale_complete f N k p J)

section Universal

private theorem bijective_comp {C : Type*} [Category* C] {X Y Z M : C} {s : X ⟶ Y} {t : Y ⟶ Z}
    (hs : Function.Bijective fun q : Y ⟶ M => s ≫ q)
    (ht : Function.Bijective fun q : Z ⟶ M => t ≫ q) :
    Function.Bijective fun q : Z ⟶ M => (s ≫ t) ≫ q := by
  have h : (fun q : Z ⟶ M => (s ≫ t) ≫ q) = (fun q => s ≫ q) ∘ fun q => t ≫ q :=
    funext fun q => Category.assoc s t q
  exact h ▸ hs.comp ht

private theorem bijective_iso {C : Type*} [Category* C] {X Y M : C} (e : X ≅ Y) :
    Function.Bijective fun q : Y ⟶ M => e.hom ≫ q :=
  e.homFromEquiv.symm.bijective

private theorem closed_universal {K Y : DerivedCategory (ModuleCat.{u+1} A)} {s : K ⟶ Y}
    (hs : ClosedFibreIso b ϖ s) {T : DerivedCategory (ModuleCat.{u+1} A)}
    (hT : _root_.IsDerivedComplete base T) : Function.Bijective fun q : Y ⟶ T => s ≫ q :=
  closed_bijective hs T
    (hT _ (Ideal.mem_sup_right (by
      rw [(UncompletedSiteCompletion.generator_spec N).1]
      exact Ideal.mem_span_singleton_self _)))
    (hT _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))

private theorem reflect {S S' : Type u} [CommRing S] [CommRing S']
    (F : ModuleCat.{u+1} S ⥤ ModuleCat.{u+1} S') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.ReflectsIsomorphisms]
    {K M : DerivedCategory (ModuleCat.{u+1} S)} (g : K ⟶ M)
    (h : IsIso (F.mapDerivedCategory.map g)) : IsIso g :=
  isIso_of_reflects_iso g F.mapDerivedCategory

variable [Smooth f]

/-- Maps from the factorial algebra to a complete object are determined by their restriction to
the cohomology of the original site. -/
theorem fromSite_universal {T : DerivedCategory (ModuleCat.{u+1} A)}
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (V).obj ((Rs).obj ((TC).obj FS)) ⟶ T => fromSite f N k p J ≫ q :=
  bijective_comp (bijective_iso _) (bijective_comp
    (closed_universal N p (stringMap_fibre _ (diagramUnit_fibre f N k p J)) hT) (bijective_iso _))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Maps from the étale algebra to a complete
object are determined by their restriction to the cohomology of the factorial site. -/
theorem etaleFromSite_universal {T : DerivedCategory (ModuleCat.{u+1} A)}
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (V).obj ((Rs).obj ((TC).obj FE)) ⟶ T =>
      etaleFromSite f N k p J ≫ q :=
  bijective_comp (bijective_iso _) (bijective_comp
    (closed_universal N p (etaleModuleUnit_closed f N k p J) hT) (bijective_comp
      (closed_universal N p (stringMap_fibre _ (etaleCompletion_fibre f N k p J)) hT)
      (bijective_iso _)))

/-- Over the original base the first arrow is an isomorphism on underlying complexes. -/
theorem firstCochains_base_isIso :
    IsIso ((V).map ((Rs).map ((TC).map (firstCochains f N k p J)))) := by
  obtain ⟨e, he, -⟩ := CompletedEtaleComparison.existsUnique_iso_of_universal
    (_root_.IsDerivedComplete base) (siteAlgebra_complete f N k p J)
    (etaleSiteAlgebra_complete f N k p J)
    (fun _ h => fromSite_universal f N k p J h) (fun _ h => etaleFromSite_universal f N k p J h)
  have h : (V).map ((Rs).map ((TC).map (firstCochains f N k p J))) = e.hom :=
    (fromSite_universal f N k p J (etaleSiteAlgebra_complete f N k p J)).injective
      ((fromSite_first f N k p J).trans he.symm)
  exact h ▸ e.isIso_hom

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The first arrow is a
map of cosimplicial commutative algebras over `B` which is an isomorphism on total complexes. -/
theorem firstCochains_isIso : IsIso ((TC).map (firstCochains f N k p J)) := by
  refine reflect (ModuleCat.restrictScalars.{u+1} ψ) _ ?_
  exact reflect (ModuleCat.restrictScalars.{u+1} φ) _ (firstCochains_base_isIso f N k p J)

end Universal

end Masullo.ADIV.CompletedSiteAlgebras
