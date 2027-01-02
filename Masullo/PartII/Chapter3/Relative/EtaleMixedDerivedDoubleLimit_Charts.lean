module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Completion
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Totalization
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Charts

/-!
# The two orders on the mixed charts, and the reduction

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15670). The maps `D → L` of divided power
envelopes on the mixed charts form a functorial family (`chartFamily`), and its quotients by both orders
are `chartTwoOrders`. Fix `c = (U, V, a)`. Over the category of all `((W, Q), b)` we obtain

* `fibreFamily f C a`: the family for the charts `(W, Q)` of `X_U` and all degrees `b`;
* `mixedDiagram`: the rings `D^{a,b}_{U,V;W,Q}`, and `mixedModules`, the same as modules over `D_c`;
* `reductionTransformation`: the maps `mixedReduction : D^{a,b} → L̂`, natural in `(W, Q)` and `b`. They
  do not depend on the choice of the reduction (`mixedReduction_unique`);
* `reductionCoefficients`, `reductionMaps`: the action of `D_c` on `L̂` and the reduction as a map of
  diagrams of `D_c`-modules.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers SpecialDiagonal
open Masullo.PartII.Chapter2

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section Family

variable {f : X ⟶ Y} [Smooth g] [Smooth f]

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `D → L` of the divided power envelopes on
all mixed charts and in all simplicial degrees. -/
@[expose] def chartFamily :
    OrderFamily.{u} ((MixedChart g f × SimplexCategory) × SimplexCategory) where
  base i := baseEnvelope i.1.1.base i.1.2.len
  total i := mixedEnvelope i.1.1 i.1.2.len i.2.len
  hom i := baseToMixedEnvelope i.1.1 i.1.2.len i.2.len
  change s := chartChange s.1.1 s.1.2 s.2
  change_id i := chartChange_id i.1.1 i.1.2 i.2
  change_comp s t := chartChange_comp s.1.1 t.1.1 s.1.2 t.1.2 s.2 t.2

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients by both orders of the family of the
charts are the diagram `chartTwoOrders`. -/
theorem chartFamily_twoOrders : (chartFamily g f).twoOrders = chartTwoOrders g f := by rfl

end Family

section Fibre

variable (f : X ⟶ Y) (C : Chart g) (a : SimplexCategory)

/-- The index `((W, Q), b)` as an index of the mixed charts, for fixed `c = (U, V, a)`. -/
@[expose] def fibreDegrees : Chart (fibreStructure f C) × SimplexCategory ⥤
    (MixedChart g f × SimplexCategory) × SimplexCategory :=
  Functor.prod (fibreIndex f C a) (𝟭 _)

section Mixed

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The rings `D^{a,b}_{U,V;W,Q}`, as a functor of `(W, Q)`
and `b`. -/
@[expose] def mixedDiagram : Chart (fibreStructure f C) × SimplexCategory ⥤ CommRingCat.{u} :=
  fibreDegrees f C a ⋙ mixedCompleted g f N k ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps `D_c → D^{a,b}_{U,V;W,Q}`, compatible in
`(W, Q)` and `b`. -/
@[expose] def mixedCoefficients :
    (Functor.const _).obj (CommRingCat.of (baseRing N k C a)) ⟶ mixedDiagram f C a N k where
  app i := CommRingCat.ofHom (structureMap N k ⟨C, i.1⟩ a i.2).hom.toRingHom
  naturality _ _ s := CommRingCat.hom_ext (RingHom.ext fun x =>
    (ConcreteCategory.congr_hom (restriction_structure N k a s.1 s.2) x).symm)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The rings `D^{a,b}_{U,V;W,Q}` as modules over `D_c`. -/
@[expose] def mixedModules :
    Chart (fibreStructure f C) × SimplexCategory ⥤ ModuleCat.{u} (baseRing N k C a) :=
  modulesOver (mixedCoefficients f C a N k)

end Mixed

variable [Smooth g] [Smooth f]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For fixed `c = (U, V, a)` the maps `D → L` on all
charts `(W, Q)` of `X_U` and in all degrees `b`. -/
@[expose] def fibreFamily : OrderFamily.{u} (Chart (fibreStructure f C) × SimplexCategory) :=
  (chartFamily g f).restrict (fibreDegrees f C a)

/-- The quotients by both orders are the restriction of `chartTwoOrders`. -/
theorem fibreFamily_twoOrders : (fibreFamily f C a).twoOrders =
    Functor.prod (fibreDegrees f C a) (𝟭 _) ⋙ chartTwoOrders g f := by rfl

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

variable {f N k} in
/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The map
`D^{a,b} → L̂` does not depend on the choice of the reduction. -/
theorem mixedReduction_unique {M : MixedChart g f} {a b : SimplexCategory}
    (ρ ρ' : (M.presentation a.len b.len).Reduction N k) : mixedReduction ρ = mixedReduction ρ' := by
  refine RingHom.ext fun x => ?_
  have h₁ := mixedReduction_natural ρ ρ' (𝟙 M) (𝟙 a) (𝟙 b) x
  have h₂ : (mixedMap N k (𝟙 M) (𝟙 a) (𝟙 b)).hom x = x :=
    ConcreteCategory.congr_hom ((mixedCompleted g f N k).map_id ((M, a), b)) x
  have h₃ : completionMap (chartChange (𝟙 M) (𝟙 a) (𝟙 b)).total (mixedReduction ρ x) =
      mixedReduction ρ x :=
    RingHom.congr_fun (completionMap_of_id
      (congrArg (fun c : Change _ _ => c.total.toRingHom) (chartChange_id M a b))) _
  exact (h₁.trans h₃).symm.trans (congrArg (mixedReduction ρ') h₂)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
reductions `D^{a,b}_{U,V;W,Q} → L̂` as one natural transformation in `(W, Q)` and `b`. -/
@[expose] def reductionTransformation : mixedDiagram f C a N k ⟶ (fibreFamily f C a).completed where
  app i := CommRingCat.ofHom (mixedReduction (a := a) (b := i.2)
    (exists_mixedReduction N k ⟨C, i.1⟩ a.len i.2.len).some)
  naturality i j s := CommRingCat.hom_ext (RingHom.ext fun x =>
    mixedReduction_natural (a := a) (a' := a) (b := i.2) (b' := j.2) _ _
      ((fibreInclusion f C).map s.1) (𝟙 a) s.2 x)

/-- The values of `reductionTransformation`, for every choice of the reduction. -/
theorem reductionTransformation_app (W : Chart (fibreStructure f C)) (b : SimplexCategory)
    (ρ : ((⟨C, W⟩ : MixedChart g f).presentation a.len b.len).Reduction N k)
    (x : mixedRing N k (⟨C, W⟩ : MixedChart g f) a b) :
    ((reductionTransformation f C a N k).app (W, b)).hom x = mixedReduction ρ x :=
  RingHom.congr_fun (mixedReduction_unique _ ρ) x

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `D_c → D^{a,b} → L̂`, compatible in
`(W, Q)` and `b`. -/
@[expose] def reductionCoefficients :
    (Functor.const _).obj (CommRingCat.of (baseRing N k C a)) ⟶ (fibreFamily f C a).completed :=
  mixedCoefficients f C a N k ≫ reductionTransformation f C a N k

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completions `L̂` on the charts `(W, Q)` and in
the degrees `b`, as modules over `D_c`. -/
@[expose] def specialModules :
    Chart (fibreStructure f C) × SimplexCategory ⥤ ModuleCat.{u} (baseRing N k C a) :=
  completedModules (fibreFamily f C a) (reductionCoefficients f C a N k)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The reductions `D^{a,b}_{U,V;W,Q} → L̂` as a map of
diagrams of `D_c`-modules. -/
@[expose] def reductionMaps : mixedModules f C a N k ⟶ specialModules f C a N k :=
  modulesMap (reductionTransformation f C a N k) rfl

/-- The map `reductionMaps` is `mixedReduction`, for every choice of the reduction. -/
theorem reductionMaps_app (W : Chart (fibreStructure f C)) (b : SimplexCategory)
    (ρ : ((⟨C, W⟩ : MixedChart g f).presentation a.len b.len).Reduction N k)
    (x : mixedRing N k (⟨C, W⟩ : MixedChart g f) a b) :
    ((reductionMaps f C a N k).app (W, b)).hom x = mixedReduction ρ x :=
  reductionTransformation_app f C a N k W b ρ x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. Over an
`I`-crystalline prism the reduction is an epimorphism of diagrams of `D_c`-modules. -/
theorem reductionMaps_epi (hG : G.IsICrystalline) : Epi (reductionMaps f C a N k) := by
  have (i : Chart (fibreStructure f C) × SimplexCategory) : Epi ((reductionMaps f C a N k).app i) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (mixedReduction_surjective (M := ⟨C, i.1⟩) (a := a) (b := i.2) _ hG)
  exact NatTrans.epi_of_epi_app _

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. Over an
`I`-crystalline prism the kernel of the reduction is `I D^{a,b}_{U,V;W,Q}`. -/
theorem reductionMaps_eq_zero_iff (hG : G.IsICrystalline) (W : Chart (fibreStructure f C))
    (b : SimplexCategory) (x : mixedRing N k (⟨C, W⟩ : MixedChart g f) a b) :
    ((reductionMaps f C a N k).app (W, b)).hom x = 0 ↔
      x ∈ G.I.map (algebraMap A (mixedRing N k (⟨C, W⟩ : MixedChart g f) a b)) :=
  (RingHom.mem_ker (f := mixedReduction (M := ⟨C, W⟩) (a := a) (b := b) _)).symm.trans
    (Ideal.ext_iff.mp (mixedReduction_ker _ hG) x)

end Fibre

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
