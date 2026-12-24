module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Closure
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Points
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Cover
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Models
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Imports

/-!
# The pro-étale site of a locally noetherian analytic adic space

Paper: Complete, I.3.5.3.1–2, pp. 102–104. The projection and its unbounded
derived functor are `ν_X` and `Rν_X`. The generating families describe the
topology by `analyticFibreProducts` and `refinement`. On a very small affine,
`periodCover_mem` gives the enlarged Kummer cover and `period_perfectoid`
and `periodPlusEquiv` identify its completed Tate pair.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AdicSpace TauCeti.Huber
open AnalyticSite AnalyticEtale

universe u

section

private theorem finiteSection {A B : TateChart.{u}} {p : B.space ⟶ A.space}
    (hp : FiniteChart p) (s : A.space ⟶ B.space) (e : s ≫ p = 𝟙 _) :
    FiniteChart s := by
  have h : FiniteChart (A := A) (B := A) (s ≫ p) := by
    erw [e, FiniteChart, ofPairHomEquiv_id]
    exact Pair.Hom.isFiniteEtale_id _
  erw [FiniteChart, ofPairHomEquiv_comp A.sheaf B.sheaf A.sheaf] at h
  exact Pair.Hom.IsFiniteEtale.of_comp (Pair.Hom.IsFiniteEtale.etale hp) h

/-- Finite étale cancellation by the graph. After testing on an affinoid,
the graph is a base change of a section of a finite étale map of affinoids. -/
theorem AffinoidFiniteEtale.of_comp {X Y Z : AdicSpace.{u}} {g : Z ⟶ Y} {f : Y ⟶ X}
    (hf : AffinoidFiniteEtale f) (hgf : AffinoidFiniteEtale (g ≫ f)) :
    AffinoidFiniteEtale g := by
  intro A hA a
  obtain ⟨B, p, q, h, hp⟩ := hf A hA (a ≫ f)
  obtain ⟨D, r, w, k, hr⟩ := hgf A hA (a ≫ f)
  let s := h.lift (𝟙 _) a (Category.id_comp _)
  have hs : s ≫ p = 𝟙 _ := h.lift_fst _ _ _
  have ht : s ≫ q = a := h.lift_snd _ _ _
  let m := h.lift r (w ≫ g) (by rw [k.w, Category.assoc])
  have hm : IsPullback m w q g := k.of_right' h
  have em : m ≫ p = r := h.lift_fst _ _ _
  have hD : IsStronglyNoetherian D.R :=
    (Pair.Hom.IsFiniteEtale.isFinite hr).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  obtain ⟨T, l, t, H, hl⟩ := affinoidFiniteEtale_of_chart (finiteSection hp s hs) D hD m
  have et : l ≫ r = t := by rw [← em, ← Category.assoc, H.w, Category.assoc, hs, Category.comp_id]
  have K := H.flip.paste_vert hm
  rw [ht, ← et] at K
  exact ⟨T, l ≫ r, l ≫ w, K, hl.comp hr⟩

end

/-- Finite étale maps of smooth affine models pass the affinoid test on their generic fibres. -/
theorem affineGenericMap_finite {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {A B : smoothZ.FullSubcategory} (u : A ⟶ B) (hf : u.hom.hom.Finite)
    (he : u.hom.hom.Etale) : AffinoidFiniteEtale (affineGenericMap c u) := by
  apply affinoidFiniteEtale_of_chart (A := affineChart c A) (C := affineChart c B)
  erw [FiniteChart, affineGenericMap, ofPairHomEquiv_comapOfPair]
  exact affineGeneric.affineMap_isFiniteEtale c u hf he

variable (X : AdicSpace.{u})

theorem analyticFiniteCancel {U V W : AnalyticEtale X} {f : U ⟶ V} {g : V ⟶ W}
    (hg : analyticFiniteEtale X g) (hfg : analyticFiniteEtale X (f ≫ g)) :
    analyticFiniteEtale X f := by
  change AffinoidFiniteEtale ((toAdic X).map (f ≫ g)) at hfg
  rw [Functor.map_comp] at hfg
  exact AffinoidFiniteEtale.of_comp hg hfg

/-- Paper: Complete, I.3.5.3.1, p. 102. Closure for all the admissible
well-ordered towers of the analytic site. -/
theorem analyticClosure (hX : X.IsLocallyNoetherianAnalytic) :
    Closure (analyticData X hX) := by
  have := AnalyticEtale.finiteLimits hX
  apply Rooted.closure _ (analyticTransitionChange X hX)
  constructor
  · intro A B D d m h
    let S := analyticData X hX
    apply (S.covering_iff d.unop).mpr
    have hs := (S.covering_iff (m.unop ≫ d.unop)).mp h.2
    rw [Functor.map_comp] at hs
    intro x
    obtain ⟨z, hz⟩ := hs x
    exact ⟨S.space.map m.unop z, hz⟩
  · intro A B D d m hd h hm
    exact ⟨analyticFiniteCancel X (f := m.unop) (g := d.unop) hd.1 h.1, hm⟩

/-- Paper: Complete, I.3.5.3.1, p. 102. Pro-étale fibre products and lifting
of compatible points, with no countability condition on the presentations. -/
theorem analyticFibreProducts (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    FibreProducts (analyticData X hX) := by
  let := AnalyticEtale.finiteLimits hX
  exact ⟨analyticClosure X hX, fun {U V W} f g _ =>
    proLift _ (analyticFiniteLifts X hX) U.property V.property W.property f.hom g.hom⟩

section

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))

local notation "S" => analyticData (affineGeneric c E)
  (affineGeneric_isLocallyNoetherianAnalytic c E)

/-- The covering map itself is pro-étale in the ambient pro-category. -/
theorem periodCover_isProEtale : IsProEtale S (periodCover c F s).hom := by
  have h := affineGeneric_isLocallyNoetherianAnalytic c E
  have := AnalyticEtale.finiteLimits h
  exact (IsProEtale S).comp_mem (towerProjection (periodTower c F s))
    ((constPro _).map (periodBaseMap c F s))
    (projection_isProEtale (periodTower c F s) S (sequence_transitions S _ (periodStep c F s)))
    (const_isProEtale S (AnalyticEtale.etale_map h (periodBaseMap c F s)))

end

end Masullo.Foundations.PrismaticSite.ProEtale
