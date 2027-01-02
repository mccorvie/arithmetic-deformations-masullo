module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Local
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Split
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Scalars

/-!
# Augmented finite diagrams admitting local contractions

Compute the ordinary limit and its higher functors by choosing a
distinguished face separately at each closed point. The conclusion
also holds in modules over a smaller base ring.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [SmallCategory J] {B D : Type u} [CommRing B] [CommRing D]
  {E : J ⥤ ModuleCat.{u} B}

local notation "loc(" P ")" => ModuleCat.localizedModuleFunctor (Ideal.primeCompl P)
local notation "limS(" S ")" => (lim : (J ⥤ ModuleCat S) ⥤ ModuleCat S)

/-- A cone computes the ordinary limit and has no higher limits. -/
@[expose] def Computes (c : Cone E) : Prop :=
  IsIso (limit.lift E c) ∧ (limS(B)).rightAcyclic E

/-- At each maximal ideal choose a vertex and a functor adjoining that vertex. -/
@[expose] def LocallySplit (c : Cone E) : Prop :=
  ∀ (P : Ideal B) [P.IsMaximal], ∃ (V : J) (H : J ⥤ J)
      (p : 𝟭 J ⟶ H) (q : (Functor.const J).obj V ⟶ H),
    p.app V = q.app V ∧ IsIso ((loc(P)).map (c.π.app V)) ∧
      ∀ j, IsIso ((loc(P)).map (E.map (p.app j)))

variable [FinCategory J]

/-- Local contractions give descent over the test ring. -/
theorem computes_of_split (c : Cone E) (h : LocallySplit c) : Computes c := by
  constructor
  · refine iso_local _ (fun P _ ↦ ?_)
    obtain ⟨V, H, p, q, _, hv, hp⟩ := h P
    have hl := split_limit p q ((loc(P)).mapCone c) hp hv
    have hi : IsIso ((loc(P)).map (limit.lift E c) ≫ (preservesLimitIso (loc(P)) E).hom) := by
      rw [lift_map]
      exact hl
    exact IsIso.of_isIso_comp_right _ (preservesLimitIso (loc(P)) E).hom
  · refine acyclic_local E fun P _ ↦ ?_
    obtain ⟨V, H, p, q, he, _, hp⟩ := h P
    exact split_acyclic p q (E ⋙ loc(P)) hp he

/-- Forget the test ring action after checking the cone. -/
theorem computes_restrict (σ : D →+* B) (c : Cone E) (h : Computes c) :
    Computes ((ModuleCat.restrictScalars σ).mapCone c) := by
  refine ⟨?_, acyclic_restrict σ E h.2⟩
  have := h.1
  rw [← lift_map]
  infer_instance

/-- Transfer the computation to any cone with the same termwise restrictions. -/
theorem computes_of_iso {F : J ⥤ ModuleCat.{u} D} (σ : D →+* B) (c : Cone E)
    (d : Cone F)
    (e : (ModuleCat.restrictScalars σ).obj c.pt ≅ d.pt)
    (a : E ⋙ ModuleCat.restrictScalars σ ≅ F)
    (ha : ∀ j, (ModuleCat.restrictScalars σ).map (c.π.app j) ≫ a.hom.app j =
      e.hom ≫ d.π.app j) (h : Computes c) : Computes d := by
  have hc := computes_restrict σ c h
  have hh := hc.1
  let t := limit.lift _ ((ModuleCat.restrictScalars σ).mapCone c)
  have eq : e.hom ≫ limit.lift F d = t ≫ lim.map a.hom := by
    refine limit.hom_ext fun j ↦ ?_
    have hπ : lim.map a.hom ≫ limit.π F j =
        limit.π _ j ≫ a.hom.app j := limMap_π _ _
    rw [Category.assoc, limit.lift_π, Category.assoc, hπ, ← Category.assoc t]
    exact (ha j).symm.trans (congrArg (· ≫ a.hom.app j)
      (limit.lift_π ((ModuleCat.restrictScalars σ).mapCone c) j).symm)
  have ht : IsIso t := hh
  have : IsIso (e.hom ≫ limit.lift F d) := by rw [eq]; infer_instance
  exact ⟨IsIso.of_isIso_comp_left e.hom _, (limS(D)).rightAcyclic.prop_of_iso a hc.2⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
