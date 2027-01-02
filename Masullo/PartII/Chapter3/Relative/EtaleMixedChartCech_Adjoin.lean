module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_LocalCone

/-!
# Adjoining a member to a finite intersection

The indexing category is the inclusion order on nonempty finite sets
of members. It admits a contraction after restriction to any one member.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {ι : Type u} (i : ι)

local notation "Faces(" I ")" => {s : Finset I // Finset.Nonempty s}

/-- The face consisting of one member. -/
@[expose] def vertex (i : ι) : Faces(ι) := ⟨{i}, Finset.singleton_nonempty _⟩

open Classical in
/-- Add a specified member to the intersection. -/
@[expose] def adjoinFace (i : ι) : Faces(ι) ⥤ Faces(ι) where
  obj I := ⟨insert i I.val, Finset.insert_nonempty _ _⟩
  map f := homOfLE (Finset.insert_subset_insert i (leOfHom f))

open Classical in
/-- The natural transformation from the unenlarged face. -/
@[expose] def toAdjoin : 𝟭 _ ⟶ adjoinFace i where
  app I := homOfLE (Finset.subset_insert i I.val)

open Classical in
/-- Every enlarged intersection lies in the chosen member. -/
@[expose] def vertexToAdjoin : (Functor.const _).obj (vertex i) ⟶ adjoinFace i where
  app I := homOfLE (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i I.val))

/-- The enlarged intersection contains the intersection with the chosen member. -/
theorem adjoin_mem {X : Type*} (U : ι → Set X) (I : Faces(ι)) :
    (⋂ j ∈ I.val, U j) ∩ U i ⊆ ⋂ j ∈ ((adjoinFace i).obj I).val, U j := by
  classical
  intro x hx
  simp only [adjoinFace, Set.mem_iInter, Finset.mem_insert]
  intro j hj
  exact hj.elim (fun e ↦ e.symm ▸ hx.2)
    ((Set.mem_iInter₂.mp hx.1) j)

variable {B : Type u} [CommRing B]

/-- It suffices to test the two types of maps at a single member for each point. -/
theorem split_faces {E : Faces(ι) ⥤ ModuleCat.{u} B} (c : Cone E)
    (h : ∀ (P : Ideal B) [P.IsMaximal], ∃ i : ι,
      IsIso ((ModuleCat.localizedModuleFunctor P.primeCompl).map (c.π.app (vertex i))) ∧
        ∀ I, IsIso ((ModuleCat.localizedModuleFunctor P.primeCompl).map
          (E.map ((toAdjoin i).app I)))) :
    LocallySplit c := by
  intro P hP
  obtain ⟨j, hv, hp⟩ := h P
  exact ⟨vertex j, adjoinFace j, toAdjoin j, vertexToAdjoin j, Subsingleton.elim _ _, hv, hp⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
