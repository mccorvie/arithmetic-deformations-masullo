module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Levels

/-!
# Positive structure maps on subcomplexes

Paper: Complete I.3.5.3.1, pp. 102–103. Test positivity on the specified maps of complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable (M : Family A)

/-- Restrict the actual renaming. -/
@[expose] def rename {I J : FintypeCat.{0}} (u : I ↪ J) : M.level I ⟶ M.level J where
  f i := ModuleCat.ofHom ((((A.rename u).f i).hom.comp (M.term I i).subtype).codRestrict _
    (M.rename_mem u i))
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((A.rename u).comm i j) x.val

theorem rename_incl {I J : FintypeCat.{0}} (u : I ↪ J) :
    M.rename u ≫ M.incl J = M.incl I ≫ A.rename u := rfl

/-- Positive fibrancy for the restricted structure maps. -/
@[expose] def Positive : Prop :=
  ∀ {I J : FintypeCat.{0}} (u : I ↪ J), Nonempty I → QuasiIso (M.rename u)

theorem positive_of_incl
    (h : ∀ I : FintypeCat.{0}, Nonempty I → QuasiIso (M.incl I)) : M.Positive := by
  intro I J u hI
  have := h J (hI.map u)
  have := h I hI
  have := A.positive u hI
  have hq : QuasiIso (M.rename u ≫ M.incl J) := by
    rw [M.rename_incl]
    infer_instance
  exact quasiIso_of_comp_right (M.rename u) (M.incl J)

/-- The restricted injection diagram. -/
@[expose] def diagram (hp : M.Positive) : InjectionDiagram R where
  level I := M.level I
  rename u := M.rename u
  rename_id I := M.cancel I (by rw [rename_incl, A.rename_id, Category.id_comp,
    Category.comp_id])
  rename_comp u v := M.cancel _ (by rw [rename_incl, A.rename_comp, Category.assoc,
    rename_incl, ← Category.assoc (M.rename u), rename_incl, Category.assoc])
  positive u := hp u

end Family

end Masullo.Complete.EInfinity.Levels
