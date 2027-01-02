module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Natural

/-!
# Inert fibres and tensor units

Inert maps have one input in each fibre. Tensoring with the unit preserves a quasi-isomorphism without a flatness assumption.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorTuples

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open OperatorDescent

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

attribute [local instance] CochainComplex.symmetricCategory

variable {m n : FinPointed.{1}}

theorem inert_fibre {u : m ⟶ n} (hu : FinPointed.inert u) (j : Fin n.len) :
    ∃ i, u.fiber j = [i] := by
  obtain ⟨a,ha,_⟩ := ((FinPointed.inert_iff u).mp hu).existsUnique j.succ_ne_zero
  obtain ⟨i,rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero
    (g := u) (x := a) (ha ▸ j.succ_ne_zero)
  refine ⟨i,List.perm_singleton.mp ((List.perm_ext_iff_of_nodup
    (u.nodup_fiber j) (List.nodup_singleton i)).mpr fun t => ?_)⟩
  rw [FinPointed.Hom.mem_fiber,List.mem_singleton]
  exact ⟨fun ht => ((FinPointed.inert_iff u).mp hu).eq_of_toFun_succ_eq ht ha,
    fun he => he.symm ▸ ha⟩

theorem unit_quasi {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso (f ⊗ₘ 𝟙 (𝟙_ Ch)) := by
  rw [tensorHom_id,← quasiIso_iff_comp_right _ (ρ_ Y).hom,rightUnitor_naturality]
  infer_instance

theorem inert_list {u : m ⟶ n} (hu : FinPointed.inert u)
    {X Y : Fin m.len → Ch} (f : X ⟶ Y) (hf : ∀ i, QuasiIso (f i)) (j : Fin n.len) :
    QuasiIso (listTensorMap f (u.fiber j)) := by
  obtain ⟨i,e⟩ := inert_fibre hu j
  rw [e,listTensorMap_cons,listTensorMap_nil]
  exact unit_quasi R _ (hf i)

end Masullo.Complete.EInfinity.OperatorTuples
