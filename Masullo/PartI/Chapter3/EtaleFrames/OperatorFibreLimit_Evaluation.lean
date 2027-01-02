module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Cone

/-!
# The counit on complexes of diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the degreewise product diagram along the
projection, then project to the corresponding label.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)

variable (R : Type) [CommRing R]

local notation "I" => P.Elementsᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "B" => push P (D := (ModuleCat R : Type 2))
local notation "V" => Restriction.along R (projection P)
local notation "T(" J ")" => Restriction.total R J

attribute [local instance] additive limits
open Restriction

/-- The product of complexes, taken one degree at a time. -/
@[expose] def gatherDegrees : CochainComplex (I ⥤ N) ℤ ⥤ CochainComplex (C ⥤ N) ℤ :=
  (B).mapHomologicalComplex Z

/-- The projection over the category of elements, on complexes. -/
@[expose] def select : gatherDegrees P R ⋙ V ⟶ 𝟭 (CochainComplex (I ⥤ N) ℤ) :=
  NatTrans.mapHomologicalComplex (projects P (D := N)) Z

theorem select_app (K : CochainComplex (I ⥤ N) ℤ) (n : ℤ) :
    ((select P R).app K).f n = project P (K.X n) := rfl

theorem gather_injective (K : CochainComplex (I ⥤ N) ℤ) [K.IsKInjective] :
    ((gatherDegrees P R).obj K).IsKInjective :=
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ (pushAdj P (D := N)) K

theorem gather_quasi (hf : ∀ i, Finite (P.obj (op i)))
    {K E : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ E) [QuasiIso f] :
    QuasiIso ((gatherDegrees P R).map f) := by
  have := colimits P (D := N) hf
  exact inferInstanceAs (QuasiIso (((B).mapHomologicalComplex Z).map f))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
