module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_EtaComponents

/-!
# Integral décalage estimates on a strict diagram

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two maps on terms respect all restrictions of the presheaf. The
parameter still occurs explicitly in the differential equations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze

variable {A : Type 1} [CommRing A] (t : A)
local notation "M" => (ModuleCat A : Type 2)

variable {D : Type 1} [SmallCategory D]
local notation "C" => CochainComplex (D ⥤ M) ℤ
local notation "Ev" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
variable (K : CochainComplex (D ⥤ ModuleCat.{1} A) ℤ)


/-- Objectwise décalage without resolving the input a second time. -/
@[expose] def raw : C :=
  (assembleComplex D).obj ((Ev).obj K ⋙ etaComplex t)

/-- First projection simultaneously on the diagram. -/
@[expose] def project (i : ℤ) : (raw t K).X i ⟶ K.X i where
  app d := out t (((Ev).obj K).obj d) i
  naturality := fun _ _ f => out_natural t i (((Ev).obj K).map f)

/-- The multiplication pair simultaneously on the diagram. -/
@[expose] def insert (i : ℤ) : K.X i ⟶ (raw t K).X i where
  app d := into t (((Ev).obj K).obj d) i
  naturality := fun _ _ f => into_natural t i (((Ev).obj K).map f)

theorem insert_project (i : ℤ) : insert t K i ≫ project t K i = t • 𝟙 (K.X i) :=
  NatTrans.ext (funext fun d => into_out t (((Ev).obj K).obj d) i)

theorem project_d (i : ℤ) : project t K i ≫ K.d i (i+1) =
    t • ((raw t K).d i (i+1) ≫ project t K (i+1)) :=
  NatTrans.ext (funext fun d => out_d t (((Ev).obj K).obj d) i)

theorem d_insert (i : ℤ) : K.d i (i+1) ≫ insert t K (i+1) =
    t • (insert t K i ≫ (raw t K).d i (i+1)) :=
  NatTrans.ext (funext fun d => d_into t (((Ev).obj K).obj d) i)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
