module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Diagram
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerFactor

/-!
# Integral maps in and out of décalage

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two term maps do not require inverting the parameter. Their
failures to commute with differentials are explicit factors of t.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze

variable {A : Type 1} [CommRing A] (t : A)
local notation "M" => (ModuleCat A : Type 2)
variable (K : CochainComplex (ModuleCat.{1} A) ℤ) (i : ℤ)


/-- First projection in the two-coordinate presentation of décalage. -/
@[expose] def out : (etaObj t K).X i ⟶ K.X i :=
  ModuleCat.ofHom ((LinearMap.fst A _ _).comp (etaTerm t K i).subtype)

/-- The canonical pair for t times any section. -/
@[expose] def into : K.X i ⟶ (etaObj t K).X i :=
  ModuleCat.ofHom
    (show K.X i →ₗ[A] etaTerm t K i from
      { toFun := fun x => ⟨(t • x, (K.d i (i+1)).hom x), map_smul _ _ _,
          congrArg (fun f : K.X i ⟶ K.X (i+1+1) => f.hom x) (K.d_comp_d _ _ _)⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (smul_add t x y) (map_add _ x y))
        map_smul' := fun a x => Subtype.ext (Prod.ext (smul_comm t a x) (map_smul _ a x)) })

theorem into_out : into t K i ≫ out t K i = t • 𝟙 (K.X i) := rfl

theorem out_d : out t K i ≫ K.d i (i+1) =
    t • ((etaObj t K).d i (i+1) ≫ out t K (i+1)) := by
  rw [etaObj_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun z => z.property.1)

theorem d_into : K.d i (i+1) ≫ into t K (i+1) =
    t • (into t K i ≫ (etaObj t K).d i (i+1)) := by
  rw [etaObj_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Prod.ext rfl ?_))
  exact (congrArg (fun f : K.X i ⟶ K.X (i+1+1) => f.hom x)
    (K.d_comp_d i _ _)).trans (smul_zero t).symm

variable {K} {L : CochainComplex (ModuleCat.{1} A) ℤ} (f : K ⟶ L)

theorem out_natural :
    ((etaComplex t).map f).f i ≫ out t L i = out t K i ≫ f.f i := rfl

theorem into_natural :
    f.f i ≫ into t L i = into t K i ≫ ((etaComplex t).map f).f i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Prod.ext ?_ ?_))
  · exact (map_smul (f.f i).hom t x).symm
  · exact congrArg (fun g : K.X i ⟶ L.X (i+1) => g.hom x) (f.comm i (i+1))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
