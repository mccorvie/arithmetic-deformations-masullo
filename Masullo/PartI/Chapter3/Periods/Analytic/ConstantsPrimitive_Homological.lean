module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Inclusion

/-!
# Reduced cohomology is homological

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The objectwise cone comparison is strengthened to the exactness
needed for the images of the two finite projections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (q : ℕ)
local notation "ρ" => (Masullo.ADIV.PrimeComparison.FiniteFixed.reduction (C := C) q)
local notation "D" => (derivedReduction (C := C) q)


/-- The additive structure on the cone differential descends along Q. -/
theorem derivedReduction_additive : (D).Additive := by
  rw [Localization.functor_additive_iff (Qh (C := C))
    (HomotopyCategory.subcategoryAcyclic C).trW]
  have : ((HomotopyCategory.quotient C (.up ℤ)) ⋙ Qh ⋙ D).Additive :=
    Functor.additive_of_iso
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (quotientCompQhIso C) (D) ≪≫
        derivedReductionIso q).symm
  exact Functor.additive_of_full_essSurj_comp (HomotopyCategory.quotient C (.up ℤ)) _

attribute [local instance] derivedReduction_additive

private theorem exactModel (T : Triangle (DerivedCategory C)) (ht : T ∈ distTriang _) :
    ∃ (W : Triangle (DerivedCategory C)) (hw : W ∈ distTriang _),
      Nonempty (((shortComplexOfDistTriangle T ht).map D) ≅ shortComplexOfDistTriangle W hw) := by
  obtain ⟨r, l, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp ht
  obtain ⟨z,hz⟩ := reducedCone_inrIso q f
  let x := (D).mapIso (Triangle.π₁.mapIso e) ≪≫ (derivedReductionIso q).app r
  let y := (D).mapIso (Triangle.π₂.mapIso e) ≪≫ (derivedReductionIso q).app l
  let v := (D).mapIso (Triangle.π₃.mapIso e) ≪≫ z
  refine ⟨_, mappingCone_triangle_distinguished ((ρ).map f), ⟨ShortComplex.isoMk x y v ?_ ?_⟩⟩
  · have h₁ : T.mor₁ ≫ e.hom.hom₂ = e.hom.hom₁ ≫ Q.map f := e.hom.comm₁
    change ((D).map e.hom.hom₁ ≫ (derivedReductionIso q).hom.app r) ≫ Q.map ((ρ).map f) =
      (D).map T.mor₁ ≫ (D).map e.hom.hom₂ ≫ (derivedReductionIso q).hom.app l
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((D).map e.hom.hom₁ ≫ ·) ((derivedReductionIso q).hom.naturality f).symm
  · have h₂ : T.mor₂ ≫ e.hom.hom₃ = e.hom.hom₂ ≫ Q.map (mappingCone.inr f) := e.hom.comm₂
    change ((D).map e.hom.hom₂ ≫ (derivedReductionIso q).hom.app l) ≫
      Q.map (mappingCone.inr ((ρ).map f)) = (D).map T.mor₂ ≫ (D).map e.hom.hom₃ ≫ z.hom
    rw [← Functor.map_comp_assoc, h₂, Functor.map_comp, Category.assoc, Category.assoc, hz]

/-- Any homological functor remains homological after derived reduction
by the natural-number differential. -/
theorem reduced_homological {B : Type*} [Category* B] [Abelian B]
    (H : DerivedCategory C ⥤ B) [H.IsHomological] :
    ((D) ⋙ H).IsHomological where
  exact T ht := by
    obtain ⟨W,hw,⟨e⟩⟩ := exactModel q T ht
    have hei := (H.mapShortComplex.mapIso e).symm
    exact ShortComplex.exact_of_iso hei (H.map_distinguished_exact W hw)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
