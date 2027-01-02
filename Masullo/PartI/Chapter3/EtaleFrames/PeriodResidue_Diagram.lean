module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-!
# The image of a cosimplicial algebra comparison modulo a scalar

Paper: Complete I.3.5.3.1, pp. 102–103. The quotient of the source by the inverse image of the principal ideal is kept as an algebra diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Scholze

variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (r : R) (f : A ⟶ B)

local notation "U" => RelativeAlgebra.modules R

/-- The kernel of the comparison followed by reduction modulo r. -/
@[expose] def residueIdeal (s : SimplexCategory) : Ideal (A.obj s) :=
  (Ideal.span {algebraMap R (B.obj s) r}).comap (f.app s).hom

theorem mem_residueIdeal (s : SimplexCategory) (x : A.obj s) :
    x ∈ residueIdeal r f s ↔ ∃ y : B.obj s, r • y = (f.app s).hom x := by
  rw [residueIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]
  exact exists_congr fun y => by rw [Algebra.smul_def, eq_comm]

theorem residueIdeal_le {s t : SimplexCategory} (g : s ⟶ t) :
    residueIdeal r f s ≤ (residueIdeal r f t).comap (A.map g).hom := by
  intro x hx
  obtain ⟨y,hy⟩ := (mem_residueIdeal r f s x).mp hx
  apply (mem_residueIdeal r f t ((A.map g).hom x)).mpr
  refine ⟨(B.map g).hom y,?_⟩
  rw [← map_smul, hy]
  exact (ConcreteCategory.congr_hom (f.naturality g) x).symm

/-- The cosimplicial quotient by the inverse image of (r). -/
@[expose] def residueDiagram : SimplexCategory ⥤ CommAlgCat.{0} R where
  obj s := CommAlgCat.of R (A.obj s ⧸ residueIdeal r f s)
  map {s t} g := CommAlgCat.ofHom <| Ideal.quotientMapₐ _ (A.map g).hom (residueIdeal_le r f g)
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := residueIdeal r f s) y
    exact congrArg (Ideal.Quotient.mk (residueIdeal r f s))
      (ConcreteCategory.congr_hom (A.map_id s) x)
  map_comp {s t u} g h := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := residueIdeal r f s) y
    exact congrArg (Ideal.Quotient.mk (residueIdeal r f u))
      (ConcreteCategory.congr_hom (A.map_comp g h) x)

/-- The quotient morphism is natural on all simplices. -/
@[expose] def residueProjection : A ⟶ residueDiagram r f where
  app s := CommAlgCat.ofHom <| Ideal.Quotient.mkₐ R (residueIdeal r f s)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl

theorem residue_surjective (s : SimplexCategory) :
    Function.Surjective (((U).map (residueProjection r f)).app s).hom :=
  Ideal.Quotient.mk_surjective (I := residueIdeal r f s)

theorem residue_zero (s : SimplexCategory) (x : A.obj s) :
    (((U).map (residueProjection r f)).app s).hom x = 0 ↔
      ∃ y : B.obj s, r • y = (f.app s).hom x :=
  Ideal.Quotient.eq_zero_iff_mem.trans (mem_residueIdeal r f s x)
end Masullo.Complete.EInfinity.BEDecalage.Residue
