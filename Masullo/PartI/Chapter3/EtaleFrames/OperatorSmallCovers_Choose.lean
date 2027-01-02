module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Codes

/-!
# Existence of codes for all marked atlases

Paper: Complete I.3.5.3.1, pp. 102–103. Smooth rings over the integers are finitely generated. Use polynomial presentations for the base and each localized chart. Only the image of the finite set of integral units needs recording.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical


theorem present (R : smoothZ.FullSubcategory) :
    ∃ t : FGAlgCatSkeleton ℤ, Nonempty (t.eval.obj ≃+* R.obj) := by
  have : Algebra.Smooth ℤ R.obj := R.property
  have hf : (algebraMap ℤ R.obj).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨t,e,-⟩ := RingHom.FiniteType.exists_smallRepr ℤ hf
  exact ⟨t,⟨e⟩⟩

theorem has_record (X : Atlas) : ∃ t : Code, Nonempty (Record X t) := by
  let n := Nat.card X.cover.ι
  let f : Fin n ≃ X.cover.ι := (Finite.equivFin X.cover.ι).symm
  let P (i : Fin n) := X.cover.piece (f i)
  obtain ⟨A,⟨a⟩⟩ := present X.base
  choose B hB using fun i => present (P i).ring
  let b (i : Fin n) := (hB i).some
  let g (i : Fin n) := (b i).symm.toRingHom.comp ((P i).base.hom.hom.comp a.toRingHom)
  let V (i : Fin n) := {z : (P i).ring.obj | ∃ u ∈ (P i).frame.units, u.val = z}
  refine ⟨⟨A, n, B, g, fun i => (b i) ⁻¹' (V i)⟩, ⟨⟨a,f,b,?_,?_⟩⟩⟩
  · intro i z
    exact (b i).apply_symm_apply _
  · intro i u
    change u ∈ (P i).frame.units ↔ (b i) ((b i).symm u.val) ∈ V i
    rw [(b i).apply_symm_apply]
    exact ⟨fun h => ⟨u,h,rfl⟩, fun ⟨v,hv,h⟩ => (Units.ext h : v = u) ▸ hv⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
