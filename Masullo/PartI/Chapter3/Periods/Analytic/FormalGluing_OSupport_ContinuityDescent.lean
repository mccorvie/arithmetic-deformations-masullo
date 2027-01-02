module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueModel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityDescent_Imports

/-!
# Čech descent of integral étale cochains along étale covers

Paper: Complete Theorem I.3.5.3.2, p. 103. The fixed integral étale cochains on affine schemes
satisfy Čech descent for each faithfully flat étale map of rings.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
open scoped Simplicial
universe u

section Nerve

private def adj {U : Scheme.{u}} {A : CommRingCat.{u}} : (U ⟶ Spec A) ≃ (A ⟶ Γ(U, ⊤)) :=
  ((ΓSpec.adjunction.homEquiv U (op A)).symm).trans
    ⟨fun f ↦ f.unop, fun f ↦ f.op, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem adj_comp {U : Scheme.{u}} {A B : CommRingCat.{u}} (h : U ⟶ Spec B) (f : A ⟶ B) :
    adj (h ≫ Spec.map f) = f ≫ adj h := by
  change ((ΓSpec.adjunction.homEquiv U (op A)).symm (h ≫ Scheme.Spec.map f.op)).unop = _
  rw [Adjunction.homEquiv_naturality_right_symm]
  rfl

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- The Čech conerve of the ring map. -/
private def rings : SimplexCategory ⥤ CommRingCat.{u} := (Arrow.mk f).cechConerve

private def base (n : SimplexCategory) : R ⟶ (rings f).obj n :=
  WidePushout.head (fun _ : Fin (n.len+1) ↦ f)

private def vertex (n : SimplexCategory) (i : Fin (n.len+1)) : S ⟶ (rings f).obj n :=
  WidePushout.ι (fun _ : Fin (n.len+1) ↦ f) i

private theorem vertex_base (n : SimplexCategory) (i : Fin (n.len+1)) :
    f ≫ vertex f n i = base f n := WidePushout.arrow_ι (fun _ : Fin (n.len+1) ↦ f) i

private theorem base_map {n m : SimplexCategory} (g : n ⟶ m) :
    base f n ≫ (rings f).map g = base f m := WidePushout.head_desc _ _ _ _

private theorem vertex_map {n m : SimplexCategory} (g : n ⟶ m) (i : Fin (n.len+1)) :
    vertex f n i ≫ (rings f).map g = vertex f m (g.toOrderHom i) :=
  WidePushout.ι_desc _ _ _ _ _

private theorem rings_ext {n : SimplexCategory} {T : CommRingCat.{u}} {a b : (rings f).obj n ⟶ T}
    (h₀ : base f n ≫ a = base f n ≫ b) (h : ∀ i, vertex f n i ≫ a = vertex f n i ≫ b) : a = b :=
  WidePushout.hom_ext _ _ _ h h₀

private theorem rings_desc {n : SimplexCategory} {T : CommRingCat.{u}} (g : R ⟶ T)
    (a : Fin (n.len+1) → (S ⟶ T)) (h : ∀ i, f ≫ a i = g) :
    ∃ d : (rings f).obj n ⟶ T, base f n ≫ d = g ∧ ∀ i, vertex f n i ≫ d = a i :=
  ⟨WidePushout.desc g a h, WidePushout.head_desc _ _ _ _, WidePushout.ι_desc _ _ _ _⟩

private def nerve : SimplexCategory ⥤ Scheme.{u}ᵒᵖ :=
  rings f ⋙ opOp _ ⋙ Scheme.Spec.op

private def nerveAug : (Functor.const SimplexCategory).obj (op (Spec R)) ⟶ nerve f where
  app n := (Spec.map (base f n)).op
  naturality n m g := by
    change 𝟙 _ ≫ (Spec.map (base f m)).op = (Spec.map (base f n)).op ≫ (Spec.map ((rings f).map g)).op
    rw [Category.id_comp, ← op_comp, ← Spec.map_comp, base_map]

private theorem lift_nerve (n : SimplexCategory) (U : Scheme.{u}) (g : U ⟶ Spec R)
    (a : Fin (n.len + 1) → (U ⟶ Spec ((rings f).obj ⦋0⦌)))
    (ha : ∀ i, a i ≫ Spec.map (base f ⦋0⦌) = g) :
    ∃ h : U ⟶ Spec ((rings f).obj n),
      ∀ i, h ≫ Spec.map ((rings f).map (SimplexCategory.const ⦋0⦌ n i)) = a i := by
  have ha' (i) : base f ⦋0⦌ ≫ adj (a i) = adj g := by rw [← adj_comp, ha]
  obtain ⟨d, hd, hd'⟩ := rings_desc f (n := n) (adj g) (fun i ↦ vertex f ⦋0⦌ 0 ≫ adj (a i))
    (fun i ↦ by rw [← Category.assoc, vertex_base, ha'])
  refine ⟨adj.symm d, fun i ↦ adj.injective ?_⟩
  rw [adj_comp, Equiv.apply_symm_apply]
  apply rings_ext
  · rw [← Category.assoc, base_map, hd, ha']
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [← Category.assoc, vertex_map]
    exact hd' i

private theorem ext_nerve (n : SimplexCategory) (U : Scheme.{u}) (h k : U ⟶ Spec ((rings f).obj n))
    (hk : ∀ i, h ≫ Spec.map ((rings f).map (SimplexCategory.const ⦋0⦌ n i)) =
      k ≫ Spec.map ((rings f).map (SimplexCategory.const ⦋0⦌ n i))) : h = k := by
  apply adj.injective
  have h' (i) : (rings f).map (SimplexCategory.const ⦋0⦌ n i) ≫ adj h =
      (rings f).map (SimplexCategory.const ⦋0⦌ n i) ≫ adj k := by
    rw [← adj_comp, ← adj_comp, hk i]
  apply rings_ext
  · rw [← base_map f (SimplexCategory.const ⦋0⦌ n 0), Category.assoc, Category.assoc, h']
  · intro i
    have e : vertex f ⦋0⦌ 0 ≫ (rings f).map (SimplexCategory.const ⦋0⦌ n i) = vertex f n i :=
      vertex_map f _ _
    rw [← e, Category.assoc, Category.assoc, h']

private theorem nerve_isCech : IsCech (nerve f) (nerveAug f) where
  lift := lift_nerve f
  ext := ext_nerve f

private theorem nerve_cover (h₁ : f.hom.Etale) (h₂ : f.hom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton ((nerveAug f).app ⦋0⦌).unop) ∈
      Scheme.etaleTopology.{u} (Spec R) := by
  have hs : Surjective (Spec.map f) := ((flat_and_surjective_SpecMap_iff f).mpr h₂).2
  have he : Etale (Spec.map f) := HasRingHomProperty.Spec_iff.mpr h₁
  have hc : Sieve.generate (Presieve.singleton (Spec.map f)) ∈
      Scheme.etaleTopology.{u} (Spec R) := by
    have key : Presieve.ofArrows (fun _ : PUnit.{u+1} ↦ Spec S) (fun _ ↦ Spec.map f) ∈
        Scheme.precoverage (@Etale.{u}) (Spec R) :=
      (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun x ↦ ⟨PUnit.unit, hs.surj x⟩, fun _ ↦ he⟩
    have e : Presieve.ofArrows (fun _ : PUnit.{u+1} ↦ Spec S) (fun _ ↦ Spec.map f) =
        Presieve.singleton (Spec.map f) := Presieve.ofArrows_pUnit _
    exact e ▸ Precoverage.generate_mem_toGrothendieck key
  refine GrothendieckTopology.superset_covering _ ?_ hc
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  obtain ⟨r, hr, -⟩ := rings_desc f (n := ⦋0⦌) f (fun _ ↦ 𝟙 S) (fun _ ↦ Category.comp_id _)
  refine ⟨_, Spec.map r, _, ⟨⟩, ?_⟩
  change Spec.map r ≫ Spec.map (base f ⦋0⦌) = Spec.map f
  rw [← Spec.map_comp, hr]

private theorem descends_of (P : Scheme.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (I : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (I.X n)] (hP : P = sect I) (h₁ : f.hom.Etale) (h₂ : f.hom.FaithfullyFlat) :
    Descends (opOp _ ⋙ Scheme.Spec.op ⋙ P) (Arrow.mk f) := by
  subst hP
  exact cech_injective (nerve_isCech f) (nerve_cover f h₁ h₂) I

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Integral étale cochains on affine schemes
satisfy Čech descent for faithfully flat étale maps of rings. -/
public theorem integral_etale_descends (h₁ : f.hom.Etale) (h₂ : f.hom.FaithfullyFlat) :
    Descends RigidValue.integral (Arrow.mk f) :=
  descends_of f _ integers.cocomplex (Big.evaluate_asFunctor _) h₁ h₂

end Nerve

end Masullo.Complete.BettiLattices.FormalGluing.Support
