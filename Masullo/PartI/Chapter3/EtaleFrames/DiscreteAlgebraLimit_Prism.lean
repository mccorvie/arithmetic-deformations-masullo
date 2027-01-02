module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Paths
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized

/-!
# Pushing and pulling cells along homotopies over the base

A family of simplices is pushed along a homotopy in the base by choosing coCartesian edges. A
homotopy given on part of a family, and at its end, extends to the whole family when the last
vertex of every missing simplex traces out an equivalence.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Prism

variable {B X S : SSet.{u}}

/-- Equivalences are coCartesian for an inner fibration over a quasicategory. -/
theorem isCoCartesian_of_isEquivalence [Quasicategory S] (p : X ⟶ S) [InnerFibration p]
    {x y : X _⦋0⦌} (e : Edge x y) (he : e.IsEquivalence) : e.IsCoCartesian p := by
  refine Edge.isCoCartesian_of_hornFilling_zero e p fun n s t hs hst ↦ ?_
  have sq : CommSq s Λ[n + 2, 0].ι p t := ⟨hst⟩
  have := InnerFibration.hasLift_horn_zero p sq (by
    have h : (Edge.mk' e.edge).IsEquivalence := by
      obtain ⟨e, rfl, rfl⟩ := e
      exact he
    rw [← hs] at h
    exact h)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private noncomputable def reversePrism (n : ℕ) :
    (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) ≅ opFunctor.obj (Δ[1] ⊗ Δ[n + 1]) :=
  ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso _).symm) ≪≫ Functor.Monoidal.μIso opFunctor _ _

private theorem preimage_reversePrism (n : ℕ) :
    (Subcomplex.unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).op.preimage (reversePrism n).hom =
      Subcomplex.unionProd.{u} Λ[1, 1] ∂Δ[n + 1] := by
  dsimp [reversePrism]
  rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd, Subcomplex.preimage_unionProd,
    op_boundary, op_horn]
  rfl

private theorem reversePrism_edge {n : ℕ} (t : Fin (n + 2)) :
    (Subcomplex.isoOfPreimageEq (reversePrism.{u} n).symm (preimage_reversePrism n)).hom.app _
      ((Subcomplex.opIso _).hom.app _ (opObjEquiv.symm
        ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) t _),
          prodStdSimplex.const_mem_unionProd_boundary _ t _⟩)) =
      ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) t.rev _),
        prodStdSimplex.const_mem_unionProd_boundary _ t.rev _⟩ := by
  apply Subtype.ext
  have h₁ := congr(($(Subcomplex.isoOfPreimageEq_hom_ι (reversePrism.{u} n).symm
    (preimage_reversePrism n))).app _ ((Subcomplex.opIso _).hom.app _
      (opObjEquiv.symm ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) t _),
        prodStdSimplex.const_mem_unionProd_boundary _ t _⟩)))
  have h₂ := congr(($(Subcomplex.opIso_hom_ι (Subcomplex.unionProd.{u} Λ[1, 0] ∂Δ[n + 1]))).app _
    (opObjEquiv.symm ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) t _),
      prodStdSimplex.const_mem_unionProd_boundary _ t _⟩))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₁ h₂
  refine h₁.trans ?_
  rw [h₂, opFunctor_map, Iso.symm_hom]
  refine Prod.ext (stdSimplex.ext _ _ fun i ↦ ?_) (stdSimplex.ext _ _ fun i ↦ ?_) <;>
    fin_cases i <;> rfl

private theorem lift_union_one [Quasicategory S] [Quasicategory X] (p : X ⟶ S) [InnerFibration p]
    {n : ℕ} (a : (Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (b : Δ[1] ⊗ Δ[n + 1] ⟶ S) (hab : a ≫ p = (Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1]).ι ≫ b)
    (ha : (Edge.mk' (a.app _ ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _),
      stdSimplex.const (n + 1) (Fin.last _) _),
        prodStdSimplex.const_mem_unionProd_boundary _ (Fin.last _) _⟩)).IsEquivalence) :
    ∃ s : Δ[1] ⊗ Δ[n + 1] ⟶ X, (Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1]).ι ≫ s = a ∧
      s ≫ p = b := by
  let E := Subcomplex.isoOfPreimageEq (reversePrism.{u} n).symm (preimage_reversePrism n)
  let adj : opFunctor.{u} ⊣ opFunctor := opEquivalence.toAdjunction
  have hι : (Subcomplex.opIso _).hom ≫ E.hom ≫ (Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1]).ι =
      opFunctor.map (Subcomplex.unionProd Λ[1, 0] ∂Δ[n + 1]).ι ≫ (reversePrism n).inv := by
    rw [Subcomplex.isoOfPreimageEq_hom_ι, Iso.symm_hom, ← Category.assoc, Subcomplex.opIso_hom_ι]
  let a' : (Subcomplex.unionProd Λ[1, 0] ∂Δ[n + 1] : SSet.{u}) ⟶ X.op :=
    adj.homEquiv _ _ ((Subcomplex.opIso _).hom ≫ E.hom ≫ a)
  have : InnerFibration (opFunctor.map p) := inferInstance
  have : Quasicategory (opFunctor.obj S) := inferInstanceAs (Quasicategory S.op)
  obtain ⟨s, hs₁, hs₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero (m := 0)
    (opFunctor.map p) a' (adj.homEquiv _ _ ((reversePrism n).inv ≫ b)) (by
      rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
        ← reassoc_of% hι, ← hab]
      simp only [Category.assoc])
    (prodStdSimplex.const_mem_unionProd_boundary _ 0 _) (by
      apply isCoCartesian_of_isEquivalence
      have h : a'.app _ ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) 0 _),
          prodStdSimplex.const_mem_unionProd_boundary _ 0 _⟩ = X.opObjEquiv.symm (a.app _
            ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _),
              stdSimplex.const (n + 1) (Fin.rev 0) _),
                prodStdSimplex.const_mem_unionProd_boundary _ (Fin.rev 0) _⟩) := by
        dsimp only [a', adj]
        rw [opEquivalence_toAdjunction_homEquiv_app, NatTrans.comp_app, NatTrans.comp_app,
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, reversePrism_edge]
      erw [h]
      rw [Edge.isEquivalence_mk'_opObjEquiv_symm_iff]
      rw [Fin.rev_zero]
      exact ha)
  have h₁ : (Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1]).ι ≫ (reversePrism n).hom =
      E.inv ≫ (Subcomplex.opIso _).inv ≫
        opFunctor.map (Subcomplex.unionProd Λ[1, 0] ∂Δ[n + 1]).ι := by
    rw [Subcomplex.opIso_inv_opFunctor_map_ι, Subcomplex.isoOfPreimageEq_inv_ι, Iso.symm_inv]
  refine ⟨(reversePrism n).hom ≫ (adj.homEquiv _ _).symm s, ?_, ?_⟩
  · rw [reassoc_of% h₁, ← Adjunction.homEquiv_naturality_left_symm, hs₁,
      Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, ← Adjunction.homEquiv_naturality_right_symm, hs₂,
      Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- The data of a partial prism, glued to one map out of the union of its end and its sides. -/
private theorem glue (p : X ⟶ S) (i : Fin 2) {n : ℕ}
    (t : Δ[1] ⊗ (∂Δ[n + 1] : SSet) ⟶ X) (x : Δ[n + 1] ⟶ X) (b : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (htp : t ≫ p = Δ[1] ◁ ∂Δ[n + 1].ι ≫ b) (htx : atEnd i _ ≫ t = ∂Δ[n + 1].ι ≫ x)
    (hx : x ≫ p = atEnd i _ ≫ b) (hi : (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex).ι =
      SSet.const (stdSimplex.obj₀Equiv.symm i)) (j₀ : Δ[0] ⟶ (Λ[1, i] : SSet.{u})) :
    ∃ a : (Subcomplex.unionProd Λ[1, i] ∂Δ[n + 1] : SSet) ⟶ X,
      a ≫ p = (Subcomplex.unionProd Λ[1, i] ∂Δ[n + 1]).ι ≫ b ∧
      (∀ v : Fin (n + 2), a.app _ ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _),
        stdSimplex.const (n + 1) v _), prodStdSimplex.const_mem_unionProd_boundary _ v _⟩ =
          track t ⟨stdSimplex.const (n + 1) v _, by
            rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩) ∧
      ∀ s : Δ[1] ⊗ Δ[n + 1] ⟶ X, (Subcomplex.unionProd Λ[1, i] ∂Δ[n + 1]).ι ≫ s = a →
        Δ[1] ◁ ∂Δ[n + 1].ι ≫ s = t ∧ atEnd i _ ≫ s = x := by
  have hk (Z : SSet.{u}) : Λ[1, i].ι ▷ Z = snd _ _ ≫ atEnd i Z := by
    ext : 1 <;> simp [hi, atEnd]
  have hp := Subcomplex.unionProd.isPushout (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n + 1]
  have hw : Λ[1, i].ι ▷ _ ≫ t = (Λ[1, i] : SSet) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ x := by
    rw [hk, Category.assoc, htx, whiskerLeft_snd_assoc]
  refine ⟨hp.desc t (snd _ _ ≫ x) hw, ?_, fun v ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · apply hp.hom_ext
    · rw [hp.inl_desc_assoc, htp, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [hp.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, hk, Category.assoc, hx,
        Category.assoc]
  · let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.const (n + 1) v _, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
    have h₁ := congr($(hp.inl_desc t (snd _ _ ≫ x) hw).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]), (SSet.const z : Δ[1] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))))
    have h₂ : stdSimplex.edge.{u} 1 0 1 (Fin.zero_le _) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    rw [track, ← Category.id_comp (lift _ _), Category.assoc, SSet.yonedaEquiv_comp]
    simp only [h₂]
    exact h₁
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hs, hp.inl_desc]
  · let j : Δ[n + 1] ⟶ (Λ[1, i] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _ ≫ j₀
    have hv : atEnd i Δ[n + 1] = lift j (𝟙 _) ≫ Λ[1, i].ι ▷ _ := by
      ext : 1 <;> simp [atEnd, j, hi]
    rw [hv, Category.assoc, ← Subcomplex.unionProd.ι₂_ι, Category.assoc, hs,
      hp.inr_desc, lift_snd_assoc, Category.id_comp]

private theorem push_point (p : X ⟶ S) [CoCartesianFibration p] (b : Δ[1] ⊗ Δ[0] ⟶ S)
    (x : Δ[0] ⟶ X) (hx : x ≫ p = atEnd 0 _ ≫ b) :
    ∃ s : Δ[1] ⊗ Δ[0] ⟶ X, s ≫ p = b ∧ atEnd 0 _ ≫ s = x ∧
      ∀ v, (Edge.mk' (track s v)).IsCoCartesian p := by
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hend : stdSimplex.δ 1 ≫ lift (𝟙 Δ[1]) (SSet.const v₀) = atEnd 0 Δ[0] := by
    ext : 1
    · simp [atEnd, stdSimplex.δ_one_eq_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsrc : S.δ 1 (track b v₀) = p.app _ (yonedaEquiv x) := by
    rw [← yonedaEquiv_comp, hx, ← hend, track, Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  obtain ⟨y, f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift
    (p := p) ((Edge.mk' (track b v₀)).ofEq hsrc rfl)
  have hb : fst _ _ ≫ yonedaEquiv.symm (track b v₀) = b := by
    rw [track, Equiv.symm_apply_apply, ← Category.assoc]
    convert Category.id_comp b
    ext : 1
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨fst _ _ ≫ yonedaEquiv.symm f.edge, ?_, ?_, fun v ↦ hf.of_edge_eq ?_⟩
  · rw [Category.assoc, yonedaEquiv_symm_comp, ← hb]
    exact congrArg (fun w ↦ fst Δ[1] Δ[0] ≫ yonedaEquiv.symm w) hfe
  · rw [atEnd_fst_assoc, ← stdSimplex.δ_one_eq_const, Edge.δ_one_yonedaEquiv_symm]
    exact yonedaEquiv.symm_apply_apply x
  · simp [track]

/-- **Pushing a family along a homotopy in the base.** Let `x : B ⟶ X` lie over the beginning of
the homotopy `b`, and let a homotopy with coCartesian tracks be given on `A`. It extends to `B`
with coCartesian tracks. -/
theorem exists_push (p : X ⟶ S) [CoCartesianFibration p] {A : B.Subcomplex}
    (b : Δ[1] ⊗ B ⟶ S) (x : B ⟶ X) (hx : x ≫ p = atEnd 0 _ ≫ b)
    (a : Δ[1] ⊗ (A : SSet) ⟶ X) (hab : a ≫ p = Δ[1] ◁ A.ι ≫ b)
    (hax : atEnd 0 _ ≫ a = A.ι ≫ x)
    (ha : ∀ v, (Edge.mk' (track a v)).IsCoCartesian p) :
    ∃ H : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ H = a ∧ H ≫ p = b ∧ atEnd 0 _ ≫ H = x ∧
      ∀ v, (Edge.mk' (track H v)).IsCoCartesian p := by
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := exists_homotopy_of_cells 0 p b x a hab hax (fun _ ↦ True)
    (fun e ↦ (Edge.mk' e).IsCoCartesian p) (fun v _ ↦ ha v) (fun n c _ t ht₁ ht₂ ht₃ ↦ by
      have hc : (c ≫ x) ≫ p = atEnd 0 _ ≫ Δ[1] ◁ c ≫ b := by
        rw [Category.assoc, hx, ← Category.assoc, ← atEnd_natural, Category.assoc]
      cases n with
      | zero =>
        obtain ⟨s, hs₁, hs₂, hs₃⟩ := push_point p _ _ hc
        refine ⟨s, ?_, hs₁, hs₂, fun v _ ↦ hs₃ v⟩
        ext m z
        exact ((le_of_eq boundary_zero) _ z.2.property).elim
      | succ n =>
        obtain ⟨a, ha₁, ha₂, ha₃⟩ := glue p 0 t (c ≫ x) (Δ[1] ◁ c ≫ b) ht₁ ht₂ hc
          (horn_one_ι_eq_const 0) (horn.ι 0 1 (by decide))
        obtain ⟨s, hs₁, hs₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero (m := 0) p a _ ha₁
          (prodStdSimplex.const_mem_unionProd_boundary _ 0 _) (by
            have h := ha₂ 0
            refine Edge.IsCoCartesian.of_edge_eq (ht₃ ⟨stdSimplex.const (n + 1) 0 _, by
              rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩ trivial) ?_
            exact h.symm)
        obtain ⟨hs₃, hs₄⟩ := ha₃ s hs₁
        refine ⟨s, hs₃, hs₂, hs₄, fun v _ ↦ ?_⟩
        have h := ht₃ ⟨v, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩ trivial
        rw [← hs₃, track_whisker] at h
        exact h)
  exact ⟨H, h₁, h₂, h₃, fun v ↦ h₄ v trivial⟩

/-- **Pulling a family back along a homotopy in the base.** Let `x : B ⟶ X` lie over the end of
the homotopy `b`, and let the homotopy be given on `A`. Suppose that `A` contains the vertices of
`B` and that the last vertex of every simplex outside `A` traces out an equivalence. Then the
homotopy extends to `B`. -/
theorem exists_pull [Quasicategory S] [Quasicategory X] (p : X ⟶ S) [InnerFibration p]
    {A : B.Subcomplex} (b : Δ[1] ⊗ B ⟶ S) (x : B ⟶ X) (hx : x ≫ p = atEnd 1 _ ≫ b)
    (a : Δ[1] ⊗ (A : SSet) ⟶ X) (hab : a ≫ p = Δ[1] ◁ A.ι ≫ b)
    (hax : atEnd 1 _ ≫ a = A.ι ≫ x) (hA : ∀ v : B _⦋0⦌, v ∈ A.obj _) (P : B _⦋0⦌ → Prop)
    (ha : ∀ v : (A : SSet) _⦋0⦌, P v.val → (Edge.mk' (track a v)).IsEquivalence)
    (hP : ∀ (n : ℕ) (c : Δ[n] ⟶ B), yonedaEquiv c ∉ A.obj _ →
      P (c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)))) :
    ∃ H : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ H = a ∧ H ≫ p = b ∧ atEnd 1 _ ≫ H = x := by
  obtain ⟨H, h₁, h₂, h₃, -⟩ := exists_homotopy_of_cells 1 p b x a hab hax P
    (fun e ↦ (Edge.mk' e).IsEquivalence) ha (fun n c hcA t ht₁ ht₂ ht₃ ↦ by
      have hc : (c ≫ x) ≫ p = atEnd 1 _ ≫ Δ[1] ◁ c ≫ b := by
        rw [Category.assoc, hx, ← Category.assoc, ← atEnd_natural, Category.assoc]
      cases n with
      | zero => exact (hcA (hA _)).elim
      | succ n =>
        obtain ⟨a, ha₁, ha₂, ha₃⟩ := glue p 1 t (c ≫ x) (Δ[1] ◁ c ≫ b) ht₁ ht₂ hc
          (horn_one_ι_eq_const 1) (horn.ι 1 0 (by decide))
        obtain ⟨s, hs₁, hs₂⟩ := lift_union_one p a _ ha₁ (by
          rw [ha₂]
          exact ht₃ _ (hP _ c hcA))
        obtain ⟨hs₃, hs₄⟩ := ha₃ s hs₁
        refine ⟨s, hs₃, hs₂, hs₄, fun v hv ↦ ?_⟩
        have h := ht₃ ⟨v, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩ hv
        rw [← hs₃, track_whisker] at h
        exact h)
  exact ⟨H, h₁, h₂, h₃⟩

/-- The form of `exists_push` for a monomorphism. -/
theorem exists_push_mono (p : X ⟶ S) [CoCartesianFibration p] {A : SSet.{u}} (i : A ⟶ B) [Mono i]
    (b : Δ[1] ⊗ B ⟶ S) (x : B ⟶ X) (hx : x ≫ p = atEnd 0 _ ≫ b)
    (a : Δ[1] ⊗ A ⟶ X) (hab : a ≫ p = Δ[1] ◁ i ≫ b) (hax : atEnd 0 _ ≫ a = i ≫ x)
    (ha : ∀ v, (Edge.mk' (track a v)).IsCoCartesian p) :
    ∃ H : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ i ≫ H = a ∧ H ≫ p = b ∧ atEnd 0 _ ≫ H = x ∧
      ∀ v, (Edge.mk' (track H v)).IsCoCartesian p := by
  let e := asIso (Subcomplex.toRange i)
  have he : e.inv ≫ i = (Subcomplex.range i).ι := by
    rw [Iso.inv_comp_eq]
    exact (Subcomplex.toRange_ι i).symm
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := exists_push p (A := Subcomplex.range i) b x hx (Δ[1] ◁ e.inv ≫ a)
    (by rw [Category.assoc, hab, ← MonoidalCategory.whiskerLeft_comp_assoc, he])
    (by rw [← Category.assoc, atEnd_natural, Category.assoc, hax, ← Category.assoc, he])
    (fun v ↦ by rw [track_whisker]; exact ha _)
  refine ⟨H, ?_, h₂, h₃, h₄⟩
  have hi : i = e.hom ≫ (Subcomplex.range i).ι := (Subcomplex.toRange_ι i).symm
  conv_lhs => rw [hi]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The form of `exists_pull` for a monomorphism. -/
theorem exists_pull_mono [Quasicategory S] [Quasicategory X] (p : X ⟶ S) [InnerFibration p]
    {A : SSet.{u}} (i : A ⟶ B) [Mono i] (b : Δ[1] ⊗ B ⟶ S) (x : B ⟶ X)
    (hx : x ≫ p = atEnd 1 _ ≫ b) (a : Δ[1] ⊗ A ⟶ X) (hab : a ≫ p = Δ[1] ◁ i ≫ b)
    (hax : atEnd 1 _ ≫ a = i ≫ x) (hA : ∀ v : B _⦋0⦌, v ∈ (Subcomplex.range i).obj _)
    (P : B _⦋0⦌ → Prop)
    (ha : ∀ v : A _⦋0⦌, P (i.app _ v) → (Edge.mk' (track a v)).IsEquivalence)
    (hP : ∀ (n : ℕ) (c : Δ[n] ⟶ B), yonedaEquiv c ∉ (Subcomplex.range i).obj _ →
      P (c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)))) :
    ∃ H : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ i ≫ H = a ∧ H ≫ p = b ∧ atEnd 1 _ ≫ H = x := by
  let e := asIso (Subcomplex.toRange i)
  have he : e.inv ≫ i = (Subcomplex.range i).ι := by
    rw [Iso.inv_comp_eq]
    exact (Subcomplex.toRange_ι i).symm
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_pull p (A := Subcomplex.range i) b x hx (Δ[1] ◁ e.inv ≫ a)
    (by rw [Category.assoc, hab, ← MonoidalCategory.whiskerLeft_comp_assoc, he])
    (by rw [← Category.assoc, atEnd_natural, Category.assoc, hax, ← Category.assoc, he])
    hA P (fun v hv ↦ by
      rw [track_whisker]
      refine ha _ ?_
      rw [← NatTrans.comp_app_apply, he]
      exact hv) hP
  refine ⟨H, ?_, h₂, h₃⟩
  have hi : i = e.hom ≫ (Subcomplex.range i).ι := (Subcomplex.toRange_ι i).symm
  conv_lhs => rw [hi]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- A constant homotopy traces out equivalences. -/
theorem track_snd_isEquivalence (x : B ⟶ X) (v : B _⦋0⦌) :
    (Edge.mk' (track (snd Δ[1] B ≫ x) v)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.id (x.app _ v)) ?_).2
    (Edge.isEquivalence_id _)
  rw [Edge.mk'_edge, track, lift_snd_assoc, const_comp, yonedaEquiv_const_one]

/-- A constant homotopy traces out coCartesian edges. -/
theorem track_snd_isCoCartesian [Quasicategory S] (p : X ⟶ S) [InnerFibration p] (x : B ⟶ X)
    (v : B _⦋0⦌) : (Edge.mk' (track (snd Δ[1] B ≫ x) v)).IsCoCartesian p :=
  isCoCartesian_of_isEquivalence p _ (track_snd_isEquivalence x v)

end Prism

end Masullo.Complete.EInfinity.SectionLimit
