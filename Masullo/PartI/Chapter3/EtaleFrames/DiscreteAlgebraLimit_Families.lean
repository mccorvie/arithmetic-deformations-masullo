module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Compose
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Prism
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Families of coCartesian edges

Families of coCartesian edges with the same source are unique up to equivalence, and composites of
such families exist. A family over an edge with source prescribed is compared with the coCartesian
family through a transformation in the target fibre.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Triangles

variable {X S Z : SSet.{u}} {p : X ⟶ S}

private theorem delta_whisker (P : Δ[1] ⊗ Z ⟶ X) (i j : Fin 2)
    (h : (stdSimplex.δ j : Δ[0] ⟶ (Δ[1] : SSet.{u})) = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    Z ◁ stdSimplex.δ j ≫ (β_ Z Δ[1]).hom ≫ P = fst Z Δ[0] ≫ atEnd i Z ≫ P := by
  rw [h, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem track_app (P : Δ[1] ⊗ Z ⟶ X) (z : Z _⦋0⦌) :
    track P z = ((β_ Z Δ[1]).hom ≫ P).app _ (Z.σ 0 z, yonedaEquiv (𝟙 Δ[1])) := by
  have h : track P z = P.app _ ((lift (𝟙 Δ[1]) (SSet.const z)).app _ (yonedaEquiv (𝟙 Δ[1]))) := by
    rw [track, ← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [h]
  exact congrArg (P.app _) (Prod.ext rfl (const_app_one (W := Δ[1]) z _))

/-- Fill a family of triangles from its first and long edges. -/
private theorem exists_push_triangle [InnerFibration p] (β : Δ[2] ⟶ S) (P R : Δ[1] ⊗ Z ⟶ X)
    (hP : P ≫ p = fst _ _ ≫ stdSimplex.δ 2 ≫ β) (hR : R ≫ p = fst _ _ ≫ stdSimplex.δ 1 ≫ β)
    (h : atEnd 0 _ ≫ P = atEnd 0 _ ≫ R)
    (hc : ∀ z, (Edge.mk' (track P z)).IsCoCartesian p) :
    ∃ H : Δ[2] ⊗ Z ⟶ X, H ≫ p = fst _ _ ≫ β ∧ stdSimplex.δ 2 ▷ Z ≫ H = P ∧
      stdSimplex.δ 1 ▷ Z ≫ H = R := by
  let b : (Λ[2, 0] : SSet) ⟶ (ihom Z).obj X := horn₂₀.isPushout.desc
    (curry ((β_ _ _).hom ≫ P)) (curry ((β_ _ _).hom ≫ R)) (by
      rw [← curry_natural_left, ← curry_natural_left, delta_whisker P 0 1 stdSimplex.δ_one_eq_const,
        delta_whisker R 0 1 stdSimplex.δ_one_eq_const, h])
  have h₁ : Z ◁ horn₂₀.ι₀₁ ≫ uncurry b = (β_ _ _).hom ≫ P := by
    rw [← uncurry_natural_left, horn₂₀.isPushout.inl_desc, uncurry_curry]
  have h₂ : Z ◁ horn₂₀.ι₀₂ ≫ uncurry b = (β_ _ _).hom ≫ R := by
    rw [← uncurry_natural_left, horn₂₀.isPushout.inr_desc, uncurry_curry]
  have hb : uncurry b ≫ p = snd _ _ ≫ Λ[2, 0].ι ≫ β := by
    apply curry_injective
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [← curry_natural_left, ← curry_natural_left, reassoc_of% h₁, hP]
      simp
    · rw [← curry_natural_left, ← curry_natural_left, reassoc_of% h₂, hR]
      simp
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_tensor_horn_zero (m := 0) p β (uncurry b) hb fun z ↦ by
    refine (hc z).of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, track_app, ← h₁, horn.edge_two_zero_eq_ι_app]
    rfl
  refine ⟨(β_ _ _).hom ≫ l, by rw [Category.assoc, hl₂]; simp, ?_, ?_⟩
  · have e : Z ◁ stdSimplex.δ 2 ≫ l = (β_ _ _).hom ≫ P := by
      rw [← h₁, ← hl₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
    rw [BraidedCategory.braiding_naturality_left_assoc, e, ← Category.assoc]
    simp
  · have e : Z ◁ stdSimplex.δ 1 ≫ l = (β_ _ _).hom ≫ R := by
      rw [← h₂, ← hl₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
    rw [BraidedCategory.braiding_naturality_left_assoc, e, ← Category.assoc]
    simp

/-- Fill a family of triangles from its two composable edges. -/
private theorem exists_comp_triangle [InnerFibration p] (β : Δ[2] ⟶ S) (P Q : Δ[1] ⊗ Z ⟶ X)
    (hP : P ≫ p = fst _ _ ≫ stdSimplex.δ 2 ≫ β) (hQ : Q ≫ p = fst _ _ ≫ stdSimplex.δ 0 ≫ β)
    (h : atEnd 1 _ ≫ P = atEnd 0 _ ≫ Q) :
    ∃ H : Δ[2] ⊗ Z ⟶ X, H ≫ p = fst _ _ ≫ β ∧ stdSimplex.δ 2 ▷ Z ≫ H = P ∧
      stdSimplex.δ 0 ▷ Z ≫ H = Q := by
  let b : (Λ[2, 1] : SSet) ⟶ (ihom Z).obj X := horn₂₁.isPushout.desc
    (curry ((β_ _ _).hom ≫ P)) (curry ((β_ _ _).hom ≫ Q)) (by
      rw [← curry_natural_left, ← curry_natural_left, delta_whisker P 1 0 stdSimplex.δ_zero_eq_const,
        delta_whisker Q 0 1 stdSimplex.δ_one_eq_const, h])
  have h₁ : horn₂₁.ι₀₁ ≫ b = curry ((β_ _ _).hom ≫ P) := horn₂₁.isPushout.inl_desc _ _ _
  have h₂ : horn₂₁.ι₁₂ ≫ b = curry ((β_ _ _).hom ≫ Q) := horn₂₁.isPushout.inr_desc _ _ _
  have sq : CommSq b Λ[2, 1].ι ((ihom Z).map p) (curry (snd _ _ ≫ β)) := ⟨by
    refine horn₂₁.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% h₁, ← curry_natural_right, ← curry_natural_left, ← curry_natural_left,
        Category.assoc, hP]
      simp
    · rw [reassoc_of% h₂, ← curry_natural_right, ← curry_natural_left, ← curry_natural_left,
        Category.assoc, hQ]
      simp⟩
  have : HasLiftingProperty Λ[2, 1].ι ((ihom Z).map p) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)) _ InnerFibration.mem
  have hl₁ := sq.fac_left
  have hl₂ : uncurry sq.lift ≫ p = snd _ _ ≫ β := by
    rw [← uncurry_natural_right, sq.fac_right, uncurry_curry]
  refine ⟨(β_ _ _).hom ≫ uncurry sq.lift, by rw [Category.assoc, hl₂]; simp, ?_, ?_⟩
  · have e : Z ◁ stdSimplex.δ 2 ≫ uncurry sq.lift = (β_ _ _).hom ≫ P := by
      rw [← uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hl₁]
      exact (congrArg uncurry h₁).trans (uncurry_curry _)
    rw [BraidedCategory.braiding_naturality_left_assoc, e, ← Category.assoc]
    simp
  · have e : Z ◁ stdSimplex.δ 0 ≫ uncurry sq.lift = (β_ _ _).hom ≫ Q := by
      rw [← uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hl₁]
      exact (congrArg uncurry h₂).trans (uncurry_curry _)
    rw [BraidedCategory.braiding_naturality_left_assoc, e, ← Category.assoc]
    simp

private theorem atEnd_delta {H : Δ[2] ⊗ Z ⟶ X} (i : Fin 2) (j : Fin 3) (i' : Fin 2) (j' : Fin 3)
    (h : (stdSimplex.δ j).app _ (stdSimplex.obj₀Equiv.symm i) =
      (stdSimplex.δ j').app _ (stdSimplex.obj₀Equiv.symm i' : (Δ[1] : SSet.{u}) _⦋0⦌)) :
    atEnd i Z ≫ stdSimplex.δ j ▷ Z ≫ H = atEnd i' Z ≫ stdSimplex.δ j' ▷ Z ≫ H := by
  rw [← Category.assoc, ← Category.assoc, atEnd, atEnd, lift_whiskerRight, lift_whiskerRight,
    const_comp, const_comp, h]

private theorem delta_track (H : Δ[2] ⊗ Z ⟶ X) (i : Fin 3) (z : Z _⦋0⦌) :
    X.δ i (yonedaEquiv (lift (𝟙 Δ[2]) (SSet.const z) ≫ H)) = track (stdSimplex.δ i ▷ Z ≫ H) z := by
  rw [track, ← stdSimplex.yonedaEquiv_δ_comp]
  congr 1

/-- The triangle traced out by a vertex in a family of triangles. -/
private theorem exists_compStruct (H : Δ[2] ⊗ Z ⟶ X) (z : Z _⦋0⦌) :
    ∃ (x y w : X _⦋0⦌) (f : Edge x y) (g : Edge y w) (h : Edge x w) (_ : f.CompStruct g h),
      f.edge = track (stdSimplex.δ 2 ▷ Z ≫ H) z ∧ g.edge = track (stdSimplex.δ 0 ▷ Z ≫ H) z ∧
        h.edge = track (stdSimplex.δ 1 ▷ Z ≫ H) z := by
  let t := yonedaEquiv (lift (𝟙 Δ[2]) (SSet.const z) ≫ H)
  let f : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 2 t)) := Edge.mk (X.δ 2 t) rfl rfl
  let g : Edge (X.δ 0 (X.δ 2 t)) (X.δ 0 (X.δ 0 t)) := Edge.mk (X.δ 0 t)
    (X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl
  let h : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 (X.δ 0 t)) := Edge.mk (X.δ 1 t)
    (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t).symm
    (X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl t)
  exact ⟨_, _, _, f, g, h, Edge.CompStruct.mk t rfl rfl rfl, delta_track H 2 z, delta_track H 0 z,
    delta_track H 1 z⟩

/-- **Composites of coCartesian families.** -/
theorem exists_comp_family [Quasicategory S] [InnerFibration p] {s t r : S _⦋0⦌} {e : Edge s t}
    {f : Edge t r} {g : Edge s r} (c : e.CompStruct f g) (P Q : Δ[1] ⊗ Z ⟶ X)
    (hP : P ≫ p = fst _ _ ≫ yonedaEquiv.symm e.edge)
    (hQ : Q ≫ p = fst _ _ ≫ yonedaEquiv.symm f.edge) (h : atEnd 1 _ ≫ P = atEnd 0 _ ≫ Q)
    (hcP : ∀ z, (Edge.mk' (track P z)).IsCoCartesian p)
    (hcQ : ∀ z, (Edge.mk' (track Q z)).IsCoCartesian p) :
    ∃ R : Δ[1] ⊗ Z ⟶ X, R ≫ p = fst _ _ ≫ yonedaEquiv.symm g.edge ∧
      atEnd 0 _ ≫ R = atEnd 0 _ ≫ P ∧ atEnd 1 _ ≫ R = atEnd 1 _ ≫ Q ∧
      ∀ z, (Edge.mk' (track R z)).IsCoCartesian p := by
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_comp_triangle (p := p) (yonedaEquiv.symm c.simplex) P Q
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, hP])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, hQ]) h
  refine ⟨stdSimplex.δ 1 ▷ Z ≫ H, ?_, ?_, ?_, fun z ↦ ?_⟩
  · rw [Category.assoc, h₁, whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
  · rw [← h₂, atEnd_delta 0 1 0 2 (by ext i; fin_cases i; rfl)]
  · rw [← h₃, atEnd_delta 1 1 1 0 (by ext i; fin_cases i; rfl)]
  · obtain ⟨_, _, _, f, g, h, c, hf, hg, hh⟩ := exists_compStruct H z
    refine (isCoCartesian_of_compStruct c ((hcP z).of_edge_eq ?_)
      ((hcQ z).of_edge_eq ?_)).of_edge_eq hh
    · rw [hf, h₂]; rfl
    · rw [hg, h₃]; rfl

/-- **Comparison with a coCartesian family.** Two families over the same edge with the same source,
the first of them coCartesian, are compared by a transformation in the target fibre. It is an
equivalence exactly where the second family is coCartesian. -/
theorem exists_comparison [Quasicategory S] [InnerFibration p] {s t : S _⦋0⦌} (e : Edge s t)
    (P R : Δ[1] ⊗ Z ⟶ X) (hP : P ≫ p = fst _ _ ≫ yonedaEquiv.symm e.edge)
    (hR : R ≫ p = fst _ _ ≫ yonedaEquiv.symm e.edge) (h : atEnd 0 _ ≫ P = atEnd 0 _ ≫ R)
    (hc : ∀ z, (Edge.mk' (track P z)).IsCoCartesian p) :
    ∃ A : Δ[1] ⊗ Z ⟶ fiber p t, atEnd 0 _ ≫ A ≫ (fiber p t).ι = atEnd 1 _ ≫ P ∧
      atEnd 1 _ ≫ A ≫ (fiber p t).ι = atEnd 1 _ ≫ R ∧
      ∀ z, (Edge.mk' (track A z)).IsEquivalence ↔ (Edge.mk' (track R z)).IsCoCartesian p := by
  let β : Δ[2] ⟶ S := yonedaEquiv.symm (S.σ 1 e.edge)
  have hβ₂ : stdSimplex.δ 2 ≫ β = yonedaEquiv.symm e.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg yonedaEquiv.symm (δ_comp_σ_succ_apply (1 : Fin 2) _)
  have hβ₁ : stdSimplex.δ 1 ≫ β = yonedaEquiv.symm e.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg yonedaEquiv.symm (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hβ₀ : stdSimplex.δ 0 ≫ β = SSet.const t := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one,
      Edge.id_edge]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (S.σ 0) e.tgt_eq)
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_push_triangle β P R (by rw [hβ₂, hP]) (by rw [hβ₁, hR]) h hc
  let A : Δ[1] ⊗ Z ⟶ fiber p t := fiber.lift (stdSimplex.δ 0 ▷ Z ≫ H) p t (by
    rw [Category.assoc, h₁, whiskerRight_fst_assoc, hβ₀, comp_const])
  have hA : A ≫ (fiber p t).ι = stdSimplex.δ 0 ▷ Z ≫ H := fiber.lift_ι _ _ _ _
  refine ⟨A, ?_, ?_, fun z ↦ ?_⟩
  · rw [hA, ← h₂, atEnd_delta 0 0 1 2 (by ext i; fin_cases i; rfl)]
  · rw [hA, ← h₃, atEnd_delta 1 0 1 1 (by ext i; fin_cases i; rfl)]
  · let T := yonedaEquiv (lift (𝟙 Δ[2]) (SSet.const z) ≫ H)
    let a : (fiber p t : SSet) _⦋1⦌ := track A z
    have ha : a.val = X.δ 0 T := by
      rw [delta_track, ← hA, track_comp]
      rfl
    let F : Edge (X.δ 1 (X.δ 2 T)) ((fiber p t : SSet).δ 1 a).val := Edge.mk (X.δ 2 T) rfl
      ((X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) T).trans (congrArg (X.δ 1) ha.symm))
    let F' : Edge (X.δ 1 (X.δ 2 T)) ((fiber p t : SSet).δ 0 a).val := Edge.mk (X.δ 1 T)
      (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T).symm
      ((X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl T).trans (congrArg (X.δ 0) ha.symm))
    let G : Edge ((fiber p t : SSet).δ 1 a) ((fiber p t : SSet).δ 0 a) := Edge.mk a rfl rfl
    let c : F.CompStruct (G.map (fiber p t).ι) F' := Edge.CompStruct.mk T rfl ha.symm rfl
    have hF₀ : F.edge = track P z := (delta_track H 2 z).trans (by rw [h₂])
    have hF₁ : F'.edge = track R z := (delta_track H 1 z).trans (by rw [h₃])
    have hF : F.IsCoCartesian p := (hc z).of_edge_eq hF₀.symm
    have hT : p.app _ T = S.σ 1 (p.app _ F.edge) := by
      have e₁ : p.app _ T = S.σ 1 e.edge := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, h₁, lift_fst_assoc, Category.id_comp,
          Equiv.apply_symm_apply]
      have e₂ : p.app _ F.edge = e.edge := by
        rw [hF₀, ← track_comp, hP, track, lift_fst_assoc, Category.id_comp,
          Equiv.apply_symm_apply]
      rw [e₁, e₂]
    constructor
    · intro hG
      have hG' : (G.map (fiber p t).ι).IsEquivalence :=
        ((Edge.isEquivalence_iff_of_edge_eq rfl).1 hG : G.IsEquivalence).map _
      exact (isCoCartesian_of_compStruct c hF
        (isCoCartesian_of_isEquivalence p _ hG')).of_edge_eq hF₁
    · intro hR'
      exact (Edge.isEquivalence_iff_of_edge_eq rfl).1
        (hF.isEquivalence_of_compStruct (hR'.of_edge_eq hF₁.symm : F'.IsCoCartesian p) c hT)

end Triangles

end Masullo.Complete.EInfinity.SectionLimit
