module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Imports

/-!
# Inert sections for the derived algebra comparisons

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46, (I.1.6.4.2).
The strict construction takes values in sections of the operator nerve.
Passing to the derived symmetric monoidal category requires the explicit
coCartesian preservation and fibre hypotheses below.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet
open MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

-- The prism and comparison proofs adapt the arguments in the pinned
-- TauCeti Isom, CoCartesian.HornFilling and CoCartesian.Uniqueness modules
-- (Tau Ceti contributors, Apache 2.0) to families over the given base edge.
section Families

open CategoryTheory.Limits

variable {X S Z : SSet.{1}} (p : X ⟶ S) {s u : S _⦋0⦌} (e : Edge s u)
local notation "baseEdge" => SSet.yonedaEquiv.symm e.edge
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

-- Families of coCartesian arrows over a fixed edge. Evaluation at the
-- source will have the right lifting property against all monomorphisms.
private def paths : (ihomOver p baseEdge : SSet).Subcomplex :=
  (ihomOver p baseEdge : SSet).fullEnhancedSubcategory fun f ↦
    (Edge.mk' (SSet.yonedaEquiv (ihomOver.obj₀Equiv f).val)).IsCoCartesian p

private def line (f : Z ⟶ paths p e) : Δ[1] ⊗ Z ⟶ X :=
  (ihomOver.homEquiv (f ≫ (paths p e).ι)).val

private theorem line_over (f : Z ⟶ paths p e) : line p e f ≫ p = fst _ _ ≫ baseEdge :=
  (ihomOver.homEquiv (f ≫ (paths p e).ι)).property

private theorem line_pre {Y : SSet.{1}} (k : Y ⟶ Z) (f : Z ⟶ paths p e) :
    line p e (k ≫ f) = Δ[1] ◁ k ≫ line p e f := by
  rw [line, Category.assoc, ihomOver.homEquiv_comp_coe]
  rfl

private theorem line_cart (f : Z ⟶ paths p e) (z : Z _⦋0⦌) :
    (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const z) ≫ line p e f))).IsCoCartesian p := by
  have h := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mp (f.app _ z).property
  change (Edge.mk' (SSet.yonedaEquiv (ihomOver.obj₀Equiv
    ((f ≫ (paths p e).ι).app _ z)).val)).IsCoCartesian p at h
  rw [ihomOver.obj₀Equiv_app_coe] at h
  exact h

private theorem lift_line (a : Δ[1] ⊗ Z ⟶ X) (ha : a ≫ p = fst _ _ ≫ baseEdge)
    (hc : ∀ z : Z _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const z) ≫ a))).IsCoCartesian p) :
    ∃ f : Z ⟶ paths p e, line p e f = a := by
  let f := ihomOver.homEquiv.symm ⟨a, ha⟩
  have hf : Subcomplex.range f ≤ paths p e := by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro z
    dsimp only [f]
    rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply]
    exact hc z
  refine ⟨Subcomplex.lift _ hf, ?_⟩
  rw [line, Subcomplex.lift_ι, show f = ihomOver.homEquiv.symm ⟨a, ha⟩ from rfl, Equiv.apply_symm_apply]

private theorem line_ext {f g : Z ⟶ paths p e} (h : line p e f = line p e g) : f = g :=
  (cancel_mono (paths p e).ι).mp (ihomOver.homEquiv.injective (Subtype.ext h))

private theorem base_zero : (baseEdge).app _ v₀ = s := by
  rw [← SSet.yonedaEquiv_const v₀, ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
    Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

private theorem base_one : (baseEdge).app _ v₁ = u := by
  rw [← SSet.yonedaEquiv_const v₁, ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
    Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]

private def start : (paths p e : SSet) ⟶ fiber p s :=
  fiber.lift (lift (SSet.const v₀) (𝟙 _) ≫ line p e (𝟙 _)) p s (by
    rw [Category.assoc, line_over, lift_fst_assoc, const_comp, base_zero])

private def finish : (paths p e : SSet) ⟶ fiber p u :=
  fiber.lift (lift (SSet.const v₁) (𝟙 _) ≫ line p e (𝟙 _)) p u (by
    rw [Category.assoc, line_over, lift_fst_assoc, const_comp, base_one])

private theorem start_eq (f : Z ⟶ paths p e) :
    f ≫ start p e ≫ (fiber p s).ι = lift (SSet.const v₀) (𝟙 _) ≫ line p e f := by
  rw [start, fiber.lift_ι, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.comp_id f, line_pre, lift_whiskerLeft_assoc, Category.id_comp, Category.comp_id]

private theorem finish_eq (f : Z ⟶ paths p e) :
    f ≫ finish p e ≫ (fiber p u).ι = lift (SSet.const v₁) (𝟙 _) ≫ line p e f := by
  rw [finish, fiber.lift_ι, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.comp_id f, line_pre, lift_whiskerLeft_assoc, Category.id_comp, Category.comp_id]

-- This is the relative prism argument for evaluation at zero, using
-- TauCeti's coCartesian horn filler in place of the absolute isomorphism case.
private theorem prism [InnerFibration p] {n : ℕ}
    (t : (∂Δ[n + 1] : SSet) ⟶ paths p e) (b : Δ[n + 1] ⟶ fiber p s)
    (h : t ≫ start p e = ∂Δ[n + 1].ι ≫ b) :
    ∃ L : Δ[1] ⊗ Δ[n + 1] ⟶ X, L ≫ p = fst _ _ ≫ baseEdge ∧
      Δ[1] ◁ ∂Δ[n + 1].ι ≫ L = line p e t ∧
      lift (SSet.const v₀) (𝟙 _) ≫ L = b ≫ (fiber p s).ι := by
  let d := b ≫ (fiber p s).ι
  have hw : Λ[1, 0].ι ▷ _ ≫ line p e t =
      (Λ[1, 0] : SSet) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ d := by
    have hk : Λ[1, 0].ι ▷ (∂Δ[n + 1] : SSet.{1}) = snd _ _ ≫ lift (SSet.const v₀) (𝟙 _) := by
      ext : 1 <;> simp [horn_one_ι_eq_const]
    rw [hk, Category.assoc, ← start_eq, ← Category.assoc t, h,
      whiskerLeft_snd_assoc, Category.assoc]
  have hp := Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]
  let a := hp.desc (line p e t) (snd _ _ ≫ d) hw
  have ha : a ≫ p = (Subcomplex.unionProd Λ[1, 0] ∂Δ[n + 1]).ι ≫ fst _ _ ≫ baseEdge := by
    apply hp.hom_ext
    · simp [a, line_over]
    · simp [a, d, horn_one_ι_eq_const]
      exact congrArg (fun x ↦ SSet.const x) (base_zero e).symm
  obtain ⟨L, hl, hlp⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero p a _ ha
    (prodStdSimplex.const_mem_unionProd_boundary _ 0 _) (by
      let z : (∂Δ[n + 1] : SSet.{1}) _⦋0⦌ :=
        ⟨stdSimplex.const (n + 1) 0 _, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
      have h₁ := congr($(hp.inl_desc (line p e t) (snd _ _ ≫ d) hw).app _
        (SSet.yonedaEquiv (𝟙 Δ[1]), (SSet.const z : Δ[1] ⟶ _).app _
          (SSet.yonedaEquiv (𝟙 Δ[1]))))
      have h₂ : stdSimplex.edge.{1} (0+1) 0 1 (Fin.zero_le _) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
        ext i
        fin_cases i <;> rfl
      refine (line_cart p e t z).of_edge_eq ?_
      rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, ← Category.id_comp (lift _ _),
        SSet.yonedaEquiv_comp]
      simp only [Edge.mk'_edge, h₂]
      exact h₁.symm)
  refine ⟨L, hlp, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hl, hp.inl_desc]
  · let j : Δ[n + 1] ⟶ (Λ[1, 0] : SSet.{1}) :=
      stdSimplex.isTerminalObj₀.from _ ≫ horn.ι 0 1 (by decide)
    have hv : (lift (SSet.const v₀) (𝟙 _) : Δ[n + 1] ⟶ Δ[1] ⊗ Δ[n + 1]) =
        lift j (𝟙 _) ≫ Λ[1, 0].ι ▷ _ := by
      ext : 1 <;> simp [horn_one_ι_eq_const]
    rw [hv, Category.assoc, ← Subcomplex.unionProd.ι₂_ι, Category.assoc, hl,
      hp.inr_desc, lift_snd_assoc, Category.id_comp]

private theorem start_rlp [CoCartesianFibration p] :
    (MorphismProperty.monomorphisms SSet.{1}).rlp (start p e) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine ⟨fun {t b} sq ↦ ?_⟩
    let x := SSet.yonedaEquiv b
    have hx := fiber.app_coe_obj₀ p x
    obtain ⟨y, f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift
      (p := p) (e.ofEq hx.symm rfl)
    obtain ⟨k, hk⟩ := lift_line p e (Z := Δ[0]) (fst _ _ ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun w ↦ fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm w) hfe) (by
      intro z
      rw [lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hf.of_edge_eq rfl)
    refine ⟨⟨{ l := k, fac_left := by ext, fac_right := ?_ }⟩⟩
    rw [← cancel_mono (fiber p s).ι, Category.assoc, start_eq, hk, lift_fst_assoc,
      ← stdSimplex.δ_one_eq_const, Edge.δ_one_yonedaEquiv_symm]
    exact (SSet.yonedaEquiv.symm_apply_eq.mpr (SSet.yonedaEquiv_comp b (fiber p s).ι).symm)
  · refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨L, hl, ht, hb⟩ := prism p e t b sq.w
    obtain ⟨k, hk⟩ := lift_line p e L hl (by
      intro z
      let y : (∂Δ[n + 1] : SSet.{1}) _⦋0⦌ := ⟨z, by
        rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
      have he := line_cart p e t y
      rw [← ht, lift_whiskerLeft_assoc, const_comp] at he
      exact he)
    refine ⟨⟨{ l := k, fac_left := line_ext p e ?_, fac_right := ?_ }⟩⟩
    · rw [line_pre, hk, ht]
    · rw [← cancel_mono (fiber p s).ι, Category.assoc, start_eq, hk, hb]

private theorem family_transport [CoCartesianFibration p] :
    ∃ T : CoCartesianTransport p e, ∃ k : (fiber p s : SSet) ⟶ paths p e,
      k ≫ start p e = 𝟙 _ ∧ T.functor = k ≫ finish p e := by
  have := isSplitEpi_of_rlp_monomorphisms (start_rlp p e)
  let k := section_ (start p e)
  have hk : k ≫ start p e = 𝟙 _ := IsSplitEpi.id _
  refine ⟨{ functor := k ≫ finish p e
            homotopy := (β_ _ _).hom ≫ line p e k
            ι₀_homotopy := ?_
            ι₁_homotopy := ?_
            homotopy_comp := ?_
            isCoCartesian := ?_ }, k, hk, rfl⟩
  · rw [← Category.assoc, show ι₀ ≫ (β_ (fiber p s : SSet) Δ[1]).hom =
        lift (SSet.const v₀) (𝟙 _) from rfl, ← start_eq, ← Category.assoc, hk, Category.id_comp]
  · rw [← Category.assoc, show ι₁ ≫ (β_ (fiber p s : SSet) Δ[1]).hom =
        lift (SSet.const v₁) (𝟙 _) from rfl, ← finish_eq, Category.assoc]
  · rw [Category.assoc, line_over, braiding_hom_fst_assoc]
  · intro x
    rw [lift_braiding_hom_assoc]
    exact line_cart p e k x

private theorem related_finishes [CoCartesianFibration p] [Quasicategory S]
    (f g : Z ⟶ paths p e) (h : f ≫ start p e = g ≫ start p e) :
    ∃ a : Edge ((ihomObj₀Equiv _ _).symm (f ≫ finish p e))
      ((ihomObj₀Equiv _ _).symm (g ≫ finish p e)), a.IsEquivalence := by
  have hp := start_rlp p e
  have := (rlp_monomorphisms_iff.mp hp).1
  have : Quasicategory (paths p e : SSet) := quasicategory_of_innerFibration (start p e)
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms hp f g h
  let K : SSet.Homotopy (f ≫ finish p e) (g ≫ finish p e) :=
    .mk' (H.h ≫ finish p e) (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])
  refine ⟨(ihomEdgeEquiv _ _).symm K,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_⟩
  have hv : (((ihomEdgeEquiv _ _).symm H).map (evalAt x _)).IsEquivalence := by
    rw [← Edge.isEquivalence_map_iff_of_rightFibration (start p e)]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
      (Edge.isEquivalence_id ((f ≫ start p e).app _ x))
    rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp,
      Category.assoc, hH, lift_fst_assoc, const_comp]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (hv.map (finish p e))
  rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge,
    ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  rfl

private theorem compatible_endpoints [CoCartesianFibration p] [Quasicategory S]
    (a : Z ⟶ (fiber p s : SSet)) (b : Z ⟶ (fiber p u : SSet)) (H : Z ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = a ≫ (fiber p s).ι) (h₁ : ι₁ ≫ H = b ≫ (fiber p u).ι)
    (hp : H ≫ p = snd _ _ ≫ baseEdge)
    (hc : ∀ z : Z _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p) :
    ∃ T : CoCartesianTransport p e,
      ∃ v : Edge ((ihomObj₀Equiv _ _).symm (a ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm b), v.IsEquivalence := by
  obtain ⟨T, k, hk, ht⟩ := family_transport p e
  obtain ⟨g, hg⟩ := lift_line p e ((β_ Δ[1] Z).hom ≫ H)
    (by rw [Category.assoc, hp, braiding_hom_snd_assoc])
    (fun z ↦ by rw [lift_braiding_hom_assoc]; exact hc z)
  have ha : g ≫ start p e = a := by
    rw [← cancel_mono (fiber p s).ι, Category.assoc, start_eq, hg, lift_braiding_hom_assoc]
    exact h₀
  have hb : g ≫ finish p e = b := by
    rw [← cancel_mono (fiber p u).ι, Category.assoc, finish_eq, hg, lift_braiding_hom_assoc]
    exact h₁
  refine ⟨T, ?_⟩
  rw [ht, ← hb, ← Category.assoc]
  apply related_finishes
  rw [Category.assoc, hk, Category.comp_id, ha]

-- After applying a functor preserving coCartesian edges, the old
-- transport family and the new one have the same sources. Contractibility
-- over the sources gives a single equivalence of the target diagrams.
private theorem compatible_family [CoCartesianFibration p] [Quasicategory S]
    {Y : SSet.{1}} {q : Y ⟶ S} (U : CoCartesianTransport q e)
    (F : Y ⟶ X) (hF : F ≫ p = q)
    (hc : ∀ ⦃x y⦄ (a : Edge x y), a.IsCoCartesian q → (a.map F).IsCoCartesian p)
    (j : Z ⟶ (fiber q s : SSet)) :
    ∃ T : CoCartesianTransport p e,
      ∃ a : Edge ((ihomObj₀Equiv _ _).symm ((j ≫ fiber.map F hF s) ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (j ≫ U.functor ≫ fiber.map F hF u)), a.IsEquivalence := by
  refine compatible_endpoints p e (j ≫ fiber.map F hF s) (j ≫ U.functor ≫ fiber.map F hF u)
    (j ▷ Δ[1] ≫ U.homotopy ≫ F) ?_ ?_ ?_ ?_
  · rw [ι₀_comp_assoc, U.ι₀_homotopy_assoc, Category.assoc, fiber.map_ι]
  · rw [ι₁_comp_assoc, U.ι₁_homotopy_assoc, Category.assoc, Category.assoc, fiber.map_ι]
  · rw [Category.assoc, Category.assoc, hF, U.homotopy_comp, whiskerRight_snd_assoc]
  · intro z
    refine (hc _ (U.isCoCartesian (j.app _ z))).of_edge_eq ?_
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      Category.assoc, lift_whiskerRight_assoc, const_comp]

end Families

-- The following cylinder uses the simplex formulas from TauCeti's
-- Nerve.NatTrans and CategoryOfOperators.Segal, with different hom
-- universes for the tuple category and the operator category.
section TensorComparison

variable {m n : FinPointed.{1}}

private def push (u : m ⟶ n) :
    CategoryOfOperators.ι Flat m ⟶ tensorTransport R u ⋙ CategoryOfOperators.ι Flat n where
  app X := ((CategoryOfOperators.ι Flat m).obj X).toPushforward u
  naturality _ _ f := tensorTransport_naturality u f

private theorem uncurry_push (u : m ⟶ n) :
    Functor.uncurry.obj (ComposableArrows.mk₁ (push R u)) ⋙ toFinPointed Flat =
      CategoryTheory.Prod.fst _ _ ⋙ ComposableArrows.mk₁ u := by
  refine CategoryTheory.Functor.ext (fun ⟨a, X⟩ ↦ ?_) (fun ⟨a, X⟩ ⟨a', Y⟩ ⟨f, g⟩ ↦ ?_)
  · fin_cases a <;> rfl
  · have h := leOfHom f
    fin_cases a <;> fin_cases a' <;> dsimp at h <;> try omega
    all_goals simp [Functor.uncurry, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
      push, toFinPointed, CategoryOfOperators.ι]

-- The tuple and operator homs live in different universes. Write out the
-- nerve cylinder of the tensor natural transformation simplex by simplex.
private def includeTuple (m : FinPointed.{1}) :
    nerve (Fin m.len → Flat) ⟶ nerve (KFlatOp R) where
  app _ := ↾fun x ↦ x ⋙ CategoryOfOperators.ι Flat m
  naturality _ _ _ := rfl

private theorem push_end (u : m ⟶ n) {k : ℕ}
    (x : (nerve (Fin m.len → Flat) ⊗ Δ[1] : SSet) _⦋k⦌)
    (y : (nerve (Fin m.len → Flat)) _⦋k⦌) (b : Fin 2)
    (hx : x.1 = y) (hb : ∀ i, stdSimplex.asOrderHom x.2 i = b) :
    (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ (push R u)) =
      y ⋙ (ComposableArrows.mk₁ (push R u)).obj b := by
  rw [stdSimplex.asOrderHom_monotone_functor_eq_const _ b hb, ← hx]
  exact Functor.const_obj_prod'_comp_uncurry_obj _ b x.1

private def pushH (u : m ⟶ n) : SSet.Homotopy (includeTuple R m)
    (nerveMap (tensorTransport R u) ≫ includeTuple R n) :=
  SSet.Homotopy.mk'
    { app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ (push R u))
      naturality _ _ _ := rfl }
    (by
      refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact push_end R u _ x 0 (ι₀_app_fst x) (ι₀_app_snd_apply x))
    (by
      refine NatTrans.ext (funext fun ⟨⟨k⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact push_end R u _ x 1 (ι₁_app_fst x) (ι₁_app_snd_apply x))

private theorem push_vertical (u : m ⟶ n) (X : Fin m.len → Flat) :
    (pushH R u).h.app _ (verticalEdge (nerveEquiv.symm X)) =
      (nerve.edgeMk ((push R u).app X)).edge := by
  let v := verticalEdge (X := nerve (Fin m.len → Flat)) (nerveEquiv.symm X)
  have h₁ : v.1 = ComposableArrows.mk₁ (𝟙 X) :=
    (verticalEdge_fst _).trans (nerve.σ₀_mk₀_eq X)
  have h₂ : (stdSimplex.asOrderHom v.2).monotone.functor = 𝟭 (Fin 2) := by
    dsimp only [v]
    rw [verticalEdge_snd (X := nerve (Fin m.len → Flat)) (nerveEquiv.symm X)]
    exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (stdSimplex.asOrderHom v.2).monotone.functor.prod' v.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (push R u)) = _
  rw [h₁, h₂, nerve.edgeMk_edge]
  exact ComposableArrows.ext₁ rfl rfl (by simp)

private theorem push_over (u : m ⟶ n) :
    (pushH R u).h ≫ nerveMap (toFinPointed Flat) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  change ((stdSimplex.asOrderHom z.2).monotone.functor.prod' z.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ (push R u))) ⋙ toFinPointed Flat =
    (stdSimplex.asOrderHom z.2).monotone.functor ⋙ ComposableArrows.mk₁ u
  rw [Functor.assoc, uncurry_push]
  rfl

private theorem onTuples_ι (n : FinPointed.{1}) :
    onTuples R n ≫ (fiber (derivedArity R) n.vertex).ι =
      includeTuple R n ≫ localizeOp R := by
  erw [onTuples, Category.assoc, fiber.map_ι, ← Category.assoc]
  congr 1
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  exact nerveFiberIso_hom_app_coe Flat n k

/-- For every pointed map, preservation just of the chosen tensor lifts
gives a transport on actual fibres. On the original tuples it agrees
up to natural equivalence with the ordered fibrewise tensor. -/
theorem tensorTransport_comparison (h : PreservesTensorLifts R) (u : m ⟶ n) :
    ∃ T : CoCartesianTransport (derivedArity R) (nerve.edgeMk u),
      ∃ v : Edge ((ihomObj₀Equiv _ _).symm (onTuples R m ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (nerveMap (tensorTransport R u) ≫ onTuples R n)),
        v.IsEquivalence := by
  have := derivedArity_coCartesian R h
  refine compatible_endpoints (derivedArity R) (nerve.edgeMk u) (onTuples R m)
    (nerveMap (tensorTransport R u) ≫ onTuples R n)
    ((pushH R u).h ≫ localizeOp R) ?_ ?_ ?_ ?_
  · erw [← Category.assoc, SSet.Homotopy.h₀, onTuples_ι]
  · erw [← Category.assoc, SSet.Homotopy.h₁, Category.assoc, Category.assoc, onTuples_ι]
  · erw [Category.assoc, localizeOp_over]
    exact push_over R u
  · intro z
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
    refine (h ((CategoryOfOperators.ι Flat m).obj X) n u).of_edge_eq ?_
    erw [Edge.map_edge, Edge.mk'_edge, ← Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id,
      push_vertical]
    rfl

end TensorComparison

section Strict

open scoped MonObj
open Mathlib.Tactic.MonTauto
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I J : Type} (A : CommMon C)

private def multiply (l : List I) : listTensor (fun _ ↦ A.X) l ⟶ A.X :=
  match l with
  | [] => η[A.X]
  | _ :: t => A.X ◁ multiply t ≫ μ[A.X]

private theorem multiply_singleton (i : I) :
    multiply A [i] = (ρ_ A.X).hom := MonObj.mul_one _

private theorem multiply_perm {l l' : List I} (h : l.Perm l') :
    (listTensorPermIso (fun _ ↦ A.X) h).hom ≫ multiply A l' = multiply A l := by
  induction h with
  | nil => simp only [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  | cons i h ih =>
    rw [listTensorPermIso_cons _ _ h, whiskerLeftIso_hom, multiply, multiply,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
  | swap i j l =>
    by_cases h : j = i
    · subst j
      simp only [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
    rw [listTensorPermIso_swap _ h, listTensorSwapIso_hom]
    simp only [multiply, ← id_tensorHom]
    rw [← mul_assoc_inv, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      whiskerRight_comp_tensorHom_assoc, IsCommMonObj.mul_comm]
  | trans h k ih ik =>
    rw [← listTensorPermIso_hom_listTensorPermIso_hom _ h k, Category.assoc, ik, ih]

private theorem multiply_append (l t : List I) :
    (listTensorAppendIso (fun _ ↦ A.X) l t).hom ≫
      (multiply A l ⊗ₘ multiply A t) ≫ μ[A.X] = multiply A (l ++ t) := by
  induction l with
  | nil =>
    erw [listTensorAppendIso_nil, Iso.symm_hom, multiply, MonObj.one_mul_hom,
      Iso.inv_hom_id_assoc]
    rfl
  | cons i l ih =>
    erw [listTensorAppendIso_cons, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Category.assoc, multiply, ← id_tensorHom A.X (multiply A l),
      associator_inv_comp_tensorHom_tensorHom_comp_assoc, tensorHom_id, MonObj.mul_assoc,
      Iso.inv_hom_id_assoc, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ih]
    rfl

private theorem multiply_flatMap (L : J → List I) (t : List J) :
    (listTensorFlatMapIso (fun _ ↦ A.X) L t).hom ≫
      listTensorMap (fun j ↦ multiply A (L j)) t ≫ multiply A t =
      multiply A (t.flatMap L) := by
  induction t with
  | nil =>
    erw [listTensorFlatMapIso_nil, listTensorMap_nil, Iso.refl_hom, Category.id_comp,
      Category.id_comp]
    rfl
  | cons j t ih =>
    rw [listTensorFlatMapIso_cons, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
      listTensorMap_cons, multiply, tensorHom_comp_whiskerLeft_assoc,
      whiskerLeft_comp_tensorHom_assoc, ih, multiply_append]
    rfl

private theorem multiply_natural {B : CommMon C} (f : A ⟶ B) (l : List I) :
    listTensorMap (fun _ ↦ f.hom.hom) l ≫ multiply B l = multiply A l ≫ f.hom.hom := by
  have one : η[A.X] ≫ f.hom.hom = η[B.X] := f.hom.isMonHom_hom.one_hom
  have mul : μ[A.X] ≫ f.hom.hom = (f.hom.hom ⊗ₘ f.hom.hom) ≫ μ[B.X] := f.hom.isMonHom_hom.mul_hom
  induction l with
  | nil => erw [listTensorMap_nil, Category.id_comp, multiply, multiply, one]
  | cons i l ih =>
    erw [listTensorMap_cons, multiply, multiply, Category.assoc, mul,
      whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, ih]
    rfl

private theorem multiply_subst {B : CommMon C} (f : A ⟶ B) (L : J → List I) (t : List J) :
    (listTensorFlatMapIso (fun _ ↦ A.X) L t).hom ≫
      listTensorMap (fun j ↦ multiply A (L j) ≫ f.hom.hom) t ≫ multiply B t =
      multiply A (t.flatMap L) ≫ f.hom.hom := by
  erw [← listTensorMap_comp (fun j ↦ multiply A (L j)) (fun _ ↦ f.hom.hom), Category.assoc, multiply_natural,
    ← Category.assoc, ← Category.assoc, Category.assoc _ (listTensorMap _ _), multiply_flatMap]
  rfl

private def sectionEval (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] :
    FinPointed.{1} × CommMon C ⥤ CategoryOfOperators.{1} C where
  obj X := ⟨X.1, fun _ ↦ X.2.X⟩
  map {X Y} f := ⟨f.1, fun j ↦ multiply X.2 (f.1.fiber j) ≫ f.2.hom.hom⟩
  map_id X := by
    refine CategoryOfOperators.hom_ext rfl fun j ↦ ?_
    rw [CategoryOfOperators.id_app, listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
    change multiply X.2 (FinPointed.Hom.fiber (𝟙 X.1) j) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← multiply_singleton X.2 j, multiply_perm]
  map_comp {X Y Z} f g := by
    refine CategoryOfOperators.hom_ext rfl fun j ↦ ?_
    rw [CategoryOfOperators.comp_app, listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
    dsimp only
    erw [← Category.assoc _ (multiply Y.2 _) _, ← Category.assoc _ (_ ≫ multiply Y.2 _) _,
      multiply_subst, Category.assoc (multiply X.2 _) _ _,
      ← Category.assoc (listTensorPermIso _ _).hom, multiply_perm X.2]
    rfl

private theorem inert_fiber {m n : FinPointed.{1}} {u : m ⟶ n}
    (h : FinPointed.inert u) (j : Fin n.len) : ∃ i, u.fiber j = [i] := by
  have hu := (FinPointed.inert_iff u).mp h
  obtain ⟨k, hk, _⟩ := hu.existsUnique j.succ_ne_zero
  obtain ⟨i, rfl⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero
    (g := u) (x := k) (hk ▸ j.succ_ne_zero)
  refine ⟨i, List.perm_singleton.mp ((List.perm_ext_iff_of_nodup
    (u.nodup_fiber j) (List.nodup_singleton i)).mpr fun t ↦ ?_)⟩
  rw [FinPointed.Hom.mem_fiber, List.mem_singleton]
  exact ⟨fun ht ↦ hu.eq_of_toFun_succ_eq ht hk, fun he ↦ he.symm ▸ hk⟩

private theorem coCartesian_of_isos {X Y : CategoryOfOperators.{1} C} (f : X ⟶ Y)
    (hf : ∀ j, IsIso (f.app j)) :
    (toFinPointed.{1,0,1} C).IsStronglyCocartesian f.base f := by
  let g : (X.pushforward f.base).obj ⟶ Y.obj := f.app
  have : IsIso g := (isIso_pi_iff g).mpr hf
  let φ := (CategoryOfOperators.ι C Y.base).map g
  have hl : (toFinPointed.{1,0,1} C).IsHomLift (𝟙 Y.base) φ := isHomLift_iff.mpr rfl
  have hφ : X.toPushforward f.base ≫ φ = f := by
    refine CategoryOfOperators.hom_ext (Category.comp_id f.base) fun j ↦ ?_
    erw [comp_ofFamily_app]
    simp only [Category.id_comp]
    rfl
  have hc := Functor.IsStronglyCocartesian.comp (p := toFinPointed C)
    (f := f.base) (g := 𝟙 Y.base) (φ := X.toPushforward f.base) (ψ := φ)
  rwa [Category.comp_id, hφ] at hc

private def strictFamily (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] :
    nerve (CommMon C) ⟶ coherentSections (nerveMap (toFinPointed.{1} C)) :=
  ihomOver.homEquiv.symm
    ⟨{ app _ := ↾fun x ↦ x.1.prod' x.2 ⋙ sectionEval C
       naturality _ _ _ := rfl }, by rw [Category.comp_id]; rfl⟩

private theorem strictFamily_inert {x y : (nerve FinPointed.{1}) _⦋0⦌}
    (e : Edge x y) (h : FinPointed.inert e.edge.hom) :
    (e.map (ihomOver.obj₀Equiv ((strictFamily C).app (.op ⦋0⦌)
      (nerveEquiv.symm A))).val).IsCoCartesian (nerveMap (toFinPointed.{1,0,1} C)) := by
  let f := (sectionEval C).map (X := (e.edge.left, A)) (Y := (e.edge.right, A))
    (e.edge.hom, 𝟙 A)
  have hf : ∀ j, IsIso (f.app j) := by
    intro j
    change IsIso (multiply A (e.edge.hom.fiber j) ≫ 𝟙 A.X)
    obtain ⟨i, hi⟩ := inert_fiber h j
    rw [hi, multiply_singleton, Category.comp_id]
    infer_instance
  have := coCartesian_of_isos f hf
  refine (nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian
    (toFinPointed.{1,0,1} C) f.base f).of_edge_eq ?_
  erw [ihomOver.obj₀Equiv_app_coe (strictFamily C) (nerveEquiv.symm A), Edge.map_edge, NatTrans.comp_app_apply,
    lift_id_const_app_one, ← nerve.edgeMk_id, nerve.edgeMk_edge]
  unfold strictFamily
  erw [Equiv.apply_symm_apply]
  exact ComposableArrows.mk₁_hom (e.edge.prod' (ComposableArrows.mk₁ (𝟙 A)) ⋙ sectionEval C)

end Strict

section Sections

/-- The full subcategory of coherent sections on the inert-preserving
vertices. This construction makes sense already for an inner fibration.
Interpreting it as commutative algebras requires the monoidal conditions. -/
@[expose] def inertSections {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1}) :
    (coherentSections p : SSet).Subcomplex :=
  (coherentSections p : SSet).fullEnhancedSubcategory fun s ↦
    ∀ ⦃x y : (nerve FinPointed.{1}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
      (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian p

instance inertSectionsQuasicategory {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})
    [InnerFibration p] : Quasicategory (inertSections p : SSet) :=
  inferInstanceAs (Quasicategory ((coherentSections p : SSet).fullEnhancedSubcategory
    _ : SSet))

/-- A vertex is exactly a section taking inert edges to coCartesian edges. -/
def inertSectionEquiv {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1}) :
    (inertSections p : SSet) _⦋0⦌ ≃
      {s : {f : nerve FinPointed.{1} ⟶ X // f ≫ p = 𝟙 _} //
        ∀ ⦃x y : (nerve FinPointed.{1}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
          (e.map s.val).IsCoCartesian p} :=
  (fullEnhancedSubcategory.verticesEquiv _).trans
    ((ihomOver.obj₀Equiv (p := p) (f := 𝟙 _)).subtypeEquiv (fun _ ↦ Iff.rfl))

/-- Actual simplicial functor on strict commutative K-flat dg algebras
before localization. A simplex of algebra maps gives an entire family
of sections via iterated multiplication on each pointed fibre. -/
def strictSections :
    nerve (CommMon Flat) ⟶ inertSections (nerveMap.{1,1} (arity R)) :=
  Subcomplex.lift (strictFamily Flat) (by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro s
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective s
    exact fun _ _ e h ↦ strictFamily_inert A e h)

/-- Preservation of ordinary coCartesian edges by the specified localization.
This is a condition on the map over the base, independent of Segal equivalences. -/
@[expose] def PreservesOperators : Prop :=
  ∀ ⦃x y : (nerve (KFlatOp R)) _⦋0⦌⦄ (e : Edge x y),
    e.IsCoCartesian (nerveMap.{1,1} (arity R)) →
      (e.map (localizeOp R)).IsCoCartesian (derivedArity R)

theorem PreservesOperators.tensor {R : Type} [CommRing R] (h : PreservesOperators R) :
    PreservesTensorLifts R := fun X _ u ↦ h _ <|
  nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian
    (toFinPointed.{1,0,1} (flatCochains R).FullSubcategory) u (X.toPushforward u)

/-- Send whole diagrams of sections through localization. The parameter
simplices are unrestricted, as required for the full section subcategory. -/
def localizeSections (h : PreservesOperators R) :
    (inertSections (nerveMap.{1,1} (arity R)) : SSet) ⟶ inertSections (derivedArity R) :=
  let p := nerveMap.{1,1} (arity R)
  let z : (ihomOver (derivedArity R) p : SSet) _⦋0⦌ :=
    ihomOver.obj₀Equiv.symm ⟨localizeOp R, localizeOp_over R⟩
  Subcomplex.lift (ihomOver.compHom (inertSections p).ι (SSet.const z)) (by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro s x y e he
    rw [ihomOver.obj₀Equiv_compHom_app_coe]
    have hs := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mp s.property
    have hz : (SSet.const z : (inertSections p : SSet) ⟶ _).app _ s = z := by simp
    rw [hz, Equiv.apply_symm_apply]
    exact (h _ (hs e he)).of_edge_eq rfl)

end Sections

section Restriction

/-- The original singleton fibre with the specified additive presentation. -/
@[expose] def includeSingleton : nerve Flat ⟶ nerve (KFlatOp R) :=
  (nerveFiberOneIso Flat).inv ≫ (fiber (nerveMap.{1,1} (arity R))
    (FinPointed.mk 1).vertex).ι

/-- The restriction is prescribed exactly, including on diagrams of complexes. -/
theorem includeSingleton_localize :
    includeSingleton R ≫ localizeOp R = onSingleton R ≫
      (fiber (derivedArity R) (FinPointed.mk 1).vertex).ι := by
  erw [includeSingleton, onSingleton, Category.assoc, Category.assoc, fiber.map_ι]
  rfl

/-- The relative singleton diagram in the localized total space. -/
@[expose] def singletonRestriction :
    { a : nerve Flat ⟶ derivedOp R // a ≫ derivedArity R =
      includeSingleton R ≫ nerveMap.{1,1} (arity R) } :=
  ⟨onSingleton R ≫ (fiber (derivedArity R) (FinPointed.mk 1).vertex).ι, by
    rw [← includeSingleton_localize, Category.assoc, localizeOp_over]⟩

/-- TauCeti's preserving-extension condition with the singleton diagram
fixed. It suffices to test membership of the given localization vertex. -/
theorem preservesOperators_iff_fixedRestriction :
    PreservesOperators R ↔
      (ihomOver.fixedRestriction.obj₀Equiv (includeSingleton R) (singletonRestriction R)).symm
        ⟨⟨localizeOp R, localizeOp_over R⟩, includeSingleton_localize R⟩ ∈
        (ihomOver.fixedRestriction.coCartesianFunctors (includeSingleton R)
          (singletonRestriction R)).obj (.op ⦋0⦌) := by
  rw [ihomOver.fixedRestriction.mem_coCartesianFunctors_obj_zero_iff,
    ihomOver.fixedRestriction.obj₀Equiv_symm_apply_val, Equiv.apply_symm_apply]
  rfl

end Restriction

section Descent

open CategoryTheory.Limits
open Masullo.ADII.Affine.DerivedPilot (marking)

private theorem product_comparison {Z X : SSet.{1}} [Quasicategory X] {I : Type}
    (f g : Z ⟶ ∏ᶜ fun _ : I ↦ X)
    (h : ∀ i, ∃ e : Edge
      ((ihomObj₀Equiv _ _).symm (f ≫ Limits.Pi.π (fun _ : I ↦ X) i))
      ((ihomObj₀Equiv _ _).symm (g ≫ Limits.Pi.π (fun _ : I ↦ X) i)), e.IsEquivalence) :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g), e.IsEquivalence := by
  choose a ha using h
  let H (i : I) := ihomEdgeEquiv _ _ (a i)
  let K : SSet.Homotopy f g := .mk' (Limits.Pi.lift fun i ↦ (H i).h)
    (Limits.Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Limits.Pi.lift_comp_π, (H i).h₀])
    (Limits.Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Limits.Pi.lift_comp_π, (H i).h₁])
  refine ⟨(ihomEdgeEquiv _ _).symm K,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦
      (Edge.isEquivalence_iff_forall_isEquivalence_map_π _).2 fun i ↦
        (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((ha i).map (evalAt x _))⟩
  rw [← (ihomEdgeEquiv _ _).symm_apply_apply (a i), Edge.map_edge (Edge.map _ _),
    ihomEdgeEquiv_symm_map_evalAt_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp,
    Category.assoc, SSet.Homotopy.mk'_h, Limits.Pi.lift_comp_π]

private theorem inert_coordinate (h : PreservesOperators R) (n : FinPointed.{1}) (i : Fin n.len) :
    ∃ T : CoCartesianTransport (derivedArity R) (nerve.edgeMk (FinPointed.ρ i)),
      ∃ a : Edge ((ihomObj₀Equiv _ _).symm (onTuples R n ≫ T.functor))
        ((ihomObj₀Equiv _ _).symm (nerveMap (CategoryTheory.Pi.eval
          (fun _ : Fin n.len ↦ Flat) i) ≫ onSingleton R)), a.IsEquivalence := by
  have := derivedArity_coCartesian R h.tensor
  obtain ⟨T, ht⟩ := compatible_family (derivedArity R) (nerve.edgeMk (FinPointed.ρ i))
    (nerveFiberProjectionTransport Flat n i) (localizeOp R) (localizeOp_over R) h
    (nerveFiberIso Flat n).hom
  have he : (nerveFiberIso Flat n).hom ≫ nerveFiberProjection Flat n i =
      nerveMap (CategoryTheory.Pi.eval (fun _ : Fin n.len ↦ Flat) i) ≫
        (nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (nerveFiberOneIso Flat).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, nerveFiberOneIso_hom,
      nerveFiberProjection_comp_nerveFiberEval, nerveFiberIso_hom_eval]
  refine ⟨T, ?_⟩
  erw [nerveFiberProjectionTransport_functor, ← Category.assoc _ (nerveFiberProjection _ _ _),
    he, Category.assoc] at ht
  erw [onTuples, onSingleton]
  exact ht

/-- Preservation of coCartesian arrows suffices for compatible inert transports.
The comparison is a natural equivalence on the entire nerve of tuples. -/
theorem inertComparison_of_preserves (h : PreservesOperators R) : InertComparison R := by
  intro n
  choose T hT using inert_coordinate R h n
  refine ⟨T, product_comparison (X := (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet))
    _ _ (fun i ↦ ?_)⟩
  erw [Category.assoc, CoCartesianTransport.piFunctor_π, tupleProduct, Limits.Pi.lift_comp_π]
  exact hT i

/-- The fibrewise universal property required of the operator localization. -/
@[expose] def LocalizesTuples : Prop :=
  ∀ n, SSet.IsLocalization (onTuples R n) (marking (tupleQuasiIso R n))

/-- The two descent statements imply all the symmetric monoidal axioms,
including the Segal equivalence at every arity. -/
theorem derivedArity_symmetricMonoidal (h : PreservesOperators R) (hl : LocalizesTuples R) :
    SSet.SymmetricMonoidal (derivedArity R) where
  toCoCartesianFibration := derivedArity_coCartesian R h.tensor
  isSegal := derivedArity_segal R hl (inertComparison_of_preserves R h)

end Descent

section Algebra

open Masullo.ADII.Affine.DerivedPilot (marking)

/-- Paper: Complete I.1.6.4.3, p. 46, (I.1.6.4.2). The proposed CAlg(D(R))
target is available given the two descent proofs. Its objects are coherent
sections, and all transformations between the inert-preserving sections are kept. -/
@[expose] def derivedCAlg (h : PreservesOperators R) (hl : LocalizesTuples R) : QCat.{1} :=
  letI := derivedArity_symmetricMonoidal R h hl
  ⟨inertSections (derivedArity R), inferInstance⟩

/-- Realization of strict commutative K-flat dg algebras under the two
descent hypotheses. It uses all arities, including the nullary operation. -/
@[expose] def strictToCAlg (h : PreservesOperators R) (hl : LocalizesTuples R) :
    nerve (CommMon Flat) ⟶ (derivedCAlg R h hl).obj :=
  strictSections R ≫ localizeSections R h

/-- Quasi-isomorphisms between strict commutative K-flat dg algebras. -/
@[expose] def strictQuasiIso : MorphismProperty (CommMon Flat) :=
  fun _ _ f ↦ flatQuasiIso R f.hom.hom

private theorem sections_reflect {X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})
    [InnerFibration p] {x y : (inertSections p : SSet) _⦋0⦌} (e : Edge x y)
    (he : ((e.map (inertSections p).ι).map (coherentSections p).ι).IsEquivalence) :
    e.IsEquivalence := by
  apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ e).mp
  suffices ∀ {x y : (coherentSections p : SSet) _⦋0⦌} (a : Edge x y),
      (a.map (coherentSections p).ι).IsEquivalence → a.IsEquivalence from this _ he
  have h : coherentSections p = fiber ((ihom (nerve FinPointed.{1})).map p)
      ((ihomObj₀Equiv _ _).symm (𝟙 _)) := by
    ext n z
    have hi : Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ coherentSections p ↔
        Subcomplex.range (SSet.yonedaEquiv.symm z) ≤ fiber ((ihom (nerve FinPointed.{1})).map p)
          ((ihomObj₀Equiv _ _).symm (𝟙 _)) := by
      rw [range_le_ihomOver_iff, range_le_fiber_iff, const_ihomObj₀Equiv_symm,
        eq_curry_iff, uncurry_natural_right]
    rwa [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff,
      Subcomplex.ofSimplex_le_iff] at hi
  rw [h]
  exact fun _ _ a ha ↦ fibre_reflects a ha

private theorem strict_uncurry (h : PreservesOperators R) :
    uncurry ((strictSections R ≫ localizeSections R h) ≫
      (inertSections (derivedArity R)).ι ≫ (coherentSections (derivedArity R)).ι) =
      (ihomOver.homEquiv (strictFamily Flat)).val ≫ localizeOp R := by
  rw [Category.assoc, ← Category.assoc (localizeSections R h), localizeSections]
  dsimp only
  erw [Subcomplex.lift_ι,
    ← Category.assoc, ← ihomOver.homEquiv_apply_coe, ihomOver.comp_compHom, comp_const,
    strictSections, Subcomplex.lift_ι, ihomOver.homEquiv_compHom_coe, ihomOver.homEquiv_const_coe,
    lift_fst_assoc]

private theorem strict_vertical {A B : CommMon Flat} (f : A ⟶ B) (m : FinPointed.{1}) :
    (sectionEval Flat).map (X := (m, A)) (Y := (m, B)) (𝟙 m, f) =
      (CategoryOfOperators.ι Flat m).map (X := fun _ ↦ A.X) (Y := fun _ ↦ B.X)
        (fun _ ↦ f.hom.hom) := by
  refine CategoryOfOperators.hom_ext rfl fun j ↦ ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  dsimp only [CategoryOfOperators.ι]
  change multiply A (FinPointed.Hom.fiber (𝟙 m) j) ≫ f.hom.hom = _
  erw [← multiply_singleton A j, multiply_perm]
  rfl

private theorem strict_at {A B : CommMon Flat} (f : A ⟶ B) (hf : strictQuasiIso R f)
    (m : FinPointed.{1}) :
    (lift (SSet.const m.vertex) (𝟙 _) ≫
      (ihomOver.homEquiv (strictFamily Flat)).val).app _ (nerve.edgeMk f).edge ∈
      operatorMarking R := by
  refine ⟨m, fun _ ↦ A.X, fun _ ↦ B.X, fun _ ↦ f.hom.hom, fun _ ↦ hf, ?_⟩
  have hl : (lift (SSet.const m.vertex) (𝟙 (nerve (CommMon Flat)))).app _
      (nerve.edgeMk f).edge = ((Edge.id m.vertex).edge, (nerve.edgeMk f).edge) :=
    Prod.ext (const_app_one m.vertex (nerve.edgeMk f).edge) rfl
  erw [← strict_vertical, NatTrans.comp_app_apply, hl, ← nerve.edgeMk_id,
    nerve.edgeMk_edge, nerve.edgeMk_edge]
  unfold strictFamily
  erw [Equiv.apply_symm_apply]
  exact ComposableArrows.mk₁_hom ((ComposableArrows.mk₁ (𝟙 m)).prod' (ComposableArrows.mk₁ f) ⋙
    sectionEval Flat)

/-- Algebra quasi-isomorphisms become equivalences of coherent sections. -/
theorem strictToCAlg_inverts (h : PreservesOperators R) (hl : LocalizesTuples R)
    (w : (nerve (CommMon Flat)) _⦋1⦌) (hw : w ∈ marking (strictQuasiIso R)) :
    ((Edge.mk' w).map (strictToCAlg R h hl)).IsEquivalence := by
  obtain ⟨A, B, f, hf, rfl⟩ := hw
  apply sections_reflect (derivedArity R)
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    ((localizeOp_isLocalization R).isEquivalence_map _ (strict_at R f hf m))
  change (((strictSections R ≫ localizeSections R h) ≫
    (inertSections (derivedArity R)).ι ≫ (coherentSections (derivedArity R)).ι) ≫
    evalAt (nerveEquiv.symm m) _).app _ (nerve.edgeMk f).edge = _
  erw [← curry_uncurry ((strictSections R ≫ localizeSections R h) ≫ _), strict_uncurry,
    curry_evalAt, ← Category.assoc]
  rfl

/-- Consequently the strict functor factors through any localization of
the strict source at quasi-isomorphisms. -/
theorem strictToCAlg_descends (h : PreservesOperators R) (hl : LocalizesTuples R)
    {B : SSet.{1}} [Quasicategory B] (q : nerve (CommMon Flat) ⟶ B)
    (hq : SSet.IsLocalization q (marking (strictQuasiIso R))) :
    ∃ F : B ⟶ (derivedCAlg R h hl).obj,
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (q ≫ F))
        ((ihomObj₀Equiv _ _).symm (strictToCAlg R h hl)), e.IsEquivalence := by
  have := (derivedCAlg R h hl).property
  exact hq.exists_factorization_up_to_equivalence _ (strictToCAlg_inverts R h hl)

/-- The constant tuple of complexes underlying a strict algebra. -/
@[expose] def strictTuple (n : FinPointed.{1}) : CommMon Flat ⥤ (Fin n.len → Flat) where
  obj A _ := A.X
  map f _ := f.hom.hom

private theorem strictTuple_eval (n : FinPointed.{1}) :
    lift (SSet.const n.vertex) (𝟙 _) ≫ (ihomOver.homEquiv (strictFamily Flat)).val =
      nerveMap (strictTuple R n) ≫ (nerveFiberIso Flat n).hom ≫
        (fiber (nerveMap.{1,1} (arity R)) n.vertex).ι := by
  unfold strictFamily
  erw [Equiv.apply_symm_apply]
  ext k x
  refine Eq.trans ?_ (nerveFiberIso_hom_app_coe Flat n k (x ⋙ strictTuple R n)).symm
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine (strict_vertical R (x.map f) n).trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- At each arity the coherent section of a strict algebra is the localization
of the constant tuple of its underlying complex, naturally on all simplices. -/
theorem strictToCAlg_eval (h : PreservesOperators R) (hl : LocalizesTuples R)
    (n : FinPointed.{1}) :
    strictToCAlg R h hl ≫ (inertSections (derivedArity R)).ι ≫
      (coherentSections (derivedArity R)).ι ≫ evalAt n.vertex _ =
        nerveMap (strictTuple R n) ≫ onTuples R n ≫ (fiber (derivedArity R) n.vertex).ι := by
  have he : onTuples R n ≫ (fiber (derivedArity R) n.vertex).ι =
      ((nerveFiberIso Flat n).hom ≫ (fiber (nerveMap.{1,1} (arity R)) n.vertex).ι) ≫
        localizeOp R := by
    erw [onTuples, Category.assoc, fiber.map_ι, Category.assoc]
    rfl
  rw [he, ← Category.assoc, ← strictTuple_eval, Category.assoc, ← strict_uncurry R h,
    ← curry_evalAt, curry_uncurry]
  rfl

section Explicit

open scoped MonObj
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I : Type} (A : CommMon C)

/-- The iterated multiplication on a pointed fibre in the strict section. -/
def strictProduct (l : List I) : listTensor (fun _ ↦ A.X) l ⟶ A.X :=
  multiply A l

theorem strictProduct_nil : strictProduct A ([] : List I) = η[A.X] := by
  unfold strictProduct
  rw [multiply]

theorem strictProduct_cons (i : I) (l : List I) :
    strictProduct A (i :: l) = A.X ◁ strictProduct A l ≫ μ[A.X] := by
  unfold strictProduct
  rw [multiply]

/-- All operators in the strict section before localization, with the algebra variable. -/
@[expose] def strictOperators (C : Type 1) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    FinPointed.{1} × CommMon C ⥤ CategoryOfOperators.{1} C where
  obj X := ⟨X.1, fun _ ↦ X.2.X⟩
  map {X Y} f := ⟨f.1, fun j ↦ strictProduct X.2 (f.1.fiber j) ≫ f.2.hom.hom⟩
  map_id X := by
    exact (sectionEval C).map_id X
  map_comp f g := by
    exact (sectionEval C).map_comp f g

/-- Paper: Complete I.1.6.4.3, p. 46. Evaluation on a varying family, including
all maps of pointed sets, computes the entire strict realization. -/
theorem strictToCAlg_operators (h : PreservesOperators R) (hl : LocalizesTuples R) :
    (ihomOver.homEquiv (strictToCAlg R h hl ≫ (inertSections (derivedArity R)).ι)).val =
      ({ app _ := ↾fun x ↦ x.1.prod' x.2 ⋙ strictOperators Flat
         naturality _ _ _ := rfl } : nerve FinPointed.{1} ⊗ nerve (CommMon Flat) ⟶
          nerve (KFlatOp R)) ≫ localizeOp R := by
  erw [ihomOver.homEquiv_apply_coe, Category.assoc]
  refine (strict_uncurry R h).trans ?_
  unfold strictFamily
  erw [Equiv.apply_symm_apply]
  rfl

end Explicit

end Algebra

section BarrattEccles

open Masullo.ADII.Affine.DerivedPilot (marking)

variable (A : CommRingCat.{0})

/-- Underlying singleton diagram for the Barratt–Eccles comparisons. This
uses additive replacement only and supplies no higher algebra operations. -/
@[expose] def beUnderlying :
    nerve (BEAlgebra A) ⟶ fiber (derivedArity A) (FinPointed.mk 1).vertex :=
  nerveMap (BEAlgebra.forget A ⋙ flatReplacement A) ≫ onSingleton A

theorem beUnderlying_inverts (w : (nerve (BEAlgebra A)) _⦋1⦌)
    (hw : w ∈ marking (BEQuasiIso A)) : ((Edge.mk' w).map (beUnderlying A)).IsEquivalence := by
  obtain ⟨X, Y, f, hf, rfl⟩ := hw
  let F := BEAlgebra.forget A ⋙ flatReplacement A
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (onSingleton_inverts A (nerve.edgeMk (F.map f)).edge
      ⟨_, _, _, flatReplacement_quasiIso A _ hf, rfl⟩)
  rw [beUnderlying, Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply, nerve.edgeMk_edge,
    nerveMap_app_mk₁, Edge.map_edge, Edge.mk'_edge, nerve.edgeMk_edge]

/-- The underlying diagram descends to any quasicategorical localization
of BE algebras, without hypotheses on coCartesian transport. -/
theorem beUnderlying_descends {B : SSet.{1}} [Quasicategory B]
    (q : nerve (BEAlgebra A) ⟶ B) (hq : SSet.IsLocalization q (marking (BEQuasiIso A))) :
    ∃ F : B ⟶ (fiber (derivedArity A) (FinPointed.mk 1).vertex : SSet),
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (q ≫ F))
        ((ihomObj₀Equiv _ _).symm (beUnderlying A)), e.IsEquivalence :=
  hq.exists_factorization_up_to_equivalence _ (beUnderlying_inverts A)

end BarrattEccles

section TensorFormulas

variable {m n : FinPointed.{1}}

/-- The actual natural transformation of tuples used by the tensor lift. -/
@[expose] def tensorPush (u : m ⟶ n) :
    CategoryOfOperators.ι Flat m ⟶ tensorTransport R u ⋙ CategoryOfOperators.ι Flat n where
  app X := ((CategoryOfOperators.ι Flat m).obj X).toPushforward u
  naturality _ _ f := tensorTransport_naturality u f

/-- Its cylinder in the unlocalized category of operators. -/
@[expose] def tensorCylinder (u : m ⟶ n) : nerve (Fin m.len → Flat) ⊗ Δ[1] ⟶ nerve (KFlatOp R) where
  app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (tensorPush R u))
  naturality _ _ _ := rfl

/-- Paper: Complete I.3.5.5.1, pp. 107–108. The coCartesian family before factoring
it through the chosen transport, retaining both ends and the arrow in the base. -/
theorem tensorCylinder_spec (h : PreservesTensorLifts R) (u : m ⟶ n) :
    let L := tensorCylinder R u ≫ localizeOp R
    ι₀ ≫ L = onTuples R m ≫ (fiber (derivedArity R) m.vertex).ι ∧
    ι₁ ≫ L = (nerveMap (tensorTransport R u) ≫ onTuples R n) ≫
      (fiber (derivedArity R) n.vertex).ι ∧
    L ≫ derivedArity R = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge ∧
    ∀ x : (nerve (Fin m.len → Flat)) _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ L))).IsCoCartesian (derivedArity R) := by
  have hv : tensorCylinder R u = (pushH R u).h := rfl
  rw [hv]
  refine ⟨?_, ?_, ?_, fun z ↦ ?_⟩
  · erw [← Category.assoc, SSet.Homotopy.h₀, onTuples_ι]
  · erw [← Category.assoc, SSet.Homotopy.h₁, Category.assoc, Category.assoc, onTuples_ι]
  · erw [Category.assoc, localizeOp_over]
    exact push_over R u
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
    refine (h ((CategoryOfOperators.ι Flat m).obj X) n u).of_edge_eq ?_
    erw [Edge.map_edge, Edge.mk'_edge, ← Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id, push_vertical]
    rfl

end TensorFormulas

section StrictFormulas

open scoped MonObj
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I : Type} (A : CommMon C)

/-- The product on the ordered fibre used in the strict section. -/
def strictFibreProduct (l : List I) : listTensor (fun _ ↦ A.X) l ⟶ A.X := multiply A l

theorem strictFibreProduct_nil :
    strictFibreProduct A ([] : List I) = η[A.X] := by rw [strictFibreProduct, multiply]

theorem strictFibreProduct_cons (i : I) (l : List I) :
    strictFibreProduct A (i :: l) = A.X ◁ strictFibreProduct A l ≫ μ[A.X] := by
  rw [strictFibreProduct, multiply, strictFibreProduct]

theorem strictFibreProduct_natural {B : CommMon C} (f : A ⟶ B) (l : List I) :
    listTensorMap (fun _ ↦ f.hom.hom) l ≫ strictFibreProduct B l =
      strictFibreProduct A l ≫ f.hom.hom :=
  multiply_natural A f l

/-- The diagram of operators evaluating all strict algebras. -/
@[expose] def strictOperator (C : Type 1) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] : FinPointed.{1} × CommMon C ⥤ CategoryOfOperators.{1} C where
  obj X := ⟨X.1, fun _ ↦ X.2.X⟩
  map {X Y} f := ⟨f.1, fun j ↦ strictFibreProduct X.2 (f.1.fiber j) ≫ f.2.hom.hom⟩
  map_id X := by exact (sectionEval C).map_id X
  map_comp f g := by exact (sectionEval C).map_comp f g

/-- Paper: Complete I.3.5.5.1, pp. 107–108. On the product of the two nerves,
the realization of a strict algebra is computed by its strict operator diagram. -/
theorem strictOperator_formula (h : PreservesOperators R) (hl : LocalizesTuples R) :
    uncurry (strictToCAlg R h hl ≫
      (inertSections (derivedArity R)).ι ≫ (coherentSections (derivedArity R)).ι) =
    ({ app _ := ↾fun x ↦ x.1.prod' x.2 ⋙ strictOperator Flat
       naturality _ _ _ := rfl } : nerve FinPointed.{1} ⊗ nerve (CommMon Flat) ⟶
         nerve (KFlatOp R)) ≫ localizeOp R := by
  erw [strictToCAlg, strict_uncurry R h]
  unfold strictFamily
  erw [Equiv.apply_symm_apply]
  rfl

end StrictFormulas

end Masullo.Complete.EInfinity
