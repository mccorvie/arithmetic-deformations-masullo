module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorPull

/-! The normalized cocycle equations on the cosimplicial pullbacks. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

open TensorProduct
open ModuleCat Lifting

local notation "P(" F "," i "," V ")" => pull (completedDiagonal F) i V
local notation "Coord(" F "," M "," V ")" => M ≃ₛₗ[RingEquiv.toRingHom (RingEquiv.symm (vertexIso F))] V
local notation "IsoEdge(" F "," V ")" =>
  P(F,(1 : Fin 2),V) ≅ P(F,(0 : Fin 2),V)

section Restriction
variable {A B D : CommRingCat.{0}}
private theorem comp_gen (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem pull_gen {C : SimplexCategory ⥤ CommRingCat.{0}} {n : ℕ}
    (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) (V : ModuleCat.{0} (C.obj ⦋0⦌)) (x : V) :
    (pullTrans C θ i V).inv (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x) =
      gen (C.map θ).hom (M := pull C i V)
        (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x) := by
  have h : C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ C.map θ =
      C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i)) := by rw [← C.map_comp]; rfl
  exact comp_gen _ _ _ h V x

variable {C : SimplexCategory ⥤ CommRingCat.{0}} {n : ℕ}
    (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) (V : ModuleCat.{0} (C.obj ⦋0⦌))
private def raise : pull C i V →+ pull C (θ.toOrderHom i) V :=
  AddMonoidHom.mk' (fun z => (pullTrans C θ i V).hom (gen (C.map θ).hom z))
    (fun z w => by rw [gen_add, map_add])

private theorem raise_gen (x : V) :
    raise (C := C) θ i V (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x) =
      gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x := by
  rw [raise, AddMonoidHom.mk'_apply, ← pull_gen (C := C) θ i V x]
  exact congrArg (fun a => a (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x))
    (pullTrans C θ i V).inv_hom_id

private theorem raise_smul (b : C.obj ⦋1⦌) (z : pull C i V) :
    raise (C := C) θ i V (b • z) = (C.map θ).hom b • raise (C := C) θ i V z := by
  rw [raise, AddMonoidHom.mk'_apply, gen_smul, map_smul]

private theorem along (ε : pull C (1 : Fin 2) V ≅ pull C (0 : Fin 2) V) (x : V) :
    ((pullTrans C θ 1 V).inv ≫ (extendScalars (C.map θ).hom).map ε.hom ≫
      (pullTrans C θ 0 V).hom)
      (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom 1))).hom x) =
      raise (C := C) θ 0 V (ε.hom (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom x)) := by
  exact congrArg (pullTrans C θ 0 V).hom
    ((congrArg ((extendScalars (C.map θ).hom).map ε.hom) (pull_gen (C := C) θ 1 V x)).trans
      (map_gen (C.map θ).hom ε.hom _))

private def generator (j : Fin (n+1)) (x : V) : pull C j V :=
  gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).hom x

private theorem generator_inj : Function.Injective (generator (C := C) V (0 : Fin 1)) := by
  have he : (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom = RingHom.id _ := by
    rw [SimplexCategory.const_eq_id, C.map_id]
    rfl
  have inj (p : C.obj ⦋0⦌ →+* C.obj ⦋0⦌) (hp : p = RingHom.id _) :
      Function.Injective (gen (M := V) p) := by
    subst p
    suffices Function.LeftInverse (fun y => ((extendScalarsId _).app V).hom y)
        (gen (M := V) (RingHom.id (C.obj ⦋0⦌))) from this.injective
    exact extendScalarsId_hom_app_one_tmul V
  exact inj _ he

variable (ε : pull C (1 : Fin 2) V ≅ pull C (0 : Fin 2) V)

private def raiseAt (j : Fin (n+1)) (hj : θ.toOrderHom 0 = j) :
    pull C (0 : Fin 2) V →+ pull C (n := n) j V := by
  subst j
  exact raise (C := C) θ 0 V

private theorem raiseAt_apply (j : Fin (n+1)) (hj : θ.toOrderHom 0 = j)
    (b : C.obj ⦋1⦌) (x : V) :
    raiseAt (C := C) θ V j hj (b • generator (C := C) V (0 : Fin 2) x) =
      (C.map θ).hom b • generator (C := C) V j x := by
  subst j
  change raise (C := C) θ 0 V _ = _
  rw [raise_smul]
  exact congrArg (fun z : pull C (θ.toOrderHom 0) V => (C.map θ).hom b • z)
    (raise_gen (C := C) θ 0 V x)

private def upFold : pull C (0 : Fin 2) V →+ pull C (0 : Fin 1) V :=
  raiseAt (C := C) (SimplexCategory.σ (0 : Fin 1)) V 0 (by decide)

private def upFirst : pull C (0 : Fin 2) V →+ pull C (0 : Fin 3) V :=
  raiseAt (C := C) (SimplexCategory.δ (2 : Fin 3)) V 0 (by decide)

private def upDirect : pull C (0 : Fin 2) V →+ pull C (0 : Fin 3) V :=
  raiseAt (C := C) (SimplexCategory.δ (1 : Fin 3)) V 0 (by decide)

private def upSecond : pull C (0 : Fin 2) V →+ pull C (1 : Fin 3) V :=
  raiseAt (C := C) (SimplexCategory.δ (0 : Fin 3)) V 1 (by decide)

private theorem normalized_generators {I : Type} (s : I → V) (hs : Function.Surjective s) :
    StratNormalized C ε ↔ ∀ v, upFold (C := C) V
      (ε.hom (generator (C := C) V (1 : Fin 2) (s v))) =
        generator (C := C) V (0 : Fin 1) (s v) := by
  let θ := SimplexCategory.σ (0 : Fin 1)
  constructor
  · intro h v
    exact (along (C := C) θ V ε (s v)).symm.trans
      (congrArg (fun f => f (generator (C := C) V (0 : Fin 1) (s v))) h)
  · intro h
    apply ((extendRestrictScalarsAdj (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom).homEquiv V
      (pull C (0 : Fin 1) V)).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := hs x
    exact (along (C := C) θ V ε (s v)).trans (h v)

private theorem along01 (v : V) :
    (stratEps01 C ε).hom (generator (C := C) V (1 : Fin 3) v) =
    upFirst (C := C) V
      (ε.hom (generator (C := C) V (1 : Fin 2) v)) :=
  along (C := C) (SimplexCategory.δ (2 : Fin 3)) V ε v

private theorem along02 (v : V) :
    (stratEps02 C ε).hom (generator (C := C) V (2 : Fin 3) v) =
    upDirect (C := C) V
      (ε.hom (generator (C := C) V (1 : Fin 2) v)) :=
  along (C := C) (SimplexCategory.δ (1 : Fin 3)) V ε v

private theorem along12 (v : V) :
    (stratEps12 C ε).hom (generator (C := C) V (2 : Fin 3) v) =
    upSecond (C := C) V
      (ε.hom (generator (C := C) V (1 : Fin 2) v)) :=
  along (C := C) (SimplexCategory.δ (0 : Fin 3)) V ε v

private theorem upFold_data (ρ : C.obj ⦋1⦌ →+* C.obj ⦋0⦌)
    (hρ : ρ = (C.map (SimplexCategory.σ (0 : Fin 1))).hom)
    {I : Type} (s : I → V) (hs : Function.Surjective s) :
    ∃ f : pull C (0 : Fin 2) V →+ pull C (0 : Fin 1) V,
      (∀ (b : C.obj ⦋1⦌) (x : V) (z u : pull C (0 : Fin 2) V) (y : pull C (0 : Fin 1) V),
      z = b • u → generator (C := C) V (0 : Fin 2) x = u →
      generator (C := C) V (0 : Fin 1) x = y → f z = ρ b • y) ∧
      (StratNormalized C ε ↔ ∀ v, f (ε.hom (generator (C := C) V (1 : Fin 2) (s v))) =
        generator (C := C) V (0 : Fin 1) (s v)) := by
  refine ⟨upFold (C := C) V, ?_, normalized_generators (C := C) V ε s hs⟩
  rintro b x z u y rfl hu hy
  subst ρ u y
  exact raiseAt_apply (C := C) (SimplexCategory.σ (0 : Fin 1)) V 0 (by decide) b x

/-- Generator formula along one face. Keeping the pullback map existential
lets us use only its action on pure tensors after changing coordinates. -/
private def FaceLaw (ρ : C.obj ⦋1⦌ →+* C.obj ⦋2⦌) {i j : Fin 3}
    (g : pull C i V ⟶ pull C j V) : Prop :=
  ∃ f : pull C (0 : Fin 2) V →+ pull C j V,
    (∀ (d : C.obj ⦋1⦌) (x : V) (z u : pull C (0 : Fin 2) V) (y : pull C j V),
      z = d • u → generator (C := C) V (0 : Fin 2) x = u →
      generator (C := C) V j x = y → f z = ρ d • y) ∧
    (∀ v : V, g (generator (C := C) V i v) =
      f (ε.hom (generator (C := C) V (1 : Fin 2) v)))

private theorem face_data
    (ρ₁ ρ₂ ρ₃ : C.obj ⦋1⦌ →+* C.obj ⦋2⦌)
    (h₁ : ρ₁ = (C.map (SimplexCategory.δ (2 : Fin 3))).hom)
    (h₂ : ρ₂ = (C.map (SimplexCategory.δ (1 : Fin 3))).hom)
    (h₃ : ρ₃ = (C.map (SimplexCategory.δ (0 : Fin 3))).hom) :
    ∃ (a : pull C (1 : Fin 3) V ⟶ pull C (0 : Fin 3) V)
      (b : pull C (2 : Fin 3) V ⟶ pull C (0 : Fin 3) V)
      (c : pull C (2 : Fin 3) V ⟶ pull C (1 : Fin 3) V),
      (StratCocycle C ε ↔ c ≫ a = b) ∧
      FaceLaw (C := C) V ε ρ₁ a ∧ FaceLaw (C := C) V ε ρ₂ b ∧ FaceLaw (C := C) V ε ρ₃ c := by
  refine ⟨(stratEps01 C ε).hom, (stratEps02 C ε).hom, (stratEps12 C ε).hom, Iff.rfl,
    ⟨upFirst (C := C) V, ?_, along01 (C := C) V ε⟩,
    ⟨upDirect (C := C) V, ?_, along02 (C := C) V ε⟩,
    ⟨upSecond (C := C) V, ?_, along12 (C := C) V ε⟩⟩
  · rintro b x z u y rfl hu hy
    subst ρ₁ u y
    exact raiseAt_apply (C := C) (SimplexCategory.δ (2 : Fin 3)) V 0 (by decide) b x
  · rintro b x z u y rfl hu hy
    subst ρ₂ u y
    exact raiseAt_apply (C := C) (SimplexCategory.δ (1 : Fin 3)) V 0 (by decide) b x
  · rintro b x z u y rfl hu hy
    subst ρ₃ u y
    exact raiseAt_apply (C := C) (SimplexCategory.δ (0 : Fin 3)) V 1 (by decide) b x

end Restriction

section InCoordinates
variable {n : ℕ} {M : ModuleCat.{0} A(F)} {V : ModuleCat.{0} B(F,0)}
    (e : Coord(F,M,V)) {L : Edge F M} {ε : IsoEdge(F,V)}

private theorem pt_generator (i : Fin (n+1)) (v : M) :
    generator (C := F.completedDiagonal) V i (e v) = pt e i v := (pt_eq e i v).symm

private theorem normalized_restrict
    (f : P(F,(0 : Fin 2),V) →+ P(F,(0 : Fin 1),V))
    (hf : ∀ (b : B(F,1)) (v : M), f (asPull e 1 (b ⊗ₜ[A(F)] v)) =
      F.reindexBlocks (fun _ : Fin 2 => (0 : Fin 1)) b • pt e (0 : Fin 1) v)
    (z : T(F,M)) : f (asPull e 1 z) = pt e (0 : Fin 1) (coeff₀ z 0) := by
  induction z using TensorProduct.inductionOn with
  | tmul b v =>
    rw [hf, taylorCoeff_zero, eval_tmul, pt_smul, powerEndpoint_zero, ev_def, taylorCoeff_zero,
      vertex_anchor]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, coeff_add, map_add]

/-- Normalization of the isomorphism is evaluation of the constant coefficient. -/
theorem normal_iff (h : Realizes e ε L) :
    StratNormalized F.completedDiagonal ε ↔ L.Normal := by
  have he : F.reindexBlocks (fun _ : Fin 2 => (0 : Fin 1)) =
      (F.completedDiagonal.map (SimplexCategory.σ (0 : Fin 1))).hom := by
    have h : (fun _ : Fin 2 => (0 : Fin 1)) =
        ⇑(SimplexCategory.σ (0 : Fin 1)).toOrderHom := by funext i; exact Subsingleton.elim (α := Fin 1) _ _
    rw [h]
    exact reindexBlocks_simplex (F := F) (n := 1) (m := 0) (SimplexCategory.σ (0 : Fin 1))
  obtain ⟨f,hf,ha⟩ := upFold_data (C := F.completedDiagonal) V ε _ he e e.surjective
  have ft (b : B(F,1)) (v : M) :
    f (asPull e 1 (b ⊗ₜ[A(F)] v)) =
    F.reindexBlocks (fun _ : Fin 2 => (0 : Fin 1)) b • pt e (0 : Fin 1) v :=
    hf b (e v) _ _ _ (asPull_tmul e 1 b v)
      (pt_generator e (0 : Fin 2) v) (pt_generator e (0 : Fin 1) v)
  have hnrm := normalized_restrict e f ft
  rw [ha]
  have inj : Function.Injective (pt e (0 : Fin 1)) := by
    intro x y he
    rw [← pt_generator, ← pt_generator] at he
    exact e.injective (generator_inj (C := F.completedDiagonal) V he)
  constructor
  · intro hn v
    have hv := hn v
    rw [pt_generator, h, hnrm, pt_generator] at hv
    exact inj hv
  · intro hn v
    rw [pt_generator, h, hnrm, hn v, pt_generator]

/-- Generator form of the cosimplicial triangle, with no change of orientation. -/
theorem triangle_iff (h : Realizes e ε L) :
    StratCocycle F.completedDiagonal ε ↔ L.Triangle := by
  obtain ⟨a,b,c,ht,⟨fa,ha,ea⟩,⟨fb,hb,eb⟩,⟨fc,hc,ec⟩⟩ :=
    face_data (C := F.completedDiagonal) V ε (F.reindexBlocks (face 2))
      (F.reindexBlocks (face 1)) (F.reindexBlocks (face 0))
      (reindexBlocks_simplex (F := F) (n := 1) (m := 2) (SimplexCategory.δ (2 : Fin 3)))
      (reindexBlocks_simplex (F := F) (n := 1) (m := 2) (SimplexCategory.δ (1 : Fin 3)))
      (reindexBlocks_simplex (F := F) (n := 1) (m := 2) (SimplexCategory.δ (0 : Fin 3)))
  rw [ht]
  have on_first (v : M) :
      a (pt e 1 v) = asPull e 2 (L.first v) := by
    have ft (b : B(F,1)) (v : M) :
      fa (asPull e 1 (b ⊗ₜ[A(F)] v)) =
      F.reindexBlocks (face 2) b • pt e (0 : Fin 3) v :=
      ha b (e v) _ _ _ (asPull_tmul e 1 b v)
        (pt_generator e (0 : Fin 2) v) (pt_generator e (0 : Fin 3) v)
    rw [← pt_generator, ea, pt_generator, h, Edge.first_apply]
    generalize L.val v = z
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      rw [ft, base_tmul (face 2) (by decide), asPull_tmul]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have on_direct (v : M) :
      b (pt e 2 v) =
        asPull e 2 ((base (face 1) (by decide)).rTensor M (L.val v)) := by
    have ft (b : B(F,1)) (v : M) :
      fb (asPull e 1 (b ⊗ₜ[A(F)] v)) =
      F.reindexBlocks (face 1) b • pt e (0 : Fin 3) v :=
      hb b (e v) _ _ _ (asPull_tmul e 1 b v)
        (pt_generator e (0 : Fin 2) v) (pt_generator e (0 : Fin 3) v)
    rw [← pt_generator, eb, pt_generator, h]
    generalize L.val v = z
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      rw [ft, base_tmul (face 1) (by decide), asPull_tmul]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have on_via (v : M) :
      a (c (pt e 2 v)) =
        asPull e 2 (L.via (L.val v)) := by
    have ft (b : B(F,1)) (v : M) :
      fc (asPull e 1 (b ⊗ₜ[A(F)] v)) =
      F.reindexBlocks (face 0) b • pt e (1 : Fin 3) v :=
      hc b (e v) _ _ _ (asPull_tmul e 1 b v)
        (pt_generator e (0 : Fin 2) v) (pt_generator e (1 : Fin 3) v)
    rw [← pt_generator, ec, pt_generator, h]
    generalize L.val v = z
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      rw [ft, map_smul, on_first, Edge.via_tmul, map_smul]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
  constructor
  · intro ht v
    apply (asPull e 2).injective
    rw [← on_direct, ← on_via, ← ModuleCat.comp_apply, ht]
  · intro ht
    apply pt_ext e
    intro v
    rw [ModuleCat.comp_apply, on_via, on_direct, ht v]

end InCoordinates

end Masullo.ADII.Site.Frame.TaylorEquivalence
