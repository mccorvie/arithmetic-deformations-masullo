module

public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Comparing principal completion maps

Paper: Complete Lemma II.3.3.3.1, pp. 179–180, Equation (II.3.3.3.2).
We use two mapping properties to characterize completion. Both pass through a
derived right adjoint with exact linear left adjoint, even for unbounded test
objects. The tower argument adapts the proof in `UncompletedSiteCompletion` to
the Koszul triangle itself, before any change of base ring.
-/

public section
noncomputable section

namespace Masullo.ADIV.SiteSectionsUncompleted

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

/-- Maps from objects where the scalar is invertible vanish on the target.
Maps from objects killed by its square see the arrow as an isomorphism. -/
structure CompletionTests {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [Linear R C]
    (a : R) {X Y : C} (i : X ⟶ Y) : Prop where
  orth : ∀ Z : C, IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ Y, g = 0
  bij : ∀ Z : C, a ^ 2 • 𝟙 Z = 0 → Function.Bijective (fun g : Z ⟶ X => g ≫ i)

namespace CompletionTests

section Adjunction

variable {R : Type u} [CommRing R] {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [Linear R C] [Linear R D]

/-- Changing the source by an isomorphism preserves the two mapping properties. -/
theorem pre {B : Type*} [Category* B] [Preadditive B] [Linear R B] {a : R}
    {X Y T : B} {i : Y ⟶ T} (h : CompletionTests a i) (p : X ⟶ Y) (hi : IsIso p) : CompletionTests a (p ≫ i) := by
  refine ⟨h.orth, fun Z hz => ?_⟩
  have hp := (isIso_iff_yoneda_map_bijective p).mp hi Z
  simpa only [Function.comp_def, Category.assoc] using (h.bij Z hz).comp hp

variable [EnoughInjectives C] [EnoughInjectives D] {F : C ⥤ D} {G : D ⥤ C}
  [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem adjoint (adj : F ⊣ G) (a : R) {X Y : DerivedCategory.Plus D} (i : X ⟶ Y)
    (ho : ∀ Z : DerivedCategory C, IsIso (a • 𝟙 Z) →
      ∀ g : F.mapDerivedCategory.obj Z ⟶ Y.obj, g = 0)
    (hb : ∀ Z : DerivedCategory C, a ^ 2 • 𝟙 Z = 0 →
      Function.Bijective (fun g : F.mapDerivedCategory.obj Z ⟶ X.obj => g ≫ i.hom)) :
    CompletionTests a (G.rightDerivedFunctorPlus.map i).hom := by
  constructor
  · intro Z hz g
    apply (adj.unboundedHomEquiv Z Y).symm.injective
    exact (ho Z hz _).trans (ho Z hz _).symm
  · intro Z hz
    have eq : (fun g : Z ⟶ (G.rightDerivedFunctorPlus.obj X).obj =>
        g ≫ (G.rightDerivedFunctorPlus.map i).hom) =
        adj.unboundedHomEquiv Z Y ∘ (fun g => g ≫ i.hom) ∘ (adj.unboundedHomEquiv Z X).symm := by
      funext g
      simp only [Function.comp_apply, adj.unboundedHomEquiv_naturality_right, Equiv.apply_symm_apply]
    rw [eq]
    exact (adj.unboundedHomEquiv Z Y).bijective.comp
      ((hb Z hz).comp (adj.unboundedHomEquiv Z X).symm.bijective)

/-- Transport the tests through a derived right adjoint by testing against the
image of the source under the exact linear left adjoint. -/
theorem map [F.Linear R] (adj : F ⊣ G) (a : R) {X Y : DerivedCategory.Plus D} (i : X ⟶ Y)
    (h : CompletionTests a i.hom) : CompletionTests a (G.rightDerivedFunctorPlus.map i).hom := by
  apply adjoint adj
  · intro Z hz
    apply h.orth
    rw [← F.mapDerivedCategory.map_id, ← Functor.map_smul]
    infer_instance
  · intro Z hz
    apply h.bij
    rw [← F.mapDerivedCategory.map_id, ← Functor.map_smul, hz, Functor.map_zero]

end Adjunction

private theorem shift_cancel {C : Type*} [Category* C] [Abelian C]
    {N A B : DerivedCategory C} (p : A ⟶ B)
    (h : ∀ f : N⟦(-1 : ℤ)⟧ ⟶ A, f ≫ p = 0 → f = 0)
    (g : N ⟶ A⟦(1 : ℤ)⟧) (hg : g ≫ p⟦(1 : ℤ)⟧' = 0) : g = 0 := by
  let adj := (shiftEquiv' (DerivedCategory C) (-1) 1 (by decide)).toAdjunction
  obtain ⟨f, hf⟩ := (adj.homEquiv N A).surjective g
  have hp : f ≫ p = 0 := by
    apply (adj.homEquiv N B).injective
    rw [adj.homEquiv_naturality_right, hf, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
    exact hg
  rw [← hf, h f hp, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]

/- On towers, twisting each transition by a and taking the successor tower give two
exact functors. Their natural maps to the identity test the completion on objects where
a is invertible and on objects killed by a², respectively. -/
section Towers
variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
local notation "Tw" => (ℕᵒᵖ ⥤ C)
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "st(" n ")" => Quiver.Hom.op (homOfLE (Nat.le_add_right n 1))

private def reindex (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) : Tw ⥤ Tw where
  obj X := Functor.ofOpSequence (X := fun n => X.obj (op (k n)))
    (fun n => a • X.map (homOfLE (hk n)).op)
  map {X Y} f := NatTrans.ofOpSequence (fun n => f.app (op (k n))) (fun n => by
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      Linear.smul_comp, Linear.comp_smul, f.naturality]
    rfl)
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

private instance reindexAdditive (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    (reindex (C := C) a k hk).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

private instance reindexPreservesLimits (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteLimits (reindex (C := C) a k hk) where
  preservesFiniteLimits S _ _ := preservesLimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesLimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private instance reindexPreservesColimits (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteColimits (reindex (C := C) a k hk) where
  preservesFiniteColimits S _ _ := preservesColimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesColimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private def twist (a : R) : reindex (C := C) a id (fun n => Nat.le_succ n) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => a ^ n • 𝟙 (X.obj (op n))) (fun n => by
    dsimp only [reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp, smul_smul, pow_succ])
  naturality X Y f := NatTrans.ext (funext fun i => by
    exact (Linear.comp_smul _ _ _ _ (a ^ i.unop) _).trans
      ((congrArg (a ^ i.unop • ·) (Category.comp_id (f.app i))).trans
        ((congrArg (a ^ i.unop • ·) (Category.id_comp (f.app i)).symm).trans
          (Linear.smul_comp _ _ _ _ _ _).symm)))

private def step (R : Type u) [CommRing R] [Linear R C] :
    reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1)) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => X.map st(n)) (fun n => by
    dsimp only [reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, one_smul]
    rfl)
  naturality X Y f := NatTrans.ext (funext fun i => (f.naturality st(i.unop)).symm)

private def derive {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) : F.mapDerivedCategory ⟶ 𝟭 _ :=
  t.mapDerivedCategory ≫ (Functor.mapDerivedCategoryIdIso Tw).hom

private theorem single {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (M : Tw) :
    (derive t).app ((J).obj M) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map (t.app M) := by
  rw [derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact congrArg ((F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ ·) (Category.comp_id _)

private theorem iso {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (Z : DerivedCategory C)
    (h : ∀ K : CochainComplex C ℤ, (DerivedCategory.Q.obj K ≅ Z) → IsIso (DerivedCategory.Q.map
      ((t.mapHomologicalComplex (.up ℤ)).app (((Δ).mapHomologicalComplex (.up ℤ)).obj K)))) :
    IsIso ((derive t).app ((L).obj Z)) := by
  let K := DerivedCategory.Q.objPreimage Z
  let e := ((L).mapIso (DerivedCategory.Q.objObjPreimageIso Z)).symm ≪≫
    (Δ).mapDerivedCategoryFactors.app K
  have hi := h K (DerivedCategory.Q.objObjPreimageIso Z)
  rw [← isIso_comp_right_iff _ ((𝟭 _).map e.hom), ← (derive t).naturality e.hom,
    isIso_comp_left_iff]
  dsimp only [Functor.comp_obj]
  rw [derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj]
  infer_instance

private theorem twist_iso (a : R) (Z : DerivedCategory C) (h : IsIso (a • 𝟙 Z)) :
    IsIso ((derive (twist a)).app ((L).obj Z)) := by
  apply iso
  intro K e
  · have hi : IsIso (a • 𝟙 (DerivedCategory.Q.obj K)) := by
      rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
        ← Category.comp_id e.hom, ← Linear.comp_smul]
      infer_instance
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    suffices QuasiIso (a ^ i.unop • 𝟙 K) from this
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id]
    induction i.unop with
    | zero => rw [pow_zero, one_smul]; infer_instance
    | succ n ih =>
      have heq : a ^ (n+1) • 𝟙 (DerivedCategory.Q.obj K) =
          (a ^ n • 𝟙 (DerivedCategory.Q.obj K)) ≫ (a • 𝟙 _) := by
        rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ]
      rw [heq]
      infer_instance

private theorem step_iso (R : Type u) [CommRing R] [Linear R C] (Z : DerivedCategory C) :
    IsIso ((derive (step R)).app ((L).obj Z)) := by
  apply iso
  intro K e
  let u := ((step R).mapHomologicalComplex (.up ℤ)).app
    (((Δ).mapHomologicalComplex (.up ℤ)).obj K)
  suffices IsIso u from DerivedCategory.Q.map_isIso u
  suffices ∀ n, IsIso (u.f n) from HomologicalComplex.Hom.isIso_of_components u
  intro i
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  exact fun j => inferInstanceAs (IsIso (𝟙 (K.X i)))

/-- If t is invertible at Z, the two factorizations of t give an inverse on Hom from Z. -/
private theorem transfer {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw)
    {T M : Tw} (m : T ⟶ M) (l : F.obj M ⟶ T)
    (hl : l ≫ m = t.app M) (hr : F.map m ≫ l = t.app T)
    {Z : DerivedCategory Tw} (hi : IsIso ((derive t).app Z)) :
    Function.Bijective (fun f : Z ⟶ (J).obj T => f ≫ (J).map m) := by
  let U := F.mapDerivedCategory
  let s := derive t
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map l
  have hd : d ≫ (J).map m = s.app ((J).obj M) := by
    dsimp only [d,s]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hl, single]
  have he : U.map ((J).map m) ≫ d = s.app ((J).obj T) := by
    have hn : U.map ((J).map m) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app M =
        (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map (F.map m) :=
      (F.mapDerivedCategorySingleFunctor 0).hom.naturality m
    dsimp only [d,s]
    rw [← Category.assoc, hn, Category.assoc, ← CategoryTheory.Functor.map_comp, hr, single]
  constructor
  · intro x y h
    have hx (f : Z ⟶ (J).obj T) : s.app Z ≫ f = U.map (f ≫ (J).map m) ≫ d :=
      (s.naturality f).symm.trans (by rw [U.map_comp, Category.assoc, he])
    exact (cancel_epi (s.app Z)).mp ((hx x).trans
      ((congrArg (fun b => U.map b ≫ d) h).trans (hx y).symm))
  · intro y
    refine ⟨inv (s.app Z) ≫ U.map y ≫ d, ?_⟩
    have hn : U.map y ≫ s.app ((J).obj M) = s.app Z ≫ y := s.naturality y
    exact (Category.assoc _ _ _).trans (by
      rw [Category.assoc, hd, hn, IsIso.inv_hom_id_assoc])

private theorem twist_bij (a : R) (O : C) (Z : DerivedCategory C) (hi : IsIso (a • 𝟙 Z)) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ m : T ⟶ (Δ).obj O, (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
      Function.Bijective (fun f : (L).obj Z ⟶ (J).obj T => f ≫ (J).map m) := by
  intro T m hm
  let F := reindex (C := C) a id (fun n => Nat.le_succ n)
  let l : F.obj ((Δ).obj O) ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  exact transfer (twist a) m l
    (NatTrans.ext (funext fun i => (Category.id_comp (m.app i)).trans (hm i.unop)))
    (NatTrans.ext (funext fun i => (Category.comp_id (m.app i)).trans (hm i.unop)))
    (twist_iso a Z hi)

/-- Successor reindexing is invertible on constant diagrams. On the multiplication
tower the same transition is divisible by a, hence so is every map from a constant
diagram. Iterating twice suffices for a source killed by a². -/
private theorem step_zero (a : R) (O : C) (Z : DerivedCategory C)
    (hz : a ^ 2 • 𝟙 Z = 0) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ f : (L).obj Z ⟶ (J).obj T, f = 0 := by
  intro T
  let F := reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1))
  let t := step (C := C) R
  let l : F.obj T ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      one_smul]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  have ht : t.app T = a • l :=
    NatTrans.ext (funext fun i => Functor.ofOpSequence_map_homOfLE_succ _ i.unop)
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map l
  have hd : (derive t).app ((J).obj T) = a • d := by
    rw [single, ht, Functor.map_smul, Linear.comp_smul]
  let s := (derive t).app ((L).obj Z)
  have hs : IsIso s := step_iso R Z
  have div (f : (L).obj Z ⟶ (J).obj T) :
      ∃ g : (L).obj Z ⟶ (J).obj T, f = a • g := by
    refine ⟨inv s ≫ F.mapDerivedCategory.map f ≫ d, ?_⟩
    have hn : F.mapDerivedCategory.map f ≫ (derive t).app ((J).obj T) =
        s ≫ f := (derive t).naturality f
    rw [← Linear.comp_smul, ← Linear.comp_smul, ← hd, hn, IsIso.inv_hom_id_assoc]
  intro f
  obtain ⟨g, rfl⟩ := div f
  obtain ⟨b, rfl⟩ := div g
  have : (Δ).Linear R := ⟨fun _ _ => rfl⟩
  have h := congrArg (L).map hz
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  rw [smul_smul, ← pow_two, ← Category.id_comp b, ← Linear.smul_comp, h, zero_comp]

private theorem shift_inj {X Y : DerivedCategory Tw} (p : X ⟶ Y)
    (Z : DerivedCategory C)
    (h : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f ≫ p = 0 → f = 0)
    (x : (L).obj Z ⟶ X⟦(1 : ℤ)⟧) (hx : x ≫ p⟦(1 : ℤ)⟧' = 0) :
    x = 0 := by
  refine shift_cancel p ?_ x hx
  intro f hf
  let e := ((L).commShiftIso (-1 : ℤ)).app Z
  exact (cancel_epi e.hom).mp ((h (e.hom ≫ f)
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hf).trans comp_zero))).trans
      comp_zero.symm)

private theorem orthogonalCone {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C)
    (h : Function.Surjective (fun f : (L).obj Z ⟶ X => f ≫ p))
    (h' : Function.Injective (fun f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X => f ≫ p))
    (g : (L).obj Z ⟶ K) : g = 0 := by
  have hw : g ≫ w = 0 := by
    apply shift_inj p Z (fun f hf => h' (a₁ := f) (a₂ := 0) (hf.trans zero_comp.symm))
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero)
  obtain ⟨b,hb⟩ := Triangle.coyoneda_exact₃ _ hd g hw
  obtain ⟨f,hf⟩ := h b
  have e : f ≫ p = b := hf
  have hp : p ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  rw [hb, Triangle.mk_mor₂, ← e, Category.assoc, hp, comp_zero]

private theorem test_bij {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C) (h : ∀ f : (L).obj Z ⟶ X, f = 0)
    (h' : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f = 0) :
    Function.Bijective (fun f : (L).obj Z ⟶ Y => f ≫ v) := by
  constructor
  · intro x y he
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hd (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hf.trans (by rw [h f, zero_comp]))
  · intro z
    have hw := shift_inj p Z (fun f _ => h' f) (z ≫ w)
      ((Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero))
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hd z hw
    exact ⟨f, hf.symm⟩

private theorem square_shift (a : R) {Z : DerivedCategory C} (h : a ^ 2 • 𝟙 Z = 0) :
    a ^ 2 • 𝟙 (Z⟦(-1 : ℤ)⟧) = 0 := by
  simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] using
    congrArg (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map h

/-- The inclusion into the Koszul cone induces a completion map after taking
the derived limit. Twisting deals with invertible sources, and shifting the
tower twice deals with sources killed by the square of the scalar. -/
theorem tower [EnoughInjectives C] [EnoughInjectives Tw] [HasLimitsOfShape ℕᵒᵖ C]
    [(lim : Tw ⥤ C).Additive] (a : R) (O : C) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ (m : T ⟶ (Δ).obj O), (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
    ∀ {K : DerivedCategory.Plus Tw} (v : (DerivedCategory.Plus.singleFunctor Tw 0).obj
        ((Δ).obj O) ⟶ K) (w : K.obj ⟶ ((J).obj T)⟦(1 : ℤ)⟧),
      Triangle.mk ((J).map m) v.hom w ∈ distTriang _ →
      CompletionTests a (lim.rightDerivedFunctorPlus.map v).hom := by
  intro T m hm K v w hd
  apply adjoint constLimAdj
  · intro Z hZ
    have hs : IsIso (a • 𝟙 (Z⟦(-1 : ℤ)⟧)) := by
      simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
        (inferInstance : IsIso ((shiftFunctor (DerivedCategory C) (-1 : ℤ)).map (a • 𝟙 Z)))
    exact orthogonalCone hd Z (twist_bij a O Z hZ m hm).surjective
      (twist_bij a O _ hs m hm).injective
  · intro Z hZ
    exact test_bij hd Z (step_zero a O Z hZ) (step_zero a O _ (square_shift a hZ))

end Towers

section Comparison
variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]

private theorem zero_of_invertible (a : R) {X Y : DerivedCategory C}
    (hx : a ^ 2 • 𝟙 X = 0) (hy : IsIso (a • 𝟙 Y)) (g : X ⟶ Y) : g = 0 := by
  apply (cancel_mono (a • 𝟙 Y)).mp
  apply (cancel_mono (a • 𝟙 Y)).mp
  rw [zero_comp, zero_comp, Linear.comp_smul, Category.comp_id, Linear.comp_smul,
    Category.comp_id, smul_smul, ← pow_two, ← Category.id_comp g, ← Linear.smul_comp, hx, zero_comp]

/-- A map with complete target and invertible scalar on its cone passes both tests. -/
theorem ofCone (a : R) {X Y W : DerivedCategory C}
    {i : X ⟶ Y} {v : Y ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk i v w ∈ distTriang _) (hi : IsIso (a • 𝟙 W))
    (ho : ∀ Z : DerivedCategory C, IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ Y, g = 0) :
    CompletionTests a i := by
  refine ⟨ho, fun Z hz => ⟨?_, ?_⟩⟩
  · intro x y he
    have hs : IsIso (a • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor _ (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hd) (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hg.trans (by rw [zero_of_invertible a hz hs g, zero_comp]))
  · intro y
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hd y (zero_of_invertible a hz hi _)
    exact ⟨x, hx.symm⟩

-- The scalar on its cone factors through the connecting map and kills
-- that map. This is why the second test uses the square of the scalar.
private theorem scalarCone_square (h : R) {X Z : DerivedCategory C} {g : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (h • 𝟙 X) g w ∈ distTriang (DerivedCategory C)) :
    h ^ 2 • 𝟙 Z = 0 := by
  have hg : (h • 𝟙 X) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : w ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (h • 𝟙 X) = 0 :=
    comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hg
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  have he : g ≫ (h • 𝟙 Z) = 0 := by rw [Linear.comp_smul, Category.comp_id, hg]
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ hd (h • 𝟙 Z) he
  have ha' : h • 𝟙 Z = w ≫ a := ha
  rw [pow_two, mul_smul, ha', ← Linear.smul_comp, hw, zero_comp]

private theorem orthogonal
    {K L W Y : DerivedCategory C}
    {η : K ⟶ L} {v : L ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang _)
    (h₀ : ∀ f : W ⟶ Y, f = 0) (h₁ : ∀ f : W⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) :
    Function.Bijective (fun f : L ⟶ Y => η ≫ f) := by
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [h₀ k, comp_zero]))
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f (h₁ _)
    exact ⟨g, hg.symm⟩

/-- The cone of a map passing the square-torsion test is h-invertible. -/
private theorem coneTest (a : R) {A B W : DerivedCategory C}
    (i : A ⟶ B) (h : ∀ Z : DerivedCategory C, a ^ 2 • 𝟙 Z = 0 →
      Function.Bijective (fun f : Z ⟶ A => f ≫ i))
    {v : B ⟶ W} {w : W ⟶ A⟦(1 : ℤ)⟧} (hd : Triangle.mk i v w ∈ distTriang _) :
    IsIso (a • 𝟙 W) := by
  have hz (Z : (DerivedCategory C)) (hZ : a ^ 2 • 𝟙 Z = 0) (g : Z ⟶ W) : g = 0 := by
    have hw : g ≫ w = 0 := by
      refine shift_cancel i (fun x hx => ?_) _ ?_
      · exact (h _ (square_shift a hZ)).injective (a₁ := x) (a₂ := 0)
          (hx.trans zero_comp.symm)
      · have he : w ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
        rw [Category.assoc, he, comp_zero]
    obtain ⟨y,hy⟩ := Triangle.coyoneda_exact₃ _ hd g hw
    obtain ⟨x,hx⟩ := (h Z hZ).surjective y
    have he : i ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
    have hxy : x ≫ i = y := hx
    rw [hy, Triangle.mk_mor₂, ← hxy, Category.assoc, he, comp_zero]
  obtain ⟨Z,p,d,ht⟩ := distinguished_cocone_triangle₁ (a • 𝟙 W)
  have hs := scalarCone_square a (rot_of_distTriang _ ht)
  have hp : p = 0 := hz Z (by
    apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact hs) p
  apply (Triangle.isZero₁_iff_isIso₂ _ ht).mp
  obtain ⟨x,hx⟩ := Triangle.coyoneda_exact₁ _ ht (𝟙 (Z⟦(1 : ℤ)⟧))
    (by rw [Triangle.mk_mor₁, hp, Functor.map_zero, comp_zero])
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
  rw [Triangle.mk_obj₁, CategoryTheory.Functor.map_id, Functor.map_zero, hx, hz _ hs x, zero_comp]

-- Neither the cone of i nor its negative shift maps nontrivially to
-- either complete target. Thus precomposition with i is bijective.
private theorem testHom (a : R) {X Y X' Y' : DerivedCategory C}
    {i : X ⟶ Y} {j : X' ⟶ Y'} (hi : CompletionTests a i) (hj : CompletionTests a j) :
    Function.Bijective (fun g : Y ⟶ Y' => i ≫ g) := by
  obtain ⟨W,v,w,hd⟩ := distinguished_cocone_triangle i
  have hi' := coneTest a i hi.bij hd
  have hs : IsIso (a • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
    simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
      (inferInstance : IsIso ((shiftFunctor (DerivedCategory C) (-1 : ℤ)).map (a • 𝟙 W)))
  exact orthogonal hd (hj.orth _ hi') (hj.orth _ hs)

private theorem testPlusHom (a : R) {X Y X' Y' : DerivedCategory.Plus C}
    {i : X ⟶ Y} {j : X' ⟶ Y'} (hi : CompletionTests a i.hom) (hj : CompletionTests a j.hom) :
    Function.Bijective (fun g : Y ⟶ Y' => i ≫ g) := by
  have h := testHom a hi hj
  constructor
  · intro g g' hg
    exact DerivedCategory.Plus.ι.map_injective
      (h.injective (a₁ := g.hom) (a₂ := g'.hom) (congrArg DerivedCategory.Plus.ι.map hg))
  · intro g
    obtain ⟨z,hz⟩ := h.surjective g.hom
    exact ⟨ObjectProperty.homMk z, DerivedCategory.Plus.ι.map_injective hz⟩
end Comparison

section
variable {C : Type*} [Category* C]

/-- Two units with the same universal mapping property extend every source isomorphism uniquely. -/
private theorem comparison_from_universal_units {X Y X' Y' : C} (u : X ⟶ Y) (v : X' ⟶ Y')
    (e₀ : X ≅ X')
    (hu : Function.Bijective (fun g : Y ⟶ Y => u ≫ g))
    (hu' : Function.Bijective (fun g : Y ⟶ Y' => u ≫ g))
    (hv : Function.Bijective (fun g : Y' ⟶ Y => v ≫ g))
    (hv' : Function.Bijective (fun g : Y' ⟶ Y' => v ≫ g)) :
    ∃! e : Y ≅ Y', u ≫ e.hom = e₀.hom ≫ v := by
  obtain ⟨g, hg : u ≫ g = e₀.hom ≫ v⟩ := hu'.surjective (e₀.hom ≫ v)
  obtain ⟨k, hk : v ≫ k = e₀.inv ≫ u⟩ := hv.surjective (e₀.inv ≫ u)
  have h₁ : g ≫ k = 𝟙 Y := hu.injective (by
    rw [← Category.assoc, hg, Category.assoc, hk, Iso.hom_inv_id_assoc, Category.comp_id])
  have h₂ : k ≫ g = 𝟙 Y' := hv'.injective (by
    rw [← Category.assoc, hk, Category.assoc, hg, Iso.inv_hom_id_assoc, Category.comp_id])
  exact ⟨⟨g, k, h₁, h₂⟩, hg, fun f hf => Iso.ext (hu'.injective (hf.trans hg.symm))⟩
end

/-- Completion maps extend every source isomorphism uniquely in the bounded
below derived category. -/
theorem compare {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
    (a : R) {X Y X' Y' : DerivedCategory.Plus C} (i : X ⟶ Y) (j : X' ⟶ Y')
    (hi : CompletionTests a i.hom) (hj : CompletionTests a j.hom) (e₀ : X ≅ X') :
    ∃! e : Y ≅ Y', i ≫ e.hom = e₀.hom ≫ j :=
  comparison_from_universal_units i j e₀ (testPlusHom a hi hi)
    (testPlusHom a hi hj) (testPlusHom a hj hi) (testPlusHom a hj hj)

end CompletionTests
end Masullo.ADIV.SiteSectionsUncompleted
