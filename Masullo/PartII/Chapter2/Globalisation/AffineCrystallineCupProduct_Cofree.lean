module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Resolution
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.RightAcyclicComposite
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-! # Cofree diagrams of modules

Complete, Theorem II.2.3.2.1, pp. 166–167. The diagram `W ↦ ∏_k Hom(W, p k) → A k` is cofree on the
family of modules `A`. It is injective if all `A k` are, every diagram embeds in one of these, and
it is acyclic for the limit over the index category.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

variable {B : Type u} [CommRing B] {D : Type (u + 1)} [Category.{u} D] {K : Type (u + 1)}

section Cofree

variable (B) in
/-- The cofree diagram `W ↦ ∏_k Hom(W, p k) → A k` on a family of modules. -/
@[expose] def cofree (p : K → D) : (Discrete K ⥤ ModuleCat.{u + 1} B) ⥤ (D ⥤ ModuleCat.{u + 1} B) where
  obj A :=
    { obj := fun W => ModuleCat.of B (∀ k : K, (W ⟶ p k) → A.obj ⟨k⟩)
      map := fun f => ModuleCat.ofHom
        { toFun := fun x k g => x k (f ≫ g)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_id := fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun g =>
        congrArg (x k) (Category.id_comp g))
      map_comp := fun f f' => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k =>
        funext fun g => congrArg (x k) (Category.assoc f f' g)) }
  map φ :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun x k g => (φ.app ⟨k⟩).hom (x k g)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B) in
/-- The family of values of a diagram at the objects `p k`. -/
@[expose] def values (p : K → D) : (D ⥤ ModuleCat.{u + 1} B) ⥤ (Discrete K ⥤ ModuleCat.{u + 1} B) :=
  (Functor.whiskeringLeft _ _ _).obj (Discrete.functor p)

/-- Maps to a cofree diagram are families of maps from the values. -/
@[expose] def cofreeAdjunction (p : K → D) : values B p ⊣ cofree B p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N A =>
        { toFun := fun φ =>
            { app := fun W => ModuleCat.ofHom
                { toFun := fun x k g => (φ.app ⟨k⟩).hom ((N.map g).hom x)
                  map_add' := fun _ _ => funext fun _ => funext fun _ =>
                    (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
                  map_smul' := fun _ _ => funext fun _ => funext fun _ =>
                    (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _) }
              naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
                funext fun k => funext fun g => congrArg (φ.app ⟨k⟩).hom
                  (ConcreteCategory.congr_hom (N.map_comp f g) x).symm) }
          invFun := fun ψ => Discrete.natTrans fun k => ModuleCat.ofHom
            { toFun := fun x => (ψ.app (p k.as)).hom x k.as (𝟙 _)
              map_add' := fun _ _ => congrFun (congrFun (map_add (ψ.app (p k.as)).hom _ _) _) _
              map_smul' := fun _ _ => congrFun (congrFun (map_smul (ψ.app (p k.as)).hom _ _) _) _ }
          left_inv := fun φ => NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext
            fun x => congrArg (φ.app k).hom (ConcreteCategory.congr_hom (N.map_id (p k.as)) x)))
          right_inv := fun ψ => NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext
            fun x => funext fun k => funext fun g => by
              refine (congrFun (congrFun (ConcreteCategory.congr_hom
                (ψ.naturality g) x) k) (𝟙 _)).trans ?_
              exact congrArg ((ψ.app W).hom x k) (Category.comp_id g))) }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

theorem cofree_additive (p : K → D) : (cofree B p).Additive where
  map_add := by
    intro A A' φ ψ
    rfl

attribute [local instance] cofree_additive

theorem cofree_preservesFiniteLimits (p : K → D) : PreservesFiniteLimits (cofree B p) :=
  have : PreservesLimitsOfSize.{0, 0} (cofree B p) :=
    (cofreeAdjunction (B := B) p).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

theorem cofree_preservesInjectives (p : K → D) : (cofree B p).PreservesInjectiveObjects :=
  have : (values B p).PreservesMonomorphisms :=
    ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun _ => inferInstanceAs (Mono (f.app _))⟩
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (cofreeAdjunction p)

private theorem exact_of_epi {A E : Type*} [Category* A] [Category* E] [Abelian A] [Abelian E]
    (G : A ⥤ E) [G.Additive] [PreservesFiniteLimits G] (h : ∀ {X Y : A} (f : X ⟶ Y), Epi f →
      Epi (G.map f)) : PreservesFiniteColimits G := by
  have : G.PreservesEpimorphisms := ⟨fun f _ => h f inferInstance⟩
  have := G.preservesHomology_of_preservesEpis_and_kernels
  exact G.preservesFiniteColimits_of_preservesHomology

private theorem app_surjective {E : Type*} [Category* E] {N N' : E ⥤ ModuleCat.{u + 1} B}
    (f : N ⟶ N') [Epi f] (W : E) : Function.Surjective (f.app W).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem cofree_preservesFiniteColimits (p : K → D) : PreservesFiniteColimits (cofree B p) :=
  have := cofree_preservesFiniteLimits (B := B) p
  exact_of_epi _ fun {X Y} f _ => by
    have (W : D) : Epi (((cofree B p).map f).app W) := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      choose x hx using fun k g => app_surjective f ⟨k⟩ (y k g)
      exact ⟨x, funext fun k => funext fun g => hx k g⟩
    exact NatTrans.epi_of_epi_app _

private def constantsCone (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B) :
    Cone ((cofree B p).obj A) := {
  pt := ModuleCat.of B (∀ k : K, A.obj ⟨k⟩)
  π := {
    app := fun _ => ModuleCat.ofHom
      { toFun := fun x k _ => x k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    naturality := fun _ _ _ => rfl } }

/-- A family of elements gives an element of the limit of a cofree diagram. -/
private def constants (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B) :
    ModuleCat.of B (∀ k : K, A.obj ⟨k⟩) ⟶ limit ((cofree B p).obj A) :=
  limit.lift _ (constantsCone p A)

private theorem constants_π (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B)
    (x : ∀ k : K, A.obj ⟨k⟩) (W : D) :
    (limit.π ((cofree B p).obj A) W).hom ((constants p A).hom x) = fun k _ => x k :=
  ConcreteCategory.congr_hom (limit.lift_π (constantsCone p A) W) x

/-- Elements of a limit of modules are determined by their components. -/
theorem lim_ext {E : Type (u + 1)} [Category.{u} E] {N : E ⥤ ModuleCat.{u + 1} B}
    {x y : (limit N : ModuleCat.{u + 1} B)}
    (h : ∀ W, (limit.π N W).hom x = (limit.π N W).hom y) : x = y :=
  Concrete.limit_ext N x y h

theorem cofree_lim_epi (p : K → D) {A A' : Discrete K ⥤ ModuleCat.{u + 1} B} (f : A ⟶ A')
    [Epi f] : Epi ((cofree B p ⋙ lim).map f) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  let N' := (cofree B p).obj A'
  let w (k : K) : A'.obj ⟨k⟩ := (limit.π N' (p k)).hom y k (𝟙 _)
  have hw (W : D) (k : K) (g : W ⟶ p k) : (limit.π N' W).hom y k g = w k := by
    have h := congrFun (congrFun (ConcreteCategory.congr_hom (limit.w N' g) y) k) (𝟙 _)
    exact (congrArg ((limit.π N' W).hom y k) (Category.comp_id g)).symm.trans h
  choose x hx using fun k => app_surjective f ⟨k⟩ (w k)
  refine ⟨(constants p A).hom x, lim_ext fun W => ?_⟩
  have h := ConcreteCategory.congr_hom (limMap_π ((cofree B p).map f) W) ((constants p A).hom x)
  refine h.trans ?_
  refine (congrArg (((cofree B p).map f).app W).hom (constants_π p A x W)).trans ?_
  exact funext fun k => funext fun g => (hx k).trans (hw W k g).symm

end Cofree

section Injectives

theorem enoughInjectives_discrete : EnoughInjectives (Discrete K ⥤ ModuleCat.{u + 1} B) := by
  refine ⟨fun N => ⟨{ J := Discrete.functor fun k => Injective.under (N.obj ⟨k⟩)
                      injective := ⟨fun {X Y} g f _ => ?_⟩
                      f := Discrete.natTrans fun k => Injective.ι (N.obj k)
                      mono := ?_ }⟩⟩
  · refine ⟨Discrete.natTrans fun k => Injective.factorThru (J := Injective.under (N.obj k))
      (g.app k) (f.app k), NatTrans.ext (funext fun k => ?_)⟩
    exact Injective.comp_factorThru (J := Injective.under (N.obj k)) (g.app k) (f.app k)
  · have (k : Discrete K) : Mono ((Discrete.natTrans (F := N)
        (G := Discrete.functor fun k => Injective.under (N.obj ⟨k⟩))
          fun k => Injective.ι (N.obj k)).app k) :=
      inferInstanceAs (Mono (Injective.ι (N.obj k)))
    exact NatTrans.mono_of_mono_app _

attribute [local instance] enoughInjectives_discrete

/-- The diagrams of modules on a large index category with small morphisms have enough
injectives. -/
theorem enoughInjectives_diagrams : EnoughInjectives (D ⥤ ModuleCat.{u + 1} B) := by
  let G := cofree B (id : D → D)
  have := cofree_preservesInjectives (B := B) (id : D → D)
  refine ⟨fun N => ?_⟩
  let A := (values B (id : D → D)).obj N
  let f : N ⟶ G.obj (Injective.under A) :=
    (cofreeAdjunction (id : D → D)).homEquiv _ _ (Injective.ι A)
  refine ⟨{ J := G.obj (Injective.under A)
            injective := G.injective_obj_of_injective inferInstance
            f := f
            mono := ?_ }⟩
  have (W : D) : Mono (f.app W) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    have h' : ((Injective.ι A).app ⟨W⟩).hom ((N.map (𝟙 W)).hom x) =
        ((Injective.ι A).app ⟨W⟩).hom ((N.map (𝟙 W)).hom y) := congrFun (congrFun h W) (𝟙 W)
    rw [N.map_id] at h'
    exact (ModuleCat.mono_iff_injective _).1
      (inferInstanceAs (Mono ((Injective.ι A).app ⟨W⟩))) h'
  exact NatTrans.mono_of_mono_app _

attribute [local instance] enoughInjectives_diagrams cofree_additive

/-- Cofree diagrams are acyclic for the limit. -/
theorem cofree_acyclic (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B) :
    (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic ((cofree B p).obj A) := by
  let G := cofree B p
  let L : (D ⥤ ModuleCat.{u + 1} B) ⥤ _ := lim
  have := cofree_preservesFiniteLimits (B := B) p
  have := cofree_preservesFiniteColimits (B := B) p
  have := cofree_preservesInjectives (B := B) p
  have : PreservesFiniteColimits (G ⋙ L) := exact_of_epi _ fun f _ => cofree_lim_epi p f
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  exact ((G ⋙ L).isZero_rightDerived_of_exact A n hn).of_iso
    (Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso G L
      (fun I hI => Functor.rightAcyclic_obj_of_preservesInjectiveObjects G L I hI) A
        (G.rightAcyclic_of_exact A) n).symm

/-- Retracts of cofree diagrams are acyclic for the limit. -/
theorem acyclic_of_retract (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B)
    {N : D ⥤ ModuleCat.{u + 1} B} (s : N ⟶ (cofree B p).obj A) (r : (cofree B p).obj A ⟶ N)
    (h : s ≫ r = 𝟙 N) : (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightAcyclic N := by
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  have hz := (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).1 (cofree_acyclic p A) n hn
  let T := (lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).rightDerived n
  have hs : T.map s = 0 := hz.eq_zero_of_tgt _
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← h, CategoryTheory.Functor.map_comp,
    hs, zero_comp]

/-- Retracts of cofree diagrams carry epimorphisms of the index category to surjections. -/
theorem surjective_of_retract (p : K → D) (A : Discrete K ⥤ ModuleCat.{u + 1} B)
    {N : D ⥤ ModuleCat.{u + 1} B} (s : N ⟶ (cofree B p).obj A) (r : (cofree B p).obj A ⟶ N)
    (h : s ≫ r = 𝟙 N) {W W' : D} (q : W ⟶ W') [Epi q] : Function.Surjective (N.map q).hom := by
  classical
  intro y
  let z := (s.app W').hom y
  let x : ((cofree B p).obj A).obj W := fun k g =>
    if e : ∃ g' : W' ⟶ p k, q ≫ g' = g then z k e.choose else 0
  have hx : (((cofree B p).obj A).map q).hom x = z := by
    refine funext fun k => funext fun g => ?_
    have e : ∃ g' : W' ⟶ p k, q ≫ g' = q ≫ g := ⟨g, rfl⟩
    exact (dite_eq_left e).trans (congrArg (z k) ((cancel_epi q).1 e.choose_spec))
  refine ⟨(r.app W).hom x, ?_⟩
  refine (ConcreteCategory.congr_hom (r.naturality q) x).symm.trans ?_
  refine (congrArg (r.app W').hom hx).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h W') y

end Injectives

section Comparison

open HomologicalComplex

/-- An augmented exact sequence `0 → N → K⁰ → K¹ → ⋯` is a quasi-isomorphism from `N`. -/
theorem quasiIso_of_exact {A : Type*} [Category* A] [Abelian A] {N : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj N ⟶ K) (w : ι.f 0 ≫ K.d 0 1 = 0) (ha : Mono (ι.f 0))
    (h₀ : (ShortComplex.mk (ι.f 0) (K.d 0 1) w).Exact)
    (h : ∀ n, (ShortComplex.mk (K.d n (n + 1)) (K.d (n + 1) (n + 2)) (K.d_comp_d _ _ _)).Exact) :
    QuasiIso ι := by
  constructor
  intro i
  cases i with
  | zero =>
    apply (CochainComplex.quasiIsoAt₀_iff ι).2
    apply (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl (K.shape _ _ (by decide))).2
    exact ⟨h₀, ha⟩
  | succ n =>
    apply (quasiIsoAt_iff_exactAt ι _ (ExactAt.of_isZero
      (isZero_single_obj_X (.up ℕ) 0 N (n + 1) (by simp)))).2
    exact (exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp [CochainComplex.next])).2 (h n)

section General

variable {A E : Type*} [Category* A] [Abelian A] [EnoughInjectives A] [Category* E] [Abelian E]
  (T : A ⥤ E) [T.Additive] [PreservesFiniteLimits T]

private theorem acyclic_of_iso {X Y : A} (e : X ≅ Y) (h : T.rightAcyclic Y) :
    T.rightAcyclic X := by
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat] at h ⊢
  exact fun n hn => (h n hn).of_iso ((T.rightDerived n).mapIso e)

/-- The terms of the extension by zero of a complex of acyclic objects are acyclic. -/
theorem acyclic_extend {K : CochainComplex A ℕ} (hK : ∀ n, T.rightAcyclic (K.X n)) (i : ℤ) :
    T.rightAcyclic ((K.extend ComplexShape.embeddingUpNat).X i) := by
  by_cases h : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := h
    exact acyclic_of_iso T (K.extendXIso _ hn) (hK n)
  · have := (K.isZero_extend_X _ i (fun n hn => h ⟨n, hn⟩)).injective
    exact T.rightAcyclic_of_injective _

/-- The extension by zero of a nonnegative complex is bounded below. -/
theorem extend_plus (K : CochainComplex A ℕ) :
    CochainComplex.plus A (K.extend ComplexShape.embeddingUpNat) :=
  ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩

/-- A quasi-isomorphism between complexes of acyclic objects is preserved by the functor. -/
theorem quasiIso_map {K L : CochainComplex A ℕ} (φ : K ⟶ L) (hφ : QuasiIso φ)
    (hK : ∀ n, T.rightAcyclic (K.X n)) (hL : ∀ n, T.rightAcyclic (L.X n)) :
    QuasiIso ((T.mapHomologicalComplex (.up ℕ)).map φ) := by
  have := (quasiIso_extendMap_iff φ ComplexShape.embeddingUpNat).2 hφ
  exact (quasiIso_mapHomologicalComplex_map_extendMap_iff T ComplexShape.embeddingUpNat φ).1
    (T.quasiIso_mapHomologicalComplex_of_rightAcyclic _ (extend_plus K) (extend_plus L)
      (acyclic_extend T hK) (acyclic_extend T hL))

end General

end Comparison

end Masullo.PartII.Chapter2.AffineCup
