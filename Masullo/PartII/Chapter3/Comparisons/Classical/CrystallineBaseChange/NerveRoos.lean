module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ChaoticNerve
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.DimShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Masullo.Foundations.PrismaticSite.SectionDiagram
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! BS Construction 4.17, p. 42, and Stacks, Tag 07JM. An explicit comparison from the
alternating complex on the nerve of a weakly initial object to the Roos complex. The strings
of the Roos complex carry a map from the weakly initial object to each vertex, so there is no
choice and the comparison commutes strictly with functors of tests. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.NerveRoos

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology
open Masullo.Roos ChaoticNerve

universe u v

section Elements

variable {B : Type v} [CommRing B]

private theorem short_quasiIso {S S' : ShortComplex (ModuleCat.{v} B)} (φ : S ⟶ S')
    (hi : ∀ x : S.X₂, S.g.hom x = 0 → ∀ y : S'.X₁, S'.f.hom y = φ.τ₂.hom x →
      ∃ z : S.X₁, S.f.hom z = x)
    (hs : ∀ y : S'.X₂, S'.g.hom y = 0 → ∃ (x : S.X₂) (z : S'.X₁), S.g.hom x = 0 ∧
      φ.τ₂.hom x + S'.f.hom z = y) : ShortComplex.QuasiIso φ := by
  let γ : ShortComplex.LeftHomologyMapData φ S.moduleCatLeftHomologyData
    S'.moduleCatLeftHomologyData := default
  let κ : LinearMap.ker S.g.hom →ₗ[B] LinearMap.ker S'.g.hom := γ.φK.hom
  have hk (x : LinearMap.ker S.g.hom) : (κ x).val = φ.τ₂.hom x.val :=
    ConcreteCategory.congr_hom γ.commi (show S.moduleCatLeftHomologyData.K from x)
  have hp (x : LinearMap.ker S.g.hom) : γ.φH.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (κ x) :=
    ConcreteCategory.congr_hom γ.commπ (show S.moduleCatLeftHomologyData.K from x)
  refine γ.quasiIso_iff.mpr ((ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_zero γ.φH.hom).mpr fun c hc => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hp] at hc
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    obtain ⟨z, hz⟩ := hi x.val x.property y ((congrArg Subtype.val hy).trans (hk x))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Subtype.ext hz⟩
  · intro c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, z, hx, hxz⟩ := hs y.val y.property
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, (hp ⟨x, hx⟩).trans ?_⟩
    refine (Submodule.Quotient.eq _).mpr ⟨-z, Subtype.ext ?_⟩
    change S'.f.hom (-z) = (κ ⟨x, hx⟩).val - y.val
    rw [hk, ← hxz, map_neg]
    abel

/-- In degree zero it suffices to compare cocycles. -/
theorem isIso_homologyMap_zero {K L : CochainComplex (ModuleCat.{v} B) ℕ} (f : K ⟶ L)
    (hi : ∀ x : K.X 0, (K.d 0 1).hom x = 0 → (f.f 0).hom x = 0 → x = 0)
    (hs : ∀ y : L.X 0, (L.d 0 1).hom y = 0 →
      ∃ x : K.X 0, (K.d 0 1).hom x = 0 ∧ (f.f 0).hom x = y) :
    IsIso (HomologicalComplex.homologyMap f 0) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff' f 0 0 1 (by simp) (by simp)]
  have h : L.d 0 0 = 0 := L.shape _ _ (by simp)
  refine short_quasiIso _ (fun x hx y hy => ⟨0, ?_⟩) fun y hy => ?_
  · change (L.d 0 0).hom y = (f.f 0).hom x at hy
    rw [h] at hy
    exact (map_zero _).trans (hi x hx hy.symm).symm
  · obtain ⟨x, hx, hxy⟩ := hs y hy
    exact ⟨x, 0, hx, (congrArg ((f.f 0).hom x + ·) (map_zero _)).trans ((add_zero _).trans hxy)⟩

theorem exactAt_succ {K : CochainComplex (ModuleCat.{v} B) ℕ} {n : ℕ}
    (h : ∀ x : K.X (n + 1), (K.d (n + 1) (n + 2)).hom x = 0 →
      ∃ y : K.X n, (K.d n (n + 1)).hom y = x) : K.ExactAt (n + 1) := by
  rw [K.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  exact h

end Elements

section Effaceable

variable {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {B : Type v} [CommRing B] {K L : D ⥤ CochainComplex (ModuleCat.{v} B) ℕ}

/-- Dimension shifting for a map of exact functors to complexes which both vanish in positive
degrees on injective objects. -/
theorem quasiIso_of_effaceable [K.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (hK : ∀ S : ShortComplex D, S.ShortExact → (S.map K).ShortExact)
    (hL : ∀ S : ShortComplex D, S.ShortExact → (S.map L).ShortExact)
    (kK : ∀ I : D, Injective I → ∀ n, (K.obj I).ExactAt (n + 1))
    (kL : ∀ I : D, Injective I → ∀ n, (L.obj I).ExactAt (n + 1))
    (t : K ⟶ L) (h : ∀ M, IsIso (HomologicalComplex.homologyMap (t.app M) 0)) (M : D) :
    QuasiIso (t.app M) := by
  suffices ∀ n M, IsIso (HomologicalComplex.homologyMap (t.app M) n) by
    refine ⟨fun n => ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact this n M
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro M
    let S : ShortComplex D := ShortComplex.mk (Injective.ι M) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := inferInstanceAs (Mono (Injective.ι M))
        epi_g := inferInstanceAs (Epi (cokernel.π _)) }
    let φ : S.map K ⟶ S.map L := S.mapNatTrans t
    have eK := (hK S hS).homology_exact₃ n (n + 1) rfl
    have eL := (hL S hS).homology_exact₃ n (n + 1) rfl
    have pK : Epi ((hK S hS).δ n (n + 1) rfl) :=
      ((hK S hS).homology_exact₁ n (n + 1) rfl).epi_f
        (((kK _ (inferInstanceAs (Injective (Injective.under M))) n).isZero_homology).eq_of_tgt _ _)
    have pL : Epi ((hL S hS).δ n (n + 1) rfl) :=
      ((hL S hS).homology_exact₁ n (n + 1) rfl).epi_f
        (((kL _ (inferInstanceAs (Injective (Injective.under M))) n).isZero_homology).eq_of_tgt _ _)
    let ψ : (ShortComplex.mk _ _ ((hK S hS).comp_δ n (n + 1) rfl)).toComposableArrows ⟶
        (ShortComplex.mk _ _ ((hL S hS).comp_δ n (n + 1) rfl)).toComposableArrows :=
      ComposableArrows.homMk₂ (HomologicalComplex.homologyMap φ.τ₂ n)
        (HomologicalComplex.homologyMap φ.τ₃ n) (HomologicalComplex.homologyMap φ.τ₁ (n + 1))
        ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
          ((congrArg (HomologicalComplex.homologyMap · n) φ.comm₂₃.symm).trans
            (HomologicalComplex.homologyMap_comp _ _ n)))
        (HomologicalComplex.HomologySequence.δ_naturality φ (hK S hS) (hL S hS) n (n + 1) rfl)
    have h₂ : IsIso (HomologicalComplex.homologyMap (t.app S.X₂) n) := ih S.X₂
    have h₃ : IsIso (HomologicalComplex.homologyMap (t.app S.X₃) n) := ih S.X₃
    exact Abelian.isIso_of_epi_of_isIso ψ eK.exact_toComposableArrows
      eL.exact_toComposableArrows pK pL
      (inferInstanceAs (Epi (HomologicalComplex.homologyMap (t.app S.X₂) n))) h₃

end Effaceable

variable {C : Type (u + 1)} [SmallCategory C]

/-- An object together with a map from x. -/
structure Rooted (x : C) : Type (u + 1) where
  obj : C
  root : x ⟶ obj

/-- Maps are arbitrary maps of the underlying objects. -/
instance instCategoryRooted (x : C) : SmallCategory (Rooted x) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- Forget the map from x. -/
@[expose] def unroot (x : C) : Rooted x ⥤ C where
  obj a := a.obj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem unroot_isEquivalence {x : C} (h : ∀ c, Nonempty (x ⟶ c)) : (unroot x).IsEquivalence :=
  { faithful := ⟨fun e => e⟩
    full := ⟨fun f => ⟨f, rfl⟩⟩
    essSurj := ⟨fun c => ⟨⟨c, (h c).some⟩, ⟨Iso.refl c⟩⟩⟩ }

section Glue

variable {F : SimplexCategory ⥤ C} {B : Type (u + 1)} [CommRing B]

/-- Push the roots along a string to its last vertex. -/
@[expose] def roots (x : C) (m : SimplexCategory) (σ : Fin (m.len + 1) ⥤ Rooted x)
    (i : Fin (m.len + 1)) : x ⟶ (unroot x).obj (σ.obj (Fin.last m.len)) :=
  (σ.obj i).root ≫ (unroot x).map (σ.map (homOfLE (Fin.le_last i)))

/-- The map out of the nerve prescribed by the roots of a string. -/
def glue (hF : IsNerve F) (m : SimplexCategory) (σ : Fin (m.len + 1) ⥤ Rooted (F.obj ⦋0⦌)) :
    F.obj m ⟶ (unroot _).obj (σ.obj (Fin.last m.len)) :=
  (hF.glue m _ (roots _ m σ)).choose

theorem vertex_glue (hF : IsNerve F) (m : SimplexCategory)
    (σ : Fin (m.len + 1) ⥤ Rooted (F.obj ⦋0⦌))
    (i : Fin (m.len + 1)) : F.map (vertex m i) ≫ glue hF m σ = roots _ m σ i :=
  (hF.glue m _ (roots _ m σ)).choose_spec.1 i

theorem map_glue (hF : IsNerve F) {m n : SimplexCategory} (θ : m ⟶ n)
    (σ : Fin (n.len + 1) ⥤ Rooted (F.obj ⦋0⦌)) :
    F.map θ ≫ glue hF n σ = glue hF m (θ.toOrderHom.monotone.functor ⋙ σ) ≫
      (unroot _).map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len))))) := by
  refine hF.hom_ext fun i => ?_
  let τ := θ.toOrderHom.monotone.functor ⋙ σ
  let l := θ.toOrderHom (Fin.last m.len)
  have h₁ : F.map (vertex m i) ≫ F.map θ ≫ glue hF n σ = roots _ n σ (θ.toOrderHom i) := by
    rw [← Category.assoc, ← F.map_comp, vertex_comp, vertex_glue]
  have h₂ : roots _ n σ (θ.toOrderHom i) =
      roots _ m τ i ≫ (unroot _).map (σ.map (homOfLE (Fin.le_last l))) := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg ((σ.obj (θ.toOrderHom i)).root ≫ (unroot _).map ·)
      (σ.map_comp (homOfLE (θ.toOrderHom.monotone (Fin.le_last i))) (homOfLE (Fin.le_last l)))
  exact h₁.trans (h₂.trans ((congrArg (· ≫ _) (vertex_glue hF m τ i).symm).trans
    (Category.assoc _ _ _)))

/-- Paper: BS Construction 4.17, p. 42. Evaluate a cochain of the nerve on a rooted string. -/
@[expose] def nerveMap (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} B) :
    F ⋙ M ⟶ cosimp (unroot (F.obj ⦋0⦌) ⋙ M) where
  app m := ModuleCat.ofHom
    { toFun := fun x σ => (M.map (glue hF m σ)).hom x
      map_add' := fun x y => funext fun σ => map_add _ x y
      map_smul' := fun c x => funext fun σ => map_smul _ c x }
  naturality m n θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
    let τ := θ.toOrderHom.monotone.functor ⋙ σ
    refine (ConcreteCategory.congr_hom (M.map_comp (F.map θ) (glue hF n σ)) x).symm.trans ?_
    refine (congrArg (fun f => (M.map f).hom x) (map_glue hF θ σ)).trans ?_
    exact ConcreteCategory.congr_hom (M.map_comp (glue hF m τ) ((unroot _).map
      (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m.len))))))) x

theorem nerveMap_apply (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} B) (m : SimplexCategory)
    (x : M.obj (F.obj m))
    (σ : Fin (m.len + 1) ⥤ Rooted (F.obj ⦋0⦌)) :
    ((nerveMap hF M).app m).hom x σ = (M.map (glue hF m σ)).hom x := by rfl

/-- The comparison on alternating complexes. -/
@[expose] def nerveRoos (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} B) :
    (alternatingCofaceMapComplex _).obj (F ⋙ M) ⟶
    complexFunctor.obj (unroot (F.obj ⦋0⦌) ⋙ M) :=
  (alternatingCofaceMapComplex _).map (nerveMap hF M)

theorem nerveRoos_natural (hF : IsNerve F) {M N : C ⥤ ModuleCat.{u + 1} B} (f : M ⟶ N) :
    (alternatingCofaceMapComplex _).map (Functor.whiskerLeft F f) ≫ nerveRoos hF N =
      nerveRoos hF M ≫ complexFunctor.map (Functor.whiskerLeft (unroot _) f) := by
  refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) ((alternatingCofaceMapComplex _).map_comp _ _))
  refine NatTrans.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun σ => ?_))
  exact ConcreteCategory.congr_hom (f.naturality (glue hF m σ)).symm x

end Glue

section Exactness

variable {B : Type (u + 1)} [CommRing B]

theorem shortExact_elements {S : ShortComplex (ModuleCat.{u + 1} B)} (hS : S.ShortExact) :
    Function.Injective S.f.hom ∧ (∀ y, S.g.hom y = 0 → ∃ x, S.f.hom x = y) ∧
      Function.Surjective S.g.hom :=
  ⟨(ModuleCat.mono_iff_injective _).mp hS.mono_f, (ShortComplex.moduleCat_exact_iff _).mp hS.exact,
    (ModuleCat.epi_iff_surjective _).mp hS.epi_g⟩

theorem shortExact_at {S : ShortComplex (C ⥤ ModuleCat.{u + 1} B)} (hS : S.ShortExact) (c : C) :
    (S.map ((evaluation _ _).obj c)).ShortExact :=
  hS.map_of_exact _

instance instComplexFunctorZero :
    (complexFunctor : (C ⥤ ModuleCat.{u + 1} B) ⥤ _).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- Roos cochains are exact in the diagram. -/
theorem roos_shortExact {S : ShortComplex (C ⥤ ModuleCat.{u + 1} B)} (hS : S.ShortExact) :
    (S.map complexFunctor).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have h (σ : Fin (n + 1) ⥤ C) := shortExact_elements (shortExact_at hS (σ.obj (Fin.last n)))
  refine { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun y hy => ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr fun x y hxy => ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr fun y => ?_ }
  · choose x hx using fun σ => (h σ).2.1 (y σ) (congrFun hy σ)
    exact ⟨x, funext hx⟩
  · exact funext fun σ => (h σ).1 (congrFun hxy σ)
  · choose x hx using fun σ => (h σ).2.2 (y σ)
    exact ⟨x, funext hx⟩

theorem roos_exactAt (I : C ⥤ ModuleCat.{u + 1} B) [Injective I] (n : ℕ) :
    (complexFunctor.obj I).ExactAt (n + 1) :=
  exactAt_succ fun x hx => roAcyclic_of_injective I n x hx

end Exactness

section Comparison

variable {F : SimplexCategory ⥤ C} {B : Type (u + 1)} [CommRing B]
  (M : C ⥤ ModuleCat.{u + 1} B)

private abbrev left (x : C) : (C ⥤ ModuleCat.{u + 1} B) ⥤ (Rooted x ⥤ ModuleCat.{u + 1} B) :=
  (Functor.whiskeringLeft _ _ _).obj (unroot x)

private theorem left_shortExact (x : C) {S : ShortComplex (C ⥤ ModuleCat.{u + 1} B)}
    (hS : S.ShortExact) : (S.map (left (B := B) x)).ShortExact :=
  hS.map_of_exact _

private theorem left_injective {x : C} (h : ∀ c, Nonempty (x ⟶ c)) (I : C ⥤ ModuleCat.{u + 1} B)
    (hI : Injective I) : Injective (unroot x ⋙ I) := by
  have := unroot_isEquivalence h
  let e : (Rooted x ⥤ ModuleCat.{u + 1} B) ≌ (C ⥤ ModuleCat.{u + 1} B) :=
    (unroot x).asEquivalence.congrLeft
  have : Functor.PreservesMonomorphisms e.functor := inferInstance
  exact Injective.injective_of_adjoint e.toAdjunction I

/-- Forgetting the roots does not change the Roos cohomology. -/
@[expose] def rootRoos (x : C) : complexFunctor.obj M ⟶ complexFunctor.obj (unroot x ⋙ M) :=
  Masullo.Foundations.PrismaticSite.roosPullComplex (unroot x) (𝟙 _)

theorem rootRoos_apply (x : C) (n : ℕ) (y : Cochains M n) (σ : Fin (n + 1) ⥤ Rooted x) :
    ((rootRoos M x).f n).hom y σ = y (σ ⋙ unroot x) := by rfl

theorem rootRoos_natural (x : C) {N : C ⥤ ModuleCat.{u + 1} B} (f : M ⟶ N) :
    complexFunctor.map f ≫ rootRoos N x =
      rootRoos M x ≫ complexFunctor.map (Functor.whiskerLeft (unroot x) f) := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

private theorem family_cocycle {J : Type (u + 1)} [SmallCategory J] (G : J ⥤ ModuleCat.{u + 1} B)
    (y : ∀ j, G.obj j) (h : ∀ {i j : J} (f : i ⟶ j), (G.map f).hom (y i) = y j) :
    ((complexFunctor.obj G).d 0 1).hom (show Cochains G 0 from fun σ => y (σ.obj (Fin.last 0))) =
      0 := by
  refine funext fun σ => (dₗ_apply G 0 _ σ).trans ?_
  rw [Fin.sum_univ_two]
  let v : G.obj (σ.obj (Fin.last 1)) := y (σ.obj (Fin.last 1))
  have e (i : Fin 2) := h (σ.map (homOfLE (Fin.le_last
    ((SimplexCategory.δ (n := 0) i).toOrderHom (Fin.last 0)))))
  refine (congrArg₂ (fun a b : G.obj (σ.obj (Fin.last 1)) =>
    (-1 : ℤ) ^ (0 : Fin 2).val • a + (-1 : ℤ) ^ (1 : Fin 2).val • b) (e 0) (e 1)).trans ?_
  change (-1 : ℤ) ^ (0 : Fin 2).val • v + (-1 : ℤ) ^ (1 : Fin 2).val • v = 0
  rw [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, add_neg_cancel]

private theorem cocycle_map {J : Type (u + 1)} [SmallCategory J] {G : J ⥤ ModuleCat.{u + 1} B}
    {x : Cochains G 0} (hx : ((complexFunctor.obj G).d 0 1).hom x = 0) {i j : J} (f : i ⟶ j) :
    (G.map f).hom (x (ComposableArrows.mk₀ i)) = x (ComposableArrows.mk₀ j) :=
  compat_of_d G x hx f

theorem rootRoos_quasiIso {x : C} (h : ∀ c, Nonempty (x ⟶ c)) : QuasiIso (rootRoos M x) := by
  let t : (complexFunctor : (C ⥤ ModuleCat.{u + 1} B) ⥤ _) ⟶ left x ⋙ complexFunctor :=
    { app := fun N => rootRoos N x, naturality := fun N N' f => rootRoos_natural N x f }
  refine quasiIso_of_effaceable (L := left x ⋙ complexFunctor) (fun S hS => roos_shortExact hS)
    (fun S hS => roos_shortExact (S := S.map (left x)) (left_shortExact x hS))
    (fun I hI n => roos_exactAt I n)
    (fun I hI n => @roos_exactAt _ _ _ _ _ (left_injective h I hI) n) t (fun N => ?_) M
  apply isIso_homologyMap_zero
  · intro y hy hz
    refine funext fun σ => ?_
    let c := σ.obj (Fin.last 0)
    let a : Rooted x := ⟨c, (h c).some⟩
    refine (cochain_zero_eq N y σ).trans ?_
    refine Eq.trans ?_ (congrFun hz (ComposableArrows.mk₀ a))
    exact (cochain_zero_eq N y (ComposableArrows.mk₀ a ⋙ unroot x)).symm
  · intro y hy
    let r (c : C) : Rooted x := ⟨c, (h c).some⟩
    have hr {a b : Rooted x} (f : a.obj ⟶ b.obj) :
        (N.map f).hom (y (ComposableArrows.mk₀ a)) = y (ComposableArrows.mk₀ b) :=
      cocycle_map (G := unroot x ⋙ N) hy (i := a) (j := b) f
    refine ⟨fun σ => y (ComposableArrows.mk₀ (r (σ.obj (Fin.last 0)))),
      family_cocycle N (fun c => y (ComposableArrows.mk₀ (r c)))
        (fun f => hr (a := r _) (b := r _) f), funext fun σ => ?_⟩
    refine Eq.trans ?_ (cochain_zero_eq (unroot x ⋙ N) y σ).symm
    refine Eq.trans ?_ (hr (a := r (σ.obj (Fin.last 0)).obj) (b := σ.obj (Fin.last 0)) (𝟙 _))
    exact (ConcreteCategory.congr_hom (N.map_id _) _).symm

private theorem glue_zero (hF : IsNerve F) (σ : Fin 1 ⥤ Rooted (F.obj ⦋0⦌)) :
    glue hF ⦋0⦌ σ = (σ.obj (Fin.last 0)).root := by
  have h := vertex_glue hF ⦋0⦌ σ 0
  rw [vertex_zero, F.map_id, Category.id_comp] at h
  refine h.trans ?_
  unfold roots
  refine (congrArg (fun f => (σ.obj 0).root ≫ (unroot _).map f)
    (σ.map_id (0 : Fin 1))).trans ?_
  exact Category.comp_id _

variable (F) in
private abbrev onNerve : (C ⥤ ModuleCat.{u + 1} B) ⥤ CochainComplex (ModuleCat.{u + 1} B) ℕ :=
  (Functor.whiskeringLeft _ _ _).obj F ⋙ alternatingCofaceMapComplex _

private instance onNerve_zero : (onNerve F (B := B)).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl

variable (F) in
private theorem coface_exact {S : ShortComplex (C ⥤ ModuleCat.{u + 1} B)} (hS : S.ShortExact) :
    (S.map (onNerve F)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => shortExact_at hS (F.obj ⦋n⦌)

/-- Paper: BS Construction 4.17, p. 42. The nerve of a weakly initial object computes the Roos
cohomology, through the explicit evaluation of cochains on rooted strings. -/
theorem nerveRoos_quasiIso (hF : IsNerve F) : QuasiIso (nerveRoos hF M) := by
  let t : onNerve F (B := B) ⟶ left (F.obj ⦋0⦌) ⋙ complexFunctor :=
    { app := fun N => nerveRoos hF N, naturality := fun N N' f => nerveRoos_natural hF f }
  have hd (N : C ⥤ ModuleCat.{u + 1} B) (n : ℕ) (x : N.obj (F.obj ⦋n⦌)) :
      (((onNerve F).obj N).d n (n + 1)).hom x =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (N.map (F.map (SimplexCategory.δ i))).hom x :=
    (ConcreteCategory.congr_hom
      (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (F ⋙ N) n) x).trans
      (objD_apply N n x)
  refine quasiIso_of_effaceable (K := onNerve F) (L := left (F.obj ⦋0⦌) ⋙ complexFunctor)
    (fun S hS => coface_exact F hS)
    (fun S hS => roos_shortExact (S := S.map (left _)) (left_shortExact _ hS))
    (fun I hI n => exactAt_succ fun x hx => ?_)
    (fun I hI n => @roos_exactAt _ _ _ _ _ (left_injective hF.weak I hI) n) t (fun N => ?_) M
  · obtain ⟨y, hy⟩ := exact_succ hF I n x
      ((objD_apply I (n + 1) x).trans ((hd I (n + 1) x).symm.trans hx))
    exact ⟨y, (hd I n y).trans ((objD_apply I n y).symm.trans hy)⟩
  apply isIso_homologyMap_zero
  · intro x hx hz
    let a : Rooted (F.obj ⦋0⦌) := ⟨F.obj ⦋0⦌, 𝟙 _⟩
    have h := congrFun hz (ComposableArrows.mk₀ a)
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg (fun f => (N.map f).hom x)
      (glue_zero hF (ComposableArrows.mk₀ a)).symm)
    exact (ConcreteCategory.congr_hom (N.map_id _) x).symm
  · intro y hy
    have hr {a b : Rooted (F.obj ⦋0⦌)} (f : a.obj ⟶ b.obj) :
        (N.map f).hom (y (ComposableArrows.mk₀ a)) = y (ComposableArrows.mk₀ b) :=
      cocycle_map (G := unroot _ ⋙ N) hy (i := a) (j := b) f
    let a : Rooted (F.obj ⦋0⦌) := ⟨F.obj ⦋0⦌, 𝟙 _⟩
    have ha (b : Rooted (F.obj ⦋0⦌)) :
        (N.map b.root).hom (y (ComposableArrows.mk₀ a)) = y (ComposableArrows.mk₀ b) :=
      hr (a := a) (b := b) b.root
    refine ⟨y (ComposableArrows.mk₀ a), ?_, funext fun σ => ?_⟩
    · refine (hd N 0 _).trans ?_
      have h (i : Fin 2) := ha ⟨F.obj ⦋1⦌, F.map (SimplexCategory.δ i)⟩
      have e := hr (a := ⟨F.obj ⦋1⦌, F.map (SimplexCategory.δ (0 : Fin 2))⟩)
        (b := ⟨F.obj ⦋1⦌, F.map (SimplexCategory.δ (1 : Fin 2))⟩) (𝟙 (F.obj ⦋1⦌))
      have e' := (ConcreteCategory.congr_hom (N.map_id (F.obj ⦋1⦌)) _).symm.trans e
      have e₂ := (h 0).trans (e'.trans (h 1).symm)
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
        one_smul]
      exact (congrArg (· + _) e₂).trans (add_neg_cancel _)
    · refine Eq.trans ?_ (cochain_zero_eq (unroot _ ⋙ N) y σ).symm
      refine Eq.trans ?_ (ha (σ.obj (Fin.last 0)))
      exact congrArg (fun f => (N.map f).hom (y (ComposableArrows.mk₀ a))) (glue_zero hF σ)

end Comparison

section Change

variable {C' : Type (u + 1)} [SmallCategory C'] (Φ : C' ⥤ C)
  {F : SimplexCategory ⥤ C} {F' : SimplexCategory ⥤ C'}
  (τ : F ⟶ F' ⋙ Φ) {B : Type (u + 1)} [CommRing B]
  {M : C ⥤ ModuleCat.{u + 1} B} {M' : C' ⥤ ModuleCat.{u + 1} B} (e : Φ ⋙ M ⟶ M')

/-- A functor of tests acts on rooted objects once the roots are compared. -/
@[expose] def rootChange {x : C} {y : C'} (r : x ⟶ Φ.obj y) : Rooted y ⥤ Rooted x where
  obj a := ⟨Φ.obj a.obj, r ≫ Φ.map a.root⟩
  map f := Φ.map f
  map_id a := Φ.map_id a.obj
  map_comp f g := Φ.map_comp f g

/-- The change of coefficients on rooted objects. -/
@[expose] def rootCoefficients {x : C} {y : C'} (r : x ⟶ Φ.obj y) :
    rootChange Φ r ⋙ unroot x ⋙ M ⟶ unroot y ⋙ M' where
  app a := e.app a.obj
  naturality a b f := e.naturality (X := a.obj) (Y := b.obj) f

theorem rootRoos_change {x : C} {y : C'} (r : x ⟶ Φ.obj y) :
    rootRoos M x ≫ Masullo.Foundations.PrismaticSite.roosPullComplex (rootChange Φ r)
        (rootCoefficients Φ e r) =
      Masullo.Foundations.PrismaticSite.roosPullComplex Φ e ≫ rootRoos M' y := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

private theorem glue_change (hF : IsNerve F) (hF' : IsNerve F') (m : SimplexCategory)
    (σ : Fin (m.len + 1) ⥤ Rooted (F'.obj ⦋0⦌)) :
    glue hF m (σ ⋙ rootChange Φ (τ.app ⦋0⦌)) = τ.app m ≫ Φ.map (glue hF' m σ) := by
  refine hF.hom_ext fun i => (vertex_glue hF m _ i).trans ?_
  have h : F.map (vertex m i) ≫ τ.app m ≫ Φ.map (glue hF' m σ) =
      τ.app ⦋0⦌ ≫ Φ.map (F'.map (vertex m i) ≫ glue hF' m σ) := by
    rw [← Category.assoc, τ.naturality, Category.assoc, Φ.map_comp]
    rfl
  refine Eq.trans ?_ h.symm
  rw [vertex_glue]
  exact (Category.assoc _ _ _).trans (congrArg (τ.app ⦋0⦌ ≫ ·) (Φ.map_comp _ _).symm)

/-- The change of coefficients on cochains of the two nerves. -/
@[expose] def nerveChange : F ⋙ M ⟶ F' ⋙ M' :=
  Functor.whiskerRight τ M ≫ Functor.whiskerLeft F' e

/-- Paper: BS Construction 4.17, p. 42. Evaluation on rooted strings commutes strictly with a
functor of tests and a comparison of the two nerves. -/
theorem nerveRoos_change (hF : IsNerve F) (hF' : IsNerve F') :
    nerveRoos hF M ≫ Masullo.Foundations.PrismaticSite.roosPullComplex
        (rootChange Φ (τ.app ⦋0⦌)) (rootCoefficients Φ e (τ.app ⦋0⦌)) =
      (alternatingCofaceMapComplex _).map (nerveChange Φ τ e) ≫ nerveRoos hF' M' := by
  refine ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) ((alternatingCofaceMapComplex _).map_comp _ _))
  refine NatTrans.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun σ => ?_))
  let g := glue hF' m σ
  have h₁ : (M.map (glue hF m (σ ⋙ rootChange Φ (τ.app ⦋0⦌)))).hom x =
      (M.map (Φ.map g)).hom ((M.map (τ.app m)).hom x) :=
    (congrArg (fun f => (M.map f).hom x) (glue_change Φ τ hF hF' m σ)).trans
      (ConcreteCategory.congr_hom (M.map_comp _ _) x)
  refine (congrArg (e.app _).hom h₁).trans ?_
  exact ConcreteCategory.congr_hom (e.naturality g) ((M.map (τ.app m)).hom x)

end Change

end Masullo.ADIV.PrimeComparison.NerveRoos

end
end
