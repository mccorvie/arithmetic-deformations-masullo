module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Families
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Tower
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Towers of Čech data on a fixed category of charts

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189. The passage from rings at all orders to complexes
of normalized cochains respects limits and surjections of towers.

* `overCharts`: a change of Čech data which fixes the category of charts.
* `exists_cochain`: a cochain of `c` with prescribed images in any number of targets exists as soon as
  a compatible family of elements with these images exists.
* `IsFamilyLimit`: the condition on compatible families of elements.
* `IsFamilyLimit.isTowerLimit`: this condition gives the condition `IsTowerLimit` on the complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.ChartSite

universe u v

variable {A : Type u} [CommRing A]

section Normalized

open AlgebraicTopology.DoldKan

variable {R : Type u} [CommRing R] {X Y : CosimplicialObject (ModuleCat.{u} R)}

private def normalize (X : CosimplicialObject (ModuleCat.{u} R)) (n : ℕ) :
    X.obj (.mk n) →ₗ[R] X.obj (.mk n) := ((PInfty (X := X.op)).f n).unop.hom

private theorem normalize_fixed (n : ℕ) (x : X.obj (.mk n)) (hx : x ∈ cosimplicialNormSubmodule X n) :
    normalize X n x = x := by
  let a := ModuleCat.ofHom (cosimplicialNormSubmodule X n).subtype
  have h : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).mpr trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).mpr
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext <| LinearMap.ext fun z =>
          (mem_cosimplicialNormSubmodule_succ X n z.val).mp z.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp h
  have hp := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at hp
  have he : a ≫ ((PInfty (X := X.op)).f n).unop = a := congrArg Quiver.Hom.unop hp
  exact ConcreteCategory.congr_hom he (⟨x, hx⟩ : cosimplicialNormSubmodule X n)

private theorem normalize_mem (n : ℕ) (x : X.obj (.mk n)) :
    normalize X n x ∈ cosimplicialNormSubmodule X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_cosimplicialNormSubmodule_succ X n _).mpr
    intro i
    have h : ((PInfty (X := X.op)).f (n + 1)).unop ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom h x

private theorem normalize_natural (t : X ⟶ Y) (n : ℕ) (x : X.obj (.mk n)) :
    (t.app (.mk n)).hom (normalize X n x) = normalize Y n ((t.app (.mk n)).hom x) := by
  have he := PInfty_f_naturality n (X := Y.op) (Y := X.op) (NatTrans.op t)
  have e : ((PInfty (X := X.op)).f n).unop ≫ t.app (.mk n) =
      t.app (.mk n) ≫ ((PInfty (X := Y.op)).f n).unop :=
    congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom e x

variable {S : Type u} [CommRing S] {σ : R →+* S} {M : CosimplicialObject (ModuleCat.{u} R)}
variable {M' : CosimplicialObject (ModuleCat.{u} S)}

private theorem norm_restrict (a : ℕ) (x : M'.obj (.mk a)) (h : x ∈ cosimplicialNormSubmodule M' a) :
    x ∈ cosimplicialNormSubmodule ((restrictCosimplicial σ).obj M') a := by
  cases a with
  | zero => exact Submodule.mem_top (R := R) (M := ((restrictCosimplicial σ).obj M').obj (.mk 0))
  | succ a =>
    exact (mem_cosimplicialNormSubmodule_succ ((restrictCosimplicial σ).obj M') a x).2
      ((mem_cosimplicialNormSubmodule_succ M' a x).1 h)

/-- A semilinear map sends the normalization of a preimage of a normalized element to that element. -/
private theorem normalize_image (t : M ⟶ (restrictCosimplicial σ).obj M') (n : ℕ) (z : M.obj (.mk n))
    (y : M'.obj (.mk n)) (hy : y ∈ cosimplicialNormSubmodule M' n)
    (h : (t.app (.mk n)).hom z = y) : (t.app (.mk n)).hom (normalize M n z) = y :=
  (normalize_natural t n z).trans ((congrArg _ h).trans
    (normalize_fixed (X := (restrictCosimplicial σ).obj M') n y (norm_restrict n y hy)))

end Normalized

variable {K : Type v} [Category.{u} K]

section Single

variable {B B' : CommAlgCat.{u} A} {F F' : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- A change of Čech data which fixes the category of charts. -/
@[expose] def overCharts (c : BaseCone B F) (c' : BaseCone B' F') (σ : B ⟶ B') (m : F ⟶ F')
    (h : ∀ i, c.app i ≫ m.app i = σ ≫ c'.app i) : CechChange c c' where
  scalars := σ
  index := 𝟭 K
  map := { app := fun i => m.app i, naturality := fun _ _ s => m.naturality s }
  structure_map i := h i

variable (c : BaseCone B F)

/-- The values of a cochain at all orders form a compatible family. -/
theorem projectDegree_family (k : K) (b : ℕ)
    (x : ((cechDiagram (algebraOver c)).obj.X (b : ℤ)).obj k) :
    (fun r => (projectDegree (algebraOver c) k b r).hom x) ∈
      Family ((Functor.curry.obj F).obj (k, .mk b)) := fun _ _ s =>
  ConcreteCategory.congr_hom
    (limit.w ((Functor.curry.obj (levelModules (algebraOver c))).obj (k, .mk b)) s) _

private def degreeEquiv (k : K) (b : ℕ) :
    ((cechDiagram (algebraOver c)).obj.X (b : ℤ)).obj k ≅
      ModuleCat.of B (cosimplicialNormSubmodule ((completedLevels (algebraOver c)).obj k) b) :=
  ((normalizedCochains (completedLevels (algebraOver c))).extendXIso
    ComplexShape.embeddingUpNat (i := b) rfl).app k

private theorem family_element (k : K) (b : ℕ) {x : ∀ r, F.obj ((k, .mk b), r)}
    (hx : x ∈ Family ((Functor.curry.obj F).obj (k, .mk b))) :
    ∃ y : ((completedLevels (algebraOver c)).obj k).obj (.mk b), ∀ r,
      (limit.π ((Functor.curry.obj (levelModules (algebraOver c))).obj (k, .mk b)) r).hom y =
        x r := by
  let P := (Functor.curry.obj (levelModules (algebraOver c))).obj (k, .mk b)
  let t : (P ⋙ forget (ModuleCat.{u} B)).sections := ⟨x, fun {i j} s => hx s⟩
  exact ⟨(Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} B)) (limit.isLimit P))).symm t,
      Types.isLimitEquivSections_symm_apply
        (isLimitOfPreserves (forget (ModuleCat.{u} B)) (limit.isLimit P)) t⟩

end Single

section Many

variable {B : CommAlgCat.{u} A} {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {ι : Type*} {B' : ι → CommAlgCat.{u} A}
variable {F' : ι → (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable (c : BaseCone B F) (c' : (n : ι) → BaseCone (B' n) (F' n))
variable (σ : (n : ι) → B ⟶ B' n) (m : (n : ι) → F ⟶ F' n)

/-- The values of the image of a cochain are the images of its values. -/
theorem overCharts_project (hm : ∀ n i, c.app i ≫ (m n).app i = σ n ≫ (c' n).app i) (n : ι) (k : K)
    (b : ℕ) (r : ℕ+ᵒᵈ) (x : ((cechDiagram (algebraOver c)).obj.X (b : ℤ)).obj k) :
    (projectDegree (algebraOver (c' n)) k b r).hom
        ((((overCharts c (c' n) (σ n) (m n) (hm n)).cochains.hom.f (b : ℤ)).app k).hom x) =
      ((m n).app ((k, .mk b), r)).hom ((projectDegree (algebraOver c) k b r).hom x) :=
  ConcreteCategory.congr_hom
    ((overCharts c (c' n) (σ n) (m n) (hm n)).cochains_project k b r) x

/-- A compatible family of elements whose images are the values of given cochains `y n` of several
targets is the family of values of a cochain with the images `y n`, after normalization. -/
theorem exists_cochain (hm : ∀ n i, c.app i ≫ (m n).app i = σ n ≫ (c' n).app i) (k : K) (b : ℕ)
    (y : ∀ n, ((cechDiagram (algebraOver (c' n))).obj.X (b : ℤ)).obj k)
    (x : ∀ r, F.obj ((k, .mk b), r)) (hx : x ∈ Family ((Functor.curry.obj F).obj (k, .mk b)))
    (h : ∀ n r, ((m n).app ((k, .mk b), r)).hom (x r) =
      (projectDegree (algebraOver (c' n)) k b r).hom (y n)) :
    ∃ z : ((cechDiagram (algebraOver c)).obj.X (b : ℤ)).obj k, ∀ n,
      (((overCharts c (c' n) (σ n) (m n) (hm n)).cochains.hom.f (b : ℤ)).app k).hom z = y n := by
  obtain ⟨w, hw⟩ := family_element c k b hx
  let w' : cosimplicialNormSubmodule ((completedLevels (algebraOver c)).obj k) b :=
    ⟨normalize _ b w, normalize_mem b w⟩
  obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective (degreeEquiv c k b).hom).mp
    inferInstance).surjective w'
  refine ⟨z, fun n => CechChange.projectDegree_ext (c' n) k b fun r => ?_⟩
  let s := overCharts c (c' n) (σ n) (m n) (hm n)
  let yn := (degreeEquiv (c' n) k b).hom.hom (y n)
  have hs : ((s.completed.app k).app (.mk b)).hom w = yn.val :=
    Concrete.limit_ext ((Functor.curry.obj (levelModules (algebraOver (c' n)))).obj (k, .mk b)) _ _
      fun r => (ConcreteCategory.congr_hom (s.completed_π k (.mk b) r) w).trans
        ((congrArg ((m n).app ((k, .mk b), r)).hom (hw r)).trans (h n r))
  have hn := normalize_image (s.completed.app k) b w yn.val yn.property hs
  have h₁ : (projectDegree (algebraOver c) k b r).hom z =
      (limit.π ((Functor.curry.obj (levelModules (algebraOver c))).obj (k, .mk b)) r).hom
        (normalize _ b w) := congrArg (fun q : cosimplicialNormSubmodule
          ((completedLevels (algebraOver c)).obj k) b => (limit.π ((Functor.curry.obj
            (levelModules (algebraOver c))).obj (k, .mk b)) r).hom q.val) hz
  refine (overCharts_project c c' σ m hm n k b r z).trans ((congrArg _ h₁).trans ?_)
  refine (ConcreteCategory.congr_hom (s.completed_π k (.mk b) r) (normalize _ b w)).symm.trans ?_
  exact congrArg (limit.π ((Functor.curry.obj
    (levelModules (algebraOver (c' n)))).obj (k, .mk b)) r).hom hn

end Many

section Tower

variable {B : CommAlgCat.{u} A} {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {B' : ℕ → CommAlgCat.{u} A}
variable {F' : ℕ → (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

/-- On compatible families of elements `F` is the limit of the tower `F' n`, and the transition maps of
the tower are surjective on compatible families. -/
structure IsFamilyLimit (m : ∀ n, F ⟶ F' n) (t : ∀ n, F' (n + 1) ⟶ F' n) : Prop where
  /-- The maps are compatible. -/
  compat : ∀ n, m (n + 1) ≫ t n = m n
  /-- A family which is compatible in both orders has a lift. -/
  lift : ∀ i (y : ∀ n r, (F' n).obj (i, r)), (∀ n, y n ∈ Family ((Functor.curry.obj (F' n)).obj i)) →
    (∀ n r, ((t n).app (i, r)).hom (y (n + 1) r) = y n r) →
      ∃ x ∈ Family ((Functor.curry.obj F).obj i), ∀ n r, ((m n).app (i, r)).hom (x r) = y n r
  /-- A compatible family is determined by its images. -/
  unique : ∀ i, ∀ x ∈ Family ((Functor.curry.obj F).obj i), ∀ x' ∈ Family ((Functor.curry.obj F).obj i),
    (∀ n r, ((m n).app (i, r)).hom (x r) = ((m n).app (i, r)).hom (x' r)) → x = x'
  /-- The transition maps are surjective on compatible families. -/
  surjective : ∀ n i, ∀ y ∈ Family ((Functor.curry.obj (F' n)).obj i),
    ∃ x ∈ Family ((Functor.curry.obj (F' (n + 1))).obj i), ∀ r, ((t n).app (i, r)).hom (x r) = y r

private theorem zero_element {R : Type u} [CommRing R] {P : K ⥤ ModuleCat.{u} R} (h : IsZero P) (k : K)
    (x y : P.obj k) : x = y := by
  have := ModuleCat.subsingleton_of_isZero (((evaluation K (ModuleCat.{u} R)).obj k).map_isZero h)
  exact Subsingleton.elim (α := ((evaluation K (ModuleCat.{u} R)).obj k).obj P) x y

variable (c : BaseCone B F) (c' : (n : ℕ) → BaseCone (B' n) (F' n))
variable (σ : (n : ℕ) → B ⟶ B' n) (τ : (n : ℕ) → B' (n + 1) ⟶ B' n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. If `F` is on compatible families the limit of the
tower `F' n`, with surjective transition maps, then the same is true in every degree and at every chart
for the diagrams of totalizations. -/
theorem IsFamilyLimit.isTowerLimit {m : ∀ n, F ⟶ F' n} {t : ∀ n, F' (n + 1) ⟶ F' n}
    (h : IsFamilyLimit m t) (hm : ∀ n i, c.app i ≫ (m n).app i = σ n ≫ (c' n).app i)
    (ht : ∀ n i, (c' (n + 1)).app i ≫ (t n).app i = τ n ≫ (c' n).app i) :
    IsTowerLimit (K := K) (σ := fun n => (σ n).hom.toRingHom) (τ := fun n => (τ n).hom.toRingHom)
      (L := cechDiagram (algebraOver c)) (M := fun n => cechDiagram (algebraOver (c' n)))
      (fun n => (overCharts c (c' n) (σ n) (m n) (hm n)).cochains)
      (fun n => (overCharts (c' (n + 1)) (c' n) (τ n) (t n) (ht n)).cochains) where
  bound n := by
    refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => ?_
    exact CechChange.cechDiagram_isZero (c' n) i hi
  compat n p k x := by
    rcases lt_or_ge p 0 with hp | hp
    · exact zero_element (CechChange.cechDiagram_isZero (c' n) p hp) k _ _
    · lift p to ℕ using hp
      refine CechChange.projectDegree_ext (c' n) k p fun r => ?_
      have h₁ := overCharts_project (c' (n + 1)) (fun _ : Unit => c' n) (fun _ => τ n) (fun _ => t n)
        (fun _ => ht n) () k p r
          ((((overCharts c (c' (n + 1)) (σ (n + 1)) (m (n + 1)) (hm (n + 1))).cochains.hom.f
            (p : ℤ)).app k).hom x)
      refine h₁.trans ((congrArg _ (overCharts_project c c' σ m hm (n + 1) k p r x)).trans ?_)
      refine Eq.trans ?_ (overCharts_project c c' σ m hm n k p r x).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h.compat n) ((k, .mk p), r)) _
  lift p k y hy := by
    rcases lt_or_ge p 0 with hp | hp
    · exact ⟨0, fun n => zero_element (CechChange.cechDiagram_isZero (c' n) p hp) k _ _,
        fun _ _ => zero_element (CechChange.cechDiagram_isZero c p hp) k _ _⟩
    · lift p to ℕ using hp
      obtain ⟨x, hx, hxy⟩ := h.lift (k, .mk p)
        (fun n r => (projectDegree (algebraOver (c' n)) k p r).hom (y n))
        (fun n => projectDegree_family (c' n) k p (y n)) (fun n r =>
          (overCharts_project (c' (n + 1)) (fun _ : Unit => c' n) (fun _ => τ n) (fun _ => t n)
            (fun _ => ht n) () k p r (y (n + 1))).symm.trans
              (congrArg (projectDegree (algebraOver (c' n)) k p r).hom (hy n)))
      obtain ⟨z, hz⟩ := exists_cochain c c' σ m hm k p y x hx hxy
      refine ⟨z, hz, fun z' hz' => CechChange.projectDegree_ext c k p fun r => ?_⟩
      refine congrFun (h.unique (k, .mk p) _ (projectDegree_family c k p z') _
        (projectDegree_family c k p z) fun n r => ?_) r
      refine (overCharts_project c c' σ m hm n k p r z').symm.trans (Eq.trans ?_
        (overCharts_project c c' σ m hm n k p r z))
      exact congrArg (projectDegree (algebraOver (c' n)) k p r).hom ((hz' n).trans (hz n).symm)
  surjective n p k y := by
    rcases lt_or_ge p 0 with hp | hp
    · exact ⟨0, zero_element (CechChange.cechDiagram_isZero (c' n) p hp) k _ _⟩
    · lift p to ℕ using hp
      obtain ⟨x, hx, hxy⟩ := h.surjective n (k, .mk p) _ (projectDegree_family (c' n) k p y)
      obtain ⟨z, hz⟩ := exists_cochain (c' (n + 1)) (fun _ : Unit => c' n) (fun _ => τ n)
        (fun _ => t n) (fun _ => ht n) k p (fun _ => y) x hx fun _ r => hxy r
      exact ⟨z, hz ()⟩

end Tower

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
