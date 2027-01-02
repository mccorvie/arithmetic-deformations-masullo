module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Shift
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.InjectiveSheafVanishing

/-!
# Čech descent for string cochains

Let `W` be a class of covers in an index category, each with a cosimplicial object of fibre
coproducts. If a diagram of modules is exact on these and every object has a cover over which
the comma category of `F : L ⥤ T` contracts, then restriction along `F` is a quasi-isomorphism on
string cochains.

An injective sheaf for the topology of covers is exact on the fibre coproducts, by adding one
vertex to a simplex. Hence the quotient of an exact diagram by an embedding in such a sheaf is
exact, and dimension shifting applies.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory Limits Opposite Masullo.Roos
open scoped Simplicial

universe u

variable {B : Type u} [CommRing B] {T L : Type u} [Category.{u} T] [Category.{u} L]

section Data

/-- The fibre coproducts of an arrow, arranged in a cosimplicial object. -/
structure FibrePowers {t t' : T} (f : t ⟶ t') where
  power : CosimplicialObject T
  vertex (a : SimplexCategory) : Fin (a.len + 1) → (t' ⟶ power.obj a)
  vertex_map {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len + 1)) :
    vertex a i ≫ power.map θ = vertex b (θ.toOrderHom i)
  base (a : SimplexCategory) (i j : Fin (a.len + 1)) : f ≫ vertex a i = f ≫ vertex a j
  desc (a : SimplexCategory) {s : T} (g : Fin (a.len + 1) → (t' ⟶ s))
    (hg : ∀ i j, f ≫ g i = f ≫ g j) : ∃ h : power.obj a ⟶ s, ∀ i, vertex a i ≫ h = g i
  hom_ext (a : SimplexCategory) {s : T} {g h : power.obj a ⟶ s}
    (e : ∀ i, vertex a i ≫ g = vertex a i ≫ h) : g = h

namespace FibrePowers
variable {t t' : T} {f : t ⟶ t'} (c : FibrePowers f)

/-- The objects of the augmented Čech complex. -/
@[expose] def spot : ℕ → T
  | 0 => t
  | n+1 => c.power.obj ⦋n⦌

/-- The Čech complex on the fibre powers with coefficients in a diagram. -/
@[expose] def cochains (D : T ⥤ ModuleCat.{u} B) : CochainComplex (ModuleCat.{u} B) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (c.power ⋙ D)

/-- The differential of the augmented Čech complex with coefficients in a diagram. -/
@[expose] def diff (D : T ⥤ ModuleCat.{u} B) : (n : ℕ) → D.obj (c.spot n) →ₗ[B] D.obj (c.spot (n+1))
  | 0 => (D.map (f ≫ c.vertex ⦋0⦌ 0)).hom
  | n+1 => ((c.cochains D).d n (n+1)).hom

theorem diff_succ_apply (D : T ⥤ ModuleCat.{u} B) (n : ℕ) (x : D.obj (c.power.obj ⦋n⦌)) :
    c.diff D (n+1) x = ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • (D.map (c.power.δ j)).hom x := by
  have hd : (c.cochains D).d n (n+1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD (c.power ⋙ D) n :=
    CochainComplex.of_d (fun n => (c.power ⋙ D).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD (c.power ⋙ D)) n
  change ((c.cochains D).d n (n+1)).hom x = _
  rw [hd]
  change (∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • D.map (c.power.δ i)).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- Exactness of the augmented Čech complex. -/
structure Exact (D : T ⥤ ModuleCat.{u} B) : Prop where
  injective : Function.Injective (c.diff D 0)
  exact (n : ℕ) (y : D.obj (c.spot (n+1))) : c.diff D (n+1) y = 0 → ∃ x, c.diff D n x = y

variable {c}

theorem diff_nat {D E : T ⥤ ModuleCat.{u} B} (g : D ⟶ E) (n : ℕ) (x : D.obj (c.spot n)) :
    c.diff E n ((g.app _).hom x) = (g.app _).hom (c.diff D n x) := by
  cases n with
  | zero => exact (ConcreteCategory.congr_hom (g.naturality (f ≫ c.vertex ⦋0⦌ 0)) x).symm
  | succ n =>
    exact (ConcreteCategory.congr_hom (((AlgebraicTopology.alternatingCofaceMapComplex _).map
      (Functor.whiskerLeft c.power g)).comm n (n+1)) x)

theorem base_vertex (n : ℕ) (j : Fin (n+2)) :
    (f ≫ c.vertex ⦋n⦌ 0) ≫ c.power.δ j = f ≫ c.vertex ⦋n+1⦌ 0 :=
  (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (c.vertex_map _ _)).trans (c.base _ _ _))

theorem diff_diff (D : T ⥤ ModuleCat.{u} B) (n : ℕ) (x : D.obj (c.spot n)) :
    c.diff D (n+1) (c.diff D n x) = 0 := by
  cases n with
  | zero =>
    have h (j : Fin 2) : (D.map (c.power.δ j)).hom ((D.map (f ≫ c.vertex ⦋0⦌ 0)).hom x) =
        (D.map (f ≫ c.vertex ⦋1⦌ 0)).hom x :=
      (ConcreteCategory.congr_hom (D.map_comp _ _) x).symm.trans
        (congrArg (fun g : t ⟶ c.power.obj ⦋1⦌ => (D.map g).hom x) (c.base_vertex 0 j))
    refine (c.diff_succ_apply D 0 _).trans ((Fin.sum_univ_two _).trans ?_)
    refine (congrArg₂ (fun a b => ((-1 : ℤ) ^ (0 : Fin 2).val • a) + ((-1 : ℤ) ^ (1 : Fin 2).val • b))
      (h 0) (h 1)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact add_neg_cancel _
  | succ n => exact ConcreteCategory.congr_hom ((c.cochains D).d_comp_d n (n+1) (n+2)) x

end FibrePowers
end Data

section InjectiveCoefficients

namespace FibrePowers
variable {t t' : T} {f : t ⟶ t'} (c : FibrePowers f)

private def free (B : Type u) [CommRing B] (x : T) : T ⥤ ModuleCat.{u} B :=
  coyoneda.obj (op x) ⋙ ModuleCat.free B

private def bs {x s : T} (a : x ⟶ s) : (free B x).obj s := ModuleCat.freeMk (R := B) a

private theorem free_lin {x s : T} {M : Type u} [AddCommGroup M] [Module B M]
    {g h : (free B x).obj s →ₗ[B] M} (e : ∀ a : x ⟶ s, g (bs a) = h (bs a)) : g = h := by
  refine Finsupp.lhom_ext fun a b => ?_
  have hb : (Finsupp.single a b : (x ⟶ s) →₀ B) = b • Finsupp.single a 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hb]
  exact (map_smul g b _).trans ((congrArg (b • ·) (e a)).trans (map_smul h b _).symm)

private theorem free_map {x s s' : T} (a : x ⟶ s) (g : s ⟶ s') :
    ((free B x).map g).hom (bs a) = bs (a ≫ g) := Finsupp.mapDomain_single

private def spread {x s : T} {M : Type u} [AddCommGroup M] [Module B M] (w : (x ⟶ s) → M) :
    (free B x).obj s →ₗ[B] M := Finsupp.lsum ℕ fun a => LinearMap.toSpanSingleton B _ (w a)

private theorem spread_bs {x s : T} {M : Type u} [AddCommGroup M] [Module B M] (w : (x ⟶ s) → M)
    (a : x ⟶ s) : spread (B := B) w (bs a) = w a :=
  (Finsupp.sum_single_index (by simp)).trans (one_smul _ _)

private def hat {D : T ⥤ ModuleCat.{u} B} {x : T} (y : D.obj x) : free B x ⟶ D where
  app s := ModuleCat.ofHom (spread fun a => (D.map a).hom y)
  naturality s s' g := by
    refine ModuleCat.hom_ext (free_lin fun a => ?_)
    refine (congrArg (spread _) (free_map a g)).trans ((spread_bs _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (D.map g).hom (spread_bs _ a)).symm
    exact ConcreteCategory.congr_hom (D.map_comp a g) y

private theorem hat_bs {D : T ⥤ ModuleCat.{u} B} {x s : T} (y : D.obj x) (a : x ⟶ s) :
    ((hat y).app s).hom (bs a) = (D.map a).hom y := spread_bs _ _

private theorem hat_id {D : T ⥤ ModuleCat.{u} B} {x : T} (y : D.obj x) :
    ((hat y).app x).hom (bs (𝟙 x)) = y :=
  (hat_bs _ _).trans (ConcreteCategory.congr_hom (D.map_id x) y)

private theorem free_ext {D : T ⥤ ModuleCat.{u} B} {x : T} {g h : free B x ⟶ D}
    (e : (g.app x).hom (bs (𝟙 x)) = (h.app x).hom (bs (𝟙 x))) : g = h := by
  refine NatTrans.ext (funext fun s => ModuleCat.hom_ext (free_lin fun a => ?_))
  have key (g : free B x ⟶ D) : (g.app s).hom (bs a) = (D.map a).hom ((g.app x).hom (bs (𝟙 x))) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (g.naturality a) _)
    exact congrArg (g.app s).hom ((free_map _ _).trans (congrArg bs (Category.id_comp a))).symm
  rw [key, key, e]

private def bd (n : ℕ) : free B (c.spot (n+1)) ⟶ free B (c.spot n) :=
  hat (c.diff _ n (bs (𝟙 _)))

private theorem bd_hat {D : T ⥤ ModuleCat.{u} B} (n : ℕ) (y : D.obj (c.spot n)) :
    c.bd n ≫ hat y = hat (c.diff D n y) := by
  refine free_ext ?_
  refine (congrArg ((hat y).app _).hom (hat_id _)).trans (Eq.trans ?_ (hat_id _).symm)
  rw [← diff_nat, hat_id]

private theorem bd_zero {s : T} (a : c.power.obj ⦋0⦌ ⟶ s) :
    ((c.bd (B := B) 0).app s).hom (bs a) = bs ((f ≫ c.vertex ⦋0⦌ 0) ≫ a) := by
  refine (hat_bs _ _).trans ?_
  refine (congrArg ((free B _).map a).hom (free_map _ _)).trans ((free_map _ _).trans ?_)
  exact congrArg bs (congrArg (· ≫ a) (Category.id_comp (f ≫ c.vertex ⦋0⦌ 0)))

private theorem bd_succ (n : ℕ) {s : T} (a : c.power.obj ⦋n+1⦌ ⟶ s) :
    ((c.bd (B := B) (n+1)).app s).hom (bs a) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • bs (c.power.δ j ≫ a) := by
  refine (hat_bs _ _).trans ?_
  refine (congrArg ((free B _).map a).hom (c.diff_succ_apply _ n _)).trans ((map_sum _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).trans (congrArg (_ • ·) ?_)
  refine (congrArg ((free B _).map a).hom (free_map _ _)).trans ((free_map _ _).trans ?_)
  exact congrArg bs (congrArg (· ≫ a) (Category.id_comp (c.power.δ j)))

-- Choose one extension of every map from the base which has one.
private def pick {s : T} (φ : t ⟶ s) (h : ∃ g : t' ⟶ s, f ≫ g = φ) : t' ⟶ s := h.choose

private theorem cons_exists {n : ℕ} {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) :
    ∃ b : c.power.obj ⦋n+1⦌ ⟶ s, ∀ i, c.vertex ⦋n+1⦌ i ≫ b =
      Fin.cases (pick (f ≫ c.vertex ⦋n⦌ 0 ≫ a) ⟨_, rfl⟩) (fun i => c.vertex ⦋n⦌ i ≫ a) i := by
  refine c.desc ⦋n+1⦌ _ ?_
  have h (i : Fin (n+2)) : f ≫ (Fin.cases (pick (f ≫ c.vertex ⦋n⦌ 0 ≫ a) ⟨_, rfl⟩)
      (fun i => c.vertex ⦋n⦌ i ≫ a) i : t' ⟶ s) = f ≫ c.vertex ⦋n⦌ 0 ≫ a := by
    cases i using Fin.cases with
    | zero => exact Exists.choose_spec (p := fun g : t' ⟶ s => f ≫ g = f ≫ c.vertex ⦋n⦌ 0 ≫ a) _
    | succ i =>
      change f ≫ c.vertex ⦋n⦌ i ≫ a = _
      rw [← Category.assoc, c.base ⦋n⦌ i 0, Category.assoc]
  exact fun i j => (h i).trans (h j).symm

private def cons {n : ℕ} {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) : c.power.obj ⦋n+1⦌ ⟶ s :=
  (c.cons_exists a).choose

private theorem cons_zero {n : ℕ} {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) :
    c.vertex ⦋n+1⦌ 0 ≫ c.cons a = pick (f ≫ c.vertex ⦋n⦌ 0 ≫ a) ⟨_, rfl⟩ :=
  (c.cons_exists a).choose_spec 0

private theorem cons_succ {n : ℕ} {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) (i : Fin (n+1)) :
    c.vertex ⦋n+1⦌ i.succ ≫ c.cons a = c.vertex ⦋n⦌ i ≫ a :=
  (c.cons_exists a).choose_spec i.succ

private theorem face_zero {n : ℕ} {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) :
    c.power.δ 0 ≫ c.cons a = a := by
  refine c.hom_ext ⦋n⦌ fun i => ?_
  rw [← Category.assoc]
  refine (congrArg (· ≫ c.cons a) (c.vertex_map (SimplexCategory.δ 0) i)).trans ?_
  exact c.cons_succ a i

private theorem face_succ {n : ℕ} {s : T} (a : c.power.obj ⦋n+1⦌ ⟶ s) (j : Fin (n+2)) :
    c.power.δ j.succ ≫ c.cons a = c.cons (c.power.δ j ≫ a) := by
  refine c.hom_ext ⦋n+1⦌ fun i => ?_
  rw [← Category.assoc]
  refine (congrArg (· ≫ c.cons a) (c.vertex_map (SimplexCategory.δ j.succ) i)).trans ?_
  have hb : f ≫ c.vertex ⦋n⦌ 0 ≫ c.power.δ j ≫ a = f ≫ c.vertex ⦋n+1⦌ 0 ≫ a := by
    have := congrArg (· ≫ a) (c.base_vertex n j)
    simpa only [Category.assoc] using this
  cases i using Fin.cases with
  | zero =>
    refine (congrArg (c.vertex ⦋n+2⦌ · ≫ c.cons a) (Fin.succ_succAbove_zero j)).trans ?_
    rw [c.cons_zero, c.cons_zero]
    simp only [hb]
  | succ i =>
    refine (congrArg (c.vertex ⦋n+2⦌ · ≫ c.cons a) (Fin.succ_succAbove_succ j i)).trans ?_
    rw [c.cons_succ, c.cons_succ, ← Category.assoc]
    exact congrArg (· ≫ a) (c.vertex_map (SimplexCategory.δ j) i).symm

private theorem single_exists {s : T} (g : t' ⟶ s) :
    ∃ a : c.power.obj ⦋0⦌ ⟶ s, c.vertex ⦋0⦌ 0 ≫ a = g :=
  let ⟨a, ha⟩ := c.desc ⦋0⦌ (fun _ => g) (fun _ _ => rfl)
  ⟨a, ha 0⟩

private def bdₗ (B : Type u) [CommRing B] (n : ℕ) (s : T) :
    (free B (c.spot (n+1))).obj s →ₗ[B] (free B (c.spot n)).obj s := ((c.bd n).app s).hom

private def add (B : Type u) [CommRing B] (n : ℕ) (s : T) :
    (free B (c.spot (n+1))).obj s →ₗ[B] (free B (c.spot (n+2))).obj s :=
  spread (x := c.power.obj ⦋n⦌) fun a => bs (x := c.power.obj ⦋n+1⦌) (c.cons a)

private theorem add_bs (n : ℕ) {s : T} (a : c.power.obj ⦋n⦌ ⟶ s) :
    c.add B n s (bs (x := c.power.obj ⦋n⦌) a) = bs (x := c.power.obj ⦋n+1⦌) (c.cons a) :=
  spread_bs _ _

private theorem resolve_zero (s : T) :
    ∃ g : (free B (c.spot 0)).obj s →ₗ[B] (free B (c.spot 1)).obj s,
    ∀ z, c.bdₗ B 1 s (c.add B 0 s z) + g (c.bdₗ B 0 s z) = z := by
  classical
  let g : (free B (c.spot 0)).obj s →ₗ[B] (free B (c.spot 1)).obj s :=
    spread (x := t) fun φ => if h : ∃ g : t' ⟶ s, f ≫ g = φ then
      bs (x := c.power.obj ⦋0⦌) (c.single_exists (pick φ h)).choose else 0
  refine ⟨g, fun z => ?_⟩
  refine LinearMap.congr_fun (f := (c.bdₗ B 1 s).comp (c.add B 0 s) + g.comp (c.bdₗ B 0 s))
    (g := LinearMap.id) (free_lin (x := c.power.obj ⦋0⦌) fun a => ?_) z
  have ha : ∃ g : t' ⟶ s, f ≫ g = (f ≫ c.vertex ⦋0⦌ 0) ≫ a :=
    ⟨c.vertex ⦋0⦌ 0 ≫ a, (Category.assoc _ _ _).symm⟩
  have h1 : g (bs (x := t) ((f ≫ c.vertex ⦋0⦌ 0) ≫ a)) =
      bs (x := c.power.obj ⦋0⦌) (c.power.δ (1 : Fin 2) ≫ c.cons a) := by
    refine (spread_bs _ _).trans ((dite_eq_left ha).trans (congrArg bs ?_))
    refine c.hom_ext ⦋0⦌ fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (c.single_exists (pick _ ha)).choose_spec.trans ?_
    rw [← Category.assoc]
    refine Eq.trans ?_ (congrArg (· ≫ c.cons a) (c.vertex_map (SimplexCategory.δ (1 : Fin 2)) 0)).symm
    refine Eq.trans ?_ (c.cons_zero a).symm
    simp only [Category.assoc]
  have h2 := (congrArg (c.bdₗ B 1 s) (c.add_bs (B := B) 0 a)).trans ((c.bd_succ 0 (c.cons a)).trans
    (Fin.sum_univ_two _))
  refine (congrArg₂ (· + ·) h2 ((congrArg g (c.bd_zero a)).trans h1)).trans ?_
  rw [c.face_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  exact neg_add_cancel_right _ _

private theorem resolve_succ (n : ℕ) (s : T) (z : (free B (c.spot (n+2))).obj s) :
    c.bdₗ B (n+2) s (c.add B (n+1) s z) + c.add B n s (c.bdₗ B (n+1) s z) = z := by
  refine LinearMap.congr_fun (f := (c.bdₗ B (n+2) s).comp (c.add B (n+1) s) +
    (c.add B n s).comp (c.bdₗ B (n+1) s))
    (g := LinearMap.id) (free_lin (x := c.power.obj ⦋n+1⦌) fun a => ?_) z
  have h1 := (congrArg (c.bdₗ B (n+2) s) (c.add_bs (B := B) (n+1) a)).trans
    ((c.bd_succ (n+1) (c.cons a)).trans (Fin.sum_univ_succ _))
  have h2 : c.add B n s (c.bdₗ B (n+1) s (bs (x := c.power.obj ⦋n+1⦌) a)) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • (bs (c.cons (c.power.δ j ≫ a)) : (free B _).obj s) := by
    refine (congrArg (c.add B n s) (c.bd_succ n a)).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun j _ =>
      (map_zsmul _ _ _).trans (congrArg (_ • ·) (c.add_bs n _))
  let S : (free B (c.power.obj ⦋n+1⦌)).obj s :=
    ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • bs (c.cons (c.power.δ j ≫ a))
  have h3 : ∑ j : Fin (n+2), (-1 : ℤ) ^ j.succ.val •
      (bs (c.power.δ j.succ ≫ c.cons a) : (free B (c.power.obj ⦋n+1⦌)).obj s) = -S := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.sum_neg_distrib _)
    rw [c.face_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  have h4 : (-1 : ℤ) ^ (0 : Fin (n+3)).val •
      (bs (c.power.δ 0 ≫ c.cons a) : (free B (c.power.obj ⦋n+1⦌)).obj s) = bs a := by
    rw [c.face_zero, Fin.val_zero, pow_zero, one_smul]
  refine (congrArg₂ (· + ·) (h1.trans (congrArg₂ (· + ·) h4 h3)) h2).trans ?_
  exact neg_add_cancel_right (bs a : (free B (c.power.obj ⦋n+1⦌)).obj s) S

/-- An injective diagram is exact on fibre powers away from the initial spot. -/
theorem exact_of_injective (I : T ⥤ ModuleCat.{u} B) [Injective I] (n : ℕ)
    (y : I.obj (c.spot (n+1))) (hy : c.diff I (n+1) y = 0) : ∃ x, c.diff I n x = y := by
  have hz (s : T) (z : (free B (c.spot (n+1))).obj s) (hz : ((c.bd (B := B) n).app s).hom z = 0) :
      ((hat y).app s).hom z = 0 := by
    have hr : ∃ w, ((c.bd (B := B) (n+1)).app s).hom w = z := by
      cases n with
      | zero =>
        obtain ⟨g, hg⟩ := c.resolve_zero (B := B) s
        exact ⟨c.add B 0 s z, Eq.trans (((congrArg (_ + g ·) hz).trans
          (congrArg (_ + ·) (map_zero g))).trans (add_zero _)).symm (hg z)⟩
      | succ n =>
        exact ⟨c.add B (n+1) s z, Eq.trans (((congrArg (_ + c.add B n s ·) hz).trans
          (congrArg (_ + ·) (map_zero _))).trans (add_zero _)).symm (c.resolve_succ n s z)⟩
    obtain ⟨w, rfl⟩ := hr
    have h0 : hat (D := I) (c.diff I (n+1) y) = 0 := by
      rw [hy]
      exact free_ext ((hat_id _).trans rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c.bd_hat (n+1) y).trans h0) s) w
  obtain ⟨r, hr⟩ := extend_of_kernel (c.bd (B := B) n) (hat y) hz
  refine ⟨(r.app _).hom (bs (𝟙 _)), ?_⟩
  rw [diff_nat]
  have := congrArg (fun g => (g.app _).hom (bs (𝟙 (c.spot (n+1))))) hr
  refine Eq.trans ?_ (this.trans (hat_id y))
  exact congrArg (r.app _).hom (hat_id _).symm

end FibrePowers

end InjectiveCoefficients

section Quotient

variable {t t' : T} {f : t ⟶ t'} {c : FibrePowers f} {D I E : T ⥤ ModuleCat.{u} B}
  {i : D ⟶ I} {q : I ⟶ E}

/-- The quotient of two diagrams exact on the fibre powers is again exact. -/
theorem FibrePowers.Exact.quotient (h : PointwiseExact i q) (hD : c.Exact D) (hI : c.Exact I) :
    c.Exact E := by
  have key (n : ℕ) (y : E.obj (c.spot n)) (hy : c.diff E n y = 0) :
      ∃ x : I.obj (c.spot n), (q.app _).hom x = y ∧ c.diff I n x = 0 := by
    obtain ⟨x, rfl⟩ := h.surjective _ y
    rw [FibrePowers.diff_nat] at hy
    obtain ⟨e, he⟩ := (h.exact _ _).mp hy
    obtain ⟨e', he'⟩ := hD.exact n e (h.injective _ (by
      rw [← FibrePowers.diff_nat]
      refine (congrArg (c.diff I (n+1)) he).trans ((FibrePowers.diff_diff I n x).trans
        (map_zero _).symm)))
    refine ⟨x - (i.app _).hom e', ?_, ?_⟩
    · rw [map_sub, (h.exact _ _).mpr ⟨e', rfl⟩, sub_zero]
    · rw [map_sub, FibrePowers.diff_nat, he']
      exact sub_eq_zero.mpr he.symm
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    obtain ⟨x, rfl, hx⟩ := key 0 y hy
    rw [(injective_iff_map_eq_zero _).mp hI.injective x hx, map_zero]
  · intro n y hy
    obtain ⟨x, rfl, hx⟩ := key (n+1) y hy
    obtain ⟨z, rfl⟩ := hI.exact n x hx
    exact ⟨(q.app _).hom z, FibrePowers.diff_nat q n z⟩

end Quotient

section Topology

/-- A class of covers contains identities, is closed under composition, and can be moved along
any arrow of the index category. -/
structure IsCovering (W : MorphismProperty T) : Prop where
  id_mem (t : T) : W (𝟙 t)
  comp_mem {t t' t'' : T} (f : t ⟶ t') (g : t' ⟶ t'') : W f → W g → W (f ≫ g)
  push {t t' s : T} (f : t ⟶ t') (g : t ⟶ s) : W f →
    ∃ (s' : T) (f' : s ⟶ s') (g' : t' ⟶ s'), W f' ∧ f ≫ g' = g ≫ f'

variable {W : MorphismProperty T}

/-- The topology whose sieves contain a cover. -/
private def topology (hW : IsCovering W) : GrothendieckTopology Tᵒᵖ where
  sieves U := {S | ∃ (t' : T) (f : U.unop ⟶ t'), W f ∧ S f.op}
  top_mem' U := ⟨_, 𝟙 _, hW.id_mem _, trivial⟩
  pullback_stable' U V S g := by
    rintro ⟨t', f, hf, hS⟩
    obtain ⟨s', f', g', hf', e⟩ := hW.push f g.unop hf
    refine ⟨s', f', hf', ?_⟩
    change S (f'.op ≫ g)
    have : f'.op ≫ g = g'.op ≫ f.op := (congrArg Quiver.Hom.op e).symm
    rw [this]
    exact S.downward_closed hS _
  transitive' U S := by
    rintro ⟨t', f, hf, hS⟩ R hR
    obtain ⟨t'', g, hg, hR'⟩ := hR hS
    exact ⟨t'', f ≫ g, hW.comp_mem f g hf hg, hR'⟩

private theorem injective_of_exact {t t' : T} {f : t ⟶ t'} {c : FibrePowers f}
    {D : T ⥤ ModuleCat.{u} B} (h : c.Exact D) : Function.Injective (D.map f).hom := by
  intro x y e
  apply h.injective
  have hx (x : D.obj t) : c.diff D 0 x = (D.map (c.vertex ⦋0⦌ 0)).hom ((D.map f).hom x) :=
    ConcreteCategory.congr_hom (D.map_comp _ _) x
  exact (hx x).trans ((congrArg _ e).trans (hx y).symm)

private theorem glue_of_exact {t t' : T} {f : t ⟶ t'} {c : FibrePowers f}
    {D : T ⥤ ModuleCat.{u} B} (h : c.Exact D) (y : D.obj t')
    (hy : ∀ (s : T) (g g' : t' ⟶ s), f ≫ g = f ≫ g' → (D.map g).hom y = (D.map g').hom y) :
    ∃ x, (D.map f).hom x = y := by
  let v := c.vertex ⦋0⦌ 0
  have hv (j : Fin 2) : (D.map (c.power.δ j)).hom ((D.map v).hom y) =
      (D.map (c.vertex ⦋1⦌ 0)).hom y := by
    refine (ConcreteCategory.congr_hom (D.map_comp _ _) y).symm.trans ?_
    refine (congrArg (fun g : t' ⟶ c.power.obj ⦋1⦌ => (D.map g).hom y)
      (c.vertex_map (SimplexCategory.δ j) 0)).trans ?_
    exact hy _ _ _ (c.base _ _ _)
  obtain ⟨x, hx⟩ := h.exact 0 ((D.map v).hom y) (by
    refine (c.diff_succ_apply D 0 _).trans ((Fin.sum_univ_two _).trans ?_)
    refine (congrArg₂ (fun a b => ((-1 : ℤ) ^ (0 : Fin 2).val • a) + ((-1 : ℤ) ^ (1 : Fin 2).val • b))
      (hv 0) (hv 1)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact add_neg_cancel _)
  refine ⟨x, ?_⟩
  obtain ⟨r, hr⟩ := c.desc ⦋0⦌ (fun _ => 𝟙 t') (fun _ _ => rfl)
  have hr' : v ≫ r = 𝟙 t' := hr 0
  have h1 := congrArg (D.map r).hom hx
  have h2 : (D.map r).hom ((D.map v).hom y) = y := by
    refine (ConcreteCategory.congr_hom (D.map_comp _ _) y).symm.trans ?_
    rw [hr', D.map_id]
    rfl
  refine Eq.trans ?_ (h1.trans h2)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (D.map_comp (f ≫ v) r) x)
  rw [Category.assoc, hr', Category.comp_id]

private theorem isSheaf_of_exact (hW : IsCovering W)
    (c : ∀ {t t' : T} (f : t ⟶ t'), W f → FibrePowers f) {D : T ⥤ ModuleCat.{u} B}
    (hD : ∀ {t t' : T} (f : t ⟶ t') (hf : W f), (c f hf).Exact D) :
    Presheaf.IsSheaf (topology hW) (unopUnop T ⋙ D) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (topology hW) _ (forget (ModuleCat.{u} B)),
    isSheaf_iff_isSheaf_of_type]
  rintro U S ⟨t', f, hf, hS⟩ x hx
  let y : D.obj t' := x f.op hS
  obtain ⟨z, hz⟩ := glue_of_exact (hD f hf) y (fun s g g' e =>
    hx (Y₁ := op t') (Y₂ := op t') (Z := op s) g.op g'.op hS hS (congrArg Quiver.Hom.op e))
  refine ⟨z, fun V g hg => ?_, fun z' hz' => ?_⟩
  · obtain ⟨s', f', g', hf', e⟩ := hW.push f g.unop hf
    apply injective_of_exact (hD f' hf')
    have h1 := hx (Y₁ := op t') (Y₂ := V) (Z := op s') g'.op f'.op hS hg (congrArg Quiver.Hom.op e)
    refine Eq.trans ?_ h1
    refine (ConcreteCategory.congr_hom (D.map_comp g.unop f') z).symm.trans ?_
    refine Eq.trans ?_ (congrArg (D.map g').hom hz)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (D.map_comp f g') z)
    rw [e]
  · exact injective_of_exact (hD f hf) ((hz' f.op hS).trans hz.symm)

private theorem exists_sheaf (hW : IsCovering W)
    (c : ∀ {t t' : T} (f : t ⟶ t'), W f → FibrePowers f) {D : T ⥤ ModuleCat.{u} B}
    (hD : ∀ {t t' : T} (f : t ⟶ t') (hf : W f), (c f hf).Exact D) :
    ∃ (I : T ⥤ ModuleCat.{u} B) (i : D ⟶ I), Injective I ∧
      (∀ t, Function.Injective (i.app t).hom) ∧
      ∀ {t t' : T} (f : t ⟶ t'), W f → Function.Injective (I.map f).hom := by
  let S : Sheaf (topology hW) (ModuleCat.{u} B) := ⟨unopUnop T ⋙ D, isSheaf_of_exact hW c hD⟩
  let J := Injective.under S
  have hJ : Injective J.obj := Sheaf.injective_obj J
  let e : (Tᵒᵖᵒᵖ ⥤ ModuleCat.{u} B) ≌ (T ⥤ ModuleCat.{u} B) := (opOpEquivalence T).congrLeft
  have hm : Mono (Injective.ι S).hom :=
    inferInstanceAs (Mono ((sheafToPresheaf _ _).map (Injective.ι S)))
  refine ⟨opOp T ⋙ J.obj, { app := fun t => (Injective.ι S).hom.app (op (op t))
                            naturality := fun t t' f => (Injective.ι S).hom.naturality f.op.op },
    (e.map_injective_iff J.obj).mpr hJ, fun t => ?_, fun {t t'} f hf x y h => ?_⟩
  · exact (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp hm (op (op t)))
  · have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (topology hW) _ (forget (ModuleCat.{u} B))).mp J.property)
    refine (hs (X := op t) (Sieve.generate (Presieve.singleton f.op))
      ⟨t', f, hf, _, 𝟙 _, _, ⟨⟩, Category.id_comp _⟩).isSeparatedFor.ext fun V g hg => ?_
    obtain ⟨Z, a, b, ⟨⟩, rfl⟩ := hg
    have key (x : J.obj.obj (op (op t))) : (J.obj.map (a ≫ f.op).op).hom x =
        (J.obj.map a.op).hom ((J.obj.map f.op.op).hom x) :=
      ConcreteCategory.congr_hom (J.obj.map_comp f.op.op a.op) x
    exact (key x).trans ((congrArg (J.obj.map a.op).hom h).trans (key y).symm)

/-- Restriction of string cochains along `F` is a quasi-isomorphism if the coefficients are exact
on the fibre powers of all covers, and if every object has a cover over which the comma category
of `F` contracts. -/
theorem pull_quasiIso (hW : IsCovering W)
    (c : ∀ {t t' : T} (f : t ⟶ t'), W f → FibrePowers f)
    (F : L ⥤ T) (D : T ⥤ ModuleCat.{u} B)
    (hD : ∀ {t t' : T} (f : t ⟶ t') (hf : W f), (c f hf).Exact D)
    (hF : ∀ t : T, ∃ (t' : T) (f : t ⟶ t'), W f ∧ Contracts (CostructuredArrow F t')) :
    QuasiIso (pullComplex F (𝟙 (F ⋙ D))) := by
  refine pull_quasiIso_of_class F (𝒜 := fun D => ∀ {t t' : T} (f : t ⟶ t') (hf : W f),
    (c f hf).Exact D) (fun D hD => ?_) D hD
  obtain ⟨I, i, hI, hi, hs⟩ := exists_sheaf hW c hD
  let q := cokernel.π i
  have h : PointwiseExact i q := by
    refine ⟨hi, fun t => ?_, fun t => ?_⟩
    · exact (ModuleCat.epi_iff_surjective _).mp
        ((NatTrans.epi_iff_epi_app _).mp (inferInstance : Epi q) t)
    · have he : (ShortComplex.mk i q (cokernel.condition i)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (he.map ((evaluation T (ModuleCat.{u} B)).obj t))
  have hE {t t' : T} (f : t ⟶ t') (hf : W f) : (c f hf).Exact I := by
    refine ⟨fun x y e => ?_, fun n y hy => (c f hf).exact_of_injective I n y hy⟩
    obtain ⟨r, hr⟩ := (c f hf).desc ⦋0⦌ (fun _ => 𝟙 t') (fun _ _ => rfl)
    apply hs f hf
    have key (x : I.obj t) : (I.map r).hom ((c f hf).diff I 0 x) = (I.map f).hom x := by
      refine (ConcreteCategory.congr_hom (I.map_comp (f ≫ (c f hf).vertex ⦋0⦌ 0) r) x).symm.trans ?_
      rw [Category.assoc, hr 0, Category.comp_id]
    exact (key x).symm.trans ((congrArg (I.map r).hom e).trans (key y))
  refine ⟨I, cokernel i, i, q, hI, fun t => ?_, h, fun f hf => (hD f hf).quotient h (hE f hf)⟩
  obtain ⟨t', f, hf, hc⟩ := hF t
  exact ⟨t', f, hs f hf, hc⟩

end Topology

end Masullo.ADIV.FibreEval
