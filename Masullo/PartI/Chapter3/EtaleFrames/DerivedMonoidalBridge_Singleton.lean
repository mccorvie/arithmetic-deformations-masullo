module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Realization
import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Singleton_Imports

/-!
# The singleton in the homotopy colimit over injections

Adjoining a new point gives a common target for the identity functor
and the constant singleton. The two transformations give prisms. Only
the transformation from the singleton is required to be pointwise
invertible on homology, including at the empty ordinal.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Higher InjectionBar
open scoped Simplicial

section Prism

private def step {n : ℕ} (j : Fin (n+1)) : Fin (n+2) →o Bool where
  toFun k := decide (j.val < k.val)
  monotone' a b h := by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    omega

private def prism {C : Type*} [Category* C] {X Y : SimplicialObject C}
    (f g : X ⟶ Y)
    (P : ∀ s : SimplexCategory, (Fin (s.len+1) →o Bool) →
      (X.obj (.op s) ⟶ Y.obj (.op s)))
    (nat : ∀ {s t : SimplexCategory} (a : s ⟶ t) (b : Fin (t.len+1) →o Bool),
      P t b ≫ Y.map a.op = X.map a.op ≫ P s (b.comp a.toOrderHom))
    (lo : ∀ s, P s (OrderHom.const _ false) = f.app (.op s))
    (hi : ∀ s, P s (OrderHom.const _ true) = g.app (.op s)) :
    SimplicialObject.Homotopy f g where
  h j := X.σ j ≫ P _ (step j)
  h_zero_comp_δ_zero n := by
    have h := X.δ_comp_σ_self (n := n) (i := 0)
    dsimp at h
    erw [Category.assoc, nat, ← Category.assoc, h, Category.id_comp, ← hi]
    apply congrArg
    ext k
    rfl
  h_last_comp_δ_last n := by
    have h := X.δ_comp_σ_succ (i := Fin.last n)
    dsimp at h
    erw [Category.assoc, nat, ← Category.assoc, h, Category.id_comp, ← lo]
    apply congrArg
    ext k
    change decide (n < ((Fin.last _).succAbove k).val) = false
    simp [Fin.succAbove, Fin.castSucc_lt_last]
    exact Nat.le_of_lt_succ k.isLt
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    erw [Category.assoc, nat, ← Category.assoc, X.δ_comp_σ_of_le hij, Category.assoc]
    congr 3
    ext k
    change decide (_ < (i.castSucc.succAbove k).val) = decide (_ < k.val)
    simp only [Fin.succAbove]
    split <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> simp
    omega
  h_succ_comp_δ_castSucc_succ j := by
    have h₁ := X.δ_comp_σ_self (i := j.succ)
    have h₂ := X.δ_comp_σ_succ (i := j.castSucc)
    dsimp at h₁ h₂
    erw [Category.assoc, nat, ← Category.assoc, h₁, Category.assoc, nat, ← Category.assoc, h₂]
    apply congrArg
    apply congrArg
    ext k
    change decide (_ < (j.castSucc.succ.succAbove k).val) =
      decide (_ < (j.castSucc.succ.succAbove k).val)
    simp only [Fin.succAbove]
    split <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> simp <;> omega
  h_castSucc_comp_δ_succ_of_lt i j hij := by
    erw [Category.assoc, nat, ← Category.assoc, X.δ_comp_σ_of_gt hij, Category.assoc]
    congr 3
    ext k
    change decide (_ < (i.succ.succAbove k).val) = decide (_ < k.val)
    simp only [Fin.succAbove]
    split <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
    simp
    omega
  h_comp_σ_castSucc_of_le i j hij := by
    erw [Category.assoc, nat, ← Category.assoc, X.σ_comp_σ hij, Category.assoc]
    congr 3
    ext k
    change decide (_ < (i.castSucc.predAbove k).val) = decide (_ < k.val)
    simp only [Fin.le_def] at hij
    simp only [Fin.predAbove]
    split <;> rename_i h <;> simp only [Fin.lt_def, Fin.val_castSucc] at h <;> simp <;> try omega
    simp [show ¬ j.val < k.val by omega, show ¬ j.val + 1 < k.val by omega]
  h_comp_σ_succ_of_lt i j hij := by
    erw [Category.assoc, nat, ← Category.assoc, ← X.σ_comp_σ hij, Category.assoc]
    congr 3
    ext k
    change decide (_ < (i.succ.predAbove k).val) = decide (_ < k.val)
    simp only [Fin.le_def] at hij
    simp only [Fin.predAbove]
    split <;> rename_i h <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h <;> simp <;> try omega
    rfl

end Prism

section Routes

private structure Route where
  obj : ℕ → ℕ
  map {n m : ℕ} : (Fin n ↪ Fin m) → (Fin (obj n) ↪ Fin (obj m))
  refl (n) : map (Function.Embedding.refl (Fin n)) = Function.Embedding.refl _
  trans {n m k} (u : Fin n ↪ Fin m) (v : Fin m ↪ Fin k) :
    map (u.trans v) = (map u).trans (map v)

private def plain : Route := ⟨id, id, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
private def fixed (n : ℕ) : Route where
  obj _ := n
  map _ := Function.Embedding.refl _
  refl _ := rfl
  trans _ _ := rfl

private def plus : Route where
  obj n := n + 1
  map {n m} u := finSumFinEquiv.symm.toEmbedding.trans
    ((u.sumMap (Function.Embedding.refl (Fin 1))).trans finSumFinEquiv.toEmbedding)
  refl n := by
    ext x
    obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective x
    cases x <;> simp
  trans {n m k} u v := by
    ext x
    obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective x
    cases x <;> simp

private structure Link (P Q : Route) where
  app (n) : Fin (P.obj n) ↪ Fin (Q.obj n)
  natural {n m} (u : Fin n ↪ Fin m) : (P.map u).trans (app m) = (app n).trans (Q.map u)

private def old : Link plain plus where
  app n := Function.Embedding.inl.trans finSumFinEquiv.toEmbedding
  natural u := by dsimp [plain, plus]; ext; simp

private def fresh : Link (fixed 1) plus where
  app n := Function.Embedding.inr.trans finSumFinEquiv.toEmbedding
  natural u := by dsimp [fixed, plus]; ext; simp

variable {R : CommRingCat.{0}} (A : ChainAlgebra R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "ord" n => FintypeCat.of (Fin n)
variable {s t : SimplexCategory}

private def routeFlag (P : Route) (F : Flag s) : Flag s where
  size i := P.obj (F.size i)
  arrow h := P.map (F.arrow h)
  refl i := by rw [F.refl, P.refl]
  trans h g := by rw [F.trans, P.trans]

private def stage (P : Route) (s : SimplexCategory) : Ch :=
  ∐ fun F : Flag s ↦ A.level (routeFlag P F).start

private def inc (P : Route) (F : Flag s) :
    A.level (routeFlag P F).start ⟶ stage A P s :=
  Sigma.ι (fun G : Flag s ↦ A.level (routeFlag P G).start) F

private def along (P : Route) (a : s ⟶ t) : stage A P t ⟶ stage A P s :=
  Sigma.desc fun F : Flag t ↦ transport A (routeFlag P F) a ≫ inc A P (F.pull a)

private theorem inc_along (P : Route) (F : Flag t) (a : s ⟶ t) :
    inc A P F ≫ along A P a = transport A (routeFlag P F) a ≫ inc A P (F.pull a) :=
  Sigma.ι_comp_desc _ _

private theorem stage_ext {P : Route} {Y : Ch} {f g : stage A P s ⟶ Y}
    (h : ∀ F : Flag s, inc A P F ≫ f = inc A P F ≫ g) : f = g :=
  Sigma.hom_ext f g h

private def bar (P : Route) : SimplicialObject Ch where
  obj s := stage A P s.unop
  map f := along A P f.unop
  map_id s := by
    apply stage_ext
    intro F
    rw [inc_along, Category.comp_id]
    erw [transport_id, Category.id_comp]
    rfl
  map_comp f g := by
    apply stage_ext
    intro F
    erw [inc_along, ← Category.assoc, inc_along, Category.assoc, inc_along,
      show (f ≫ g).unop = g.unop ≫ f.unop by rfl, transport_comp]
    exact Category.assoc _ _ _


private def push {P Q : Route} (u : Link P Q) (F : Flag s) :
    A.level (routeFlag P F).start ⟶ A.level (routeFlag Q F).start :=
  A.rename (u.app (F.size 0))

private def shift {P Q : Route} (u : Link P Q) : bar A P ⟶ bar A Q where
  app s := Limits.Sigma.map (fun F : Flag s.unop ↦ push A u F)
  naturality s t f := by
    apply stage_ext
    intro F
    dsimp only [bar]
    unfold inc along
    erw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_map,
      ← Category.assoc _ (Limits.Sigma.map _), Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc]
    unfold push transport
    erw [← Category.assoc, ← A.rename_comp, ← Category.assoc, ← A.rename_comp]
    congr 2
    exact u.natural _

private def project (P : Route) : bar A P ⟶ replacement A where
  app s := Sigma.desc fun F : Flag s.unop ↦ ι A (routeFlag P F)
  naturality s t f := by
    apply stage_ext
    intro F
    erw [← Category.assoc, inc_along, Category.assoc]
    unfold inc
    erw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc, ι_restrict]
    rfl

private theorem shift_quasi (s : SimplexCategoryᵒᵖ) : QuasiIso ((shift A fresh).app s) := by
  rw [quasiIso_iff]
  intro i
  apply (TauCeti.quasiIsoAt_sigmaMap_iff (fun F : Flag s.unop ↦ push A fresh F)).mpr
  intro F
  have h : QuasiIso (push A fresh F) := A.positive _ ⟨(0 : Fin 1)⟩
  exact (quasiIso_iff _).mp h i

private def atEnd (P Q : Route) : Bool → Route
  | false => P
  | true => Q

private def linkAt {P Q : Route} (u : Link P Q) (n : ℕ) : ∀ b, Fin (P.obj n) ↪ Fin ((atEnd P Q b).obj n)
  | false => Function.Embedding.refl _
  | true => u.app n

private def across {P Q : Route} (u : Link P Q) {n m} (v : Fin n ↪ Fin m) :
    ∀ {a b : Bool}, a ≤ b → Fin ((atEnd P Q a).obj n) ↪ Fin ((atEnd P Q b).obj m)
  | false, false, _ => P.map v
  | false, true, _ => (P.map v).trans (u.app m)
  | true, false, h => False.elim (by contradiction)
  | true, true, _ => Q.map v

private theorem across_trans {P Q : Route} (u : Link P Q) {n m k} (v : Fin n ↪ Fin m) (w : Fin m ↪ Fin k)
    {a b d : Bool} (h : a ≤ b) (g : b ≤ d) :
    across u (v.trans w) (h.trans g) = (across u v h).trans (across u w g) := by
  cases a <;> cases b <;> cases d <;> first | contradiction | simp only [across, Route.trans]
  all_goals first | rfl | exact congrArg (fun e ↦ (P.map v).trans e) (u.natural w)

private theorem across_start {P Q : Route} (u : Link P Q) {n m} (v : Fin n ↪ Fin m) {a b : Bool} (h : a ≤ b) :
    (P.map v).trans (linkAt u m b) = (linkAt u n a).trans (across u v h) := by
  cases a <;> cases b <;> first | contradiction | rfl | exact u.natural _

private def mixed {P Q : Route} (u : Link P Q) (F : Flag s) (b : Fin (s.len+1) →o Bool) : Flag s where
  size i := (atEnd P Q (b i)).obj (F.size i)
  arrow h := across u (F.arrow h) (b.monotone h)
  refl i := by
    erw [F.refl]
    exact (show ∀ a : Bool, across u (Function.Embedding.refl (Fin (F.size i)))
      (le_refl a) = Function.Embedding.refl _ from fun a ↦ by
        cases a <;> [exact P.refl _; exact Q.refl _]) (b i)
  trans h g := by rw [F.trans]; exact across_trans u _ _ _ _

private def sweep {P Q : Route} (u : Link P Q) (s : SimplexCategory) (b : Fin (s.len+1) →o Bool) :
    stage A P s ⟶ row A s :=
  Sigma.desc fun F : Flag s ↦ A.rename (I := (routeFlag P F).start)
    (J := (mixed u F b).start) (linkAt u _ (b 0)) ≫ ι A (mixed u F b)

private theorem sweep_natural {P Q : Route} (u : Link P Q) (a : s ⟶ t) (b : Fin (t.len+1) →o Bool) :
    sweep A u t b ≫ restrict A a = along A P a ≫ sweep A u s (b.comp a.toOrderHom) := by
  apply stage_ext
  intro F
  rw [← Category.assoc, ← Category.assoc, inc_along]
  erw [Category.assoc (transport A (routeFlag P F) a)]
  unfold inc sweep
  erw [Sigma.ι_comp_desc, Category.assoc, ι_restrict, Sigma.ι_comp_desc]
  unfold transport
  erw [← Category.assoc, ← A.rename_comp, ← Category.assoc _ _ (ι A (mixed u (F.pull a) _)), ← A.rename_comp]
  congr 2
  exact (across_start u (F.arrow (Fin.zero_le (a.toOrderHom 0))) (b.monotone (Fin.zero_le (a.toOrderHom 0)))).symm

private def slide {P Q : Route} (u : Link P Q) :
    SimplicialObject.Homotopy (project A P) (shift A u ≫ project A Q) :=
  prism _ _ (sweep A u) (sweep_natural A u) (fun s ↦ by
    apply stage_ext
    intro F
    unfold inc sweep
    erw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, A.rename_id, Category.id_comp]
    rfl) (fun s ↦ by
    apply stage_ext
    intro F
    unfold inc sweep
    erw [NatTrans.comp_app, Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_map,
      Category.assoc, Sigma.ι_comp_desc]
    rfl)

/-- The constant flag at an ordinal. -/
@[expose] def constantFlag (n : ℕ) (s : SimplexCategory) : Flag s where
  size _ := n
  arrow _ := Function.Embedding.refl _
  refl _ := rfl
  trans _ _ := rfl

local notation "T" => simplicialTotal R
local notation "pt" => FintypeCat.of (Fin 1)
local notation "Z" => Functor.obj (Functor.const SimplexCategoryᵒᵖ)
  (InjectionDiagram.level (ExternalProduct.toInjectionDiagram (ChainAlgebra.toExternalProduct A)) pt)

private def point : Z ⟶ replacement A where
  app s := ι A (constantFlag 1 s.unop)
  naturality s t f := by
    erw [Functor.const_obj_map, Category.id_comp, ι_restrict]
    unfold transport
    erw [A.rename_id, Category.id_comp]
    rfl

private def fold : bar A (fixed 1) ⟶ Z where
  app s := Sigma.desc (fun _ : Flag s.unop ↦ 𝟙 (A.level pt))
  naturality s t f := by
    apply stage_ext
    intro F
    erw [← Category.assoc, inc_along, Category.assoc]
    unfold inc transport
    erw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc, A.rename_id]
    rfl

private theorem project_fixed : project A (fixed 1) = fold A ≫ point A := by
  apply NatTrans.ext; funext s
  apply stage_ext
  intro F
  unfold inc
  erw [NatTrans.comp_app, Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc, Category.id_comp]
  rfl

private theorem project_plain : project A plain = 𝟙 (replacement A) := by
  ext1 s
  apply stage_ext
  intro F
  unfold inc
  erw [Sigma.ι_comp_desc, Category.comp_id]
  rfl

/-- The natural map from the singleton level to the normalized homotopy colimit. -/
def singletonToRealization : A.level pt ⟶ (realization R).obj A :=
  ι A (constantFlag 1 ⦋0⦌) ≫ vertices (replacement A)

theorem singletonToRealization_natural {B : ChainAlgebra R} (f : A ⟶ B) :
    singletonToRealization A ≫ (realization R).map f = f.app pt ≫ singletonToRealization B := by
  unfold singletonToRealization
  erw [Category.assoc, vertices_natural, ← Category.assoc, ι_rowMap, Category.assoc]

private theorem comp_congr {K L M : Ch} (a b : K ⟶ L) (g : L ⟶ M) (p : ℤ)
    (h : homologyMap a p = homologyMap b p) :
    homologyMap (a ≫ g) p = homologyMap (b ≫ g) p := by
  rw [homologyMap_comp, homologyMap_comp, h]

private theorem sample (p : ℤ) :
    homologyMap (singletonToRealization A) p ≫ homologyMap ((T).map (shift A old)) p =
      homologyMap (inc A (fixed 1) (constantFlag 1 ⦋0⦌) ≫ vertices (bar A (fixed 1))) p ≫
        homologyMap ((T).map (shift A fresh)) p := by
  change homologyMap (inc A plain (constantFlag 1 ⦋0⦌) ≫ vertices (bar A plain)) p ≫ _ = _
  erw [← homologyMap_comp, ← homologyMap_comp, Category.assoc, vertices_natural,
    Category.assoc, vertices_natural]
  unfold inc
  erw [← Category.assoc, Sigma.ι_map, ← Category.assoc _ ((shift A fresh).app _),
    Sigma.ι_map, Category.assoc, Category.assoc (push A fresh _)]
  exact comp_congr _ _ _ p (External.rename_independent A pt (ord 2) p (old.app 1) (fresh.app 1))

private theorem sample_fold :
    (inc A (fixed 1) (constantFlag 1 ⦋0⦌) ≫ vertices (bar A (fixed 1))) ≫ (T).map (fold A) =
      vertices Z := by
  erw [Category.assoc, vertices_natural]
  unfold inc
  erw [← Category.assoc, Sigma.ι_comp_desc, Category.id_comp]

private theorem retract_iso {C : Type*} [Category* C] {U V W D E : C}
    (x : U ⟶ V) (v : U ⟶ E) [IsIso v] (a : E ⟶ V) (b : V ⟶ W)
    (d : D ⟶ W) [IsIso d] (e : W ⟶ V) (r : D ⟶ E) (i : U ⟶ D)
    (hx : v ≫ a = x) (hir : i ≫ r = v) (hi : x ≫ b = i ≫ d)
    (hb : b ≫ e = 𝟙 V) (hr : r ≫ a = d ≫ e) : IsIso x := by
  refine ⟨b ≫ inv d ≫ r ≫ inv v, ?_, ?_⟩
  · rw [← Category.assoc, hi, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
      hir, IsIso.hom_inv_id]
  · rw [← hx, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      hr, IsIso.inv_hom_id_assoc, hb]

/-- Positive fibrancy is built into the injection diagram. -/
theorem singletonToRealization_quasiIso : QuasiIso (singletonToRealization A) := by
  rw [quasiIso_iff]
  intro p
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := vertices_constant (A.level pt)
  have := simplicialTotal_quasiIso _ (shift_quasi A)
  refine retract_iso _ (homologyMap (vertices Z) p) (homologyMap ((T).map (point A)) p)
    (homologyMap ((T).map (shift A old)) p) (homologyMap ((T).map (shift A fresh)) p)
    (homologyMap ((T).map (project A plus)) p) (homologyMap ((T).map (fold A)) p)
    _ ?_ ?_ (sample A p) ?_ ?_
  · erw [← homologyMap_comp, vertices_natural]
    rfl
  · erw [← homologyMap_comp, sample_fold]
    rfl
  · have h := simplicialTotal_homotopy (slide A old) p
    erw [project_plain, (T).map_id, homologyMap_id, Functor.map_comp, homologyMap_comp] at h
    exact h.symm
  · have h := simplicialTotal_homotopy (slide A fresh) p
    rw [project_fixed, Functor.map_comp, Functor.map_comp, homologyMap_comp, homologyMap_comp] at h
    exact h

private def fixedLink {m n : ℕ} (v : Fin m ↪ Fin n) : Link (fixed m) (fixed n) :=
  ⟨fun _ ↦ v, fun _ ↦ rfl⟩

/-- In realization, renaming a coefficient along any injection does not
change the image of the class at its vertex. -/
theorem vertex_rename {m n : ℕ} (v : Fin m ↪ Fin n) (p : ℤ) :
    homologyMap (ι A (constantFlag m ⦋0⦌) ≫ vertices (replacement A)) p =
      homologyMap (A.rename (I := ord m) (J := ord n) v ≫
        ι A (constantFlag n ⦋0⦌) ≫ vertices (replacement A)) p := by
  let F := constantFlag 1 ⦋0⦌
  have h := congrArg (homologyMap (inc A (fixed m) F ≫ vertices (bar A (fixed m))) p ≫ ·)
    (simplicialTotal_homotopy (slide A (fixedLink v)) p)
  erw [← homologyMap_comp, ← homologyMap_comp, Category.assoc, vertices_natural,
    Category.assoc _ (vertices (bar A (fixed m))), vertices_natural, NatTrans.comp_app] at h
  unfold inc at h
  erw [← Category.assoc, Sigma.ι_comp_desc,
    ← Category.assoc _ ((shift A (fixedLink v)).app _ ≫ _), ← Category.assoc,
    Sigma.ι_map, Category.assoc (push A _ _), Sigma.ι_comp_desc, Category.assoc] at h
  exact h

section Product
open BarrattEccles External
local notation "two" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "F" => constantFlag 1 ⦋0⦌

private theorem numbered (w : Fin 1 → Equiv.Perm (Fin 2)) :
    join F F w = constantFlag 2 ⦋0⦌ := by
  suffices h : @Flag.arrow _ (join F F w) = @Flag.arrow _ (constantFlag 2 ⦋0⦌) by
    unfold join constantFlag at *
    congr
  funext i j h
  have : i = j := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact (join F F w).refl i

private theorem congr_inclusion {p q : ℤ} (e : p = q)
    {a : (A.level pt).homology p} {b : (A.level pt).homology q}
    {x : (A.level two).X p} {y : (A.level two).X q}
    (h : Represents (X := A.level two) ((inclusionIso A p).hom a) x)
    (ha : HEq a b) (hx : HEq x y) :
    Represents (X := A.level two) ((inclusionIso A q).hom b) y := by
  subst q
  rwa [← eq_of_heq ha, ← eq_of_heq hx]

/-- The right unit characterizes the map used to internalize the external product. -/
theorem singletonInclusion (p : ℤ) :
    (inclusionIso A p).hom = homologyMap
      (A.rename (I := pt) (J := two) Function.Embedding.inl) p := by
  ext a
  obtain ⟨x,hx⟩ := exists_rep a
  let u : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
  let v : pt ↪ two := Function.Embedding.inl
  let w := Function.Embedding.refl (Fin 1)
  let j := (Equiv.sumEmpty pt (Fin 0)).toEmbedding
  have hj : j.trans v = w.sumMap u := by
    ext1 z
    cases z with
    | inl z => rfl
    | inr z => exact Fin.elim0 z
  have hu := (emptyClass_rep A).map (A.rename (I := ord 0) (J := pt) u)
  have hm := mul_rep A pt pt p 0 hx hu
  rw [← singletonProduct_spec] at hm
  refine Represents.unique (congr_inclusion A (add_zero p) hm
    (singletonProduct_right A p a) ?_) (hx.map _)
  have hn := A.laws.natural (I := pt) (J := ord 0) (K := pt) (L := pt) w u p 0 x A.unit
  unfold w at hn
  rw [A.rename_id, id_f, ModuleCat.id_apply, ← hj, A.rename_comp (J := pt),
    comp_f, ModuleCat.comp_apply] at hn
  rw [← hn]
  exact (show ∀ (i : ℤ) (y : (A.level pt).X i), i = p → HEq y x →
    HEq ((A.rename (I := pt) (J := two) v).f i y)
      ((A.rename (I := pt) (J := two) v).f p x) from fun i y e h ↦ by
        subst i; rw [eq_of_heq h]) _ _ (add_zero p) (A.laws.right_unit pt p x)

private theorem throughTwo (w : Fin 1 → Equiv.Perm (Fin 2)) (n : ℤ) :
    homologyMap (singletonToRealization A) n =
      (inclusionIso A n).hom ≫
        homologyMap (sortMap F F w A ≫ ι A (join F F w) ≫ vertices (replacement A)) n := by
  let v : Fin 1 ↪ Fin 2 := Function.Embedding.inl.trans (number F F w 0).toEmbedding
  have h := vertex_rename A v n
  have he : A.rename (I := pt) (J := ord 2) v =
      A.rename (I := pt) (J := two) Function.Embedding.inl ≫ sortMap F F w A :=
    A.rename_comp (I := pt) (J := two) (K := ord 2) _ _
  have hedge : ι A (constantFlag 2 ⦋0⦌) = ι A (join F F w) := by
    apply eq_of_heq
    exact (show ∀ G H : Flag ⦋0⦌, G = H → HEq (ι A G) (ι A H) from
      fun G H e ↦ by subst H; rfl) _ _ (numbered w).symm
  refine h.trans ?_
  erw [he, hedge, Category.assoc]
  rw [singletonInclusion]
  exact homologyMap_comp (A.rename (I := pt) (J := two) Function.Embedding.inl)
    (sortMap F F w A ≫ ι A (join F F w) ≫ vertices (replacement A)) n

/-- On cycles the actual binary entry on vertex summands represents the
singleton product. Either permutation at the vertex gives the same class. -/
theorem singletonToRealization_entry (a : («EΣ» 2).obj (.op ⦋0⦌)) (p q : ℤ)
    {b : (A.level pt).homology p} {d : (A.level pt).homology q} {x y}
    (hx : Represents (X := A.level pt) b x) (hy : Represents (X := A.level pt) d y) :
    Represents (X := (realization R).obj A)
      (homologyMap (singletonToRealization A) (p+q) (singletonProduct A p q b d))
      ((vertices (replacement A)).f (p+q) (entry F F A a p q x y)) := by
  let w := word _ _ a
  erw [throughTwo A w, ModuleCat.comp_apply, singletonProduct_spec]
  exact (mul_rep A pt pt p q hx hy).map (sortMap F F w A ≫ ι A (join F F w) ≫ vertices (replacement A))

end Product

/-- Degreewise coordinate of the singleton inclusion in the Moore total. -/
theorem singletonToRealization_f (p : ℤ) :
    (singletonToRealization A).f p =
      (ι A (constantFlag 1 ⦋0⦌)).f p ≫
        (Subobject.underlyingIso (𝟙 ((replacement A) _⦋0⦌))).inv.f p ≫
          summand (replacement A) 0 p p (by simp) := by
  exact (comp_f (ι A (constantFlag 1 ⦋0⦌)) (vertices (replacement A)) p).trans
    (congrArg ((ι A (constantFlag 1 ⦋0⦌)).f p ≫ ·) (vertices_f (replacement A) p))

end Routes
end Masullo.Complete.EInfinity
