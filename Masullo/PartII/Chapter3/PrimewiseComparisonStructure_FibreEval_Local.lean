module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Strings
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Staircase
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Acyclic

/-!
# Locally contractible comma categories and injective coefficients

Let `F : L ⥤ T` be a functor whose comma category over a suitable cover of every object is
contractible through natural transformations. For an injective diagram on `T` which is separated
for these covers, restriction along `F` preserves the acyclicity of string cochains and
identifies the cocycles in degree zero.

The proof represents string cochains of the restricted diagram by free diagrams. A cocycle kills
the kernel of the boundary, because this can be checked on the covers. Injectivity then gives
the extension.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory Limits Masullo.Roos

universe u

variable {B : Type u} [CommRing B] {T L : Type u} [Category.{u} T] [Category.{u} L]
  (F : L ⥤ T)

section Chains

/-- Free diagram on the strings in `L` together with an arrow from the image of the last vertex. -/
private def chains (B : Type u) [CommRing B] (n : ℕ) : T ⥤ ModuleCat.{u} B where
  obj t := ModuleCat.of B ((Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) →₀ B)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain B B fun s => ⟨s.1, s.2 ≫ g⟩)
  map_id t := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun s b => ?_)
    refine (Finsupp.mapDomain_single).trans ?_
    exact congrArg (Finsupp.single · b) (Sigma.ext rfl (heq_of_eq (Category.comp_id s.2)))
  map_comp g h := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun s b => ?_)
    refine (Finsupp.mapDomain_single).trans (Eq.trans ?_
      ((congrArg (Finsupp.mapDomain _) Finsupp.mapDomain_single).trans
        Finsupp.mapDomain_single).symm)
    exact congrArg (Finsupp.single · b) (Sigma.ext rfl (heq_of_eq (Category.assoc s.2 g h).symm))

variable {F}

private def sg {n : ℕ} {t : T} (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t)
    (b : B) : (chains F B n).obj t := Finsupp.single s b

private theorem chains_lin {n : ℕ} {t : T} {M : Type u} [AddCommGroup M] [Module B M]
    {f g : (chains F B n).obj t →ₗ[B] M} (h : ∀ s b, f (sg s b) = g (sg s b)) : f = g :=
  Finsupp.lhom_ext h

private theorem chains_map_single {n : ℕ} {t t' : T} (g : t ⟶ t')
    (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) (b : B) :
    ((chains F B n).map g).hom (sg s b) = sg ⟨s.1, s.2 ≫ g⟩ b :=
  Finsupp.mapDomain_single

/-- A linear map out of the free module, given on the basis. -/
private def spread' {M : Type u} [AddCommGroup M] [Module B M] {n : ℕ} {t : T}
    (w : (Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) → M) :
    (chains F B n).obj t →ₗ[B] M :=
  Finsupp.lsum ℕ fun s => LinearMap.toSpanSingleton B _ (w s)

private theorem spread'_single {M : Type u} [AddCommGroup M] [Module B M] {n : ℕ} {t : T}
    (w : (Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) → M) (s) (b : B) :
    spread' w (sg s b) = b • w s :=
  Finsupp.sum_single_index (by simp)

/-- The natural map out of the free diagram given by a string cochain. -/
private def hat {D : T ⥤ ModuleCat.{u} B} {n : ℕ} (y : Cochains (F ⋙ D) n) :
    chains F B n ⟶ D where
  app t := ModuleCat.ofHom (spread' fun s => (D.map s.2).hom (y s.1))
  naturality t t' g := by
    refine ModuleCat.hom_ext (chains_lin fun s b => ?_)
    refine (congrArg (spread' _) (chains_map_single g s b)).trans ?_
    refine (spread'_single _ _ _).trans (Eq.trans ?_
      (congrArg (D.map g).hom (spread'_single _ _ _)).symm)
    change b • (D.map (s.2 ≫ g)).hom (y s.1) = (D.map g).hom (b • (D.map s.2).hom (y s.1))
    rw [D.map_comp, map_smul]
    rfl

private theorem hat_single {D : T ⥤ ModuleCat.{u} B} {n : ℕ} (y : Cochains (F ⋙ D) n) {t : T}
    (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) (b : B) :
    ((hat y).app t).hom (sg s b) = b • (D.map s.2).hom (y s.1) :=
  spread'_single _ _ _

private def univ (n : ℕ) : Cochains (F ⋙ chains F B n) n :=
  fun σ => sg ⟨σ, 𝟙 _⟩ 1

private theorem hat_univ {D : T ⥤ ModuleCat.{u} B} {n : ℕ} (y : Cochains (F ⋙ D) n) :
    natₗ (Functor.whiskerLeft F (hat y)) n (univ n) = y := by
  funext σ
  refine (hat_single y _ 1).trans ?_
  rw [one_smul, D.map_id]
  rfl

private theorem sg_eq {n : ℕ} {t : T} (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t)
    (b : B) : sg s b = b • ((chains F B n).map s.2).hom (univ n s.1) := by
  refine Eq.symm ((congrArg (b • ·) (chains_map_single s.2 _ 1)).trans ?_)
  refine (Finsupp.smul_single b _ (1 : B)).trans ?_
  exact congrArg₂ (fun h c => (sg (⟨s.1, h⟩ : Σ σ : Fin (n+1) ⥤ L,
    F.obj (σ.obj (Fin.last n)) ⟶ t) c : (chains F B n).obj t)) (Category.id_comp s.2) (mul_one b)

private theorem chains_ext {D : T ⥤ ModuleCat.{u} B} {n : ℕ} {f g : chains F B n ⟶ D}
    (h : natₗ (Functor.whiskerLeft F f) n (univ n) = natₗ (Functor.whiskerLeft F g) n (univ n)) :
    f = g := by
  refine NatTrans.ext (funext fun t => ModuleCat.hom_ext (chains_lin fun s b => ?_))
  have key (f : chains F B n ⟶ D) : (f.app t).hom (sg s b) =
      b • (D.map s.2).hom (natₗ (Functor.whiskerLeft F f) n (univ n) s.1) := by
    refine (congrArg (f.app t).hom (sg_eq s b)).trans ((map_smul _ _ _).trans ?_)
    exact congrArg (b • ·) (ConcreteCategory.congr_hom (f.naturality s.2) _)
  exact (key f).trans ((congrArg (fun z => b • (D.map s.2).hom
    ((z : Cochains (F ⋙ D) n) s.1)) h).trans (key g).symm)

private theorem hat_nat {D E : T ⥤ ModuleCat.{u} B} {n : ℕ} (y : Cochains (F ⋙ D) n)
    (g : D ⟶ E) : hat (natₗ (Functor.whiskerLeft F g) n y) = hat y ≫ g := by
  refine chains_ext ?_
  rw [hat_univ, Functor.whiskerLeft_comp, ← natₗ_comp_apply, hat_univ]

private def bd (n : ℕ) : chains F B (n+1) ⟶ chains F B n := hat (dₗ _ n (univ n))

private theorem bd_hat {D : T ⥤ ModuleCat.{u} B} {n : ℕ} (y : Cochains (F ⋙ D) n) :
    bd n ≫ hat y = hat (dₗ (F ⋙ D) n y) := by
  rw [bd, ← hat_nat, ← d_natₗ, hat_univ]

end Chains

section Slices

variable {F} {D : T ⥤ ModuleCat.{u} B} {t : T}

/-- String cochains with constant coefficients on a comma category. -/
private def slice {n : ℕ} (y : Cochains (F ⋙ D) n) :
    Cochains ((Functor.const (CostructuredArrow F t)).obj (D.obj t)) n :=
  pull (G := F ⋙ D) (G' := (Functor.const _).obj (D.obj t)) (CostructuredArrow.proj F t)
    { app := fun s => D.map s.hom
      naturality := fun s s' g => by
        refine ((D.map_comp _ _).symm.trans (congrArg D.map (CostructuredArrow.w g))).trans ?_
        exact (Category.comp_id _).symm } n y

private def lift {n : ℕ} (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) :
    Fin (n+1) ⥤ CostructuredArrow F t where
  obj i := CostructuredArrow.mk (F.map (s.1.map (homOfLE (Fin.le_last i))) ≫ s.2)
  map {i j} g := CostructuredArrow.homMk (s.1.map g) (by
    change F.map (s.1.map g) ≫ F.map _ ≫ s.2 = F.map _ ≫ s.2
    rw [← Category.assoc, ← F.map_comp, ← s.1.map_comp]
    rfl)
  map_id i := by
    apply CostructuredArrow.hom_ext
    exact s.1.map_id i
  map_comp g h := by
    apply CostructuredArrow.hom_ext
    exact s.1.map_comp g h

private theorem slice_lift {n : ℕ} (y : Cochains (F ⋙ D) n)
    (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) :
    slice y (lift s) = (D.map s.2).hom (y s.1) := by
  change (D.map (F.map (s.1.map (𝟙 _)) ≫ s.2)).hom (y s.1) = _
  rw [s.1.map_id, F.map_id, Category.id_comp]

/-- Extend a constant cochain on the comma category linearly to the free module. -/
private def spread {M : ModuleCat.{u} B} {n : ℕ}
    (w : Cochains ((Functor.const (CostructuredArrow F t)).obj M) n) :
    (chains F B n).obj t →ₗ[B] M :=
  spread' fun s => w (lift s)

private theorem spread_single {M : ModuleCat.{u} B} {n : ℕ}
    (w : Cochains ((Functor.const (CostructuredArrow F t)).obj M) n)
    (s : Σ σ : Fin (n+1) ⥤ L, F.obj (σ.obj (Fin.last n)) ⟶ t) (b : B) :
    spread w (sg s b) = b • w (lift s) :=
  spread'_single _ _ _

private theorem arrow_heq {a a' b b' : CostructuredArrow F t} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) (f' : a' ⟶ b') (h : HEq f.left f'.left) : HEq f f' := by
  subst ha hb
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

private theorem lift_face {n : ℕ} (s : Σ σ : Fin (n+2) ⥤ L, F.obj (σ.obj (Fin.last (n+1))) ⟶ t)
    (θ : Fin (n+1) →o Fin (n+2)) :
    θ.monotone.functor ⋙ lift s = lift ⟨θ.monotone.functor ⋙ s.1,
      F.map (s.1.map (homOfLE (Fin.le_last (θ (Fin.last n))))) ≫ s.2⟩ := by
  have ho (i : Fin (n+1)) : (θ.monotone.functor ⋙ lift s).obj i =
      (lift ⟨θ.monotone.functor ⋙ s.1,
        F.map (s.1.map (homOfLE (Fin.le_last (θ (Fin.last n))))) ≫ s.2⟩).obj i := by
    refine congrArg CostructuredArrow.mk ?_
    change F.map _ ≫ s.2 = F.map (s.1.map _) ≫ F.map (s.1.map _) ≫ s.2
    rw [← Category.assoc, ← F.map_comp, ← s.1.map_comp]
    rfl
  exact CategoryTheory.Functor.hext ho fun i j g => arrow_heq (ho i) (ho j) _ _ HEq.rfl

private theorem spread_bd {M : ModuleCat.{u} B} {n : ℕ}
    (w : Cochains ((Functor.const (CostructuredArrow F t)).obj M) n) :
    spread (dₗ _ n w) = (spread w).comp ((bd n).app t).hom := by
  refine chains_lin fun s b => ?_
  rw [spread_single, LinearMap.comp_apply, bd, hat_single, map_smul]
  refine congrArg (b • ·) ?_
  rw [dₗ_apply, dₗ_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let θ := (SimplexCategory.δ (n := n) j).toOrderHom
  let g := F.map (s.1.map (homOfLE (Fin.le_last (θ (Fin.last n)))))
  have e : ((chains F B n).map s.2).hom (((chains F B n).map g).hom
      (univ n (θ.monotone.functor ⋙ s.1))) =
      sg ⟨θ.monotone.functor ⋙ s.1, g ≫ s.2⟩ 1 := by
    refine (congrArg ((chains F B n).map s.2).hom (chains_map_single g _ 1)).trans ?_
    refine (chains_map_single s.2 _ 1).trans ?_
    exact congrArg (fun h => sg (⟨_, h ≫ s.2⟩ : Σ σ : Fin (n+1) ⥤ L,
      F.obj (σ.obj (Fin.last n)) ⟶ t) (1 : B)) (Category.id_comp g)
  refine Eq.trans ?_ (congrArg (spread w) (map_zsmul ((chains F B n).map s.2).hom _ _)).symm
  refine Eq.trans ?_ (map_zsmul (spread w) _ _).symm
  refine congrArg ((-1 : ℤ) ^ j.val • ·) ?_
  refine Eq.trans ?_ (congrArg (spread w) e).symm
  rw [spread_single, one_smul]
  exact congrArg (show (Fin (n+1) ⥤ CostructuredArrow F t) → M from w) (lift_face s θ)

private theorem spread_slice {n : ℕ} (y : Cochains (F ⋙ D) n) :
    spread (slice (t := t) y) = ((hat y).app t).hom := by
  refine chains_lin fun s b => ?_
  rw [spread_single, hat_single, slice_lift]

private theorem slice_d {n : ℕ} (y : Cochains (F ⋙ D) n) :
    slice (t := t) (dₗ _ n y) = dₗ _ n (slice y) := (d_pull _ _ n y).symm

end Slices

section Injective

variable {F} {I : T ⥤ ModuleCat.{u} B}

/-- Covers on which the diagram is separated and the comma category contracts. -/
@[expose] def LocallyContracts (F : L ⥤ T) (I : T ⥤ ModuleCat.{u} B) : Prop :=
  ∀ t : T, ∃ (t' : T) (g : t ⟶ t'), Function.Injective (I.map g).hom ∧
    Contracts (CostructuredArrow F t')

private theorem kills (h : LocallyContracts F I) {n : ℕ}
    (y : Cochains (F ⋙ I) (n+1)) (hy : dₗ (F ⋙ I) (n+1) y = 0) (t : T)
    (z : (chains F B (n+1)).obj t) (hz : ((bd n).app t).hom z = 0) :
    ((hat y).app t).hom z = 0 := by
  obtain ⟨t', g, hg, hc⟩ := h t
  apply hg
  let z' := ((chains F B (n+1)).map g).hom z
  have hz' : ((bd n).app t').hom z' = 0 := by
    refine (ConcreteCategory.congr_hom ((bd n).naturality g) z).trans ?_
    exact (congrArg ((chains F B n).map g).hom hz).trans (map_zero _)
  obtain ⟨w, hw⟩ := hc.exact (I.obj t') n (slice y) (by rw [← slice_d, hy]; exact map_zero _)
  have e : ((hat y).app t').hom z' = 0 := by
    rw [← spread_slice, ← hw, spread_bd, LinearMap.comp_apply, hz', map_zero]
  exact (ConcreteCategory.congr_hom ((hat y).naturality g) z).symm.trans (e.trans (map_zero _).symm)

/-- Extend a map into an injective diagram if it vanishes on the pointwise kernels. -/
theorem extend_of_kernel {M N I : T ⥤ ModuleCat.{u} B} [Injective I] (f : M ⟶ N) (g : M ⟶ I)
    (h : ∀ t (z : M.obj t), (f.app t).hom z = 0 → (g.app t).hom z = 0) :
    ∃ r : N ⟶ I, f ≫ r = g := by
  have hk : kernel.ι f ≫ g = 0 := by
    refine NatTrans.ext (funext fun t => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
    exact h t _ (ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition f) t) z)
  have hs : (ShortComplex.mk _ _ (kernel.condition f)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)
  exact ⟨hs.descToInjective g hk, hs.comp_descToInjective g hk⟩

/-- An injective diagram which is separated on covers with contractible comma categories
restricts to an acyclic diagram. -/
theorem LocallyContracts.roAcyclic [Injective I] (h : LocallyContracts F I) :
    RoAcyclic (F ⋙ I) := by
  intro n y hy
  obtain ⟨r, hr⟩ := extend_of_kernel (bd n) (hat y) (kills h y hy)
  refine ⟨natₗ (Functor.whiskerLeft F r) n (univ n), ?_⟩
  have e : hat (natₗ (Functor.whiskerLeft F r) n (univ n)) = r := chains_ext (hat_univ _)
  have := bd_hat (natₗ (Functor.whiskerLeft F r) n (univ n))
  rw [e, hr] at this
  have h2 := congrArg (fun f => natₗ (Functor.whiskerLeft F f) (n+1) (univ (n+1))) this
  rw [hat_univ, hat_univ] at h2
  exact h2.symm

private def augment : chains F B 0 ⟶ (Functor.const T).obj (ModuleCat.of B B) :=
  hat (D := (Functor.const T).obj (ModuleCat.of B B)) (fun _ => (1 : B))

/-- Cocycles in degree zero extend uniquely from the restricted diagram. -/
theorem LocallyContracts.extend_zero [Injective I] (h : LocallyContracts F I)
    (y : Cochains (F ⋙ I) 0) (hy : dₗ (F ⋙ I) 0 y = 0) :
    ∃ x : Cochains I 0, dₗ I 0 x = 0 ∧ pull F (𝟙 (F ⋙ I)) 0 x = y := by
  have hk (t : T) (z : (chains F B 0).obj t) (hz : ((augment (F := F) (B := B)).app t).hom z = 0) :
      ((hat y).app t).hom z = 0 := by
    obtain ⟨t', g, hg, hc⟩ := h t
    apply hg
    let z' := ((chains F B 0).map g).hom z
    have hz' : ((augment (F := F) (B := B)).app t').hom z' = 0 :=
      (ConcreteCategory.congr_hom ((augment (F := F) (B := B)).naturality g) z).trans hz
    obtain ⟨m, hm⟩ := hc.constant (I.obj t') (slice y) (by rw [← slice_d, hy]; exact map_zero _)
    have e : ((hat y).app t').hom =
        (LinearMap.toSpanSingleton B _ m).comp ((augment (F := F) (B := B)).app t').hom := by
      rw [← spread_slice]
      refine chains_lin fun s b => ?_
      rw [spread_single, hm, LinearMap.comp_apply, augment, hat_single]
      exact congrArg (· • m) (mul_one b).symm
    have e' : ((hat y).app t').hom z' = 0 := by
      rw [e, LinearMap.comp_apply, hz', map_zero]
    exact (ConcreteCategory.congr_hom ((hat y).naturality g) z).symm.trans
      (e'.trans (map_zero _).symm)
  obtain ⟨r, hr⟩ := extend_of_kernel (augment (F := F) (B := B)) (hat y) hk
  have hn {t t' : T} (g : t ⟶ t') : (I.map g).hom ((r.app t).hom (1 : B)) = (r.app t').hom (1 : B) :=
    (ConcreteCategory.congr_hom (r.naturality g) (1 : B)).symm
  refine ⟨fun σ => (r.app _).hom (1 : B), ?_, ?_⟩
  · funext σ
    rw [dₗ_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    refine (congrArg₂ (· + -·) (hn _) (hn _)).trans (add_neg_cancel _)
  · funext σ
    have h1 := congrFun ((congrArg (fun f => natₗ (Functor.whiskerLeft F f) 0 (univ 0)) hr).trans
      (hat_univ y)) σ
    refine Eq.trans ?_ h1
    refine congrArg (r.app _).hom ?_
    refine Eq.symm ((hat_single _ _ _).trans ?_)
    exact one_mul (1 : B)

/-- A cocycle in degree zero vanishes if its restriction does. -/
theorem LocallyContracts.zero_ext (h : LocallyContracts F I)
    (x : Cochains I 0) (hx : dₗ I 0 x = 0) (h0 : pull F (𝟙 (F ⋙ I)) 0 x = 0) : x = 0 := by
  have hs (σ σ' : Fin 1 ⥤ T) (e : σ.obj 0 = σ'.obj 0) : σ = σ' := by
    refine CategoryTheory.Functor.hext (fun i => by rw [Subsingleton.elim i 0]; exact e) ?_
    intro i j g
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain rfl := Subsingleton.elim g (𝟙 _)
    rw [σ.map_id, σ'.map_id, e]
  have hv {t : T} (σ σ' : Fin 1 ⥤ T) (e : σ = σ') (a : σ.obj 0 ⟶ t) (a' : σ'.obj 0 ⟶ t)
      (ha : HEq a a') : (I.map a).hom (x σ) = (I.map a').hom (x σ') := by
    subst e
    obtain rfl := eq_of_heq ha
    rfl
  have hn (σ σ' : Fin 1 ⥤ T) (g : σ.obj 0 ⟶ σ'.obj 0) : (I.map g).hom (x σ) = x σ' := by
    let τ : Fin 2 ⥤ T := ComposableArrows.mk₁ g
    have hd := congrFun hx τ
    rw [dₗ_apply, Fin.sum_univ_two] at hd
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at hd
    let a₁ : τ.obj 0 ⟶ τ.obj 1 := τ.map (homOfLE (Fin.le_last 0))
    let a₀ : τ.obj 1 ⟶ τ.obj 1 := τ.map (homOfLE (Fin.le_last 1))
    have h1 := hv ((SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙ τ) σ
      (hs _ _ rfl) a₁ g (heq_of_eq rfl)
    have h0 := hv ((SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙ τ) σ'
      (hs _ _ rfl) a₀ (𝟙 _) (heq_of_eq (τ.map_id 1))
    refine h1.symm.trans ((add_neg_eq_zero.mp hd).symm.trans (h0.trans ?_))
    exact congrArg (fun f : I.obj (σ'.obj 0) ⟶ I.obj (σ'.obj 0) => f.hom (x σ')) (I.map_id _)
  funext σ
  obtain ⟨t', g, hg, hc⟩ := h (σ.obj 0)
  obtain ⟨s⟩ := hc.nonempty
  let l : Fin 1 ⥤ L := (Functor.const _).obj s.left
  have h1 : x (l ⋙ F) = 0 := congrFun h0 l
  apply hg
  have h2 := hn σ ((Functor.const _).obj t') g
  have h3 := hn (l ⋙ F) ((Functor.const _).obj t') s.hom
  refine h2.trans (h3.symm.trans ?_)
  rw [h1]
  exact (map_zero _).trans (map_zero _).symm

end Injective

end Masullo.ADIV.FibreEval
