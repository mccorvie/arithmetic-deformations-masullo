module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_First
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Alternating
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Koszul
public import Mathlib.Algebra.Homology.Functor
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Relative PD Poincaré lemma with crystal coefficients

Use the Koszul differential of II.3.3.3.2 on the first vertex, acting on
the module by extension of scalars from the other vertices. All the
constructions commute with maps of coefficients and of étale charts.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct
universe u
section SlotKoszul
open scoped TensorProduct
open exteriorPower

variable {B : Type u} [CommRing B] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] {ι κ : Type u} [Fintype ι] [Fintype κ]

local notation "Ω" i:arg p:arg => (⋀[B]^(p) (i →₀ B))

private def slotD (D : ι → M →ₗ[B] M) (p : ℕ) :
    M ⊗[B] Ω ι p →ₗ[B] M ⊗[B] Ω ι (p+1) :=
  ∑ i, TensorProduct.map (D i) (wedgeLeft (Finsupp.single i (1 : B)) p)

private theorem slotD_apply (D : ι → M →ₗ[B] M) (p : ℕ) (x : M) (w : Ω ι p) :
    slotD D p (x ⊗ₜ w) =
      ∑ i, D i x ⊗ₜ[B] wedgeLeft (Finsupp.single i (1 : B)) p w := by
  simp only [slotD, LinearMap.sum_apply, TensorProduct.map_tmul]

private theorem slotD_sq (D : ι → M →ₗ[B] M)
    (h : ∀ i j x, D i (D j x) = D j (D i x)) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD D (p+1) (slotD D p z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  | tmul x w =>
    simp only [slotD_apply, map_sum]
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      dsimp only [Prod.swap]
      rw [h i j, ← TensorProduct.tmul_add]
      suffices hz : wedgeLeft (Finsupp.single j 1) (p+1) (wedgeLeft (Finsupp.single i 1) p w) +
          wedgeLeft (Finsupp.single i 1) (p+1) (wedgeLeft (Finsupp.single j 1) p w) = 0 by
        rw [hz, TensorProduct.tmul_zero]
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero, coe_wedgeLeft, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    · rintro ⟨i,j⟩ hn e
      obtain rfl : j = i := congrArg Prod.fst e
      apply hn
      rw [← LinearMap.comp_apply _ _ w, wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply,
        TensorProduct.tmul_zero]
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap

private theorem wedge_rename (b : ι → κ) (i : ι) (p : ℕ) (w : Ω ι p) :
    exteriorPower.map (p+1) (Finsupp.lmapDomain B B b) (wedgeLeft (Finsupp.single i 1) p w) =
      wedgeLeft (Finsupp.single (b i) 1) p (exteriorPower.map p (Finsupp.lmapDomain B B b) w) := by
  apply Subtype.ext
  rw [coe_map, coe_wedgeLeft, coe_wedgeLeft, coe_map, map_mul,
    ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem slotD_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD E p (TensorProduct.map g (exteriorPower.map p (Finsupp.lmapDomain B B b)) z) =
      TensorProduct.map g (exteriorPower.map (p+1) (Finsupp.lmapDomain B B b)) (slotD D p z) := by
  induction z using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul x w =>
    simp only [TensorProduct.map_tmul, slotD_apply, h, TensorProduct.sum_tmul, map_sum, wedge_rename]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (b i)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), TensorProduct.zero_tmul]
    · simp

private def slotFirst (D : ι → M →ₗ[B] M) :
    M →ₗ[B] M ⊗[B] Ω ι 1 :=
  (slotD D 0).comp ((TensorProduct.mk B M (Ω ι 0)).flip (ιMulti B 0 Fin.elim0))

private theorem slotFirst_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (x : M) :
    slotFirst E (g x) =
      TensorProduct.map g (exteriorPower.map 1 (Finsupp.lmapDomain B B b)) (slotFirst D x) := by
  have hw : (Finsupp.lmapDomain B B b) ∘ (Fin.elim0 : Fin 0 → ι →₀ B) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have ht := slotD_natural D E b g h 0 (x ⊗ₜ[B] ιMulti B 0 Fin.elim0)
  rw [TensorProduct.map_tmul, map_apply_ιMulti, hw] at ht
  exact ht

end SlotKoszul

private theorem quasi_of_exact {B : Type u} [CommRing B]
    {S K : CochainComplex (ModuleCat.{u} B) ℕ} (u : S ⟶ K)
    (hS : ∀ p, IsZero (S.X (p+1))) (hi : Function.Injective (u.f 0))
    (hz : ∀ x, K.d 0 1 x = 0 → ∃ y, u.f 0 y = x)
    (hp : ∀ p x, K.d (p+1) (p+2) x = 0 → ∃ y, K.d p (p+1) y = x) : QuasiIso u := by
  constructor
  intro p
  cases p with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact ⟨(ShortComplex.moduleCat_exact_iff _).mpr hz, (ModuleCat.mono_iff_injective _).mpr hi⟩
    · exact S.shape 0 0 (by simp)
    · exact (hS 0).eq_of_tgt _ _
    · exact K.shape 0 0 (by simp)
  | succ p =>
    rw [quasiIsoAt_iff_exactAt _ _ (ShortComplex.exact_of_isZero_X₂ _ (hS p)),
      K.exactAt_iff' p (p+1) (p+2) (by simp) (by simp)]
    exact (ShortComplex.moduleCat_exact_iff _).mpr (hp p)


variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
local notation "R₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "upN" => ComplexShape.up ℕ

private theorem labels_id (C : Chart f) : labels f (𝟙 C) = id := rfl

private theorem labels_comp {C D E : Chart f} (g : C ⟶ D) (h : D ⟶ E) :
    labels f (g ≫ h) = labels f h ∘ labels f g := rfl

@[expose] public def slotCoeffs (p : ℕ) (D : Pairs ⥤ ModuleCat.{u} R₀) : Pairs ⥤ ModuleCat.{u} R₀ where
  obj i := ModuleCat.of R₀ (D.obj i ⊗[R₀] (⋀[R₀]^p (i.1.V →₀ R₀)))
  map g := ModuleCat.ofHom (TensorProduct.map (D.map g).hom
    (exteriorPower.map p (Finsupp.lmapDomain R₀ R₀ (labels f g.1))))
  map_id i := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_id, labels_id, ModuleCat.hom_id, Finsupp.lmapDomain_id,
      exteriorPower.map_id, TensorProduct.map_id]
    rfl
  map_comp g h := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_comp, labels_comp, ModuleCat.hom_comp,
      Finsupp.lmapDomain_comp, exteriorPower.map_comp, TensorProduct.map_comp]
    rfl

@[expose] public def tensor (p : ℕ) :
    (Pairs ⥤ ModuleCat.{u} R₀) ⥤ Pairs ⥤ ModuleCat.{u} R₀ where
  obj D := slotCoeffs f p D
  map a :=
    { app := fun i => ModuleCat.ofHom (TensorProduct.map (a.app i).hom LinearMap.id)
      naturality := by
        intro i j g
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro x w
        have h := ConcreteCategory.congr_hom (a.naturality g) x
        simp only [slotCoeffs, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
        exact congrArg (fun z => z ⊗ₜ[R₀] _) h }
  map_id D := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact TensorProduct.map_id
  map_comp a b := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x w
    rfl

@[expose] public def slotPairs : ℕ → (EtaleStratified N f) ⥤ Pairs ⥤ ModuleCat.{u} R₀ :=
  fun p => Nat.casesOn p (Adic.pdDiagram f N) (fun k => Adic.pdDiagram f N ⋙ tensor f (k+1))

@[expose] public def family (p : ℕ) : SimplexCategory ⥤ (EtaleStratified N f) ⥤ Chart f ⥤ ModuleCat.{u} R₀ :=
  (slotPairs f N p ⋙ Functor.curry ⋙ (Functor.flipping).functor).flip

variable (T : (EtaleStratified N f)) (C : Chart f) (n : ℕ)

private def step : ∀ p : ℕ, ((slotPairs f N p).obj T).obj (C,⦋n+1⦌) ⟶
    ((slotPairs f N (p+1)).obj T).obj (C,⦋n+1⦌) :=
  fun p => Nat.casesOn (motive := fun j => ((slotPairs f N j).obj T).obj (C,⦋n+1⦌) ⟶
    ((slotPairs f N (j+1)).obj T).obj (C,⦋n+1⦌)) p
    (by let e := ModuleCat.ofHom (slotFirst (partials f N T C n)); exact e)
    (fun k => ModuleCat.ofHom (slotD (partials f N T C n) (k+1)))

private theorem step_chart {C D : Chart f} {n m : ℕ}
    (g : C ⟶ D) (θ : ⦋n+1⦌ ⟶ ⦋m+1⦌) (a : ⦋n⦌ ⟶ ⦋m⦌)
    (ha : δ (0 : Fin (n+2)) ≫ θ = a ≫ δ (0 : Fin (m+2)))
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (p : ℕ) :
    ((slotPairs f N p).obj T).map (CategoryTheory.Prod.mkHom g θ) ≫ step f N T D m p =
      step f N T C n p ≫ ((slotPairs f N (p+1)).obj T).map (CategoryTheory.Prod.mkHom g θ) := by
  let t := ((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g θ)
  let l := ((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g a)
  have h := transport f N (T:=T) (S:=T) g θ hθ t l (transportChart f N T g θ a ha)
  cases p with
  | zero => exact ModuleCat.hom_ext (LinearMap.ext
      (slotFirst_natural (partials f N T C n) (partials f N T D m) (labels f g) t.hom h))
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_natural (partials f N T C n) (partials f N T D m) (labels f g) t.hom h (p+1)))

private theorem step_coeff {T S : (EtaleStratified N f)} (b : T ⟶ S) (p : ℕ) :
    ((slotPairs f N p).map b).app (C,⦋n+1⦌) ≫ step f N S C n p =
      step f N T C n p ≫ ((slotPairs f N (p+1)).map b).app (C,⦋n+1⦌) := by
  let t := ((Adic.pdDiagram f N).map b).app (C,⦋n+1⦌)
  let l := ((Adic.pdDiagram f N).map b).app (C,⦋n⦌)
  have h := transport f N (T:=T) (S:=S) (𝟙 C) (𝟙 ⦋n+1⦌) (fun _ => Iff.rfl) t l
    (transportCoeff f N T S b C n)
  cases p with
  | zero =>
    have e := slotFirst_natural (partials f N T C n) (partials f N S C n) (labels f (𝟙 C)) t.hom h
    rw [labels_id, Finsupp.lmapDomain_id, exteriorPower.map_id] at e
    exact ModuleCat.hom_ext (LinearMap.ext e)
  | succ p =>
    have e := slotD_natural (partials f N T C n) (partials f N S C n) (labels f (𝟙 C)) t.hom h (p+1)
    rw [labels_id, Finsupp.lmapDomain_id, exteriorPower.map_id, exteriorPower.map_id] at e
    exact ModuleCat.hom_ext (LinearMap.ext e)

private theorem step_sq (p : ℕ) :
    step f N T C n p ≫ step f N T C n (p+1) = 0 := by
  have h := (commute f N T C n).choose_spec.2.1
  cases p with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact slotD_sq (partials f N T C n) h 0
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0)
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_sq (partials f N T C n) h (p+1)))

private theorem step_constant :
    let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))
    ((slotPairs f N 0).obj T).map t ≫ step f N T C n 0 = 0 := by
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change slotD (partials f N T C n) 0
    (((Adic.pdDiagram f N).obj T).map t x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0) = 0
  rw [slotD_apply]
  exact Finset.sum_eq_zero fun j _ => by erw [constGen f N T C n j x, TensorProduct.zero_tmul]

/-- The first-vertex differential simultaneously for all crystals and charts. -/
public def differential : Alternating.Positive (family f N) where
  d p n :=
    { app := fun T =>
        { app := fun C => step f N T C n p
          naturality := fun {_ _} g => step_chart f N T g (𝟙 ⦋n+1⦌) (𝟙 ⦋n⦌)
            ((Category.comp_id _).trans (Category.id_comp _).symm) (fun _ => Iff.rfl) p }
      naturality := fun {_ _} b => NatTrans.ext (funext fun C => step_coeff f N C n b p) }
  sq p n := NatTrans.ext (funext fun T => NatTrans.ext (funext fun C => step_sq f N T C n p))
  comm p _n i := NatTrans.ext (funext fun T => NatTrans.ext (funext fun C =>
    step_chart f N T (𝟙 C) (δ i.succ) (δ i) (δ_comp_δ (Fin.zero_le i))
      (fun _ => Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)) p))
  constant n := NatTrans.ext (funext fun T => NatTrans.ext (funext fun C => step_constant f N T C n))


private theorem slot_exact (p : ℕ) (x : ((slotPairs f N (p+1)).obj T).obj (C,⦋n+1⦌))
    (hx : step f N T C n (p+1) x = 0) :
    ∃ y, step f N T C n p y = x := by
  choose H hp hcomm using (commute f N T C n).choose_spec.2.2.1
  let D := partials f N T C n
  have hz := SlotKoszul.positive D H (slotD D) (slotD_apply D)
    (slotD_sq D (commute f N T C n).choose_spec.2.1) hp hcomm p x hx
  obtain ⟨y,hy⟩ := hz
  cases p with
  | succ p => exact ⟨y,hy⟩
  | zero =>
    let e := SlotKoszul.emptyEquiv R₀ (((Adic.pdDiagram f N).obj T).obj (C,⦋n+1⦌)) C.V
    refine ⟨e y, ?_⟩
    have he : e y ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 (Fin.elim0 : Fin 0 → C.V →₀ R₀) = y :=
      e.injective (SlotKoszul.empty_apply _)
    exact (congrArg (slotD D 0) he).trans hy

private theorem slot_zero :
    let g := ((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2))))
    Function.Injective g ∧ ∀ x, step f N T C n 0 x = 0 → ∃ y, g y = x := by
  intro g
  let L := (Adic.pdDiagram f N).obj T
  let a := CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))
  let b := CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin (n+1)))
  have h : L.map a ≫ L.map b = 𝟙 _ := by
    have e : a ≫ b = 𝟙 _ := Prod.ext (Category.id_comp _) δ_comp_σ_self
    rw [← L.map_comp, e, L.map_id]
  refine ⟨Function.LeftInverse.injective (g := L.map b) fun x =>
    ConcreteCategory.congr_hom h x, ?_⟩
  intro x hx
  let D := partials f N T C n
  have h0 := SlotKoszul.closed D (slotD D) (slotD_apply D) x hx
  refine ⟨L.map b x, ?_⟩
  exact (ConcreteCategory.congr_hom (L.map_comp b a).symm x).trans
    ((commute f N T C n).choose_spec.2.2.2 x h0)

/-- Exactness in each relative column, including the horizontal sections. -/
public theorem poincare : QuasiIso ((differential f N).extend.constants n) := by
  let D := (differential f N).extend
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro T
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro C
  let E := (evaluation (Chart f) (ModuleCat.{u} R₀)).obj C
  let F := (evaluation (EtaleStratified N f) (Chart f ⥤ ModuleCat.{u} R₀)).obj T
  apply quasi_of_exact
  · intro p
    exact E.map_isZero (F.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 _ (p+1)
      (Nat.succ_ne_zero _)))
  · change Function.Injective ((((D.constants n).f 0).app T).app C)
    rw [D.constants_zero]
    exact (slot_zero f N T C n).1
  · change ∀ x, (((D.forms (n+1)).d 0 1).app T).app C x = 0 →
      ∃ y, (((D.constants n).f 0).app T).app C y = x
    rw [D.constants_zero, D.forms_d]
    exact (slot_zero f N T C n).2
  · intro p
    change ∀ x, (((D.forms (n+1)).d (p+1) (p+2)).app T).app C x = 0 →
      ∃ y, (((D.forms (n+1)).d p (p+1)).app T).app C y = x
    rw [D.forms_d, D.forms_d]
    exact slot_exact f N T C n p


section Words

/-- The coefficients at a single vertex of the chart. -/
@[expose] public def terms : ModuleCat.{u} R₀ :=
  ((Adic.pdDiagram f N).obj T).obj (C,⦋0⦌)

/-- Pull a section to vertex zero, differentiate there holding vertex one
fixed, then restrict to the diagonal. -/
@[expose] public def connection (i : C.V) : terms f N T C →ₗ[R₀] terms f N T C :=
  let L := (Adic.pdDiagram f N).obj T
  let u := L.map (CategoryTheory.Prod.mkHom (𝟙 C) (δ (1 : Fin 2)))
  let v := L.map (CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1)))
  v.hom.comp ((partials f N T C 0 i).comp u.hom)

/-- Koszul complex in simplex degree zero. -/
@[expose] public def source : EtaleStratified N f ⥤ CochainComplex (Chart f ⥤ ModuleCat.{u} R₀) ℕ :=
  ((differential f N).extend.forms 0).asFunctor

private theorem word_linear_ext {B M T ι : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup T] [Module B T] (p : ℕ)
    (a b : M ⊗[B] (⋀[B]^p (ι →₀ B)) →ₗ[B] T)
    (h : ∀ (x : M) (v : Fin p → ι),
      a (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1)) =
      b (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1))) : a = b := by
  have hs : Submodule.span B (Set.range fun i : ι => Finsupp.single i (1 : B)) = ⊤ := by
    rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
  apply TensorProduct.ext'
  intro x y
  let t := TensorProduct.mk B M (⋀[B]^p (ι →₀ B)) x
  suffices a.comp t = b.comp t from LinearMap.congr_fun this y
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span_of_span B p _ hs)]
  rintro ⟨_, w, hw, rfl⟩
  choose v hv using fun i => hw (Set.mem_range_self (f := w) i)
  change a (x ⊗ₜ[B] exteriorPower.ιMulti B p w) = b (x ⊗ₜ[B] exteriorPower.ιMulti B p w)
  rw [← funext hv]
  exact h x v


/-- A coefficient times a word of free differentials. -/
@[expose] public def word (p : ℕ) (x : terms f N T C) (v : Fin p → C.V) :
    (((source f N).obj T).X p).obj C := by
  cases p with
  | zero => exact x
  | succ p => exact x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))

public theorem word_ext (p : ℕ) {P : ModuleCat.{u} R₀}
    (a b : (((source f N).obj T).X p).obj C ⟶ P)
    (h : ∀ x v, a (word f N T C p x v) = b (word f N T C p x v)) : a = b := by
  apply ModuleCat.hom_ext
  cases p with
  | zero => exact LinearMap.ext fun x => h x Fin.elim0
  | succ p =>
    exact word_linear_ext (B := R₀) (M := terms f N T C) (ι := C.V) (T := P)
      (p+1) a.hom b.hom h

public theorem word_map {C D : Chart f} (g : C ⟶ D)
    (p : ℕ) (x : terms f N T C) (v : Fin p → C.V) :
    (((source f N).obj T).X p).map g (word f N T C p x v) =
      word f N T D p (((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x)
        (labels f g ∘ v) := by
  cases p with
  | zero => rfl
  | succ p =>
    let t := ((Adic.pdDiagram f N).obj T).map (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌))
    change TensorProduct.map t.hom (exteriorPower.map (p+1) (Finsupp.lmapDomain R₀ R₀ (labels f g)))
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))) = _
    erw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
    have hw : (Finsupp.lmapDomain R₀ R₀ (labels f g)) ∘
        (fun i => Finsupp.single (v i) (1 : R₀)) =
        (fun i => Finsupp.single (labels f g (v i)) (1 : R₀)) := by
      funext i
      rw [Function.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hw]
    rfl


public theorem word_coeff {T S : EtaleStratified N f} (b : T ⟶ S)
    (p : ℕ) (x : terms f N T C) (v : Fin p → C.V) :
    ((((source f N).map b).f p).app C) (word f N T C p x v) =
      word f N S C p (((Adic.pdDiagram f N).map b).app (C,⦋0⦌) x) v := by
  cases p <;> rfl

public theorem word_d (p : ℕ) (x : terms f N T C) (v : Fin p → C.V) :
    ((((source f N).obj T).d p (p+1)).app C) (word f N T C p x v) =
      ∑ i : C.V, word f N T C (p+1) (connection f N T C i x) (Fin.cons i v) := by
  let L := (Adic.pdDiagram f N).obj T
  let a := L.map (CategoryTheory.Prod.mkHom (𝟙 C) (δ (1 : Fin 2)))
  let b := L.map (CategoryTheory.Prod.mkHom (𝟙 C) (σ (0 : Fin 1)))
  let D := partials f N T C 0
  let w := exteriorPower.ιMulti R₀ p (fun k => Finsupp.single (v k) (1 : R₀))
  change (((((differential f N).extend.forms 0).d p (p+1)).app T).app C) _ = _
  rw [Alternating.SlotDifferential.forms_d]
  have hw (k : ℕ) :
      exteriorPower.map k (Finsupp.lmapDomain R₀ R₀ (labels f (𝟙 C))) = LinearMap.id := by
    rw [labels_id, Finsupp.lmapDomain_id, exteriorPower.map_id]
  have hd : (((((differential f N).extend.d p 0).app T).app C) (word f N T C p x v)) =
      TensorProduct.map b.hom LinearMap.id (slotD D p (a x ⊗ₜ[R₀] w)) := by
    cases p with
    | zero =>
      have he : w = exteriorPower.ιMulti R₀ 0 (Fin.elim0 : Fin 0 → C.V →₀ R₀) := by
        apply congrArg (exteriorPower.ιMulti R₀ 0)
        funext j
        exact j.elim0
      rw [he, ← hw 1]
      rfl
    | succ p =>
      have he : TensorProduct.map a.hom
          (exteriorPower.map (p+1) (Finsupp.lmapDomain R₀ R₀ (labels f (𝟙 C))))
          (x ⊗ₜ[R₀] w) = a x ⊗ₜ[R₀] w := by
        rw [hw]
        rfl
      rw [← he, ← hw (p+2)]
      rfl
  erw [hd, slotD_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Fin.cons (Finsupp.single i (1 : R₀))
      (fun k => Finsupp.single (v k) (1 : R₀)) =
      fun k => Finsupp.single (Fin.cons (α := fun _ => ↥C.V) i v k) (1 : R₀) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  dsimp only [w]
  rw [exteriorPower.wedgeLeft_ιMulti, he]
  rfl

end Words
end Masullo.ADIV.UncompletedCoefficientComparison.First
