module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
public import Masullo.Foundations.ChartSite.Basic
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Masullo.PartII.Chapter2.UncompletedSite.Substitution
import Masullo.PartII.Chapter2.UncompletedSite_Imports

/-! # Charts `(U, V)`, the index category and the rings `B^a_{U,V,r}` (Definition II.2.1.1.1, p. 158).

Part of `Masullo.PartII.Chapter2.UncompletedSite`. The charts, the rings `B^a_{U,V,r}` and the
diagram `levelFunctor f N k` are built here from the prism. The category of étale charts `(i, W)` is
the one of `Masullo.Foundations.ChartSite.Basic` for that diagram. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]

/-! ### Charts -/

variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}

/-- Paper: Complete Definition II.2.1.1.1, p. 158. For `U` affine étale over `X` the structure map
`A₀ = A/I → Γ(U, O_U)` of the composite `U → X → Spec A₀`. -/
@[expose] def chartScalars (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (U : X.AffineEtale) :
    A ⧸ G.I →+* U.left.unop :=
  (Spec.preimage (U.hom ≫ f)).hom

/-- Characterizing lemma for `chartScalars`. -/
theorem chartScalars_map (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (U : X.AffineEtale) :
    Spec.map (CommRingCat.ofHom (chartScalars f U)) = U.hom ≫ f :=
  Spec.map_preimage _

/-- Pullback of functions along `U' → U` over `X` is `A₀`-linear. -/
theorem chartScalars_comp (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {U U' : X.AffineEtale}
    (g : U' ⟶ U) : g.left.unop.hom.comp (chartScalars f U) = chartScalars f U' := by
  have h : CommRingCat.ofHom (chartScalars f U) ≫ g.left.unop =
      CommRingCat.ofHom (chartScalars f U') := by
    apply Spec.map_injective
    rw [Spec.map_comp, chartScalars_map, chartScalars_map]
    have hw : Spec.map g.left.unop ≫ U.hom = U'.hom := by simpa using g.w
    rw [← Category.assoc, hw]
  exact congrArg CommRingCat.Hom.hom h

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A pair `(U, V)`: an affine scheme `U` étale over
`X` and a finite set `V` of generators of `Γ(U, O_U)` over `A₀`, as in Definition II.1.6.1.1.

Deviation: `f` is an arbitrary morphism to `Spec (A/I)`; the paper takes `X` smooth over `A₀`.
The smooth specialization is the one used by the theorems (`[Smooth f]`). -/
structure Chart (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  U : X.AffineEtale
  V : Finset U.left.unop
  generates : Function.Surjective
    (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop))

variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

namespace Chart

/-- Paper: Complete Definition II.2.1.1.1, p. 158. An arrow `(U, V) → (U', V')` is an `X`-map
`g : U' → U` with `g^*(V) ⊆ V'`. Arrows point in the direction of the maps on rings. -/
@[ext] structure Hom (C D : Chart f) where
  base : D.U ⟶ C.U
  labels : ∀ v ∈ C.V, base.left.unop v ∈ D.V

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The presentations `(U, V)`, with arrows in the
direction of ring maps. -/
instance instCategoryChart : Category (Chart f) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ h => h⟩
  comp g h := ⟨h.base ≫ g.base, fun v hv => h.labels _ (g.labels v hv)⟩
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variables `T_{j,v}`, `0 ≤ j ≤ a`, `v ∈ V`. -/
@[expose] def Variables (C : Chart f) (a : ℕ) : Type u := Fin (a + 1) × C.V

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The evaluation `T_{j,v} ↦ v` from `A[T_{j,v}]` to
`R = Γ(U, O_U)`. -/
@[expose] def evaluation (C : Chart f) (a : ℕ) :
    MvPolynomial (C.Variables a) A →+* C.U.left.unop :=
  MvPolynomial.eval₂Hom ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I)) (fun i => i.2.val)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The ideal `K` of the diagonal immersion of `U`
into the product of `a + 1` copies of `Spec A[T_v : v ∈ V]`. -/
@[expose] def kernel (C : Chart f) (a : ℕ) : Ideal (MvPolynomial (C.Variables a) A) :=
  RingHom.ker (C.evaluation a)

/-- The ideal `I` lies in the kernel of evaluation, since `R` is an `A₀`-algebra. -/
theorem ideal_le_kernel (C : Chart f) (a : ℕ) :
    G.I.map (algebraMap A (MvPolynomial (C.Variables a) A)) ≤ C.kernel a := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change C.evaluation a (MvPolynomial.C x) = 0
  rw [evaluation, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

variable {C D E : Chart f} {a b c : SimplexCategory}

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The substitution `T_{j,v} ↦ T_{θ(j), g^* v}`. -/
@[expose] def substitute (g : C ⟶ D) (θ : a ⟶ b) (i : C.Variables a.len) : D.Variables b.len :=
  (θ.toOrderHom i.1, ⟨g.base.left.unop i.2.val, g.labels _ i.2.property⟩)

/-- Substitution is compatible with evaluation on the diagonals. -/
theorem evaluation_substitute (g : C ⟶ D) (θ : a ⟶ b) (x) :
    D.evaluation b.len (MvPolynomial.rename (substitute g θ) x) =
      g.base.left.unop (C.evaluation a.len x) := by
  have h : (D.evaluation b.len).comp (MvPolynomial.rename (R := A) (substitute g θ)).toRingHom =
      g.base.left.unop.hom.comp (C.evaluation a.len) := by
    refine MvPolynomial.ringHom_ext (fun y => ?_) (fun i => ?_)
    · change D.evaluation b.len (MvPolynomial.rename _ (MvPolynomial.C y)) =
        g.base.left.unop.hom (C.evaluation a.len (MvPolynomial.C y))
      rw [MvPolynomial.rename_C, evaluation, evaluation, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
        ← chartScalars_comp f g.base, RingHom.comp_apply]
    · change D.evaluation b.len (MvPolynomial.rename _ (MvPolynomial.X i)) =
        g.base.left.unop.hom (C.evaluation a.len (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, evaluation, evaluation, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_X']
      rfl
  exact RingHom.congr_fun h x

/-- Substitution preserves the kernels of the presentations. -/
theorem kernel_substitute (g : C ⟶ D) (θ : a ⟶ b) :
    C.kernel a.len ≤ (D.kernel b.len).comap (MvPolynomial.rename (R := A) (substitute g θ)) := by
  intro x hx
  change D.evaluation b.len (MvPolynomial.rename _ x) = 0
  rw [evaluation_substitute, show C.evaluation a.len x = 0 from hx, map_zero]

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The ring `B^a_{U,V,r} = F^a_{U,V}/G_r`, as an
`A`-algebra. No completion along `I` is taken. -/
@[expose] def Level (C : Chart f) (a : ℕ) (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a) ⧸
    N.factorialLevel k (C.ideal_le_kernel a) r)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The map `B^a_{U,V,r} → B^{a'}_{U',V',r'}` for
`r' ≤ r`, which sends `T_{j,v}` to `T_{θ(j), g^* v}` and reduces modulo `G_{r'}`. -/
@[expose] def levelMap (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    C.Level N k a.len r ⟶ D.Level N k b.len s :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _
    (N.adamsMap k (substitute g θ) (kernel_substitute g θ))
    (N.adamsMap_level k (C.ideal_le_kernel a.len) (D.ideal_le_kernel b.len) _
      (kernel_substitute g θ) h))

/-- Characterizing lemma for `levelMap` on classes. -/
theorem levelMap_mk (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r)
    (x : ADIV.AllOrders.adams N (C.Variables a.len) k (C.kernel a.len)) :
    (levelMap N k g θ h).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (N.adamsMap k (substitute g θ) (kernel_substitute g θ) x) := by rfl

/-- The transition maps preserve identities. -/
theorem levelMap_id (C : Chart f) (a : SimplexCategory) (r : ℕ+) :
    levelMap N k (𝟙 C) (𝟙 a) (le_refl r) = 𝟙 _ := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val

/-- The transition maps compose. -/
theorem levelMap_comp (g : C ⟶ D) (h : D ⟶ E) (θ : a ⟶ b) (η : b ⟶ c) {r s t : ℕ+}
    (hs : s ≤ r) (ht : t ≤ s) :
    levelMap N k (g ≫ h) (θ ≫ η) (ht.trans hs) =
      levelMap N k g θ hs ≫ levelMap N k h η ht := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_comp (substitute g θ) (substitute h η)) x.val

end Chart

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The indices `i = (U, V, a, r)`, with `a ≥ 0` and
`r ≥ 1`. An arrow from `i` to `i'` consists of an arrow of presentations, an order-preserving map
`[a] → [a']` and the inequality `r' ≤ r`, so arrows again point in the direction of the maps on
rings. -/
@[expose] def Index (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) : Type (u + 1) :=
  (Chart f × SimplexCategory) × ℕ+ᵒᵈ

/-- The category of indices. -/
instance instCategoryIndex : Category.{u} (Index f) :=
  inferInstanceAs (Category ((Chart f × SimplexCategory) × ℕ+ᵒᵈ))

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

variable (f) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The diagram of rings `i ↦ B^a_{U,V,r}`. -/
@[expose] def levelFunctor : Index f ⥤ CommAlgCat.{u} A where
  obj i := i.1.1.Level N k i.1.2.len (OrderDual.ofDual i.2)
  map g := Chart.levelMap N k g.1.1 g.1.2 (leOfHom g.2)
  map_id i := Chart.levelMap_id N k i.1.1 i.1.2 _
  map_comp g h := Chart.levelMap_comp N k g.1.1 h.1.1 g.1.2 h.1.2 _ _

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The scheme `T_i = Spec B^a_{U,V,r}`. -/
@[expose, reducible] def chartScheme (i : Index f) : Scheme.{u} :=
  Foundations.ChartSite.chartScheme (levelFunctor f N k) i

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The map `T_{i'} → T_i` over an arrow of
indices. -/
@[expose, reducible] def chartSchemeMap {i j : Index f} (g : i ⟶ j) :
    chartScheme N k j ⟶ chartScheme N k i :=
  Foundations.ChartSite.chartSchemeMap (levelFunctor f N k) g

/-- The maps `T_{i'} → T_i` preserve identities. -/
theorem chartSchemeMap_id (i : Index f) : chartSchemeMap N k (𝟙 i) = 𝟙 _ :=
  Foundations.ChartSite.chartSchemeMap_id (levelFunctor f N k) i

/-- The maps `T_{i'} → T_i` compose. -/
theorem chartSchemeMap_comp {i j l : Index f} (g : i ⟶ j) (h : j ⟶ l) :
    chartSchemeMap N k (g ≫ h) = chartSchemeMap N k h ≫ chartSchemeMap N k g :=
  Foundations.ChartSite.chartSchemeMap_comp (levelFunctor f N k) g h

/-- Paper: Complete Definition II.2.1.1.1, p. 158. An object of the global prismatic site
`𝒫_fac(X/A)`: an index `i = (U, V, a, r)` and an étale map `W → T_i`. It is the generic site
`Masullo.Foundations.ChartSite.EtaleChart` of the diagram of rings `levelFunctor f N k`.
Deviation: `W` is affine ("We may take `W` affine throughout", p. 158), and `U`, `W` are presented
as spectra in Mathlib's small affine étale site. Deviation (generality): `f` is an arbitrary
morphism to `Spec (A/I)`; the paper takes `X` smooth over `A₀`, which is the hypothesis `[Smooth f]`
of the theorems. -/
@[expose] def EtaleChart (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) : Type (u + 1) :=
  Foundations.ChartSite.EtaleChart (levelFunctor f N k)

namespace EtaleChart

variable {N k}

/-- The object `(i, W)` of the site. -/
@[expose, reducible] def mk (index : Index f) (W : (chartScheme N k index).AffineEtale) :
    EtaleChart f N k :=
  Foundations.ChartSite.EtaleChart.mk index W

/-- The index `i` of an object `(i, W)` of the site. -/
@[expose, reducible] def index (Y : EtaleChart f N k) : Index f :=
  Foundations.ChartSite.EtaleChart.index Y

/-- The affine étale `T_i`-scheme `W` of an object `(i, W)` of the site. -/
@[expose, reducible] def W (Y : EtaleChart f N k) : (chartScheme N k Y.index).AffineEtale :=
  Foundations.ChartSite.EtaleChart.W Y

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A map of the site from `(i', W')` to `(i, W)`:
the index data together with a map `W' → W` over the resulting map `T_{i'} → T_i`. -/
@[expose, reducible] def Hom (Y' Y : EtaleChart f N k) : Type u :=
  Foundations.ChartSite.EtaleChart.Hom Y' Y

namespace Hom

/-- A map of the site from its index data and a map of rings of functions over it. -/
@[expose, reducible] def mk {Y' Y : EtaleChart f N k} (indices : Y.index ⟶ Y'.index)
    (pullback : Y.W.left.unop ⟶ Y'.W.left.unop)
    (w : Spec.map pullback ≫ Y.W.hom = Y'.W.hom ≫ chartSchemeMap N k indices) : Hom Y' Y :=
  Foundations.ChartSite.EtaleChart.Hom.mk indices pullback w

/-- The index data of a map of the site. -/
@[expose, reducible] def indices {Y' Y : EtaleChart f N k} (g : Hom Y' Y) : Y.index ⟶ Y'.index :=
  Foundations.ChartSite.EtaleChart.Hom.indices g

/-- The map of rings of functions underlying a map of the site. -/
@[expose, reducible] def pullback {Y' Y : EtaleChart f N k} (g : Hom Y' Y) :
    Y.W.left.unop ⟶ Y'.W.left.unop :=
  Foundations.ChartSite.EtaleChart.Hom.pullback g

/-- A map of the site lies over the map `T_{i'} → T_i` of its index data. -/
theorem w {Y' Y : EtaleChart f N k} (g : Hom Y' Y) :
    Spec.map g.pullback ≫ Y.W.hom = Y'.W.hom ≫ chartSchemeMap N k g.indices :=
  Foundations.ChartSite.EtaleChart.Hom.w g

/-- Maps of the site are equal if their index data and their maps of rings are equal. -/
@[ext] theorem ext {Y' Y : EtaleChart f N k} {g h : Hom Y' Y} (h₁ : g.indices = h.indices)
    (h₂ : g.pullback = h.pullback) : g = h :=
  Foundations.ChartSite.EtaleChart.Hom.ext h₁ h₂

end Hom

/-- The identity of `W` lies over the identity of `T_i`. -/
theorem id_w (Y : EtaleChart f N k) : Spec.map (𝟙 Y.W.left.unop) ≫ Y.W.hom =
    Y.W.hom ≫ chartSchemeMap N k (𝟙 Y.index) :=
  Foundations.ChartSite.EtaleChart.id_w Y

/-- Composites of maps over the `T_i` lie over the composites. -/
theorem comp_w {Y₁ Y₂ Y₃ : EtaleChart f N k} (g : Hom Y₁ Y₂) (h : Hom Y₂ Y₃) :
    Spec.map (h.pullback ≫ g.pullback) ≫ Y₃.W.hom =
      Y₁.W.hom ≫ chartSchemeMap N k (h.indices ≫ g.indices) :=
  Foundations.ChartSite.EtaleChart.comp_w g h

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The category underlying `𝒫_fac(X/A)`. -/
instance instCategoryEtaleChart : Category (EtaleChart f N k) where
  __ := Foundations.ChartSite.EtaleChart.instCategoryEtaleChart (D := levelFunctor f N k)
  Hom := Hom

/-- A map over `T_i` is a map over the identity arrow of `i`. -/
theorem etale_w {i : Index f} {W W' : (chartScheme N k i).AffineEtale} (g : W' ⟶ W) :
    Spec.map g.left.unop ≫ W.hom = W'.hom ≫ chartSchemeMap N k (𝟙 i) :=
  Foundations.ChartSite.EtaleChart.etale_w (D := levelFunctor f N k) g

variable (N k) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The inclusion of the small affine étale site of
`T_i`, with `i` fixed. -/
@[expose] def atIndex (i : Index f) : (chartScheme N k i).AffineEtale ⥤ EtaleChart f N k :=
  Foundations.ChartSite.EtaleChart.atIndex (levelFunctor f N k) i

variable (f N k) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. (II.2.1.1.1) The presheaf of rings
`O_fac(W) = Γ(W, O_W)`. -/
@[expose] def sections : (EtaleChart f N k)ᵒᵖ ⥤ CommRingCat.{u} :=
  Foundations.ChartSite.EtaleChart.sections (levelFunctor f N k)

end EtaleChart

end Masullo.PartII.Chapter2
