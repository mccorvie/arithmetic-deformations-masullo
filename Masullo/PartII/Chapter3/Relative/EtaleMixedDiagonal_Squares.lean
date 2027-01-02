module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Levels

/-!
# Change of base chart, fibre restriction and redundant variables

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573), and the preceding example.

* `mixedMap`, `baseMap`, `structureMap`: the maps of the completed rings `D^{a,b}_{U,V;W,Q}` and `D_c`.
* `baseChange_restriction_square`: a change of base chart `c ⟶ c'` commutes with the restriction of
  fibre charts and with maps in the fibre degree. `baseChange_structure_square` is the square with the
  structure maps `D_c → D^{a,b}`.
* `Chart.insertGenerator`: a chart with one more, redundant, generator. The squares above for a
  redundant base variable and for a redundant fibre variable are `redundant_base_square` and
  `redundant_fibre_square`. `MixedChart.kernel_of_bijective` computes the new ideal: it is generated
  by the old one and by the equations which express the variables in terms of the old ones.
* `mixedTwoOrder`: the rings with independent orders on the base and on the fibre.
  `vertexDifference_ne_zero`: for every base order `q`, in particular for `q = 1`, and every fibre
  order `r` the powers `(Z_{j,w} - Z_{i,w})^n`, `n < r`, are nonzero. So the fibre orders remain
  independent when the base is taken modulo `G_1`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2
open scoped TensorProduct CategoryTheory.Prod

universe u

section Abstract

variable {B R S : Type*} [CommRing B] [CommRing R] [CommRing S] {σ τ : Type*}

private theorem kernel_redundant (c : B →+* R) (d : B →+* S) (x : σ → R) (y : τ → S) (φ : R →+* S)
    (hφ : Function.Injective φ) (ρ : σ → τ) (hc : φ.comp c = d) (hx : ∀ i, y (ρ i) = φ (x i))
    (p : τ → MvPolynomial σ B)
    (hp : ∀ t, φ (MvPolynomial.eval₂Hom c x (p t)) = y t) :
    RingHom.ker (MvPolynomial.eval₂Hom d y) =
      (RingHom.ker (MvPolynomial.eval₂Hom c x)).map (MvPolynomial.rename (R := B) ρ) ⊔
        Ideal.span (Set.range fun t : τ => (MvPolynomial.X t : MvPolynomial τ B) - MvPolynomial.rename ρ (p t)) := by
  have hr : (MvPolynomial.eval₂Hom d y).comp (MvPolynomial.rename (R := B) ρ).toRingHom =
      φ.comp (MvPolynomial.eval₂Hom c x) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, ← hc]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', hx]
  refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
  · let J := (RingHom.ker (MvPolynomial.eval₂Hom c x)).map (MvPolynomial.rename (R := B) ρ) ⊔
      Ideal.span (Set.range fun t : τ => (MvPolynomial.X t : MvPolynomial τ B) - MvPolynomial.rename ρ (p t))
    let β : MvPolynomial τ B →ₐ[B] MvPolynomial σ B := MvPolynomial.aeval p
    have h₁ : φ.comp ((MvPolynomial.eval₂Hom c x).comp β.toRingHom) =
        MvPolynomial.eval₂Hom d y := by
      refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
      · simp only [β, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, ← hc]
      · simp only [β, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', hp]
    have h₂ : (Ideal.Quotient.mk J).comp
        ((MvPolynomial.rename (R := B) ρ).toRingHom.comp β.toRingHom) = Ideal.Quotient.mk J := by
      refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
      · simp only [β, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
      · simp only [β, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
          MvPolynomial.aeval_X]
        have hi : (MvPolynomial.X i : MvPolynomial τ B) - MvPolynomial.rename ρ (p i) ∈ J :=
          Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
        exact (Ideal.Quotient.eq.mpr hi).symm
    have hβ : β z ∈ RingHom.ker (MvPolynomial.eval₂Hom c x) :=
      hφ ((RingHom.congr_fun h₁ z).trans (hz.trans (map_zero φ).symm))
    have hJ : MvPolynomial.rename ρ (β z) ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem (MvPolynomial.rename (R := B) ρ) hβ)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((RingHom.congr_fun h₂ z).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hJ))
  · refine Ideal.map_le_iff_le_comap.mpr fun z hz => ?_
    exact (RingHom.congr_fun hr z).trans ((congrArg φ hz).trans (map_zero φ))
  · rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    change MvPolynomial.eval₂Hom d y _ = 0
    rw [map_sub, MvPolynomial.eval₂Hom_X', sub_eq_zero, ← hp t]
    exact (RingHom.congr_fun hr (p t)).symm

open Classical in
private theorem exists_order_test (c : B →+* S) (y : τ → S) (ρ : σ → τ) (i₀ i₁ : τ) (h : i₀ ≠ i₁)
    (hy : y i₀ = y i₁) (hρ : ∀ i, ρ i ≠ i₁) (n : ℕ) :
    ∃ l : MvPolynomial τ B →+ S,
      (∀ r, n < r → ∀ x ∈ RingHom.ker (MvPolynomial.eval₂Hom c y) ^ r, l x = 0) ∧
      (∀ x ∈ ((RingHom.ker (MvPolynomial.eval₂Hom c y)).comap
        (MvPolynomial.rename (R := B) ρ).toRingHom).map (MvPolynomial.rename (R := B) ρ).toRingHom,
          l x = 0) ∧
      l ((MvPolynomial.X i₁ - MvPolynomial.X i₀) ^ n) = 1 := by
  let φ : MvPolynomial τ B →+* Polynomial S := MvPolynomial.eval₂Hom (Polynomial.C.comp c)
    (fun i => Polynomial.C (y i) + if i = i₁ then Polynomial.X else 0)
  have h₀ : (Polynomial.evalRingHom 0).comp φ = MvPolynomial.eval₂Hom c y := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
    · simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_C]
      split_ifs
      · rw [Polynomial.eval_X, add_zero]
      · rw [Polynomial.eval_zero, add_zero]
  have h₁ : φ.comp (MvPolynomial.rename (R := B) ρ).toRingHom =
      (Polynomial.C.comp (MvPolynomial.eval₂Hom c y)).comp
        (MvPolynomial.rename (R := B) ρ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    · simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', ite_eq_right (hρ i), add_zero]
  have hK : (RingHom.ker (MvPolynomial.eval₂Hom c y)).map φ ≤ Ideal.span {Polynomial.X} := by
    refine Ideal.map_le_iff_le_comap.mpr fun z hz => Ideal.mem_span_singleton.mpr ?_
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact (RingHom.congr_fun h₀ z).trans hz
  refine ⟨(Polynomial.lcoeff S n).toAddMonoidHom.comp φ.toAddMonoidHom, fun r hr x hx => ?_,
    fun x hx => ?_, ?_⟩
  · have hx' := Ideal.pow_right_mono hK r ((Ideal.map_pow φ _ r).le (Ideal.mem_map_of_mem φ hx))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hx'
    exact hx' n hr
  · have hx' : φ x = 0 := by
      refine (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_ :
        ((RingHom.ker (MvPolynomial.eval₂Hom c y)).comap
          (MvPolynomial.rename (R := B) ρ).toRingHom).map
            (MvPolynomial.rename (R := B) ρ).toRingHom ≤ RingHom.ker φ) hx
      exact (RingHom.congr_fun h₁ z).trans ((congrArg Polynomial.C hz).trans Polynomial.C_0)
    exact (congrArg (Polynomial.lcoeff S n) hx').trans (map_zero _)
  · have hφ : φ ((MvPolynomial.X i₁ - MvPolynomial.X i₀) ^ n) = Polynomial.X ^ n := by
      simp only [φ, map_pow, map_sub, MvPolynomial.eval₂Hom_X', ite_true, ite_eq_right h, hy, add_zero,
        add_sub_cancel_left]
    exact (congrArg (Polynomial.lcoeff S n) hφ).trans
      ((Polynomial.lcoeff_apply _ _).trans (Polynomial.coeff_X_pow_self n))

end Abstract

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

/-! ### One more generator -/

section Insert

variable {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

open Classical in
/-- A chart with one more generator `v`. Since the old generators suffice, the new variables are
redundant. -/
@[expose] def _root_.Masullo.PartII.Chapter2.Chart.insertGenerator (C : Chart z)
    (v : C.U.left.unop) : Chart z where
  U := C.U
  V := insert v C.V
  generates y := by
    obtain ⟨x, hx⟩ := C.generates y
    refine ⟨MvPolynomial.rename
      (fun w : C.V => (⟨w.val, Finset.mem_insert_of_mem w.property⟩ : (insert v C.V : Finset _))) x,
      ?_⟩
    exact (MvPolynomial.eval₂Hom_rename _ _ _ x).trans hx

/-- The new generator belongs to the enlarged list. -/
theorem _root_.Masullo.PartII.Chapter2.Chart.mem_insertGenerator (C : Chart z)
    (v : C.U.left.unop) : v ∈ (C.insertGenerator v).V := by
  classical
  exact Finset.mem_insert_self v C.V

/-- The inclusion of a list of generators in the enlarged one. On the rings of functions it is the
identity. -/
@[expose] def _root_.Masullo.PartII.Chapter2.Chart.toInsert (C : Chart z) (v : C.U.left.unop) :
    C ⟶ C.insertGenerator v :=
  show Chart.Hom C (C.insertGenerator v) from
    { base := 𝟙 C.U
      labels := fun _ h => by
        classical
        exact Finset.mem_insert_of_mem h }

end Insert

/-! ### The completed rings and their maps -/

section Maps

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The ring `D_c`, `c = (U, V, a)`. -/
@[expose] def baseRing (C : Chart g) (a : SimplexCategory) : CommAlgCat.{u} A :=
  (baseCompleted g N k).obj (C, a)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The ring `D^{a,b}_{U,V;W,Q}`. -/
@[expose] def mixedRing (M : MixedChart g f) (a b : SimplexCategory) : CommAlgCat.{u} A :=
  (mixedCompleted g f N k).obj ((M, a), b)

variable {C D E : Chart g} {M M' M'' : MixedChart g f} {a a' a'' b b' b'' : SimplexCategory}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map `D_c → D_{c'}`. -/
@[expose] def baseMap (t : C ⟶ D) (θ : a ⟶ a') : baseRing N k C a ⟶ baseRing N k D a' :=
  (baseCompleted g N k).map (t ×ₘ θ)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of the rings `D^{a,b}_{U,V;W,Q}` given by an
arrow of pairs of charts and maps of the two simplicial degrees. -/
@[expose] def mixedMap (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    mixedRing N k M a b ⟶ mixedRing N k M' a' b' :=
  (mixedCompleted g f N k).map ((s ×ₘ θ) ×ₘ η)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The structure map `D_c → D^{a,b}_{U,V;W,Q}`. -/
@[expose] def structureMap (M : MixedChart g f) (a b : SimplexCategory) :
    baseRing N k M.base a ⟶ mixedRing N k M a b :=
  (structureCompleted g f N k).app ((M, a), b)

/-- The projection `D^{a,b}_{U,V;W,Q} → F^{a,b}/G_r`. -/
@[expose] def mixedProjection (M : MixedChart g f) (a b : SimplexCategory) (r : ℕ+) :
    mixedRing N k M a b ⟶ FrameLevel N k (M.frame a.len b.len) r :=
  limit.π ((Functor.curry.obj (mixedLevels g f N k)).obj ((M, a), b)) (OrderDual.toDual r)

/-- The projection `D_c → B^a_{U,V,r}`. -/
@[expose] def baseProjectionLevel (C : Chart g) (a : SimplexCategory) (r : ℕ+) :
    baseRing N k C a ⟶ C.Level N k a.len r :=
  limit.π ((Functor.curry.obj (levelFunctor g N k)).obj (C, a)) (OrderDual.toDual r)

/-- The projections from `D^{a,b}_{U,V;W,Q}` are compatible with the reductions to smaller orders. -/
theorem mixedProjection_transition (M : MixedChart g f) (a b : SimplexCategory) {r m : ℕ+}
    (h : r ≤ m) : mixedProjection N k M a b m ≫ frameLevelMap N k (𝟙 (M.frame a.len b.len)) h =
      mixedProjection N k M a b r :=
  (congrArg (fun s => mixedProjection N k M a b m ≫ frameLevelMap N k s h)
    ((mixedFrame g f).map_id ((M, a), b)).symm).trans
      (limit.w ((Functor.curry.obj (mixedLevels g f N k)).obj ((M, a), b))
        (homOfLE h : OrderDual.toDual m ⟶ OrderDual.toDual r))

/-- The reductions of the rings of a base chart in terms of frames. -/
theorem levelFunctor_reduction (C : Chart g) (a : SimplexCategory) {r m : ℕ+} (h : r ≤ m) :
    (levelFunctor g N k).map ((𝟙 (C, a), homOfLE h) :
        ((C, a), OrderDual.toDual m) ⟶ ((C, a), OrderDual.toDual r)) =
      frameLevelMap N k (𝟙 ((baseFrame g).obj (C, a))) h := by
  let t : ((C, a), OrderDual.toDual m) ⟶ ((C, a), OrderDual.toDual r) := (𝟙 (C, a), homOfLE h)
  let E := (baseFrame g).obj (C, a)
  let t' : (E, OrderDual.toDual m) ⟶ (E, OrderDual.toDual r) := (𝟙 E, homOfLE h)
  have e₁ : (Functor.prod (baseFrame g) (𝟭 _)).map t = t' :=
    Prod.ext ((baseFrame g).map_id (C, a)) rfl
  have e₂ : (levelFunctor g N k).map t =
      (frameLevels N k).map ((Functor.prod (baseFrame g) (𝟭 _)).map t) := by rfl
  have e₃ : (frameLevels N k).map t' = frameLevelMap N k (𝟙 E) h := by rfl
  have e₄ := congrArg (frameLevels N k).map e₁
  exact e₂.trans (e₄.trans e₃)

/-- The projections from `D_c` are compatible with the reductions to smaller orders. -/
theorem baseProjectionLevel_transition (C : Chart g) (a : SimplexCategory) {r m : ℕ+}
    (h : r ≤ m) : baseProjectionLevel N k C a m ≫
      frameLevelMap N k (𝟙 ((baseFrame g).obj (C, a))) h = baseProjectionLevel N k C a r :=
  (congrArg (baseProjectionLevel N k C a m ≫ ·) (levelFunctor_reduction N k C a h).symm).trans
    (limit.w ((Functor.curry.obj (levelFunctor g N k)).obj (C, a))
      (homOfLE h : OrderDual.toDual m ⟶ OrderDual.toDual r))

/-- At every order the map `mixedMap` is the substitution of variables. -/
theorem mixedMap_projection (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') (r : ℕ+) :
    mixedMap N k s θ η ≫ mixedProjection N k M' a' b' r =
      mixedProjection N k M a b r ≫ frameLevelMap N k (MixedChart.frameHom s θ η) le_rfl :=
  limMap_π _ _

/-- At every order the map `baseMap` is the substitution of variables. -/
theorem baseMap_projection (t : C ⟶ D) (θ : a ⟶ a') (r : ℕ+) :
    baseMap N k t θ ≫ baseProjectionLevel N k D a' r =
      baseProjectionLevel N k C a r ≫ Chart.levelMap N k t θ le_rfl :=
  limMap_π _ _

/-- At every order the structure map is the inclusion of the `T`-variables. -/
theorem structureMap_projection (M : MixedChart g f) (a b : SimplexCategory) (r : ℕ+) :
    structureMap N k M a b ≫ mixedProjection N k M a b r =
      baseProjectionLevel N k M.base a r ≫
        frameLevelMap N k ((baseToMixed g f).app ((M, a), b)) le_rfl :=
  limMap_π _ _

/-- Maps to `D^{a,b}_{U,V;W,Q}` agree if they agree at every order. -/
theorem mixedRing_hom_ext {R : CommAlgCat.{u} A} {s t : R ⟶ mixedRing N k M a b}
    (h : ∀ r, s ≫ mixedProjection N k M a b r = t ≫ mixedProjection N k M a b r) : s = t :=
  limit.hom_ext fun r => h (OrderDual.ofDual r)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Identities act as identities. -/
theorem mixedMap_id (M : MixedChart g f) (a b : SimplexCategory) :
    mixedMap N k (𝟙 M) (𝟙 a) (𝟙 b) = 𝟙 _ :=
  (mixedCompleted g f N k).map_id ((M, a), b)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. "These operations compose." -/
theorem mixedMap_comp (s : M ⟶ M') (t : M' ⟶ M'') (θ : a ⟶ a') (θ' : a' ⟶ a'') (η : b ⟶ b')
    (η' : b' ⟶ b'') : mixedMap N k (s ≫ t) (θ ≫ θ') (η ≫ η') =
      mixedMap N k s θ η ≫ mixedMap N k t θ' η' :=
  (mixedCompleted g f N k).map_comp ((s ×ₘ θ) ×ₘ η) ((t ×ₘ θ') ×ₘ η')

/-- Identities of base charts act as identities. -/
theorem baseMap_id (C : Chart g) (a : SimplexCategory) : baseMap N k (𝟙 C) (𝟙 a) = 𝟙 _ :=
  (baseCompleted g N k).map_id (C, a)

/-- The maps `D_c → D_{c'}` compose. -/
theorem baseMap_comp (s : C ⟶ D) (t : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    baseMap N k (s ≫ t) (θ ≫ θ') = baseMap N k s θ ≫ baseMap N k t θ' :=
  (baseCompleted g N k).map_comp (s ×ₘ θ) (t ×ₘ θ')

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps of mixed rings are semilinear over the maps
`D_c → D_{c'}`. -/
theorem structureMap_naturality (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    baseMap N k s.base θ ≫ structureMap N k M' a' b' =
      structureMap N k M a b ≫ mixedMap N k s θ η :=
  (structureCompleted g f N k).naturality ((s ×ₘ θ) ×ₘ η)

/-! ### The squares -/

variable (f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. For a map `c → c'` of base charts and a fibre chart
`(W', Q')` over `U'`, the map `D^{a,b}_{U,V;W',Q'} → D^{a',b}_{U',V';W',Q'}` which substitutes the base
variables and keeps the variables of the list `Q'`. -/
@[expose] def baseChangeMap (t : C ⟶ D) (θ : a ⟶ a') (W : Chart (fibreStructure f D))
    (b : SimplexCategory) :
    mixedRing N k ⟨C, transportChart f t W⟩ a b ⟶ mixedRing N k ⟨D, W⟩ a' b :=
  mixedMap N k ((transportLift f t).app W) θ (𝟙 b)

variable (f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. For a fixed base chart, the restriction of fibre
charts with a map of the fibre degree. -/
@[expose] def fibreRestriction (a : SimplexCategory) {W W' : Chart (fibreStructure f C)}
    (h : W ⟶ W') (η : b ⟶ b') : mixedRing N k ⟨C, W⟩ a b ⟶ mixedRing N k ⟨C, W'⟩ a b' :=
  mixedMap N k ((fibreInclusion f C).map h) (𝟙 a) η

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The change of base chart commutes with the
restriction of fibre charts and with all maps of the fibre degree. -/
theorem baseChange_restriction_square (t : C ⟶ D) (θ : a ⟶ a')
    {W W' : Chart (fibreStructure f D)} (h : W ⟶ W') (η : b ⟶ b') :
    baseChangeMap f N k t θ W b ≫ fibreRestriction f N k a' h η =
      fibreRestriction f N k a ((transport f t).map h) η ≫ baseChangeMap f N k t θ W' b' := by
  refine (mixedMap_comp N k _ _ _ _ _ _).symm.trans (Eq.trans ?_ (mixedMap_comp N k _ _ _ _ _ _))
  rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  exact congrArg (fun s => mixedMap N k s θ η) ((transportLift f t).naturality h).symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The change of base chart is semilinear over
`D_c → D_{c'}`. -/
theorem baseChange_structure_square (t : C ⟶ D) (θ : a ⟶ a') (W : Chart (fibreStructure f D))
    (b : SimplexCategory) :
    baseMap N k t θ ≫ structureMap N k ⟨D, W⟩ a' b =
      structureMap N k ⟨C, transportChart f t W⟩ a b ≫ baseChangeMap f N k t θ W b :=
  structureMap_naturality N k ((transportLift f t).app W) θ (𝟙 b)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The restriction of fibre charts is linear over
`D_c`. -/
theorem restriction_structure (a : SimplexCategory) {W W' : Chart (fibreStructure f C)}
    (h : W ⟶ W') (η : b ⟶ b') :
    structureMap N k ⟨C, W⟩ a b ≫ fibreRestriction f N k a h η =
      structureMap N k ⟨C, W'⟩ a b' :=
  (structureMap_naturality N k ((fibreInclusion f C).map h) (𝟙 a) η).symm.trans
    ((congrArg (· ≫ structureMap N k ⟨C, W'⟩ a b') (baseMap_id N k C a)).trans
      (Category.id_comp _))

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Every map of mixed rings given by an arrow of pairs
is a fibre restriction over the first base chart, followed by a change of base chart. -/
theorem mixedMap_factor (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    ∃ h : M.fibre ⟶ transportChart f s.base M'.fibre, mixedMap N k s θ η =
      fibreRestriction f N k a h η ≫ baseChangeMap f N k s.base θ M'.fibre b' := by
  obtain ⟨h, hh, -⟩ := transportLift_existsUnique f s
  refine ⟨h, Eq.trans ?_ (mixedMap_comp N k _ _ _ _ _ _)⟩
  rw [Category.id_comp, Category.comp_id]
  exact congrArg (fun t => mixedMap N k t θ η) hh.symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The square for a redundant fibre variable: adding a
generator `w` to `Q'` commutes with every change of base chart. -/
theorem redundant_fibre_square (t : C ⟶ D) (θ : a ⟶ a') (W : Chart (fibreStructure f D))
    (w : W.U.left.unop) (b : SimplexCategory) :
    baseChangeMap f N k t θ W b ≫ fibreRestriction f N k a' (W.toInsert w) (𝟙 b) =
      fibreRestriction f N k a ((transport f t).map (W.toInsert w)) (𝟙 b) ≫
        baseChangeMap f N k t θ (W.insertGenerator w) b :=
  baseChange_restriction_square N k t θ (W.toInsert w) (𝟙 b)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The square for a redundant base variable: adding a
generator `v` to `V`, with `U` and the number of copies fixed, commutes with the restriction of fibre
charts. -/
theorem redundant_base_square (C : Chart g) (v : C.U.left.unop) (a : SimplexCategory)
    {W W' : Chart (fibreStructure f (C.insertGenerator v))} (h : W ⟶ W') (η : b ⟶ b') :
    baseChangeMap f N k (C.toInsert v) (𝟙 a) W b ≫ fibreRestriction f N k a h η =
      fibreRestriction f N k a ((transport f (C.toInsert v)).map h) η ≫
        baseChangeMap f N k (C.toInsert v) (𝟙 a) W' b' :=
  baseChange_restriction_square N k (C.toInsert v) (𝟙 a) h η

end Maps

/-! ### The ideal with redundant variables -/

section Redundant

variable {M M' : MixedChart g f} {a a' b b' : SimplexCategory}

/-- The variables of a presentation with the same ring `Γ(W)` have lifts to polynomials in the old
variables. -/
theorem MixedChart.exists_variable_lift (s : M ⟶ M') (hs : Function.Bijective s.pull.hom)
    (a b a' b' : ℕ) : ∃ p : M'.Variables a' b' → MvPolynomial (M.Variables a b) A,
      ∀ i, s.pull (M.evaluation a b (p i)) = M'.generator a' b' i := by
  refine ⟨fun i => ((hs.surjective.comp (M.evaluation_surjective a b)) (M'.generator a' b' i)).choose,
    fun i => ?_⟩
  exact ((hs.surjective.comp (M.evaluation_surjective a b)) (M'.generator a' b' i)).choose_spec

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Let an arrow of pairs induce an isomorphism on
`Γ(W)`. For instance one adds generators to `Q` or to `V`, or keeps `W` and changes the base chart.
Then the new presentation ideal is generated by the image of the old one and by one equation for every
variable, which expresses the variable by the old ones. -/
theorem MixedChart.kernel_of_bijective (s : M ⟶ M') (hs : Function.Bijective s.pull.hom)
    (θ : a ⟶ a') (η : b ⟶ b')
    (p : M'.Variables a'.len b'.len → MvPolynomial (M.Variables a.len b.len) A)
    (hp : ∀ i, s.pull (M.evaluation a.len b.len (p i)) = M'.generator a'.len b'.len i) :
    M'.kernel a'.len b'.len =
      (M.kernel a.len b.len).map (MvPolynomial.rename (R := A) (MixedChart.substitute s θ η)) ⊔
        Ideal.span (Set.range fun i =>
          MvPolynomial.X i - MvPolynomial.rename (MixedChart.substitute s θ η) (p i)) := by
  refine kernel_redundant _ _ _ _ s.pull.hom hs.injective (MixedChart.substitute s θ η)
    ((RingHom.comp_assoc _ _ _).symm.trans (congrArg (RingHom.comp · (Ideal.Quotient.mk G.I))
      (MixedChart.pull_scalars s))) (fun i => ?_) p hp
  rcases i with i | j
  · exact (ConcreteCategory.congr_hom (MixedChart.baseFunctions_naturality s) i.2.val).symm
  · rfl

/-- The change of base chart `transportLift` keeps `Γ(W)`, so `MixedChart.kernel_of_bijective`
applies to it. -/
theorem transportLift_bijective {C D : Chart g} (t : C ⟶ D) (W : Chart (fibreStructure f D)) :
    Function.Bijective ((transportLift f t).app W).pull.hom :=
  Function.bijective_id

/-- Adding a generator to the fibre chart keeps `Γ(W)`, so `MixedChart.kernel_of_bijective` applies
to it. -/
theorem toInsert_bijective {C : Chart g} (W : Chart (fibreStructure f C)) (w : W.U.left.unop) :
    Function.Bijective ((fibreInclusion f C).map (W.toInsert w)).pull.hom :=
  Function.bijective_id

end Redundant

/-! ### Independent orders -/

section TwoOrders

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

variable (g f) in
/-- The inclusions of the base variables in the mixed ones, as a functor to arrows of frames. -/
@[expose] def baseArrow :
    (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ Arrow (Frame G) where
  obj i := Arrow.mk ((baseToMixed g f).app i)
  map s := Arrow.homMk ((baseIndex g f ⋙ baseFrame g).map s) ((mixedFrame g f).map s)
    ((baseToMixed g f).naturality s)
  map_id i := by
    ext1
    · exact (baseIndex g f ⋙ baseFrame g).map_id i
    · exact (mixedFrame g f).map_id i
  map_comp s t := by
    ext1
    · exact (baseIndex g f ⋙ baseFrame g).map_comp s t
    · exact (mixedFrame g f).map_comp s t

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The rings
`F^{a,b}/(G_r + G_q(c) F^{a,b})`, with the order `q` on the base chart `c` and the order `r` on the
mixed diagonal, functorially in all the data. The two orders are independent. -/
@[expose] def mixedTwoOrder :
    (((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (baseArrow g f) (𝟭 _)) (𝟭 _) ⋙ twoOrders N k

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The structure maps
`B^a_{U,V,q} → F^{a,b}/(G_r + G_q(c) F^{a,b})`, for all `q` and `r`. -/
@[expose] def structureTwoOrder :
    CategoryTheory.Prod.fst _ _ ⋙ Functor.prod (baseIndex g f) (𝟭 _) ⋙ levelFunctor g N k ⟶
      mixedTwoOrder g f N k :=
  Functor.whiskerLeft (Functor.prod (Functor.prod (baseArrow g f) (𝟭 _)) (𝟭 _))
    (twoOrderStructure N k)

variable {N k}

/-- The difference `Z_{j,w} - Z_{i,w}` of two copies of a fibre variable. -/
@[expose] def vertexDifference (M : MixedChart g f) (a b : SimplexCategory) (i j : Fin (b.len + 1))
    (w : M.fibre.V) : MvPolynomial (M.Variables a.len b.len) A :=
  MvPolynomial.X (M.inFibre a.len b.len (j, w)) - MvPolynomial.X (M.inFibre a.len b.len (i, w))

/-- The difference of two copies of a fibre variable lies in the presentation ideal. -/
theorem vertexDifference_mem (M : MixedChart g f) (a b : SimplexCategory) (i j : Fin (b.len + 1))
    (w : M.fibre.V) : vertexDifference M a b i j w ∈ M.kernel a.len b.len := by
  change M.evaluation a.len b.len _ = 0
  rw [vertexDifference, map_sub, MixedChart.evaluation_X, MixedChart.evaluation_X]
  exact sub_self w.val

variable (N k) in
/-- Paper: Complete Example II.3.5.1.3, p. 187 and Definition II.3.5.2.1, p. 187. Let `(Γ(W))_ℚ ≠ 0`.
For every order `q` on the base chart, in particular for `q = 1`, and every order `r` on the mixed
diagonal the powers `(Z_{j,w} - Z_{i,w})^n` with `n < r` are nonzero in
`F^{a,b}/(G_r + G_q(c) F^{a,b})`. So the orders of the fibre do not collapse when the base chart is
taken modulo `G_1`. -/
theorem vertexDifference_ne_zero (M : MixedChart g f) [Nontrivial (ℚ ⊗[ℤ] M.fibre.U.left.unop)]
    (a b : SimplexCategory) {i j : Fin (b.len + 1)} (hij : i ≠ j) (w : M.fibre.V) (q r : ℕ+) {n : ℕ}
    (hn : n < r.val) :
    (Ideal.Quotient.mk (twoOrderIdeal N k ((baseToMixed g f).app ((M, a), b)) q r)
      (framePolynomial N k (M.frame a.len b.len) (vertexDifference M a b i j w ^ n)) :
        FrameAlgebra N k (M.frame a.len b.len) ⧸
          twoOrderIdeal N k ((baseToMixed g f).app ((M, a), b)) q r) ≠ 0 := by
  let ι : M.fibre.U.left.unop →+* ℚ ⊗[ℤ] M.fibre.U.left.unop :=
    Algebra.TensorProduct.includeRight.toRingHom
  let c : A →+* M.fibre.U.left.unop :=
    (chartScalars (fibreStructure f M.base) M.fibre.U).comp (Ideal.Quotient.mk G.I)
  let y := M.generator a.len b.len
  have hι : MvPolynomial.eval₂Hom (ι.comp c) (ι ∘ y) = ι.comp (M.evaluation a.len b.len) :=
    (MvPolynomial.comp_eval₂Hom c y ι).symm
  have hK : M.kernel a.len b.len ≤ RingHom.ker (MvPolynomial.eval₂Hom (ι.comp c) (ι ∘ y)) := by
    intro x hx
    exact (RingHom.congr_fun hι x).trans ((congrArg ι hx).trans (map_zero ι))
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_order_test (ι.comp c) (ι ∘ y) (M.inBase a.len b.len)
    (M.inFibre a.len b.len (i, w)) (M.inFibre a.len b.len (j, w))
    (fun h => hij (congrArg Prod.fst (Sum.inr_injective h))) rfl (fun _ => Sum.inl_ne_inr) n
  refine twoOrder_ne_zero N k ((baseToMixed g f).app ((M, a), b)) q r l
    (fun x hx => h₁ r.val hn x (Ideal.pow_right_mono hK _ hx)) (fun x hx => h₂ x ?_) _ ?_
  · refine Ideal.map_mono ?_ hx
    exact (Ideal.pow_le_self q.ne_zero).trans ((M.base_le_kernel a.len b.len).trans
      (Ideal.comap_mono hK))
  · exact fun h => one_ne_zero (h₃.symm.trans h)

end TwoOrders

end Masullo.PartII.Chapter3.EtaleMixed
