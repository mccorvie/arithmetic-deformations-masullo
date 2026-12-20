module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis

/-! Complete, Part III, Chapter 4, §III.4.3.3 (PDF p. 329; TeX lines 29662–29685).

* `Presentation`: a pair `(Y, U)` and its tower of charts `A_r^a`.
* `completedRing`, `completedModule`, `completedPullback`: the limits `Ê^a`, `N = lim_r N_r` and
  `N^{(a)}` of (III.4.3.3.4). -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

section QuotientHelpers

private theorem surjective_ker_of_quotient {E A : Type} [CommRing E] [CommRing A] (I : Ideal E)
    (e : (E ⧸ I) ≃+* A) (k : E →+* A) (h : ∀ z, k z = e (Ideal.Quotient.mk I z)) :
    Function.Surjective k ∧ RingHom.ker k = I := by
  constructor
  · intro y
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm y)
    exact ⟨z, (h z).trans ((congrArg e hz).trans (e.apply_symm_apply y))⟩
  · ext z
    rw [RingHom.mem_ker, h, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end QuotientHelpers

/-! ### A fixed presentation and its tower of orders -/

/-- Paper: Complete §III.4.3.1, p. 325. A pair `(Y, U)`: an affine étale chart of `X` and a finite
set of generators of its algebra. -/
structure Presentation (X : (smoothBSchemes H).FullSubcategory) where
  Y : X.obj.left.AffineEtale
  U : Finset Y.left.unop
  gen :
    letI : Algebra (𝓞 H) Y.left.unop :=
      (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U : Set Y.left.unop) = ⊤

namespace Presentation

/-- A map of presentations: `Y' → Y` over `X` such that the images of `U` belong to `U'`. -/
@[ext] structure Hom (Q P : Presentation X) where
  y : Q.Y ⟶ P.Y
  genMap : ∀ x ∈ P.U, y.left.unop.hom x ∈ Q.U

variable (P : Presentation X)

/-- The algebra `R` of the affine chart `Y`. -/
@[expose] def ring : Type := P.Y.left.unop

instance instCommRingRing : CommRing P.ring := inferInstanceAs (CommRing P.Y.left.unop)

instance instAlgebraRing : Algebra (𝓞 H) P.ring :=
  (Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra

/-- The generators, as a family indexed by the variables. -/
@[expose] def coord : P.U → P.ring := fun x ↦ x.val

/-- The index of order `r`. -/
@[expose] def index (r : ℕ+) : ConnIndex X := ⟨P.Y, P.U, P.gen, r⟩

variable {P}

/-- A map of presentations, together with `r' ≤ r`, as a map of indices. -/
@[expose] def Hom.atLevel {Q : Presentation X} (f : Hom Q P) {r' r : ℕ+} (h : r' ≤ r) :
    Q.index r' ⟶ P.index r :=
  (⟨f.y, f.genMap, h⟩ : ConnIndexHom _ _)

/-- The map on variables induced by a map of presentations. -/
@[expose] def Hom.onVariables {Q : Presentation X} (f : Hom Q P) : P.U → Q.U :=
  fun x ↦ ⟨f.y.left.unop.hom x.val, f.genMap x.val x.property⟩

variable (P)

/-- The identity map of a presentation. -/
@[expose] def idHom : Hom P P := ⟨𝟙 P.Y, fun _ hx ↦ hx⟩

variable (M)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. The quotient map `E^a → A_r^a`. -/
def toRing (a : ℕ) (r : ℕ+) :
    adamsEnvelope M (vertexIdeal (H := H) P.coord a) →+* ringAt M (P.index r) a :=
  (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).toRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk (hFactorialFiltration M (deformationChartKer ((P.index r).chart ⦋a⦌))
      (vertexIdeal_mem_h P.coord a) r))

theorem toRing_def (a : ℕ) (r : ℕ+) (z : adamsEnvelope M (vertexIdeal (H := H) P.coord a)) :
    P.toRing M a r z = deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)
      (Ideal.Quotient.mk (hFactorialFiltration M (deformationChartKer ((P.index r).chart ⦋a⦌))
        (vertexIdeal_mem_h P.coord a) r) z) := by rfl

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. `A_r^a = E^a / G_r^a` with
`G_r^a = b_r M_r^a`. -/
theorem toRing_surjective_ker (a : ℕ) (r : ℕ+) :
    Function.Surjective (P.toRing M a r) ∧
      RingHom.ker (P.toRing M a r) =
        hFactorialFiltration M (vertexIdeal (H := H) P.coord a) (vertexIdeal_mem_h P.coord a) r := by
  exact surjective_ker_of_quotient
    (hFactorialFiltration M (vertexIdeal (H := H) P.coord a) (vertexIdeal_mem_h P.coord a) r)
    (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).toRingEquiv (P.toRing M a r)
    (P.toRing_def M a r)

variable {P}

/-- A map of presentations and a map of vertices carry `K^a` into `K'^b`. -/
theorem Hom.vertexIdeal_le {Q : Presentation X} (f : Hom Q P) {a b : ℕ}
    (θ : Fin (a + 1) → Fin (b + 1)) :
    (vertexIdeal (H := H) P.coord a).map (MvPolynomial.rename
      fun p : Fin (a + 1) × P.U ↦ (θ p.1, f.onVariables p.2)).toRingHom ≤
        vertexIdeal (H := H) Q.coord b := by
  let φ : P.ring →+* Q.ring := f.y.left.unop.hom
  have halg : φ.comp (algebraMap (𝓞 H) P.ring) = algebraMap (𝓞 H) Q.ring := by
    have h : f.y.left ≫ Scheme.Spec.preimage (P.Y.hom ≫ X.obj.hom) =
        Scheme.Spec.preimage (Q.Y.hom ≫ X.obj.hom) := by
      apply Scheme.Spec.map_injective
      rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
      have hw : Scheme.Spec.map f.y.left ≫ P.Y.hom = Q.Y.hom := f.y.w.trans (Category.comp_id _)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.obj.hom) hw)
    exact congrArg (fun k ↦ k.unop.hom) h
  have hcomp : (presentationMap H fun p : Fin (b + 1) × Q.U ↦ Q.coord p.2).comp
      (MvPolynomial.rename
        fun p : Fin (a + 1) × P.U ↦ (θ p.1, f.onVariables p.2)).toRingHom =
      φ.comp (presentationMap H fun p : Fin (a + 1) × P.U ↦ P.coord p.2) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      refine (congrArg _ (MvPolynomial.rename_C _ s)).trans
        ((MvPolynomial.eval₂Hom_C _ _ _).trans ?_)
      refine Eq.trans ?_ (congrArg φ (MvPolynomial.eval₂Hom_C _ _ s).symm)
      exact (DFunLike.congr_fun halg (PowerSeries.constantCoeff s)).symm
    · intro p
      refine (congrArg _ (MvPolynomial.rename_X _ p)).trans
        ((MvPolynomial.eval₂Hom_X' _ _ _).trans ?_)
      exact congrArg φ (MvPolynomial.eval₂Hom_X'
        ((algebraMap (𝓞 H) P.ring).comp PowerSeries.constantCoeff)
        (fun p : Fin (a + 1) × P.U ↦ P.coord p.2) p).symm
  refine Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_
  rw [vertexIdeal, RingHom.mem_ker] at hp
  rw [Ideal.mem_comap, vertexIdeal, RingHom.mem_ker]
  exact (DFunLike.congr_fun hcomp p).trans ((congrArg φ hp).trans (map_zero _))

section ChartSubstitution

private theorem spec_of_eq_choose {α : Type} {p : α → Prop} {x : α} {h : ∃ y, p y}
    (e : x = h.choose) : p x := by
  rw [e]
  exact h.choose_spec

end ChartSubstitution

/-- Paper: Complete §III.4.2.4.1, p. 322. The map `A_r^a → A'_{r'}^b` is the one induced on the
quotients by the substitution `X_{j,x} ↦ X_{θ(j), f(x)}`. -/
theorem ringMap_toRing {Q : Presentation X} (f : Hom Q P) {r' r : ℕ+} (h : r' ≤ r) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (z : adamsEnvelope M (vertexIdeal (H := H) P.coord a)) :
    ringMap M (f.atLevel h) θ (P.toRing M a r z) =
      Q.toRing M b r' (envelopeMap M (K := vertexIdeal (H := H) P.coord a)
        (L := vertexIdeal (H := H) Q.coord b)
        (fun p : Fin (a + 1) × P.U ↦ (θ.toOrderHom p.1, f.onVariables p.2))
        (f.vertexIdeal_le θ.toOrderHom) z) := by
  obtain ⟨ρ, hρ, hd, hv, _, hq⟩ := spec_of_eq_choose
    (deformationChartRingHom_def M (ConnIndex.chartHom (f.atLevel h) θ))
  have hz : ρ z = envelopeMap M _ (f.vertexIdeal_le θ.toOrderHom) z :=
    Subtype.ext ((hv z).trans (envelopeMap_val M _ (f.vertexIdeal_le θ.toOrderHom) z).symm)
  rw [P.toRing_def, Q.toRing_def, ringMap, hq]
  have hmk := (deformationChartRingEquiv M ((P.index r).chart ⦋a⦌)).symm_apply_apply
    (Ideal.Quotient.mk _ z)
  exact congrArg (deformationChartRingEquiv M ((Q.index r').chart ⦋b⦌))
    ((congrArg (Ideal.quotientMapₐ _ ρ hρ) hmk).trans (congrArg (Ideal.Quotient.mk _) hz))

section IdentitySubstitution

private theorem w353_21_envelopeMap_identity {ι : Type} (K : Ideal P[ι])
    (φ : ι → ι) (hφ : φ = id) (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ K)
    (z : adamsEnvelope M K) : envelopeMap M φ hKL z = z := by
  subst φ
  apply Subtype.ext
  rw [envelopeMap_val]
  have hloc : IsLocalization.map (Localization (allDenoms M ι))
      (MvPolynomial.rename (R := S) (id : ι → ι)).toRingHom
        (allDenoms_rename_le M (id : ι → ι)) =
      RingHom.id (Localization (allDenoms M ι)) := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]
    exact congrArg (algebraMap _ _) (MvPolynomial.rename_id_apply p)
  rw [hloc, RingHom.id_apply]

end IdentitySubstitution

/-- The quotient maps `E^a → A_r^a` are compatible in `r`. -/
theorem toRing_compatible (P : Presentation X) (a : ℕ)
    (z : adamsEnvelope M (vertexIdeal (H := H) P.coord a)) ⦃r' r : ℕ+⦄ (h : r' ≤ r) :
    ringMap M (P.idHom.atLevel h) (𝟙 ⦋a⦌) (P.toRing M a r z) = P.toRing M a r' z := by
  rw [ringMap_toRing M P.idHom h (𝟙 ⦋a⦌)]
  apply congrArg (P.toRing M a r')
  apply w353_21_envelopeMap_identity M
  funext p
  exact Prod.ext rfl (Subtype.ext rfl)

end Presentation

/-! ### The scalar action of `S` and the completed modules -/

instance instModuleScalarValue (N : VertexModules M X) (i : ConnIndex X) : Module S (Value N i) :=
  Module.compHom _ (algebraMap S (ringAt M i 0))

theorem scalar_smul_value (N : VertexModules M X) (i : ConnIndex X) (s : S) (m : Value N i) :
    s • m = algebraMap S (ringAt M i 0) s • m := by rfl

instance instModuleScalarPullback (N : VertexModules M X) (i : ConnIndex X) (a : ℕ)
    (k : Fin (a + 1)) : Module S (VertexPullback N i a k) :=
  Module.compHom _ (algebraMap S (ringAt M i a))

theorem scalar_smul_pullback (N : VertexModules M X) (i : ConnIndex X) (a : ℕ) (k : Fin (a + 1))
    (s : S) (z : VertexPullback N i a k) : s • z = algebraMap S (ringAt M i a) s • z := by rfl

theorem ringMap_vertexZero {i' i : ConnIndex X} (f : i' ⟶ i) (a : ℕ) (b : ringAt M i 0) :
    ringMap M f (𝟙 ⦋a⦌) (vertexMap M i a 0 b) = vertexMap M i' a 0 (ringMap M f (𝟙 ⦋0⦌) b) := by
  refine (ringMap_comp M f (𝟙 i) _ _ b).trans (Eq.trans ?_ (ringMap_comp M (𝟙 i') f _ _ b).symm)
  rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

/-- The map `A_r^a → A'_{r'}^a` as a semilinear map. -/
def ringMapSemilinear {i' i : ConnIndex X} (f : i' ⟶ i) (a : ℕ) :
    ringAt M i a →ₛₗ[(ringMap M f (𝟙 ⦋a⦌)).toRingHom] ringAt M i' a where
  toFun := ringMap M f (𝟙 ⦋a⦌)
  map_add' := map_add _
  map_smul' := map_mul _

theorem ringMapSemilinear_apply {i' i : ConnIndex X} (f : i' ⟶ i) (a : ℕ) (z : ringAt M i a) :
    ringMapSemilinear f a z = ringMap M f (𝟙 ⦋a⦌) z := by rfl

/-- Change of chart on `p_0^* N_r`. -/
def VertexPullback.change (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i) (a : ℕ) :
    VertexPullback N i a 0 →+ VertexPullback N i' a 0 :=
  VertexTensor.map _ (ringMap M f (𝟙 ⦋0⦌)).toRingHom (ringMap M f (𝟙 ⦋a⦌)).toRingHom
    (ringMap_vertexZero f a) (ringMapSemilinear f a) (Value.change N f)

theorem VertexPullback.change_tmul (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i)
    (a : ℕ) (z : ringAt M i a) (m : Value N i) :
    VertexPullback.change N f a (tmul 0 z m) =
      tmul 0 (ringMap M f (𝟙 ⦋a⦌) z) (Value.change N f m) :=
  VertexTensor.map_tmul _ _ _ _ _ _ z m

theorem VertexPullback.change_smul (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i)
    (a : ℕ) (z : ringAt M i a) (y : VertexPullback N i a 0) :
    VertexPullback.change N f a (z • y) =
      ringMap M f (𝟙 ⦋a⦌) z • VertexPullback.change N f a y :=
  VertexTensor.map_smul _ _ _ _ _ _ z y

/-- A morphism of systems on `p_0^* N_r`. -/
def VertexPullback.map {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X) (a : ℕ) :
    VertexPullback N i a 0 →+ VertexPullback N' i a 0 :=
  VertexTensor.map _ (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) LinearMap.id (Value.map φ i)

theorem VertexPullback.map_tmul {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X) (a : ℕ)
    (z : ringAt M i a) (m : Value N i) :
    VertexPullback.map φ i a (tmul 0 z m) = tmul 0 z (Value.map φ i m) :=
  VertexTensor.map_tmul _ _ _ _ _ _ z m

section Completions

variable (M) (P : Presentation X)

/-- Paper: Complete §III.4.3.3, (III.4.3.3.4), p. 329. The completed algebra
`Ê^a = lim_r A_r^a`. -/
@[expose] def completedRing (a : ℕ) : Subalgebra S (∀ r : ℕ+, ringAt M (P.index r) a) where
  carrier := {x | ∀ ⦃r' r : ℕ+⦄ (h : r' ≤ r), ringMap M (P.idHom.atLevel h) (𝟙 ⦋a⦌) (x r) = x r'}
  mul_mem' hx hy _ _ h := (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx h) (hy h))
  add_mem' hx hy _ _ h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  algebraMap_mem' s _ _ _ := AlgHom.commutes _ s

variable {M} (N : VertexModules M X)

/-- Paper: Complete §III.4.3.3, (III.4.3.3.4), p. 329. The module `N = lim_r N_r`. A neighbourhood
basis of zero is given by the kernels of the projections `m ↦ m r`. -/
@[expose] def completedModule : Submodule S (∀ r : ℕ+, Value N (P.index r)) where
  carrier := {x | ∀ ⦃r' r : ℕ+⦄ (h : r' ≤ r), Value.change N (P.idHom.atLevel h) (x r) = x r'}
  add_mem' hx hy _ _ h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  zero_mem' _ _ _ := map_zero _
  smul_mem' s x hx _ r h := ((Value.change N _).map_smulₛₗ _ (x r)).trans
    (congrArg₂ (· • ·) (AlgHom.commutes (ringMap M (P.idHom.atLevel h) (𝟙 ⦋0⦌)) s) (hx h))

/-- Paper: Complete §III.4.3.3, (III.4.3.3.4), p. 329. The module
`N^{(a)} = lim_r (A_r^a ⊗_{A_r^0, p_0} N_r)`. -/
@[expose] def completedPullback (a : ℕ) :
    Submodule S (∀ r : ℕ+, VertexPullback N (P.index r) a 0) where
  carrier := {x | ∀ ⦃r' r : ℕ+⦄ (h : r' ≤ r),
    VertexPullback.change N (P.idHom.atLevel h) a (x r) = x r'}
  add_mem' hx hy _ _ h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  zero_mem' _ _ _ := map_zero _
  smul_mem' s x hx _ r h := (VertexPullback.change_smul N _ a _ (x r)).trans
    (congrArg₂ (· • ·) (AlgHom.commutes (ringMap M (P.idHom.atLevel h) (𝟙 ⦋a⦌)) s) (hx h))

variable {P N}

/-- The module `N` is over `Ê^0`, acting at each order. -/
instance instSMulCompletedModule : SMul (completedRing M P 0) (completedModule P N) :=
  ⟨fun f m ↦ ⟨fun r ↦ f.val r • m.val r, fun _ _ h ↦ ((Value.change N _).map_smulₛₗ _ _).trans
    (congrArg₂ (· • ·) (f.property h) (m.property h))⟩⟩

theorem completed_smul_val (f : completedRing M P 0) (m : completedModule P N) (r : ℕ+) :
    (f • m).val r = f.val r • m.val r := by rfl

instance instModuleCompletedModule : Module (completedRing M P 0) (completedModule P N) where
  one_smul _ := Subtype.ext (funext fun _ ↦ one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := Subtype.ext (funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := Subtype.ext (funext fun _ ↦ zero_smul _ _)

private theorem atLevel_square {Q : Presentation X} (f : Presentation.Hom Q P) {r' r : ℕ+}
    (h : r' ≤ r) : (Q.idHom.atLevel h : Q.index r' ⟶ Q.index r) ≫ f.atLevel (le_refl r) =
      f.atLevel (le_refl r') ≫ P.idHom.atLevel h :=
  ConnIndexHom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Paper: Complete Theorem III.4.3.4.2, p. 331. The map `m ↦ m'` on the limits induced by a map
of presentations. -/
def completedChange (N : VertexModules M X) {Q : Presentation X} (f : Presentation.Hom Q P) :
    completedModule P N →+ completedModule Q N where
  toFun m := ⟨fun r ↦ Value.change N (f.atLevel (le_refl r)) (m.val r), fun r' r h ↦ by
    rw [Value.change_comp, atLevel_square, ← Value.change_comp, m.property h]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

theorem completedChange_val (N : VertexModules M X) {Q : Presentation X}
    (f : Presentation.Hom Q P) (m : completedModule P N) (r : ℕ+) :
    (completedChange N f m).val r = Value.change N (f.atLevel (le_refl r)) (m.val r) := by rfl

/-- The map on the limits induced by a morphism of systems. -/
def completedMap {N N' : VertexModules M X} (φ : N ⟶ N') (P : Presentation X) :
    completedModule P N →+ completedModule P N' where
  toFun m := ⟨fun r ↦ Value.map φ _ (m.val r), fun r' r h ↦ by
    rw [← Value.map_change, m.property h]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

theorem completedMap_val {N N' : VertexModules M X} (φ : N ⟶ N') (P : Presentation X)
    (m : completedModule P N) (r : ℕ+) :
    (completedMap φ P m).val r = Value.map φ _ (m.val r) := by rfl

theorem completedMap_id (N : VertexModules M X) (P : Presentation X) (m : completedModule P N) :
    completedMap (𝟙 N) P m = m :=
  Subtype.ext (funext fun _ ↦ Value.map_id_apply N _ _)

theorem completedMap_comp {N N' N'' : VertexModules M X} (φ : N ⟶ N') (ψ : N' ⟶ N'')
    (P : Presentation X) (m : completedModule P N) :
    completedMap (φ ≫ ψ) P m = completedMap ψ P (completedMap φ P m) :=
  Subtype.ext (funext fun _ ↦ Value.map_comp_apply φ ψ _ _)

variable (M P)

/-- The map `E^a → Ê^a`. -/
def toCompletedRing (a : ℕ) :
    adamsEnvelope M (vertexIdeal (H := H) P.coord a) →+* completedRing M P a :=
  (RingHom.pi fun r ↦ P.toRing M a r).codRestrict (completedRing M P a).toSubring
    fun z ↦ P.toRing_compatible M a z

theorem toCompletedRing_val (a : ℕ) (z : adamsEnvelope M (vertexIdeal (H := H) P.coord a))
    (r : ℕ+) : (toCompletedRing M P a z).val r = P.toRing M a r z := by rfl

end Completions
end Masullo.ADIII.LTCrystals
