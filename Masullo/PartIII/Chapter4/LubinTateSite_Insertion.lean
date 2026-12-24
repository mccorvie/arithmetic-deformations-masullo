module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
import Masullo.PartIII.Chapter4.LubinTateSite_Insertion_Imports

/-! Complete Theorem III.4.2.2.1, p. 313. Special-fibre substitutions on
finite presentations. We use the vertexwise interpolation of the two lifts
as in Part I, TaylorModel.Presentations.Classical. -/

noncomputable section
namespace Masullo.ADIII.LubinTateInsertion

open NumberField CategoryTheory AlgebraicTopology Opposite
open scoped TensorProduct Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
local notation "B" => 𝓞 H
local notation "S" => PowerSeries B
local notation "P[" ι "]" => MvPolynomial ι S
local notation "K(" u ")" => RingHom.ker (presentationMap H u)

variable {R ι κ μ : Type} [CommRing R] [Algebra (𝓞 H) R]
variable {u : ι → R} {v : κ → R} {w : μ → R}

private structure Lift (H : Type) [Field H] [NumberField H] {R ι κ : Type}
    [CommRing R] [Algebra (𝓞 H) R] (u : ι → R) (v : κ → R) where
  hom : MvPolynomial ι (PowerSeries (𝓞 H)) →ₐ[PowerSeries (𝓞 H)] MvPolynomial κ (PowerSeries (𝓞 H))
  comm : ∀ p, presentationMap H v (hom p) = presentationMap H u p

private def ofX (a : P[ι] →ₐ[S] P[κ]) (h : ∀ i, presentationMap H v (a (MvPolynomial.X i)) = u i) :
    Lift H u v where
  hom := a
  comm := by
    suffices he : (presentationMap H v).comp a.toRingHom = presentationMap H u from
      RingHom.congr_fun he
    apply MvPolynomial.ringHom_ext
    · intro s
      change presentationMap H v (a (algebraMap S P[ι] s)) = _
      rw [a.commutes]
      simp only [MvPolynomial.algebraMap_eq, presentationMap, MvPolynomial.eval₂Hom_C]
    · intro i
      exact (h i).trans (MvPolynomial.eval₂Hom_X' _ _ _).symm

private def comp (a : Lift H u v) (b : Lift H v w) : Lift H u w where
  hom := b.hom.comp a.hom
  comm p := (b.comm _).trans (a.comm p)

private def reduce (a : Lift H u v) : specialFibrePoly H ι →ₐ[B] specialFibrePoly H κ :=
  Ideal.quotientMapₐ (Ideal.span {(MvPolynomial.C PowerSeries.X : P[κ])}) (a.hom.restrictScalars B)
    (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      change a.hom (algebraMap S P[ι] PowerSeries.X) ∈ _
      rw [a.hom.commutes]
      exact Ideal.mem_span_singleton_self _)

private theorem reduced_ideal (a : Lift H u v) :
    (specialFibreIdeal K(u)).map (reduce a).toRingHom ≤ specialFibreIdeal K(v) := by
  have e : (reduce a).toRingHom.comp (toSpecialFibrePoly H ι) =
      (toSpecialFibrePoly H κ).comp a.hom.toRingHom := RingHom.ext fun _ ↦ rfl
  rw [specialFibreIdeal, specialFibreIdeal, Ideal.map_map, e, ← Ideal.map_map]
  apply Ideal.map_mono
  exact Ideal.map_le_iff_le_comap.mpr fun p hp ↦ (a.comm p).trans hp

private def embedding (I : Ideal P[ι]) :
    specialFibreEnvelope M I →ₐ[B] TensorProduct B (specialFibrePoly H ι) H where
  __ := specialFibreToRat M I
  commutes' b := by
    let i : specialFibrePoly H ι →ₐ[B] TensorProduct B (specialFibrePoly H ι) H :=
      Algebra.TensorProduct.includeLeft
    have hp := RingHom.congr_fun (polyToSpecialFibreEnvelope_comp M I) (algebraMap B P[ι] b)
    change polyToSpecialFibreEnvelope M I (algebraMap B (specialFibrePoly H ι) b) =
      toSpecialFibreEnvelope M I (algebraMap P[ι] (adamsEnvelope M I) (algebraMap B P[ι] b)) at hp
    rw [← IsScalarTower.algebraMap_apply B P[ι] (adamsEnvelope M I)] at hp
    exact (congrArg (specialFibreToRat M I) hp.symm).trans
      ((RingHom.congr_fun (specialFibreToRat_comp M I) (algebraMap B _ b)).trans (i.commutes b))

variable [Finite ι] [Finite κ] [Finite μ]

private theorem maps_range (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u)) (hv : Function.Surjective (presentationMap H v))
    (a : Lift H u v) (x : specialFibreEnvelope M K(u)) :
    Algebra.TensorProduct.map (reduce a) (AlgHom.id B H) (embedding M K(u) x) ∈
      (embedding M K(v)).range := by
  let t := Algebra.TensorProduct.map (reduce a) (AlgHom.id B H)
  have hx : embedding M K(u) x ∈ Set.range (specialFibreToRat M K(u)) := ⟨x, rfl⟩
  rw [LubinTateRegularity.specialFibreToRat_range_adjoin M hR u hu] at hx
  change t _ ∈ Set.range (specialFibreToRat M K(v))
  rw [LubinTateRegularity.specialFibreToRat_range_adjoin M hR v hv]
  generalize embedding M K(u) x = z at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨f, hf, n, hn, rfl⟩ := hz
    rw [Algebra.TensorProduct.map_tmul, map_pow]
    exact Algebra.subset_adjoin ⟨_, reduced_ideal a (Ideal.mem_map_of_mem _ hf), n, hn, rfl⟩
  | algebraMap p =>
    rw [show t (algebraMap (specialFibrePoly H ι) _ p) =
      algebraMap (specialFibrePoly H κ) _ (reduce a p) from
        DFunLike.congr_fun (Algebra.TensorProduct.map_comp_includeLeft (reduce a) (AlgHom.id B H)) p]
    exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ h k => rw [map_add]; exact Subalgebra.add_mem _ h k
  | mul _ _ _ _ h k => rw [map_mul]; exact Subalgebra.mul_mem _ h k

private theorem envelope (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (a : Lift H u v) :
    ∃ f : specialFibreEnvelope M K(u) →ₐ[B] specialFibreEnvelope M K(v),
      f.toRingHom.comp (polyToSpecialFibreEnvelope M _) =
        (polyToSpecialFibreEnvelope M _).comp (reduce a).toRingHom ∧
      ∀ n, (specialFactorialSystem M K(u)).level n ≤
        ((specialFactorialSystem M K(v)).level n).comap f.toRingHom := by
  let t := Algebra.TensorProduct.map (reduce a) (AlgHom.id B H)
  let e := embedding M K(v)
  have hi : Function.Injective e := specialFibreToRat_injective M hR v hv
  let b := AlgEquiv.ofInjective e hi
  let f := b.symm.toAlgHom.comp ((t.comp (embedding M K(u))).codRestrict e.range
    (maps_range M hR hu hv a))
  have hf (x) : specialFibreToRat M K(v) (f x) = t (specialFibreToRat M K(u) x) :=
    congrArg Subtype.val (b.apply_symm_apply _)
  refine ⟨f, RingHom.ext fun p ↦ hi ?_, fun n ↦ ?_⟩
  · exact (hf _).trans ((congrArg t (RingHom.congr_fun (specialFibreToRat_comp M K(u)) p)).trans
      (RingHom.congr_fun (specialFibreToRat_comp M K(v)) (reduce a p)).symm)
  rw [specialFactorialSystem_level, specialFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgHom.commutes]
  apply Ideal.mul_mono le_rfl
  apply Ideal.map_le_iff_le_comap.mpr
  let i : specialFibrePoly H ι →ₐ[B] TensorProduct B (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let j : specialFibrePoly H κ →ₐ[B] TensorProduct B (specialFibrePoly H κ) H :=
    Algebra.TensorProduct.includeLeft
  have h : ((specialFibreIdeal K(u) ^ n).map i.toRingHom).map t.toRingHom ≤
      (specialFibreIdeal K(v) ^ n).map j.toRingHom := by
    have ht : t.toRingHom.comp i.toRingHom = j.toRingHom.comp (reduce a).toRingHom :=
      congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeLeft (reduce a) (AlgHom.id B H))
    rw [Ideal.map_map, ht, ← Ideal.map_map, Ideal.map_pow]
    exact Ideal.map_mono (pow_le_pow_left' (reduced_ideal a) n)
  intro x hx
  change specialFibreToRat M K(v) (f x) ∈ (specialFibreIdeal K(v) ^ n).map j.toRingHom
  rw [hf]
  exact h (Ideal.mem_map_of_mem t.toRingHom hx)

local notation "C(" u ")" => ModuleCat.of B (specialFactorialCompletion M K(u))

private def action (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (a : Lift H u v) : C(u) ⟶ C(v) :=
  let f := (envelope M hR hu hv a).choose
  let h := (envelope M hR hu hv a).choose_spec.2
  let F : specialFactorialCompletion M K(u) →ₐ[B] specialFactorialCompletion M K(v) :=
    { __ := (specialFactorialSystem M K(u)).map (specialFactorialSystem M K(v))
        f.toRingHom id monotone_id h
      commutes' b := by
        exact (Masullo.System.map_of _ _ f.toRingHom id monotone_id h
          (algebraMap B (specialFibreEnvelope M K(u)) b)).trans
          (congrArg (specialFactorialSystem M K(v)).of (f.commutes b)) }
  ModuleCat.ofHom F.toLinearMap

private theorem action_level (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (a : Lift H u v)
    (x : specialFactorialCompletion M K(u)) (n : ℕ) (p : specialFibreEnvelope M K(u))
    (hp : x.val n = Ideal.Quotient.mk _ p) :
    (show specialFactorialCompletion M K(v) from action M hR hu hv a x).val n =
      Ideal.Quotient.mk _ ((envelope M hR hu hv a).choose p) := by
  change Ideal.quotientMap _ _ ((envelope M hR hu hv a).choose_spec.2 n) (x.val n) = _
  rw [hp]
  rfl

private theorem action_comp (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (hw : Function.Surjective (presentationMap H w))
    (a : Lift H u v) (b : Lift H v w) (d : Lift H u w) (hd : b.hom.comp a.hom = d.hom) :
    action M hR hu hv a ≫ action M hR hv hw b = action M hR hu hw d := by
  let f := (envelope M hR hu hv a).choose
  let j := (envelope M hR hv hw b).choose
  have he : j.comp f = (envelope M hR hu hw d).choose := by
    apply (specialFibreEnvelope_functorial M hR hR u hu w hw (reduce d) (reduced_ideal d)).unique
      _ (envelope M hR hu hw d).choose_spec.1
    apply RingHom.ext
    intro p
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}) p
    exact (congrArg j (RingHom.congr_fun (envelope M hR hu hv a).choose_spec.1 _)).trans
      ((RingHom.congr_fun (envelope M hR hv hw b).choose_spec.1 _).trans
        (congrArg (fun z ↦ polyToSpecialFibreEnvelope M K(w) (toSpecialFibrePoly H μ z))
          (DFunLike.congr_fun hd x)))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((show specialFactorialCompletion M K(u) from x).val n)
  exact (action_level M hR hv hw b _ n _ (action_level M hR hu hv a x n p hp.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun he p)).trans
      (action_level M hR hu hw d x n p hp.symm).symm)

private theorem action_rename (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u)) (hv : Function.Surjective (presentationMap H v))
    (a : Lift H u v) (φ : ι → κ) (ha : a.hom = MvPolynomial.rename φ)
    (h : K(u).map (MvPolynomial.rename φ).toRingHom ≤ K(v)) :
    action M hR hu hv a = ModuleCat.ofHom (specialFactorialCompletionRename M φ h).toLinearMap := by
  obtain ⟨f, hf, hpoly, hmap⟩ := specialFactorialCompletionRename_map_spec M φ h
  have he : f = (envelope M hR hu hv a).choose := by
    apply (specialFibreEnvelope_functorial M hR hR u hu v hv (reduce a) (reduced_ideal a)).unique
      _ (envelope M hR hu hv a).choose_spec.1
    apply RingHom.ext
    intro p
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}) p
    exact (hpoly x).trans (congrArg (fun z ↦ polyToSpecialFibreEnvelope M K(v) (toSpecialFibrePoly H κ z))
      (DFunLike.congr_fun ha.symm x))
  subst f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (RingHom.congr_fun hmap x).symm

section Blocks

local notation "vars(" u "," n ")" => (fun p : Fin (n + 1) × _ ↦ u (Prod.snd p))

private def block {n : ℕ} (j : Fin (n+1)) : P[ι] →ₐ[S] P[Fin (n+1) × ι] :=
  MvPolynomial.rename (Prod.mk j)

private theorem block_eval {n : ℕ} (j : Fin (n+1)) (p : P[ι]) :
    presentationMap H vars(u,n) (block j p) = presentationMap H u p :=
  (ofX (u := u) (v := vars(u,n)) (block j) (fun i ↦ by
    rw [block, MvPolynomial.rename_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _)).comm p

private theorem onto (hu : Function.Surjective (presentationMap H u)) (n : ℕ) :
    Function.Surjective (presentationMap H vars(u,n)) := by
  intro x
  obtain ⟨p, rfl⟩ := hu x
  exact ⟨block 0 p, block_eval 0 p⟩

private def blocks {n : ℕ} (a : Fin (n+1) → Lift H u v) : Lift H vars(u,n) vars(v,n) :=
  ofX (MvPolynomial.aeval (fun p ↦ block p.1 ((a p.1).hom (MvPolynomial.X p.2)))) (by
    intro i
    rw [MvPolynomial.aeval_X, block_eval, (a i.1).comm]
    exact MvPolynomial.eval₂Hom_X' _ _ _)

private theorem blocks_X {n : ℕ} (a : Fin (n+1) → Lift H u v) (j : Fin (n+1)) (i : ι) :
    (blocks a).hom (MvPolynomial.X (j,i)) = block j ((a j).hom (MvPolynomial.X i)) :=
  MvPolynomial.aeval_X _ _

private theorem blocks_block {n : ℕ} (a : Fin (n+1) → Lift H u v) (j : Fin (n+1)) (p : P[ι]) :
    (blocks a).hom (block j p) = block j ((a j).hom p) := by
  suffices he : (blocks a).hom.comp (block j) = (block j).comp (a j).hom from DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, block, MvPolynomial.rename_X]
  exact blocks_X a j i

private def simplex (u : ι → R) {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) :
    Lift H vars(u,n) vars(u,m) :=
  ofX (MvPolynomial.rename (fun p ↦ (α p.1, p.2))) (fun i ↦ by
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _)

private theorem simplex_block {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (j : Fin (n+1)) (p : P[ι]) :
    (simplex u α).hom (block j p) = block (α j) p := by
  change MvPolynomial.rename _ (MvPolynomial.rename _ p) = _
  rw [MvPolynomial.rename_rename]
  rfl

private def diagram (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u)) :
    CosimplicialObject (ModuleCat.{0} B) where
  obj n := C(vars(u,n.len))
  map {n m} θ := action M hR (onto hu n.len) (onto hu m.len) (simplex u θ.toOrderHom)
  map_id n := by
    let h : K(vars(u,n.len)).map (MvPolynomial.rename id).toRingHom ≤ K(vars(u,n.len)) := by
      rw [MvPolynomial.rename_id]
      exact Ideal.map_le_iff_le_comap.mpr le_rfl
    rw [action_rename M hR _ _ _ id rfl h, specialFactorialCompletionRename_id]
    rfl
  map_comp {n m k} θ φ := by
    symm
    apply action_comp
    exact MvPolynomial.rename_comp_rename _ _

private theorem action_natural (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u)) (hv : Function.Surjective (presentationMap H v))
    {n m : SimplexCategory} (θ : n ⟶ m) (a : Fin (m.len+1) → Lift H u v) :
    (diagram M hR hu).map θ ≫ action M hR (onto hu _) (onto hv _) (blocks a) =
      action M hR (onto hu _) (onto hv _) (blocks (a ∘ θ.toOrderHom)) ≫ (diagram M hR hv).map θ := by
  let d := comp (simplex u θ.toOrderHom) (blocks a)
  refine (action_comp M hR _ _ _ _ _ d rfl).trans (action_comp M hR _ _ _ _ _ d ?_).symm
  apply MvPolynomial.algHom_ext
  rintro ⟨j,i⟩
  change (simplex v θ.toOrderHom).hom ((blocks _).hom _) =
    (blocks a).hom (MvPolynomial.rename _ (MvPolynomial.X (j,i)))
  rw [blocks_X, simplex_block, MvPolynomial.rename_X, blocks_X]
  rfl

private def onDiagram (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (a : Lift H u v) :
    diagram M hR hu ⟶ diagram M hR hv where
  app n := action M hR (onto hu _) (onto hv _) (blocks (fun _ : Fin (n.len+1) ↦ a))
  naturality _ _ θ := action_natural M hR hu hv θ (fun _ ↦ a)

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)

private theorem homotopy (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u))
    (hv : Function.Surjective (presentationMap H v)) (a : Lift H u v) (b : Lift H v u) :
    Nonempty (Homotopy ((Alt).map (onDiagram M hR hu hv a) ≫ (Alt).map (onDiagram M hR hv hu b))
      (𝟙 _)) := by
  let e : Lift H u u := ⟨AlgHom.id _ _, fun _ ↦ rfl⟩
  let mix (n : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op n)) (j : Fin (n.len+1)) :=
    if (SSet.stdSimplex.objEquiv s).toOrderHom j = 0 then comp a b else e
  rw [← Functor.map_comp, ← (Alt).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun n s ↦
    action M hR (onto hu _) (onto hu _) (blocks (mix n s)), ?_, ?_, ?_⟩
  · intro n m θ s
    exact action_natural M hR hu hu θ (mix m s)
  · intro n
    symm
    refine action_comp M hR (onto hu _) (onto hv _) (onto hu _)
      (blocks (fun _ : Fin (n.len+1) ↦ a)) (blocks (fun _ ↦ b)) _ ?_
    apply MvPolynomial.algHom_ext
    rintro ⟨j,i⟩
    rw [AlgHom.comp_apply, blocks_X, blocks_block, blocks_X]
    rfl
  · intro n
    refine Eq.trans ?_ ((diagram M hR hu).map_id n)
    suffices h : blocks (fun j : Fin (n.len+1) ↦ if (1 : Fin 2) = 0 then comp a b else e) =
        simplex u (𝟙 n : n ⟶ n).toOrderHom from congrArg (action M hR (onto hu _) (onto hu _)) h
    simp only [one_ne_zero, ite_false]
    suffices h : (blocks (fun _ : Fin (n.len+1) ↦ e)).hom = (simplex u (𝟙 n : n ⟶ n).toOrderHom).hom by
      exact (show ∀ x y : Lift H vars(u,n.len) vars(u,n.len), x.hom = y.hom → x = y by
        rintro ⟨x, _⟩ ⟨y, _⟩ rfl; rfl) _ _ h
    apply MvPolynomial.algHom_ext
    rintro ⟨j,i⟩
    rw [blocks_X]
    exact (MvPolynomial.rename_X _ _).trans (MvPolynomial.rename_X id (j,i)).symm

private theorem exists_lift (u : ι → R) (hv : Function.Surjective (presentationMap H v)) :
    Nonempty (Lift H u v) := by
  choose p hp using fun i ↦ hv (u i)
  exact ⟨ofX (MvPolynomial.aeval p) (fun i ↦ by rw [MvPolynomial.aeval_X, hp])⟩

/-- Reindexing vertices respects the ideal of relations. -/
public theorem reindex_ker (u : ι → R) {n m : SimplexCategory} (θ : n ⟶ m) :
    K(vars(u,n.len)).map (MvPolynomial.rename (fun p ↦ (θ.toOrderHom p.1, p.2))).toRingHom ≤
      K(vars(u,m.len)) :=
  Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ((simplex u θ.toOrderHom).comm x).trans hx

/-- Paper: Complete Theorem III.4.2.2.1, p. 313. The special-fibre diagram
for a finite list of generators, with its ordinary vertex reindexings. -/
@[expose] public def presentationDiagram (u : ι → R) : CosimplicialObject (ModuleCat.{0} B) where
  obj n := C(vars(u,n.len))
  map {n m} θ := ModuleCat.ofHom (specialFactorialCompletionRename M _ (reindex_ker u θ)).toLinearMap
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact AlgHom.congr_fun (specialFactorialCompletionRename_id M (reindex_ker u (𝟙 n))) x
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact AlgHom.congr_fun (specialFactorialCompletionRename_comp M _ _
      (reindex_ker u θ) (reindex_ker u φ) (reindex_ker u (θ ≫ φ))) x

private def compare (hR : Algebra.Smooth B R) (hu : Function.Surjective (presentationMap H u)) :
    presentationDiagram M u ≅ diagram M hR hu :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro n m θ
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (action_rename M hR (onto hu _) (onto hu _) (simplex u θ.toOrderHom) _
      rfl (reindex_ker u θ)).symm)

/-- Paper: Complete Theorem III.4.2.2.1, p. 313. Any reindexing between
finite generating presentations of the same smooth algebra induces a
quasi-isomorphism on alternating cochains of the special-fibre completions. -/
public theorem quasiIso_rename (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u)) (hv : Function.Surjective (presentationMap H v))
    (φ : ι → κ) (hφ : ∀ i, v (φ i) = u i)
    (f : presentationDiagram M u ⟶ presentationDiagram M v)
    (hf : ∀ n : SimplexCategory, ∃ h : K(vars(u,n.len)).map
        (MvPolynomial.rename (fun p ↦ (p.1, φ p.2))).toRingHom ≤ K(vars(v,n.len)),
      f.app n = ModuleCat.ofHom (specialFactorialCompletionRename M _ h).toLinearMap) :
    QuasiIso ((Alt).map f) := by
  let a : Lift H u v := ofX (MvPolynomial.rename φ) (fun i ↦ by
    rw [MvPolynomial.rename_X]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hφ i))
  obtain ⟨b⟩ := exists_lift v hu
  obtain ⟨ha⟩ := homotopy M hR hu hv a b
  obtain ⟨hb⟩ := homotopy M hR hv hu b a
  let e : HomotopyEquiv _ _ := ⟨_, _, ha, hb⟩
  have h : QuasiIso ((Alt).map (onDiagram M hR hu hv a)) := e.quasiIso_hom
  have he : f ≫ (compare M hR hv).hom = (compare M hR hu).hom ≫ onDiagram M hR hu hv a := by
    apply NatTrans.ext
    funext n
    obtain ⟨k, hk⟩ := hf n
    rw [NatTrans.comp_app, NatTrans.comp_app, hk]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    symm
    refine action_rename M hR (onto hu _) (onto hv _) (blocks (fun _ : Fin (n.len+1) ↦ a)) _ ?_ k
    apply MvPolynomial.algHom_ext
    rintro ⟨j,i⟩
    rw [blocks_X, MvPolynomial.rename_X]
    change MvPolynomial.rename _ (MvPolynomial.rename _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
  rw [← quasiIso_iff_comp_right _ ((Alt).map (compare M hR hv).hom), ← Functor.map_comp, he,
    Functor.map_comp, quasiIso_iff_comp_left]
  exact h

end Blocks
end Masullo.ADIII.LubinTateInsertion
