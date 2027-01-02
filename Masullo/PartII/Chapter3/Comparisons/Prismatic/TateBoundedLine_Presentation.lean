module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTransversalLine_BaseChange

/-!
# The positive Breuil–Kisin line from a transversal presentation

For a map of prisms from a Noetherian oriented transversal prism, extend the
divided conormal limit to the target. The orientation is used to prove that
the canonical maps are isomorphisms. The target need not be transversal.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateBoundedLine

open TauCeti Ideal TateTransversalLine
open scoped TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B]

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

private def extend (σ : A →+* B) (u : M →ₛₗ[σ] N) :
    letI _alg := σ.toAlgebra
    B ⊗[A] M →ₗ[B] N :=
  letI _alg := σ.toAlgebra
  letI _modN := Module.compHom N σ
  letI _tower : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  LinearMap.liftBaseChange B
    ({ toFun := u, map_add' := map_add u, map_smul' := map_smulₛₗ u } : M →ₗ[A] N)

private theorem extend_tmul (σ : A →+* B) (u : M →ₛₗ[σ] N) (b : B) (x : M) :
    letI _alg := σ.toAlgebra
    extend σ u (b ⊗ₜ[A] x) = b • u x := by
  let alg := σ.toAlgebra
  let modN := Module.compHom N σ
  let tower : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  rw [extend, LinearMap.liftBaseChange_tmul]
  rfl

private theorem tensorGen [Algebra A B] (e : M)
    (he : Function.Surjective (fun a : A ↦ a • e)) :
    Function.Surjective (fun b : B ↦ b ⊗ₜ[A] e) := by
  intro z
  induction z with
  | add x y hx hy =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨b + c, TensorProduct.add_tmul _ _ _⟩
  | tmul b x =>
    obtain ⟨a, rfl⟩ := he x
    exact ⟨a • b, TensorProduct.smul_tmul a b e⟩

end Tensor

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B]
  {P : Prism p A} {Q : Prism p B} (f : P.Hom Q)

/-- Paper: Complete II.3.8.1.2, p. 207. Extension of the transversal tower limit
along the specified prism map. No orientation enters the module. -/
@[expose] def Line (hP : P.IsTransversal) :=
  letI _alg := f.toRingHom.toAlgebra
  B ⊗[A] hP.twist

instance instLineAddCommGroup (hP : P.IsTransversal) : AddCommGroup (Line f hP) :=
  inferInstanceAs (letI _alg := f.toRingHom.toAlgebra; AddCommGroup (B ⊗[A] hP.twist))

instance instLineModule (hP : P.IsTransversal) : Module B (Line f hP) :=
  inferInstanceAs (letI _alg := f.toRingHom.toAlgebra; Module B (B ⊗[A] hP.twist))

/-- Pure tensors with the algebra structure fixed by the presentation. -/
def tmul (hP : P.IsTransversal) (b : B) (x : hP.twist) : Line f hP :=
  letI _alg := f.toRingHom.toAlgebra
  b ⊗ₜ[A] x

theorem tmul_def (hP : P.IsTransversal) (b : B) (x : hP.twist) :
    letI _alg := f.toRingHom.toAlgebra
    tmul f hP b x = b ⊗ₜ[A] x := by rfl

theorem induction (hP : P.IsTransversal) {motive : Line f hP → Prop}
    (pure : ∀ b x, motive (tmul f hP b x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : Line f hP) : motive z := by
  let alg := f.toRingHom.toAlgebra
  exact TensorProduct.inductionOn (R := A) (M := B) (N := hP.twist) z pure add

theorem smul_tmul (hP : P.IsTransversal) (a b : B) (x : hP.twist) :
    a • tmul f hP b x = tmul f hP (a * b) x := by
  let alg := f.toRingHom.toAlgebra
  exact TensorProduct.smul_tmul' a b x

section Conormal

private def imageOrientation (d : P.Orientation) : Q.Orientation :=
  ⟨f.toRingHom d.gen, by rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]⟩

private theorem classGen (d : P.Orientation) :
    Function.Surjective (fun a : A ↦ a • P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) := by
  intro y
  obtain ⟨x, rfl⟩ := P.ideal.toCotangent_surjective y
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp (d.ideal_eq.le x.property)
  exact ⟨a, by dsimp only; rw [← map_smul]; exact congrArg P.ideal.toCotangent (Subtype.ext ha)⟩

private theorem classAnn (d : P.Orientation) {a : A}
    (ha : a • P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩ = 0) : a ∈ P.ideal := by
  rw [← map_smul, toCotangent_eq_zero, Submodule.coe_smul_of_tower, smul_eq_mul] at ha
  change a * d.gen ∈ P.ideal ^ 2 at ha
  rw [d.ideal_eq, span_singleton_pow, mem_span_singleton', pow_two] at ha
  obtain ⟨b, hb⟩ := ha
  rw [d.ideal_eq, mem_span_singleton']
  exact ⟨b, d.isRegular.right ((mul_assoc b d.gen d.gen).trans hb)⟩

private theorem conormalBijective (d : P.Orientation) :
    Function.Bijective (extend f.toRingHom
      (conormalMap _ (map_le_iff_le_comap.mp f.map_ideal_le))) := by
  let alg := f.toRingHom.toAlgebra
  let e := P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩
  let t := imageOrientation f d
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨b, rfl⟩ := tensorGen (B := B) e (classGen d) z
    rw [extend_tmul, conormalMap_class] at hz
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp (t.ideal_eq.le (classAnn t hz))
    change (c * f.toRingHom d.gen) ⊗ₜ[A] e = 0
    rw [mul_comm]
    change (d.gen • c) ⊗ₜ[A] e = 0
    rw [TensorProduct.smul_tmul, Cotangent.smul_eq_zero_of_mem d.gen_mem,
      TensorProduct.tmul_zero]
  · intro y
    obtain ⟨b, rfl⟩ := classGen t y
    refine ⟨b ⊗ₜ[A] e, ?_⟩
    rw [extend_tmul, conormalMap_class]
    rfl

/-- Scalar extension of the conormal. Rigidity identifies the generators
and regularity of the image generator gives injectivity. -/
def conormalEquiv (d : P.Orientation) :
    letI _alg := f.toRingHom.toAlgebra
    B ⊗[A] P.ideal.Cotangent ≃ₗ[B] Q.ideal.Cotangent :=
  letI _alg := f.toRingHom.toAlgebra
  LinearEquiv.ofBijective _ (conormalBijective f d)

theorem conormalEquiv_tmul (d : P.Orientation) (b : B) (x : P.ideal.Cotangent) :
    letI _alg := f.toRingHom.toAlgebra
    conormalEquiv f d (b ⊗ₜ[A] x) =
      b • conormalMap f.toRingHom (map_le_iff_le_comap.mp f.map_ideal_le) x := by
  let alg := f.toRingHom.toAlgebra
  rw [conormalEquiv, LinearEquiv.ofBijective_apply, extend_tmul]

theorem conormalEquiv_eq (d t : P.Orientation) :
    conormalEquiv f d = conormalEquiv f t := by
  let alg := f.toRingHom.toAlgebra
  apply LinearEquiv.ext
  intro z
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b x => rw [conormalEquiv_tmul, conormalEquiv_tmul]

end Conormal

variable [IsNoetherianRing A]

/-- Paper: Complete II.3.8.1.2, p. 207. Invertibility survives extension to the
bounded prism, without any flatness assumption on the presentation. -/
theorem invertible (hP : P.IsTransversal)
    (d : P.Orientation) : Module.Invertible B (Line f hP) := by
  let alg := f.toRingHom.toAlgebra
  have := TateTransversalLine.invertible hP d
  exact inferInstanceAs (Module.Invertible B (B ⊗[A] hP.twist))

section Basis

private theorem tmulGen (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    Function.Surjective (fun b : B ↦ tmul f hP b e) := by
  let alg := f.toRingHom.toAlgebra
  exact tensorGen e (lift_bijective hP d he).surjective

/-- A specified lift of the oriented conormal gives a basis after extension. -/
theorem exists_basis_of_lift (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) :
    ∃ v : Module.Basis Unit B (Line f hP), v () = tmul f hP 1 e := by
  have := invertible f hP d
  let l := LinearMap.toSpanSingleton B (Line f hP) (tmul f hP 1 e)
  have hl : Function.Surjective l := by
    intro z
    obtain ⟨b, rfl⟩ := tmulGen f hP d he z
    exact ⟨b, (smul_tmul f hP b 1 e).trans (by rw [mul_one])⟩
  let E := LinearEquiv.ofBijective l (Module.Invertible.bijective_of_surjective hl)
  refine ⟨(Module.Basis.singleton Unit B).map E, ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul B (tmul f hP 1 e)

theorem nonempty_basis (hP : P.IsTransversal)
    (d : P.Orientation) : Nonempty (Module.Basis Unit B (Line f hP)) := by
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  exact ⟨(exists_basis_of_lift f hP d he).choose⟩

end Basis

section Reduction

/-- The first projection extended to the target, followed by the map of conormals. -/
def toConormal (hP : P.IsTransversal) (d : P.Orientation) : Line f hP →ₗ[B] Q.ideal.Cotangent :=
  letI _alg := f.toRingHom.toAlgebra
  (conormalEquiv f d).toLinearMap.comp ((projection hP).baseChange B)

theorem toConormal_tmul (hP : P.IsTransversal) (d : P.Orientation) (b : B) (x : hP.twist) :
    toConormal f hP d (tmul f hP b x) =
      b • conormalMap f.toRingHom (map_le_iff_le_comap.mp f.map_ideal_le) (projection hP x) := by
  let alg := f.toRingHom.toAlgebra
  exact conormalEquiv_tmul f d b (projection hP x)

private theorem toConormal_lift (hP : P.IsTransversal) (d : P.Orientation) {e : hP.twist}
    (he : projection hP e = P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩) (b : B) :
    let t := imageOrientation f d
    toConormal f hP d (tmul f hP b e) = b • Q.ideal.toCotangent ⟨t.gen, t.gen_mem⟩ := by
  rw [toConormal_tmul, he, conormalMap_class]
  rfl

theorem toConormal_surjective (hP : P.IsTransversal) (d : P.Orientation) :
    Function.Surjective (toConormal f hP d) := by
  obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
  intro y
  obtain ⟨b, rfl⟩ := classGen (imageOrientation f d) y
  exact ⟨tmul f hP b e, toConormal_lift f hP d he b⟩

theorem ker_toConormal (hP : P.IsTransversal) (d : P.Orientation) :
    LinearMap.ker (toConormal f hP d) = Q.ideal • (⊤ : Submodule B (Line f hP)) := by
  apply le_antisymm
  · obtain ⟨e, he⟩ := projection_surjective hP (P.ideal.toCotangent ⟨d.gen, d.gen_mem⟩)
    intro z hz
    obtain ⟨b, rfl⟩ := tmulGen f hP d he z
    rw [LinearMap.mem_ker, toConormal_lift f hP d he] at hz
    have hb := classAnn (imageOrientation f d) hz
    dsimp only
    rw [← mul_one b, ← smul_tmul]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  · refine Submodule.smul_le.mpr fun b hb x _ ↦ ?_
    rw [LinearMap.mem_ker, map_smul, Cotangent.smul_eq_zero_of_mem hb]

/-- Paper: Complete II.3.8.1.2, p. 207. The canonical reduction to the conormal
of the target prism. -/
def reduction (hP : P.IsTransversal) (d : P.Orientation) :
    (Line f hP ⧸ (Q.ideal • (⊤ : Submodule B (Line f hP)))) ≃ₗ[B ⧸ Q.ideal] Q.ideal.Cotangent :=
  LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    ((Submodule.quotEquivOfEq _ _ (ker_toConormal f hP d).symm).trans
      ((toConormal f hP d).quotKerEquivOfSurjective (toConormal_surjective f hP d)))

theorem reduction_mk (hP : P.IsTransversal) (d : P.Orientation) (z : Line f hP) :
    reduction f hP d (Submodule.Quotient.mk z) = toConormal f hP d z := by
  rw [reduction, LinearEquiv.extendScalarsOfSurjective_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem reduction_tmul (hP : P.IsTransversal) (d : P.Orientation) (b : B) (x : hP.twist) :
    reduction f hP d (Submodule.Quotient.mk (tmul f hP b x)) =
      b • conormalMap f.toRingHom (map_le_iff_le_comap.mp f.map_ideal_le)
        (TateTransversalLine.reduction hP d (Submodule.Quotient.mk x)) := by
  rw [reduction_mk, toConormal_tmul, TateTransversalLine.reduction_mk]

/-- Changing the orientation on the same presentation leaves the reduction unchanged. -/
theorem reduction_eq (hP : P.IsTransversal)
    (d t : P.Orientation) : reduction f hP d = reduction f hP t := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [reduction_mk, reduction_mk, toConormal, toConormal, conormalEquiv_eq f d t]

/-- When the target is itself transversal, the reduction recovers its first projection
under the scalar extension equivalence. -/
theorem reduction_transversal [IsNoetherianRing B] (hP : P.IsTransversal)
    (hQ : Q.IsTransversal) (d : P.Orientation) (t : Q.Orientation) (z : Line f hP) :
    letI _alg := f.toRingHom.toAlgebra
    reduction f hP d (Submodule.Quotient.mk z) =
      TateTransversalLine.reduction hQ t
        (Submodule.Quotient.mk (baseChange f hP hQ d z)) := by
  let alg := f.toRingHom.toAlgebra
  induction z using induction f hP with
  | pure b x =>
    exact (reduction_tmul f hP d b x).trans (reduction_baseChange f hP hQ d t b x).symm
  | add x y hx hy =>
    erw [map_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
      map_add, map_add, hx, hy]

end Reduction

section Change

variable {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C}
  {a : P.Hom R} {g : Q.Hom R}

private theorem tmul_smul (hQ : Q.IsTransversal) (b : B) (c : C) (x : hQ.twist) :
    tmul g hQ c (b • x) = g.toRingHom b • tmul g hQ c x := by
  let alg := g.toRingHom.toAlgebra
  rw [smul_tmul]
  exact (TensorProduct.smul_tmul b c x).symm

private def push (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) : hP.twist →ₛₗ[a.toRingHom] Line g hQ where
  toFun x := tmul g hQ 1 (twistMap u hP hQ x)
  map_add' x y := by
    let alg := g.toRingHom.toAlgebra
    rw [map_add]
    exact TensorProduct.tmul_add _ _ _
  map_smul' b x := by
    rw [map_smulₛₗ, tmul_smul, ← w, Prism.Hom.comp_toRingHom, RingHom.comp_apply]

private def changeMap (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) : Line a hP →ₗ[C] Line g hQ :=
  letI _alg := a.toRingHom.toAlgebra
  extend a.toRingHom (push hP u hQ w)

private theorem changeMap_tmul (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (c : C) (x : hP.twist) :
    changeMap hP u hQ w (tmul a hP c x) = tmul g hQ c (twistMap u hP hQ x) := by
  let alg := a.toRingHom.toAlgebra
  refine (extend_tmul a.toRingHom (push hP u hQ w) c x).trans ?_
  exact (smul_tmul g hQ c 1 _).trans (by rw [mul_one])

variable [IsNoetherianRing B]

private theorem changeMap_bijective (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (d : P.Orientation) :
    Function.Bijective (changeMap hP u hQ w) := by
  have := invertible a hP d
  have := invertible g hQ (imageOrientation u d)
  apply Module.Invertible.bijective_of_surjective
  intro z
  let alg := u.toRingHom.toAlgebra
  induction z using induction g hQ with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | pure c y =>
    obtain ⟨t, rfl⟩ := (baseChange u hP hQ d).surjective y
    induction t with
    | add x y hx hy =>
      obtain ⟨x, ex⟩ := hx
      obtain ⟨y, ey⟩ := hy
      refine ⟨x + y, ?_⟩
      rw [map_add, ex, ey, map_add]
      let algC := g.toRingHom.toAlgebra
      exact (TensorProduct.tmul_add _ _ _).symm
    | tmul b x =>
      refine ⟨g.toRingHom b • tmul a hP c x, ?_⟩
      rw [map_smul, changeMap_tmul, baseChange_tmul, tmul_smul]

/-- Paper: Complete II.3.8.1.2, p. 207. A morphism over the target between
Noetherian transversal presentations gives an equivalence of their lines. -/
def changePresentation (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (d : P.Orientation) :
    Line a hP ≃ₗ[C] Line g hQ :=
  LinearEquiv.ofBijective _ (changeMap_bijective hP u hQ w d)

theorem changePresentation_tmul (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (d : P.Orientation) (c : C) (x : hP.twist) :
    changePresentation hP u hQ w d (tmul a hP c x) = tmul g hQ c (twistMap u hP hQ x) :=
  changeMap_tmul hP u hQ w c x

theorem changePresentation_eq (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (d t : P.Orientation) :
    changePresentation hP u hQ w d = changePresentation hP u hQ w t := by
  apply LinearEquiv.ext
  intro z
  induction z using induction a hP with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | pure c x => rw [changePresentation_tmul, changePresentation_tmul]

theorem changePresentation_id (hP : P.IsTransversal) (d : P.Orientation) :
    changePresentation hP (Prism.Hom.id P) hP (Prism.Hom.comp_id a) d =
      LinearEquiv.refl C (Line a hP) := by
  apply LinearEquiv.ext
  intro z
  induction z using induction a hP with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | pure c x => rw [changePresentation_tmul, twistMap_id, LinearEquiv.refl_apply]

/-- The comparison for a composite agrees with the successive comparisons. -/
theorem changePresentation_comp (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    {D : Type*} [CommRing D] [DeltaRing p D] [IsNoetherianRing D]
    {S : Prism p D} {k : S.Hom R} (v : Q.Hom S) (hS : S.IsTransversal)
    (w : g.comp u = a) (s : k.comp v = g) (d : P.Orientation) (t : Q.Orientation) :
    (changePresentation hP u hQ w d).trans (changePresentation hQ v hS s t) =
      changePresentation hP (v.comp u) hS
        ((Prism.Hom.comp_assoc k v u).symm.trans (by rw [s, w])) d := by
  apply LinearEquiv.ext
  intro z
  induction z using induction a hP with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | pure c x =>
    rw [LinearEquiv.trans_apply, changePresentation_tmul, changePresentation_tmul,
      changePresentation_tmul, twistMap_comp u v hP hQ hS]

private theorem conormal_comp (u : P.Hom Q) (w : g.comp u = a) (x : P.ideal.Cotangent) :
    conormalMap g.toRingHom (map_le_iff_le_comap.mp g.map_ideal_le)
      (conormalMap u.toRingHom (map_le_iff_le_comap.mp u.map_ideal_le) x) =
    conormalMap a.toRingHom (map_le_iff_le_comap.mp a.map_ideal_le) x := by
  obtain ⟨y, rfl⟩ := P.ideal.toCotangent_surjective x
  rw [conormalMap_class, conormalMap_class, conormalMap_class]
  exact congrArg _ (Subtype.ext ((Prism.Hom.comp_apply g u y).symm.trans
    (congrArg (fun m : P.Hom R ↦ m y) w)))

private theorem reduce_twist (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (d : P.Orientation) (t : Q.Orientation) (x : hP.twist) :
    TateTransversalLine.reduction hQ t (Submodule.Quotient.mk (twistMap u hP hQ x)) =
      conormalMap u.toRingHom (map_le_iff_le_comap.mp u.map_ideal_le)
        (TateTransversalLine.reduction hP d (Submodule.Quotient.mk x)) := by
  let alg := u.toRingHom.toAlgebra
  have h := reduction_baseChange u hP hQ d t 1 x
  rwa [baseChange_tmul, one_smul, one_smul] at h

/-- The conormal square commutes on all classes, for independent orientations. -/
theorem reduction_changePresentation (hP : P.IsTransversal) (u : P.Hom Q) (hQ : Q.IsTransversal)
    (w : g.comp u = a) (d : P.Orientation) (t : Q.Orientation)
    (z : Line a hP) :
    reduction g hQ t (Submodule.Quotient.mk (changePresentation hP u hQ w d z)) =
      reduction a hP d (Submodule.Quotient.mk z) := by
  induction z using induction a hP with
  | add x y hx hy =>
    rw [map_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, map_add, map_add, hx, hy]
  | pure c x =>
    rw [changePresentation_tmul, reduction_tmul, reduction_tmul, reduce_twist hP u hQ d t,
      conormal_comp u w]

end Change

end Masullo.ADIV.PrimeComparison.TateBoundedLine
