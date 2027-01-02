module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Charts
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Frames

/-!
# The mixed diagonal on étale charts

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573).

For a base chart `c = (U, V, a)`, a fibre chart `(W, Q)` over `X_U` and a degree `b` the presentation
is `A[T_{i,v}, Z_{j,w}] → Γ(W)` with `0 ≤ i ≤ a`, `v ∈ V`, `0 ≤ j ≤ b`, `w ∈ Q`, `T_{i,v} ↦ f^*(v)|_W` and
`Z_{j,w} ↦ w`. The variables form a disjoint union, so a section which occurs both as `f^*(v)` and as
an element of `Q` gives different variables.

* `mixedFrame g f` is the functor `(c, (W, Q), b) ↦` (variables, kernel). Its arrows are the
  substitutions `T_{i,v} ↦ T_{θ(i), t^*v}`, `Z_{j,w} ↦ Z_{η(j), h^*w}`.
* `mixedLevels`, `mixedCompleted` are the rings `F^{a,b}/G_r` and their limits
  `D^{a,b}_{U,V;W,Q} = lim_r F^{a,b}/G_r`.
* `baseToMixed` is the inclusion of the `T`-variables. It gives the structure maps
  `structureLevel`, `structureCompleted` from the rings of the base chart, natural in all arrows.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

section Abstract

variable {B R S : Type*} [CommRing B] [CommRing R] [CommRing S] {σ τ : Type*}

private theorem eval_rename (c : B →+* R) (d : B →+* S) (x : σ → R) (y : τ → S) (φ : R →+* S)
    (ρ : σ → τ) (hc : φ.comp c = d) (h : ∀ i, y (ρ i) = φ (x i)) (p : MvPolynomial σ B) :
    MvPolynomial.eval₂Hom d y (MvPolynomial.rename ρ p) = φ (MvPolynomial.eval₂Hom c x p) := by
  have h : (MvPolynomial.eval₂Hom d y).comp (MvPolynomial.rename (R := B) ρ).toRingHom =
      φ.comp (MvPolynomial.eval₂Hom c x) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, ← hc]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', h]
  exact RingHom.congr_fun h p

private theorem eval_surjective (q : B →+* R) (hq : Function.Surjective q) (c : R →+* S)
    (x : σ → S) (hx : Function.Surjective (MvPolynomial.eval₂Hom c x)) :
    Function.Surjective (MvPolynomial.eval₂Hom (c.comp q) x) := by
  intro s
  obtain ⟨p, rfl⟩ := hx s
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective q hq p
  exact ⟨p, (MvPolynomial.eval₂_map q x c p).symm⟩

end Abstract

namespace MixedChart

section Functions

variable (M : MixedChart g f)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The pullback `v ↦ f^*(v)|_W` from `Γ(U)` to `Γ(W)`. -/
@[expose] def baseFunctions : M.base.U.left.unop ⟶ M.fibre.U.left.unop :=
  Spec.preimage (M.fibre.U.hom ≫ pullback.snd f M.base.U.hom)

/-- Characterizing lemma for `baseFunctions`. -/
theorem baseFunctions_map :
    Spec.map M.baseFunctions = M.fibre.U.hom ≫ pullback.snd f M.base.U.hom :=
  Spec.map_preimage _

/-- The pullback of functions is a map over `A₀`. -/
theorem baseFunctions_scalars :
    M.baseFunctions.hom.comp (chartScalars g M.base.U) =
      chartScalars (fibreStructure f M.base) M.fibre.U := by
  have h : CommRingCat.ofHom (chartScalars g M.base.U) ≫ M.baseFunctions =
      CommRingCat.ofHom (chartScalars (fibreStructure f M.base) M.fibre.U) := by
    apply Spec.map_injective
    rw [Spec.map_comp, chartScalars_map, chartScalars_map, baseFunctions_map]
    exact (Category.assoc _ _ _).trans
      (congrArg (M.fibre.U.hom ≫ ·) (fibreStructure_eq_snd f M.base).symm)
  exact congrArg CommRingCat.Hom.hom h

variable {M} {M' : MixedChart g f}

/-- Pullback of functions from the base commutes with the arrows of pairs. -/
theorem baseFunctions_naturality (s : M ⟶ M') :
    M.baseFunctions ≫ s.pull = s.base.base.left.unop ≫ M'.baseFunctions := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, baseFunctions_map, baseFunctions_map]
  have h := congrArg (· ≫ pullback.snd f M.base.U.hom) s.w
  exact (Category.assoc _ _ _).symm.trans (h.trans ((Category.assoc _ _ _).trans
    ((congrArg (M'.fibre.U.hom ≫ ·) (fibreSourceMap_snd f s.base)).trans
      (Category.assoc _ _ _).symm)))

/-- The map of rings of an arrow of pairs is a map over `A₀`. -/
theorem pull_scalars (s : M ⟶ M') :
    s.pull.hom.comp (chartScalars (fibreStructure f M.base) M.fibre.U) =
      chartScalars (fibreStructure f M'.base) M'.fibre.U := by
  rw [← baseFunctions_scalars, ← baseFunctions_scalars, ← chartScalars_comp g s.base.base,
    ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  exact congrArg (fun q => (CommRingCat.Hom.hom q).comp (chartScalars g M.base.U))
    (baseFunctions_naturality s)

end Functions

section Presentation

variable (M : MixedChart g f) (a b : ℕ)

/-- Paper: Complete Equation (II.3.5.2.1), p. 187. The variables `T_{i,v}`, `0 ≤ i ≤ a`, `v ∈ V`, and
`Z_{j,w}`, `0 ≤ j ≤ b`, `w ∈ Q`, as a disjoint union. -/
@[expose] def Variables : Type u := M.base.Variables a ⊕ M.fibre.Variables b

/-- Paper: Complete Equation (II.3.5.2.1), p. 187. The images `T_{i,v} ↦ f^*(v)|_W` and
`Z_{j,w} ↦ w` of the variables. -/
@[expose] def generator : M.Variables a b → M.fibre.U.left.unop :=
  Sum.elim (fun i => M.baseFunctions i.2.val) (fun j => j.2.val)

/-- Paper: Complete Equation (II.3.5.2.1), p. 187. The presentation `P^{a,b} → S = Γ(W)`. -/
@[expose] def evaluation : MvPolynomial (M.Variables a b) A →+* M.fibre.U.left.unop :=
  MvPolynomial.eval₂Hom
    ((chartScalars (fibreStructure f M.base) M.fibre.U).comp (Ideal.Quotient.mk G.I))
    (M.generator a b)

/-- The value of the presentation on scalars. -/
theorem evaluation_C (x : A) : M.evaluation a b (MvPolynomial.C x) =
    chartScalars (fibreStructure f M.base) M.fibre.U (Ideal.Quotient.mk G.I x) :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The value of the presentation on a variable. -/
theorem evaluation_X (i : M.Variables a b) :
    M.evaluation a b (MvPolynomial.X i) = M.generator a b i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The inclusion of the `T`-variables. -/
@[expose] def inBase : M.base.Variables a → M.Variables a b := Sum.inl

/-- The inclusion of the `Z`-variables. -/
@[expose] def inFibre : M.fibre.Variables b → M.Variables a b := Sum.inr

/-- The presentation restricted to the `T`-variables is the one of the base chart, followed by the
pullback of functions. -/
theorem evaluation_inBase (x : MvPolynomial (M.base.Variables a) A) :
    M.evaluation a b (MvPolynomial.rename (M.inBase a b) x) =
      M.baseFunctions (M.base.evaluation a x) :=
  eval_rename _ _ _ _ M.baseFunctions.hom (M.inBase a b)
    ((RingHom.comp_assoc _ _ _).symm.trans
      (congrArg (RingHom.comp · (Ideal.Quotient.mk G.I)) M.baseFunctions_scalars))
    (fun _ => rfl) x

/-- The presentation restricted to the `Z`-variables is the one of the fibre chart. -/
theorem evaluation_inFibre (x : MvPolynomial (M.fibre.Variables b) A) :
    M.evaluation a b (MvPolynomial.rename (M.inFibre a b) x) = M.fibre.evaluation b x :=
  eval_rename _ _ _ _ (RingHom.id M.fibre.U.left.unop) (M.inFibre a b) (RingHom.id_comp _) (fun _ => rfl) x

/-- Paper: Complete Equation (II.3.5.2.1), p. 187. The presentation is surjective, already on the
`Z`-variables of one vertex. -/
theorem evaluation_surjective : Function.Surjective (M.evaluation a b) := by
  intro y
  obtain ⟨x, hx⟩ := eval_surjective (Ideal.Quotient.mk G.I) Ideal.Quotient.mk_surjective _ _
    M.fibre.generates y
  refine ⟨MvPolynomial.rename (fun q => M.inFibre a b ((0 : Fin (b + 1)), q)) x, ?_⟩
  exact (eval_rename _ _ _ _ (RingHom.id M.fibre.U.left.unop)
    (fun q => M.inFibre a b ((0 : Fin (b + 1)), q))
    (RingHom.id_comp _) (fun _ => rfl) x).trans hx

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The ideal of the mixed immersion of `W`. -/
@[expose] def kernel : Ideal (MvPolynomial (M.Variables a b) A) := RingHom.ker (M.evaluation a b)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The inclusion of the `T`-variables preserves the
presentation ideals. -/
theorem base_le_kernel : M.base.kernel a ≤
    (M.kernel a b).comap (MvPolynomial.rename (R := A) (M.inBase a b)) := fun x hx =>
  (M.evaluation_inBase a b x).trans
    ((congrArg M.baseFunctions.hom hx).trans (map_zero M.baseFunctions.hom))

/-- The inclusion of the `Z`-variables preserves the presentation ideals. -/
theorem fibre_le_kernel : M.fibre.kernel b ≤
    (M.kernel a b).comap (MvPolynomial.rename (R := A) (M.inFibre a b)) := fun x hx =>
  (M.evaluation_inFibre a b x).trans hx

/-- The ideal `I` lies in the kernel of the mixed presentation. -/
theorem ideal_le_kernel :
    G.I.map (algebraMap A (MvPolynomial (M.Variables a b) A)) ≤ M.kernel a b := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change M.evaluation a b (MvPolynomial.C x) = 0
  rw [evaluation_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The variables and the ideal of the mixed
presentation. -/
@[expose] def frame : Frame G := ⟨M.Variables a b, M.kernel a b, M.ideal_le_kernel a b⟩

end Presentation

section Substitution

variable {M M' M'' : MixedChart g f} {a a' a'' b b' b'' : SimplexCategory}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The substitution `T_{i,v} ↦ T_{θ(i), t^*v}`,
`Z_{j,w} ↦ Z_{η(j), h^*w}` of an arrow of pairs and maps `θ`, `η` of the two simplicial degrees. -/
@[expose] def substitute (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    M.Variables a.len b.len → M'.Variables a'.len b'.len :=
  Sum.map (Chart.substitute s.base θ)
    (fun j => (η.toOrderHom j.1, ⟨s.pull j.2.val, s.labels _ j.2.property⟩))

/-- Substitution is compatible with the presentations. -/
theorem evaluation_substitute (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') (x) :
    M'.evaluation a'.len b'.len (MvPolynomial.rename (substitute s θ η) x) =
      s.pull (M.evaluation a.len b.len x) := by
  refine eval_rename _ _ _ _ s.pull.hom (substitute s θ η)
    ((RingHom.comp_assoc _ _ _).symm.trans
      (congrArg (RingHom.comp · (Ideal.Quotient.mk G.I)) (pull_scalars s))) (fun i => ?_) x
  rcases i with i | j
  · exact (ConcreteCategory.congr_hom (baseFunctions_naturality s) i.2.val).symm
  · rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Substitution preserves the presentation ideals. -/
theorem kernel_substitute (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    M.kernel a.len b.len ≤ (M'.kernel a'.len b'.len).comap
      (MvPolynomial.rename (R := A) (substitute s θ η)) := by
  intro x hx
  change M'.evaluation a'.len b'.len (MvPolynomial.rename _ x) = 0
  rw [evaluation_substitute, show M.evaluation a.len b.len x = 0 from hx, map_zero]

/-- The substitution as a map of frames. -/
@[expose] def frameHom (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    M.frame a.len b.len ⟶ M'.frame a'.len b'.len :=
  ⟨substitute s θ η, kernel_substitute s θ η⟩

end Substitution

end MixedChart

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The mixed presentations
`((U, V; W, Q), [a], [b]) ↦ P^{a,b} → Γ(W)`, with all substitutions. -/
@[expose] def mixedFrame : (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ Frame G where
  obj i := i.1.1.frame i.1.2.len i.2.len
  map s := MixedChart.frameHom s.1.1 s.1.2 s.2
  map_id _ := Frame.hom_ext (funext fun i => by rcases i with i | j <;> rfl)
  map_comp _ _ := Frame.hom_ext (funext fun i => by rcases i with i | j <;> rfl)

variable (g) in
/-- Paper: Complete Definition II.1.6.1.1, p. 155. The presentations of the base charts. -/
@[expose] def baseFrame : Chart g × SimplexCategory ⥤ Frame G where
  obj i := ⟨i.1.Variables i.2.len, i.1.kernel i.2.len, i.1.ideal_le_kernel i.2.len⟩
  map s := ⟨Chart.substitute s.1 s.2, Chart.kernel_substitute s.1 s.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (g f) in
/-- The base chart with its simplicial degree of a mixed index. -/
@[expose] def baseIndex :
    (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ Chart g × SimplexCategory :=
  CategoryTheory.Prod.fst _ _ ⋙ Functor.prod (MixedChart.baseProjection g f) (𝟭 _)

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The inclusion of the `T`-variables preserves the
presentation ideals, naturally in all substitutions. -/
@[expose] def baseToMixed : baseIndex g f ⋙ baseFrame g ⟶ mixedFrame g f where
  app i := ⟨i.1.1.inBase i.1.2.len i.2.len, i.1.1.base_le_kernel i.1.2.len i.2.len⟩
  naturality _ _ _ := Frame.hom_ext rfl

/-! ### The rings -/

section Rings

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The rings `F^{a,b}/G_r` of the mixed diagonal,
functorially in the base chart, the fibre chart, the two simplicial degrees and the order. -/
@[expose] def mixedLevels :
    ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (mixedFrame g f) (𝟭 _) ⋙ frameLevels N k

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The value of `mixedLevels`. -/
theorem mixedLevels_obj (M : MixedChart g f) (a b : SimplexCategory) (r : ℕ+ᵒᵈ) :
    (mixedLevels g f N k).obj (((M, a), b), r) =
      FrameLevel N k (M.frame a.len b.len) (OrderDual.ofDual r) := by rfl

variable (g) in
/-- The rings `B^a_{U,V,r}` of the base charts are those of the site `𝒫_fac(Y/A)`. -/
theorem baseFrame_levels :
    Functor.prod (baseFrame g) (𝟭 _) ⋙ frameLevels N k = levelFunctor g N k := by rfl

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. At every order `r` the inclusion of the
`T`-variables gives a ring map `B^a_{U,V,r} → F^{a,b}/G_r`, natural in all arrows. -/
@[expose] def structureLevel :
    Functor.prod (baseIndex g f) (𝟭 _) ⋙ levelFunctor g N k ⟶ mixedLevels g f N k :=
  Functor.whiskerRight (NatTrans.prod (baseToMixed g f) (𝟙 (𝟭 ℕ+ᵒᵈ))) (frameLevels N k)

variable (g) in
/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The rings `D^a_{U,V} = lim_r B^a_{U,V,r}` of the base
charts. For `c = (U, V, a)` the value is the ring `D_c` of Definition II.3.5.2.1. -/
@[expose] def baseCompleted : Chart g × SimplexCategory ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj (levelFunctor g N k) ⋙ lim

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The rings `D^{a,b}_{U,V;W,Q} = lim_r F^{a,b}/G_r` with
all substitutions. -/
@[expose] def mixedCompleted :
    (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj (mixedLevels g f N k) ⋙ lim

variable (g f) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. "Inclusion of the `T`-variables induces a map from
`D_c`": the map `D_c → D^{a,b}_{U,V;W,Q}`, natural in all arrows. -/
@[expose] def structureCompleted :
    baseIndex g f ⋙ baseCompleted g N k ⟶ mixedCompleted g f N k :=
  Functor.whiskerRight (Functor.curry.map (structureLevel g f N k)) lim

end Rings

end Masullo.PartII.Chapter3.EtaleMixed
