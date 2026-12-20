module

public import Masullo.AppendixA.AffineDiagram.CoherentUnit
public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Masullo.AppendixA.Derived.CompletionModel
public import Mathlib.CategoryTheory.Functor.OfSequence
import Masullo.AppendixA.AffineDiagram.CompletedDiagram_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, p. 51: Proposition 4.2.16, the completed affine diagram.

`𝒬 = R lim_m 𝒬_m` is formed concretely from a strict model `K : KanModel Ch` of Proposition 4.2.12:
the levels `𝒬_m` are restricted along `Ŝ → S_m`, the strict transitions of `K` make them a tower
`ℕᵒᵖ → Fun(𝒞, Ch(Ŝ))`, and the derived inverse limit is the Milnor mapping cocone
`fib(1 − shift : ∏_m 𝒬_m → ∏_m 𝒬_m)` taken objectwise, as in Definition 2.4.1 (`Sec2f`). Limits in
the functor category are computed objectwise, as in the printed proof.

Deviation (whole file): the printed limit is taken in `Fun(N𝒞, D_∞(Ŝ))`. We take the Milnor
cocone of the strict tower of cochain functors (which models the homotopy limit and keeps all
compatibilities under composition at the cochain level) and record its image in `D(Ŝ)`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### The base change `Ŝ → S_m` -/

section Sec4nA

open scoped Pointwise

private theorem sec4n_a_evalₐ_eq_zero_iff (m : ℕ) (x : Sh) :
    AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x = 0 ↔
      x ∈ Ideal.span {algebraMap S Sh h ^ m} := by
  have hfg : (Ideal.span (Set.singleton h) : Ideal S).FG :=
    ⟨{h}, by rw [Finset.coe_singleton]; rfl⟩
  have h1 : AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x = 0 ↔
      AdicCompletion.eval (Ideal.span (Set.singleton h)) S m x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval _ x (by simp), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (by simp), hx, map_zero]
  have hk := AdicCompletion.pow_smul_top_eq_ker_eval (M := S) (n := m) hfg
  have hpow : (Ideal.span (Set.singleton h) : Ideal S) ^ m = Ideal.span {h ^ m} :=
    Ideal.span_singleton_pow h m
  have he : (Ideal.span (Set.singleton h) : Ideal S) ^ m • (⊤ : Submodule S Sh) =
      h ^ m • (⊤ : Submodule S Sh) := by
    rw [hpow, Submodule.ideal_span_singleton_smul]
  rw [h1, ← LinearMap.mem_ker, ← hk, he, Ideal.mem_span_singleton',
    ← map_pow, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, by rw [mul_comm, Algebra.smul_def]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, by rw [mul_comm, Algebra.smul_def]⟩

end Sec4nA

section Base

/-- Paper: Complete Proposition A.4.2.18, p. 521. The reduction `Ŝ = ℤ[[h]] → S_m`, evaluation of the
`h`-adic completion at level `m`. -/
@[expose] def shToSm (m : ℕ) : Sh →+* Sm m :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).toRingHom.comp
    (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m).toRingHom

/-- Paper: Complete Proposition A.4.2.18, p. 521. `shToSm` is compatible with the structure maps from `S`. -/
theorem shToSm_algebraMap (m : ℕ) (s : S) :
    shToSm m (algebraMap S Sh s) = algebraMap S (Sm m) s := by
  change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
    (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m (algebraMap S Sh s)) =
      Ideal.Quotient.mk (Ideal.span {h ^ m}) s
  rw [AlgHom.commutes]
  rfl

/-- Paper: Complete Proposition A.4.2.18, p. 521. The reductions are compatible with the precision steps:
`Ŝ → S_{m+1} → S_m` is `Ŝ → S_m`. -/
theorem shToSm_step (m : ℕ) : shToSm m = (smStep m).comp (shToSm (m + 1)) := by
  ext x
  induction x using AdicCompletion.induction_on with
  | _ f =>
    change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
        (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m (AdicCompletion.mk _ _ f)) =
      smStep m (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h (m + 1))
        (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) (m + 1) (AdicCompletion.mk _ _ f)))
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk (Ideal.span {h ^ m}) (f m) =
      Ideal.Quotient.mk (Ideal.span {h ^ m}) (f (m + 1))
    have hf := AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_succ m) f
    rw [Submodule.Quotient.eq] at hf
    have hf' := neg_mem hf
    rw [neg_sub] at hf'
    have hf'' : f m - f (m + 1) ∈ Ideal.span (Set.singleton h) ^ m := by
      simpa only [smul_eq_mul, Ideal.mul_top] using hf'
    have key : Ideal.span {h ^ m} = Ideal.span (Set.singleton h) ^ m :=
      (Ideal.span_singleton_pow h m).symm
    rw [Ideal.Quotient.eq, key]
    exact hf''

/-- Paper: Complete Proposition A.4.2.18, p. 521. Non-vacuity: `Ŝ → S_m` is surjective with kernel `(hᵐ)`. -/
theorem shToSm_witness (m : ℕ) : Function.Surjective (shToSm m) ∧
    RingHom.ker (shToSm m) = Ideal.span {algebraMap S Sh h ^ m} := by
  have hx : ∀ x : Sh, shToSm m x = Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
      (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x) := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, hxy⟩ := AdicCompletion.surjective_evalₐ (Ideal.span (Set.singleton h)) m
      ((Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).symm y)
    exact ⟨x, (hx x).trans ((congrArg _ hxy).trans (RingEquiv.apply_symm_apply _ _))⟩
  · ext x
    rw [RingHom.mem_ker, ← sec4n_a_evalₐ_eq_zero_iff]
    constructor
    · intro h0
      exact (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).injective
        (((hx x).symm.trans h0).trans (map_zero _).symm)
    · intro h0
      exact (hx x).trans ((congrArg _ h0).trans (map_zero _))

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The derived reduction `− ⊗^L_Ŝ S_m`. -/
@[expose] def derivedReduction (m : ℕ) :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} (Sm m)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).functor

/-- Paper: Complete Proposition A.4.2.18, p. 521. Restriction of scalars along `Ŝ → S_m` of `ℤ`-indexed
complexes ("we first restrict each `𝒬_m` along `Ŝ → S_m`"). -/
@[expose] def resShZ (m : ℕ) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ModuleCat.restrictScalars (shToSm m)).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Proposition A.4.2.18, p. 521. Termwise extension of scalars `S_m ⊗_Ŝ (−)` of `ℤ`-indexed
complexes. -/
@[expose] def extShZ (m : ℕ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapHomologicalComplex (.up ℤ)

section Sec4nB

private theorem sec4n_b_exists_ext (m : ℕ) {M : ModuleCat.{0} Sh} {N : ModuleCat.{0} (Sm m)}
    (β : M ⟶ (ModuleCat.restrictScalars (shToSm m)).obj N) :
    ∃ a : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).obj M ⟶ N,
      ∀ x : M, a ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = β x :=
  ⟨(ModuleCat.extendScalars (shToSm m)).map β ≫
    (ModuleCat.extendRestrictScalarsAdj (shToSm m)).counit.app N, fun x ↦
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (shToSm m) N (β x)⟩

end Sec4nB

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("induces the morphism (A.4.2.30) by adjunction"). The
transpose `S_m ⊗_Ŝ X → Y`, `s ⊗ x ↦ s · π(x)`, of a map `π : X → Y` of complexes of
`Ŝ`-modules into a complex of `S_m`-modules. -/
theorem exists_extTranspose (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) :
    ∃! ψ : (extShZ m).obj X ⟶ Y, ∀ (n : ℤ) (x : X.X n),
      ψ.f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = π.f n x := by
  choose a ha using fun n : ℤ ↦ sec4n_b_exists_ext m (M := X.X n) (N := Y.X n) (π.f n)
  refine ⟨{ f := a, comm' := fun i j _ ↦ ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_ },
    ha, fun ψ hψ ↦ HomologicalComplex.hom_ext _ _ fun n ↦
      ModuleCat.ExtendScalars.hom_ext fun x ↦ (hψ n x).trans (ha n x).symm⟩
  have h1 : (a i ≫ Y.d i j) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = Y.d i j (π.f i x) :=
    congrArg (fun z ↦ Y.d i j z) (ha i x)
  have h2 : (((extShZ m).obj X).d i j ≫ a j) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
      π.f j (X.d i j x) := ha j (X.d i j x)
  have h3 : π.f j (X.d i j x) = Y.d i j (π.f i x) :=
    (congrArg (fun g : X.X i ⟶ ((resShZ m).obj Y).X j ↦ g x) (π.comm i j)).symm
  exact h1.trans (h3.symm.trans h2.symm)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The adjoint transpose of a map into a restriction. -/
def extTranspose (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) :
    (extShZ m).obj X ⟶ Y :=
  (exists_extTranspose m π).exists.choose

/-- Paper: Complete Proposition A.4.2.18, p. 521. `extTranspose` is `1 ⊗ x ↦ π(x)`. -/
theorem extTranspose_spec (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) (n : ℤ) (x : X.X n) :
    (extTranspose m π).f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = π.f n x :=
  (exists_extTranspose m π).exists.choose_spec n x

/-- Paper: Complete Proposition A.4.2.18, p. 521. Restriction along `S_{m+1} → S_m` followed by restriction
along `Ŝ → S_{m+1}` is restriction along `Ŝ → S_m`. -/
@[expose] def resStepShIso (m : ℕ) : resStepZ m ⋙ resShZ (m + 1) ≅ resShZ m :=
  Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp' (shToSm (m + 1)) (smStep m) (shToSm m) (shToSm_step m)).symm
    (.up ℤ)

end Base

/-! ### The Milnor homotopy limit of a tower -/

section Sec4nMilnorHelpers

private theorem sec4n_cone_map_id {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (a : K ⟶ K) (b : L ⟶ L) (ha : a = 𝟙 K) (hb : b = 𝟙 L)
    (comm : φ ≫ b = a ≫ φ) : CochainComplex.mappingCone.map φ φ a b comm = 𝟙 _ := by
  subst ha hb
  exact CochainComplex.mappingCone.map_id φ

private theorem sec4n_cone_map_comp {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (φ₃ : K₃ ⟶ L₃)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (a' : K₂ ⟶ K₃) (b' : L₂ ⟶ L₃) (c : K₁ ⟶ K₃) (d : L₁ ⟶ L₃)
    (hc : c = a ≫ a') (hd : d = b ≫ b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₂ ≫ b' = a' ≫ φ₃) (comm'' : φ₁ ≫ d = c ≫ φ₃) :
    CochainComplex.mappingCone.map φ₁ φ₃ c d comm'' =
      CochainComplex.mappingCone.map φ₁ φ₂ a b comm ≫
        CochainComplex.mappingCone.map φ₂ φ₃ a' b' comm' := by
  subst hc hd
  exact CochainComplex.mappingCone.map_comp φ₁ φ₂ φ₃ a b comm a' b' comm'

end Sec4nMilnorHelpers

section Milnor

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The product `∏_m X_m` of a tower. -/
@[expose] def towerProd (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  ∏ᶜ fun m : ℕ ↦ X.obj (Opposite.op m)

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29), with Definition 2.4.1, p. 9. The
endomorphism `1 − shift` of `∏_m X_m`, `(x_m)_m ↦ (x_m − t(x_{m+1}))_m`, whose mapping fiber is the
derived inverse limit. -/
@[expose] def towerShift (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    towerProd X ⟶ towerProd X :=
  Pi.lift fun m ↦ Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) m -
    Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) (m + 1) ≫ X.map (homOfLE (Nat.le_succ m)).op

/-- Paper: Complete Proposition A.4.2.18, p. 521. `1 − shift` is natural in the tower. -/
theorem towerShift_naturality {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y) :
    towerShift X ≫ Limits.Pi.map (fun m : ℕ ↦ α.app (Opposite.op m)) =
      Limits.Pi.map (fun m : ℕ ↦ α.app (Opposite.op m)) ≫ towerShift Y := by
  apply Limits.Pi.hom_ext
  intro m
  dsimp only [towerShift, towerProd]
  simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Preadditive.sub_comp,
    Preadditive.comp_sub, Limits.Pi.lift_comp_π_assoc, Limits.Pi.map_π_assoc, α.naturality]

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The Milnor model
`R lim_m X_m = fib(1 − shift)` of the derived inverse limit of a tower. -/
@[expose] def milnor (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  CochainComplex.mappingCocone (towerShift X)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The map of Milnor limits induced by a map of towers. -/
@[expose] def milnorMap {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y) :
    milnor X ⟶ milnor Y :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m)) (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
    (towerShift_naturality α))

/-- Paper: Complete Proposition A.4.2.18, p. 521. Milnor limits preserve identities. -/
theorem milnorMap_id (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    milnorMap (𝟙 X) = 𝟙 (milnor X) :=
  (congrArg (fun f ↦ (shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map f)
    (sec4n_cone_map_id (towerShift X)
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (𝟙 X) (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (𝟙 X) (Opposite.op m))
      Limits.Pi.map_id Limits.Pi.map_id (towerShift_naturality (𝟙 X)))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- Paper: Complete Proposition A.4.2.18, p. 521. Milnor limits preserve composition. -/
theorem milnorMap_comp {X Y Z : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y)
    (β : Y ⟶ Z) : milnorMap (α ≫ β) = milnorMap α ≫ milnorMap β :=
  (congrArg (fun f ↦ (shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map f)
    (sec4n_cone_map_comp (towerShift X) (towerShift Y) (towerShift Z)
      (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ β.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ β.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (α ≫ β) (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (α ≫ β) (Opposite.op m))
      (Limits.Pi.map_comp_map _ _).symm (Limits.Pi.map_comp_map _ _).symm
      (towerShift_naturality α) (towerShift_naturality β) (towerShift_naturality (α ≫ β)))).trans
    (CategoryTheory.Functor.map_comp _ _ _)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The Milnor limit as a functor on towers. -/
@[expose] def milnorFunctor :
    (ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj := milnor
  map := milnorMap
  map_id := milnorMap_id
  map_comp := milnorMap_comp

/-- Paper: Complete Proposition A.4.2.18, p. 521. The projection `R lim_n X_n → X_m` of the limit to a level
of the tower. -/
@[expose] def milnorProj (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (m : ℕ) :
    milnor X ⟶ X.obj (Opposite.op m) :=
  CochainComplex.mappingCocone.fst (towerShift X) ≫ Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) m

end Milnor

/-! ### Proposition 4.2.16 -/

section Completed

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The level `𝒬_m` restricted along `Ŝ → S_m`. -/
@[expose] def levelSh (m : ℕ) : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ := K.G m ⋙ resShZ m

/-- Paper: Complete Proposition A.4.2.18, p. 521. The strict transitions of the tower of restricted levels,
"the ones just constructed by (4.2.21)". -/
@[expose] def stepSh (m : ℕ) : levelSh K (m + 1) ⟶ levelSh K m :=
  Functor.whiskerRight (K.step m) (resShZ (m + 1)) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (K.G m) (resStepShIso m).hom

/-- Paper: Complete Proposition A.4.2.18, p. 521. The tower `(𝒬_m)_m` in `Fun(𝒞, Ch(Ŝ))`. -/
@[expose] def towerSh : ℕᵒᵖ ⥤ (AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :=
  Functor.ofOpSequence (stepSh K)

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The cochain-level completed diagram
`R lim_m 𝒬_m : 𝒞 → Ch(Ŝ)`, the Milnor limit taken objectwise. -/
@[expose] def completedCh : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (towerSh K).flip ⋙ milnorFunctor

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The completed affine diagram
`𝒬 = R lim_m 𝒬_m : 𝒞 → D(Ŝ)`. -/
@[expose] def completedDiagram : AffObj ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  completedCh K ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.4.2.18, p. 521. The projection of the limiting diagram to the level `m`. -/
@[expose] def completedProj (m : ℕ) (R : AffObj) :
    (completedCh K).obj R ⟶ (resShZ m).obj ((K.G m).obj R) :=
  milnorProj ((towerSh K).flip.obj R) m

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The comparison
`𝒬(R) ⊗^L_Ŝ S_m → 𝒬_m(R)` induced by the projection by adjunction: derived reduction, the
comparison with termwise reduction, and the transpose of the projection. -/
@[expose] def reductionMap (m : ℕ) (R : AffObj) :
    (derivedReduction m).obj ((completedDiagram K).obj R) ⟶ (qm K m).obj R :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).comparison.app
      ((completedCh K).obj R) ≫
    DerivedCategory.Q.map (extTranspose m (completedProj K m R))

section Sec4nC1

open CochainComplex HomComplex in
private theorem sec4n_c_fst_nat {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫ CochainComplex.mappingCocone.fst φ₂ =
      CochainComplex.mappingCocone.fst φ₁ ≫ a := by
  ext p : 1
  have hf : ∀ {K L : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : K ⟶ L),
      (mappingCocone.fst φ).f p = (mappingCone.fst φ).1.v (p + -1) p (by lia) := by
    intro K L φ
    simp only [mappingCocone.fst, Int.reduceNeg, HomologicalComplex.neg_f_apply,
      shiftFunctor_obj_X', Cocycle.homOf_f, Cocycle.leftShift_coe,
      Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by lia), shiftFunctor_obj_X, mul_zero,
      Int.reduceSub, mul_neg, neg_mul, one_mul, neg_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, EuclideanDomain.div_self, zero_add, Int.negOnePow_one,
      shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      Units.neg_smul, one_smul]
    rfl
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫ (mappingCocone.fst φ₂).f p =
    (mappingCocone.fst φ₁).f p ≫ a.f p
  rw [hf φ₁, hf φ₂]
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia)
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_fst_v,
      Category.comp_id]
    exact (mappingCone.inl_v_fst_v_assoc φ₁ p (p + -1) (by lia) (a.f p)).symm
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v, comp_zero]
    exact ((mappingCone.inr_f_fst_v_assoc φ₁ (p + -1) p (by lia) (a.f p)).trans zero_comp).symm

end Sec4nC1

section Sec4nC2

private theorem sec4n_c_proj_nat (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (completedCh K).map f ≫ completedProj K m R₂ =
      completedProj K m R₁ ≫ (resShZ m).map ((K.G m).map f) := by
  have h1 := sec4n_c_fst_nat (towerShift ((towerSh K).flip.obj R₁))
    (towerShift ((towerSh K).flip.obj R₂))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (towerShift_naturality ((towerSh K).flip.map f))
  have h2 : (completedCh K).map f ≫ completedProj K m R₂ =
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map _ _
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (towerShift_naturality ((towerSh K).flip.map f))) ≫
        CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₂))) ≫
        Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m :=
    (Category.assoc _ _ _).symm
  refine h2.trans ((congrArg (· ≫ Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m)
    h1).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₁)) ≫ ·)
    (Limits.Pi.map_π _ m)).trans ?_
  exact (Category.assoc _ _ _).symm

private theorem sec4n_c_ext_nat (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (extShZ m).map ((completedCh K).map f) ≫ extTranspose m (completedProj K m R₂) =
      extTranspose m (completedProj K m R₁) ≫ (K.G m).map f := by
  refine (exists_extTranspose m
    (completedProj K m R₁ ≫ (resShZ m).map ((K.G m).map f))).unique ?_ ?_
  · intro n x
    have h1 : ((extShZ m).map ((completedCh K).map f)).f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
        ((1 : Sm m) ⊗ₜ[Sh, shToSm m] (((completedCh K).map f).f n x)) := rfl
    have h2 := congrArg (fun g ↦ g.f n x) (sec4n_c_proj_nat K m f)
    exact (congrArg (fun y ↦ (extTranspose m (completedProj K m R₂)).f n y) h1).trans
      ((extTranspose_spec m (completedProj K m R₂) n _).trans h2)
  · intro n x
    exact congrArg (fun y ↦ ((K.G m).map f).f n y)
      (extTranspose_spec m (completedProj K m R₁) n x)

end Sec4nC2

/-- Paper: Complete Proposition A.4.2.18, p. 521. The comparison (A.4.2.30) is natural on `𝒞`. -/
theorem reductionMap_naturality (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (completedDiagram K ⋙ derivedReduction m).map f ≫ reductionMap K m R₂ =
      reductionMap K m R₁ ≫ (qm K m).map f := by
  have hnat := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
    (shToSm m)).comparison.naturality ((completedCh K).map f)
  have hQ : DerivedCategory.Q.map ((extShZ m).map ((completedCh K).map f)) ≫
      DerivedCategory.Q.map (extTranspose m (completedProj K m R₂)) =
      DerivedCategory.Q.map (extTranspose m (completedProj K m R₁)) ≫
        DerivedCategory.Q.map ((K.G m).map f) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sec4n_c_ext_nat K m f]
  unfold reductionMap
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQ).trans (Category.assoc _ _ _).symm)

section DerivedCompleteness

local notation "Ih" => (Ideal.span (Set.singleton h))
private def sw340_r31_restrictBase : ModuleCat.{0} Sh ⥤ ModuleCat.{0} S :=
  ModuleCat.restrictScalars (algebraMap S Sh)

local notation "U" => sw340_r31_restrictBase
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Every term of a finite level has nilpotent parameter action after restriction to S. -/
private theorem sw340_r31_complete_term (m : ℕ) (M : ModuleCat.{0} (Sm m)) :
    IsDerivedCompleteModule Ih ((U).obj ((ModuleCat.restrictScalars (shToSm m)).obj M)) := by
  let N := (U).obj ((ModuleCat.restrictScalars (shToSm m)).obj M)
  rw [DerivedCompleteRecurrence.isDerivedCompleteModule_iff_forall_bijective_recurrence]
  intro r hr
  apply (DerivedCompleteRecurrence.isIso_oneSubSmulShift_moduleCat_iff N r).mp
  rw [← isDerivedCompleteAt_iff_isIso]
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨m, ?_⟩
  ext1
  rw [smul_id_pow, End.zero_asHom]
  apply ModuleCat.hom_ext
  ext y
  have hz : algebraMap S (Sm m) (r ^ m) = 0 := by
    rw [← RingHom.mem_ker, ker_algebraMap_Sm, ← Ideal.span_singleton_pow]
    exact Ideal.pow_mem_pow hr m
  have hy : shToSm m (algebraMap S Sh (r ^ m)) • (show M from y) = (0 : M) := by
    rw [shToSm_algebraMap, hz, zero_smul]
  exact hy

private theorem sw340_r31_complete_prod (X Y : ModuleCat.{0} S)
    (hX : IsDerivedCompleteModule Ih X) (hY : IsDerivedCompleteModule Ih Y) :
    IsDerivedCompleteModule Ih (ModuleCat.of S (X × Y)) := by
  rw [DerivedCompleteRecurrence.isDerivedCompleteModule_iff_forall_bijective_recurrence] at hX hY ⊢
  intro r hr
  have hx := hX r hr
  have hy := hY r hr
  constructor
  · intro a b hab
    have h₁ := hx.injective (funext fun n ↦ congrArg Prod.fst (congrFun hab n))
    have h₂ := hy.injective (funext fun n ↦ congrArg Prod.snd (congrFun hab n))
    exact funext fun n ↦ Prod.ext (congrFun h₁ n) (congrFun h₂ n)
  · intro b
    obtain ⟨a₁, ha₁⟩ := hx.surjective (fun n ↦ (b n).1)
    obtain ⟨a₂, ha₂⟩ := hy.surjective (fun n ↦ (b n).2)
    exact ⟨fun n ↦ (a₁ n, a₂ n), funext fun n ↦ Prod.ext (congrFun ha₁ n) (congrFun ha₂ n)⟩

private theorem sw340_r31_complete_towerProd {Ch : Choices} (K : KanModel Ch) (R : AffObj) (i : ℤ) :
    IsDerivedCompleteModule Ih ((U).obj ((towerProd ((towerSh K).flip.obj R)).X i)) := by
  let T := (towerSh K).flip.obj R
  let E := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) i
  let F : ℕ → CochainComplex (ModuleCat.{0} Sh) ℤ := fun m ↦ T.obj (Opposite.op m)
  let G := fun m ↦ E.obj (F m)
  let : (U).IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap S Sh)).isRightAdjoint
  let : PreservesLimit (Discrete.functor F) E := inferInstanceAs
    (PreservesLimit (Discrete.functor F) (HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) i))
  let j : (U).obj ((towerProd T).X i) ≅ ModuleCat.of S (∀ m : ℕ, (U).obj (G m)) :=
    (U).mapIso (PreservesProduct.iso E F) ≪≫ PreservesProduct.iso U G ≪≫ ModuleCat.piIsoPi _
  apply IsDerivedCompleteModule.of_iso _ j.symm
  apply IsDerivedCompleteModule.pi
  intro m
  exact sw340_r31_complete_term m (((K.G m).obj R).X i)

/-- Each term of the Milnor fibre is a binary biproduct of terms of the tower product. -/
private theorem sw340_r31_complete_milnorTerm {Ch : Choices} (K : KanModel Ch) (R : AffObj) (i : ℤ) :
    IsDerivedCompleteModule Ih ((U).obj (((completedCh K).obj R).X i)) := by
  let T := (towerSh K).flip.obj R
  let P := (towerProd T).X i
  let P' := (towerProd T).X (i + -1)
  let : (U).IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap S Sh)).isRightAdjoint
  let : PreservesBinaryBiproducts U := preservesBinaryBiproducts_of_preservesBinaryProducts U
  let j : (U).obj (((completedCh K).obj R).X i) ≅ ModuleCat.of S ((U).obj P × (U).obj P') :=
    (U).mapIso (CountableMilnorTower.milnorDegreeIso T i) ≪≫
      Functor.mapBiprod U P P' ≪≫ ModuleCat.biprodIsoProd _ _
  exact (sw340_r31_complete_prod _ _ (sw340_r31_complete_towerProd K R i)
    (sw340_r31_complete_towerProd K R (i + -1))).of_iso j.symm

private theorem sw340_r31_complete_of_terms (C : CochainComplex (ModuleCat.{0} S) ℤ)
    (hc : ∀ i, IsDerivedCompleteModule Ih (C.X i)) : Derived.Complete C := by
  apply (Derived.complete_iff_derivedComplete C).mpr
  have ha : hIdeal S = Ih := by rw [hIdeal, Algebra.algebraMap_self_apply]; rfl
  rw [ha, isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology C hc i).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} S) i).symm.app C)

end DerivedCompleteness

/-- Paper: Complete Proposition A.4.2.18, p. 521. The values of `𝒬` are derived `h`-complete (as complexes of
`S`-modules, Definition 2.4.1). -/
theorem completedDiagram_complete (R : AffObj) :
    Derived.Complete (((ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex
      (.up ℤ)).obj ((completedCh K).obj R)) := by
  exact sw340_r31_complete_of_terms _ (sw340_r31_complete_milnorTerm K R)

section ScalarQuotient

private def sw340_r31_quotientLinearEquiv {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B B) ≃ₗ[A] A ⧸ RingHom.ker f :=
  let e := (RingHom.quotientKerEquivOfSurjective hf).symm
  { e.toAddEquiv with
    map_smul' := fun r x ↦ by
      let y : B := x
      show e (f r * y) = r • e y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }

private def sw340_r31_tensorQuotient {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (M : ModuleCat.{0} A) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[A]
      M ⧸ (RingHom.ker f • (⊤ : Submodule A M)) :=
  (TensorProduct.congr (sw340_r31_quotientLinearEquiv f hf) (LinearEquiv.refl A M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))

private theorem sw340_r31_tensorQuotient_unit {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (M : ModuleCat.{0} A) (x : M) :
    sw340_r31_tensorQuotient f hf M ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) =
      Submodule.Quotient.mk x := by
  let B' := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let e : B' ≃ₗ[A] A ⧸ RingHom.ker f := sw340_r31_quotientLinearEquiv f hf
  let one : B' := (1 : B)
  have he : e one = 1 := map_one (RingHom.quotientKerEquivOfSurjective hf).symm
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  show TensorProduct.quotTensorEquivQuotSMul M _ (TensorProduct.congr e (LinearEquiv.refl A M)
    (one ⊗ₜ[A] x)) = _
  rw [TensorProduct.congr_tmul, he, LinearEquiv.refl_apply,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

end ScalarQuotient

section CompletedTerms

open scoped Pointwise
local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "Hc" => Masullo.ADII.ToricPresentation.hCompletion
local notation "t" => (algebraMap S Sh h)

private def sw340_r31_evalEquiv (m : ℕ) (M : ModuleCat.{0} S) :
    (M ⧸ (Ih ^ m • (⊤ : Submodule S M))) ≃ₗ[S]
      (ModuleCat.restrictScalars (algebraMap S (Sm m))).obj
        ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M) :=
  (Submodule.quotEquivOfEq _ _ (congrArg (· • (⊤ : Submodule S M))
    ((Ideal.span_singleton_pow h m).trans (ker_algebraMap_Sm m).symm))).trans
      (sw340_r31_tensorQuotient _ (algebraMap_Sm_surjective m) M).symm

private theorem sw340_r31_evalEquiv_mk (m : ℕ) {M : ModuleCat.{0} S} (x : M) :
    sw340_r31_evalEquiv m M (Submodule.Quotient.mk x) =
      (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x := by
  apply (sw340_r31_tensorQuotient _ (algebraMap_Sm_surjective m) M).injective
  exact (LinearEquiv.apply_symm_apply _ _).trans
    (sw340_r31_tensorQuotient_unit _ (algebraMap_Sm_surjective m) M x).symm

private theorem sw340_r31_eval_smul (m : ℕ) {M : ModuleCat.{0} S}
    (a : Sh) (s : S) (hs : algebraMap S (Sm m) s = shToSm m a)
    (x : AdicCompletion Ih M) :
    AdicCompletion.eval Ih M m (a • x) = s • AdicCompletion.eval Ih M m x := by
  have h1 : AdicCompletion.evalₐ Ih m a = AdicCompletion.evalₐ Ih m (algebraMap S Sh s) := by
    apply (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).injective
    exact hs.symm.trans (shToSm_algebraMap m s).symm
  calc
    AdicCompletion.eval Ih M m (a • x) =
      AdicCompletion.eval Ih M m ((algebraMap S Sh s) • x) := by
        simp only [AdicCompletion.eval_apply, AdicCompletion.smul_eval,
          AdicCompletion.val_smul_eq_evalₐ_smul, h1]
    _ = s • AdicCompletion.eval Ih M m x := by
      rw [IsScalarTower.algebraMap_smul, map_smul]

private def sw340_r31_termProj (m : ℕ) (M : ModuleCat.{0} S) :
    (Hc).obj M ⟶ (ModuleCat.restrictScalars (shToSm m)).obj
      ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M) :=
  let N := (ModuleCat.restrictScalars (shToSm m)).obj
    ((ModuleCat.extendScalars (algebraMap S (Sm m))).obj M)
  let q := (sw340_r31_evalEquiv m M).toLinearMap.comp (AdicCompletion.eval Ih M m)
  ModuleCat.ofHom (R := Sh) (Y := N)
    { q.toAddMonoidHom with
      map_smul' := fun a x ↦ by
        obtain ⟨s, hs⟩ := algebraMap_Sm_surjective m (shToSm m a)
        have he : q (a • x) = s • q x :=
          (congrArg (sw340_r31_evalEquiv m M) (sw340_r31_eval_smul m a s hs x)).trans
            (map_smul (sw340_r31_evalEquiv m M) s _)
        exact he.trans (congrArg (fun r : Sm m ↦ r • (q x :
          (ModuleCat.extendScalars (algebraMap S (Sm m))).obj M)) hs) }

private theorem sw340_r31_termProj_of (m : ℕ) {M : ModuleCat.{0} S} (x : M) :
    sw340_r31_termProj m M (AdicCompletion.of Ih M x) =
      (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x :=
  sw340_r31_evalEquiv_mk m x

private theorem sw340_r31_termProj_surjective (m : ℕ) (M : ModuleCat.{0} S) :
    Function.Surjective (sw340_r31_termProj m M) :=
  (sw340_r31_evalEquiv m M).surjective.comp (AdicCompletion.eval_surjective Ih M m)

private theorem sw340_r31_eval_representative (m : ℕ) {M : ModuleCat.{0} S}
    (x : AdicCompletion Ih M) :
    ∃ y : M, AdicCompletion.eval Ih M m (AdicCompletion.of Ih M y) =
      AdicCompletion.eval Ih M m x :=
  Submodule.Quotient.mk_surjective _ _

end CompletedTerms

section SingletonComparison

variable {Ch : Choices} (K : KanModel Ch)

private def sw340_r31_chartStep (R : AffObj) (m : ℕ) :
    (resShZ (m + 1)).obj ((extZ (m + 1)).obj (lComplex (m + 1) (Ch.chart R))) ⟶
      (resShZ m).obj ((extZ m).obj (lComplex m (Ch.chart R))) :=
  (resShZ (m + 1)).map (lStep m (Ch.chart R)) ≫
    (resStepShIso m).hom.app _

open scoped Classical in
private def sw340_r31_lastObjectToKan (σ : Str) (m : ℕ) :
    (extZ m).obj (lComplex m (Ch.chart (last.obj σ))) ⟶ (K.G m).obj (last.obj σ) :=
  if hR : SpecialNonempty (last.obj σ) then
    lastObjectMap m Ch σ hR ≫ eqToHom (fiberFunctor_obj m Ch σ hR).symm ≫ K.unit m σ
  else 0

private theorem sw340_r31_chart_subsingleton (R : AffObj) (hR : ¬ SpecialNonempty R) :
    Subsingleton (AdicCompletion (hIdeal R.ring) R.ring) := by
  have htop : hIdeal R.ring = ⊤ := by
    by_contra hne
    exact hR (Ideal.Quotient.nontrivial_iff.mpr hne)
  refine ⟨fun x y ↦ AdicCompletion.ext fun n ↦ ?_⟩
  obtain ⟨u⟩ := Submodule.unique_quotient_iff_eq_top.mpr
    (show (hIdeal R.ring ^ n • ⊤ : Submodule R.ring R.ring) = ⊤ by
      rw [htop, Ideal.top_pow, Submodule.top_smul])
  exact @Subsingleton.elim _ (@Unique.instSubsingleton _ u) _ _

private theorem sw340_r31_lastObjectToKan_quasiIso (σ : Str) (m : ℕ) :
    QuasiIso (sw340_r31_lastObjectToKan K σ m) := by
  classical
  by_cases hR : SpecialNonempty (last.obj σ)
  · rw [sw340_r31_lastObjectToKan, dite_eq_left hR]
    have : QuasiIso (lastObjectMap m Ch σ hR) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (isIso_lastObjectMap m Ch σ hR)
    have := K.quasiIso_unit m σ
    infer_instance
  · have hs := sw340_r31_chart_subsingleton (last.obj σ) hR
    have hchart : IsZero (Ch.chart (last.obj σ)).complex := by
      rw [IsZero.iff_id_eq_zero]
      ext r x
      exact Subsingleton.elim (α := (Fin r ↪o Fin (Ch.dim (last.obj σ))) →
        AdicCompletion (hIdeal (last.obj σ).ring) (last.obj σ).ring) _ _
    let E := ModuleCat.extendScalars (algebraMap S (Sm m))
    let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).isLeftAdjoint
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    let : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
    have hred : IsZero (lComplex m (Ch.chart (last.obj σ))) :=
      (E.mapHomologicalComplex (.up ℕ)).map_isZero hchart
    have htgt : IsZero ((qm K m).obj (last.obj σ)) := IsZero.of_iso
      (DerivedCategory.Q.map_isZero (isZero_fiberFunctor m Ch σ hR))
      (@asIso _ _ _ _ _ (isIso_Q_unit K m σ)).symm
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    exact IsZero.isIso (DerivedCategory.Q.map_isZero ((extZ m).map_isZero hred)) htgt _

private theorem sw340_r31_lastObjectToKan_step (σ : Str) (m : ℕ) :
    sw340_r31_lastObjectToKan K σ (m + 1) ≫ (K.step m).app (last.obj σ) =
      lStep m (Ch.chart (last.obj σ)) ≫ (resStepZ m).map (sw340_r31_lastObjectToKan K σ m) := by
  classical
  by_cases hR : SpecialNonempty (last.obj σ)
  · have hv := lastObjectMap_step m Ch σ hR
    rw [sw340_r31_lastObjectToKan, dite_eq_left hR, sw340_r31_lastObjectToKan, dite_eq_left hR]
    simp only [Category.assoc, K.unit_step m σ, fiberStep_app m Ch σ hR,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
    simp only [← Category.assoc]
    rw [hv]
  · simp only [sw340_r31_lastObjectToKan, dite_eq_right hR, resStepZ, zero_comp,
      Functor.map_zero]
    exact (comp_zero : lStep m (Ch.chart (last.obj σ)) ≫ 0 = 0).symm

private def sw340_r31_chartTower (R : AffObj) :
    ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  Functor.ofOpSequence
    (X := fun m ↦ (resShZ m).obj ((extZ m).obj (lComplex m (Ch.chart R))))
    (sw340_r31_chartStep (Ch := Ch) R)

/-- At a fixed affine object, the singleton units compare the full towers of chart reductions and Kan terms. -/
private def sw340_r31_singletonTowerMap (R : AffObj) :
    sw340_r31_chartTower (Ch := Ch) R ⟶ (towerSh K).flip.obj R :=
  NatTrans.ofOpSequence
    (fun m ↦ (resShZ m).map (sw340_r31_lastObjectToKan K (singleton R) m)) (by
      intro m
      have hk : ((towerSh K).flip.obj R).map (homOfLE (Nat.le_succ m)).op =
          (stepSh K m).app R := by
        exact congrArg (fun g ↦ g.app R) (Functor.ofOpSequence_map_homOfLE_succ (stepSh K) m)
      have ht : (sw340_r31_chartTower (Ch := Ch) R).map (homOfLE (Nat.le_succ m)).op =
          sw340_r31_chartStep (Ch := Ch) R m :=
        Functor.ofOpSequence_map_homOfLE_succ
          (X := fun n ↦ (resShZ n).obj ((extZ n).obj (lComplex n (Ch.chart R))))
          (sw340_r31_chartStep (Ch := Ch) R) m
      rw [hk, ht]
      let a (n : ℕ) : (extZ n).obj (lComplex n (Ch.chart R)) ⟶ (K.G n).obj R :=
        sw340_r31_lastObjectToKan K (singleton R) n
      let V := resShZ (m + 1)
      let l := lStep m (Ch.chart R)
      let t := (K.step m).app R
      let j := (resStepShIso m).hom
      have hc : a (m + 1) ≫ t = l ≫ (resStepZ m).map (a m) :=
        sw340_r31_lastObjectToKan_step K (singleton R) m
      change (V.map l ≫ j.app _) ≫ (resShZ m).map (a m) =
        V.map (a (m + 1)) ≫ (V.map t ≫ j.app _)
      calc
        _ = V.map l ≫ (V.map ((resStepZ m).map (a m)) ≫ j.app _) :=
          (Category.assoc _ _ _).trans (congrArg (V.map l ≫ ·) (j.naturality (a m)).symm)
        _ = V.map (l ≫ (resStepZ m).map (a m)) ≫ j.app _ :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.app _) (V.map_comp _ _).symm)
        _ = V.map (a (m + 1) ≫ t) ≫ j.app _ := congrArg (fun f ↦ V.map f ≫ j.app _) hc.symm
        _ = _ := (congrArg (· ≫ j.app _) (V.map_comp _ _)).trans (Category.assoc _ _ _))

end SingletonComparison

section ChartCompletion

open HomologicalComplex
open scoped Pointwise
local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "Hc" => Masullo.ADII.ToricPresentation.hCompletion
local notation "e" => ComplexShape.embeddingUpNat

private theorem sw340_r31_termProj_natural (m : ℕ) {M N : ModuleCat.{0} S}
    (f : M ⟶ N) :
    (Hc).map f ≫ sw340_r31_termProj m N = sw340_r31_termProj m M ≫
      (ModuleCat.restrictScalars (shToSm m)).map
        ((ModuleCat.extendScalars (algebraMap S (Sm m))).map f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := sw340_r31_eval_representative m x
  have hz : sw340_r31_termProj m M x =
      sw340_r31_termProj m M (AdicCompletion.of Ih M y) :=
    congrArg (sw340_r31_evalEquiv m M) hy.symm
  have hw : sw340_r31_termProj m N ((Hc).map f x) =
      sw340_r31_termProj m N ((Hc).map f (AdicCompletion.of Ih M y)) :=
    congrArg ((sw340_r31_evalEquiv m N).toLinearMap ∘
      f.hom.reduceModIdeal (Ih ^ m)) hy.symm
  change sw340_r31_termProj m N ((Hc).map f x) =
    (ModuleCat.restrictScalars (shToSm m)).map
      ((ModuleCat.extendScalars (algebraMap S (Sm m))).map f) (sw340_r31_termProj m M x)
  rw [hw, hz]
  exact (congrArg (sw340_r31_termProj m N) (AdicCompletion.map_of Ih f.hom y)).trans
    ((sw340_r31_termProj_of m (f y)).trans
      (congrArg (fun w : (ModuleCat.extendScalars (algebraMap S (Sm m))).obj M ↦
        (ModuleCat.extendScalars (algebraMap S (Sm m))).map f w) (sw340_r31_termProj_of m y)).symm)

private def sw340_r31_completeNat (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    CochainComplex (ModuleCat.{0} Sh) ℕ :=
  ((Hc).mapHomologicalComplex (.up ℕ)).obj C

private def sw340_r31_projNat (m : ℕ) (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    sw340_r31_completeNat C ⟶
      ((ModuleCat.restrictScalars (shToSm m)).mapHomologicalComplex (.up ℕ)).obj ((toSmC m).obj C) where
  f n := sw340_r31_termProj m (C.X n)
  comm' i j _ := (sw340_r31_termProj_natural m (C.d i j)).symm

private def sw340_r31_proj (m : ℕ) (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    (sw340_r31_completeNat C).extend e ⟶ (resShZ m).obj ((extZ m).obj ((toSmC m).obj C)) :=
  extendMap (sw340_r31_projNat m C) e ≫
    (mapHomologicalComplexExtendIso (ModuleCat.restrictScalars (shToSm m)) ((toSmC m).obj C) e).hom

private theorem sw340_r31_proj_f (m : ℕ) (C : CochainComplex (ModuleCat.{0} S) ℕ) (n : ℕ) :
    (sw340_r31_proj m C).f (n : ℤ) =
      ((sw340_r31_completeNat C).extendXIso e (rfl : (n : ℤ) = n)).hom ≫
        sw340_r31_termProj m (C.X n) ≫ (ModuleCat.restrictScalars (shToSm m)).map
          ((((toSmC m).obj C).extendXIso e (rfl : (n : ℤ) = n)).inv) :=
  extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (rfl : (n : ℤ) = n)

private theorem sw340_r31_lStep_f_aux (m n : ℕ)
    {A : CochainComplex (ModuleCat.{0} (Sm (m + 1))) ℕ}
    {B : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (f : A ⟶ (resStepN m).obj B) :
    (extendMap f e ≫ (extResIso m B).hom).f (n : ℤ) =
      (A.extendXIso e (rfl : (n : ℤ) = n)).hom ≫ f.f n ≫
        (ModuleCat.restrictScalars (smStep m)).map
          (B.extendXIso e (rfl : (n : ℤ) = n)).inv := by
  have hh := HomologicalComplex.comp_f ((extZ (m + 1)).map f) (extResIso m B).hom (n : ℤ)
  let a := A.extendXIso e (rfl : (n : ℤ) = n)
  let b := ((resStepN m).obj B).extendXIso e (rfl : (n : ℤ) = n)
  let c := B.extendXIso e (rfl : (n : ℤ) = n)
  have h₁ : ((extZ (m + 1)).map f).f (n : ℤ) = a.hom ≫ f.f n ≫ b.inv :=
    extendMap_f f e (rfl : (n : ℤ) = n)
  have h₂ : (extResIso m B).hom.f (n : ℤ) =
      b.hom ≫ (ModuleCat.restrictScalars (smStep m)).map c.inv := extResIso_hom_f m B n
  let H := ModuleCat.restrictScalars (smStep m)
  have hd := b.inv_hom_id_assoc (H.map c.inv)
  have hc : (a.hom ≫ f.f n ≫ b.inv) ≫ (b.hom ≫ H.map c.inv) =
      a.hom ≫ f.f n ≫ H.map c.inv :=
    (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·) (Category.assoc _ _ _)).trans
      (congrArg (fun g ↦ a.hom ≫ f.f n ≫ g) hd))
  exact hh.trans ((congrArg₂ (· ≫ ·) h₁ h₂).trans hc)

private theorem sw340_r31_lStep_f {Ch : Choices} (R : AffObj) (m n : ℕ)
    (x : ((extZ (m + 1)).obj (lComplex (m + 1) (Ch.chart R))).X (n : ℤ)) :
    (sw340_r31_chartStep (Ch := Ch) R m).f (n : ℤ) x =
      (((lComplex m (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)).inv)
        (((toSmStep m).app (Ch.chart R).complex).f n
          (((lComplex (m + 1) (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)).hom x)) := by
  have he := sw340_r31_lStep_f_aux m n ((toSmStep m).app (Ch.chart R).complex)
  exact congrArg (fun g ↦ g x) he

private theorem sw340_r31_eval_step_aux (m : ℕ) (M : ModuleCat.{0} S)
    {X Y : Type} (a : (M ⧸ (Ih ^ (m + 1) • (⊤ : Submodule S M))) → X)
    (b : (M ⧸ (Ih ^ m • (⊤ : Submodule S M))) → Y) (f : X → Y)
    (hf : ∀ y : M, f (a (Submodule.Quotient.mk y)) = b (Submodule.Quotient.mk y))
    (x : AdicCompletion Ih M) :
    f (a (AdicCompletion.eval Ih M (m + 1) x)) = b (AdicCompletion.eval Ih M m x) := by
  obtain ⟨y, hy⟩ := sw340_r31_eval_representative (m + 1) x
  let z := AdicCompletion.of Ih M y
  have hlow : AdicCompletion.eval Ih M m z = AdicCompletion.eval Ih M m x :=
    ((AdicCompletion.transitionMap_comp_eval_apply Ih M (Nat.le_succ m) z).symm.trans
      (congrArg (AdicCompletion.transitionMap Ih M (Nat.le_succ m)) hy)).trans
        (AdicCompletion.transitionMap_comp_eval_apply Ih M (Nat.le_succ m) x)
  exact (congrArg (f ∘ a) hy.symm).trans ((hf y).trans (congrArg b hlow))

private theorem sw340_r31_proj_eval {Ch : Choices} (R : AffObj) (m n : ℕ)
    (z : ((sw340_r31_completeNat (Ch.chart R).complex).extend e).X (n : ℤ)) :
    (sw340_r31_proj m (Ch.chart R).complex).f (n : ℤ) z =
      (((lComplex m (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)).inv)
        (sw340_r31_termProj m ((Ch.chart R).complex.X n)
          (((sw340_r31_completeNat (Ch.chart R).complex).extendXIso e
            (rfl : (n : ℤ) = n)).hom z)) :=
  congrArg (fun f ↦ f z) (sw340_r31_proj_f m (Ch.chart R).complex n)

private theorem sw340_r31_proj_step {Ch : Choices} (R : AffObj) (m : ℕ) :
    sw340_r31_proj (m + 1) (Ch.chart R).complex ≫ sw340_r31_chartStep (Ch := Ch) R m =
      sw340_r31_proj m (Ch.chart R).complex := by
  apply HomologicalComplex.hom_ext
  intro i
  let C := (Ch.chart R).complex
  by_cases hi : ∃ n, (e).f n = i
  · obtain ⟨n, rfl⟩ := hi
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (sw340_r31_chartStep (Ch := Ch) R m).f (n : ℤ)
      ((sw340_r31_proj (m + 1) C).f (n : ℤ) z) = (sw340_r31_proj m C).f (n : ℤ) z
    let x := ((sw340_r31_completeNat C).extendXIso e (rfl : (n : ℤ) = n)).hom z
    let H := (toSmStep m).app C
    let f := H.f n
    have hxy : f (sw340_r31_termProj (m + 1) (C.X n) x) =
        sw340_r31_termProj m (C.X n) x := by
      apply sw340_r31_eval_step_aux m (C.X n) (sw340_r31_evalEquiv (m + 1) (C.X n))
        (sw340_r31_evalEquiv m (C.X n)) (fun w ↦ f w) _ x
      intro y
      exact (congrArg (fun w ↦ f w) (sw340_r31_evalEquiv_mk (m + 1) y)).trans
        ((toSmStep_spec m C n y).trans (sw340_r31_evalEquiv_mk m y).symm)
    let a := (lComplex (m + 1) (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)
    let b := (lComplex m (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)
    have hh : a.hom (a.inv (sw340_r31_termProj (m + 1) (C.X n) x)) =
        sw340_r31_termProj (m + 1) (C.X n) x :=
      congrArg (fun f ↦ f (sw340_r31_termProj (m + 1) (C.X n) x)) a.inv_hom_id
    have h₁ := sw340_r31_lStep_f R m n ((sw340_r31_proj (m + 1) C).f (n : ℤ) z)
    have h₂ : a.hom ((sw340_r31_proj (m + 1) C).f (n : ℤ) z) =
        sw340_r31_termProj (m + 1) (C.X n) x :=
      (congrArg (fun w ↦ a.hom w) (sw340_r31_proj_eval R (m + 1) n z)).trans hh
    exact h₁.trans ((congrArg (fun y ↦ b.inv (f y)) h₂).trans
      ((congrArg (fun y ↦ b.inv y) hxy).trans (sw340_r31_proj_eval R m n z).symm))
  · exact ((sw340_r31_completeNat C).isZero_extend_X e i fun n hn ↦ hi ⟨n, hn⟩).eq_of_src _ _

end ChartCompletion

section ChartLimit

open HomologicalComplex
local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "e" => ComplexShape.embeddingUpNat

private def sw340_r31_chartCone {Ch : Choices} (R : AffObj) :
    Cone (sw340_r31_chartTower (Ch := Ch) R) where
  pt := (sw340_r31_completeNat (Ch.chart R).complex).extend e
  π := NatTrans.ofOpSequence (fun m ↦ sw340_r31_proj m (Ch.chart R).complex) (by
    intro m
    have ht : (sw340_r31_chartTower (Ch := Ch) R).map (homOfLE (Nat.le_succ m)).op =
        sw340_r31_chartStep (Ch := Ch) R m :=
      Functor.ofOpSequence_map_homOfLE_succ
        (X := fun n ↦ (resShZ n).obj ((extZ n).obj (lComplex n (Ch.chart R))))
        (sw340_r31_chartStep (Ch := Ch) R) m
    exact (Category.id_comp _).trans ((sw340_r31_proj_step R m).symm.trans
      (congrArg (sw340_r31_proj (m + 1) (Ch.chart R).complex ≫ ·) ht.symm)))

/-- The evaluations of an adic completion give a limit when they identify the tower terms with the quotients. -/
private theorem sw340_r31_isLimit_evaluations {F : ℕᵒᵖ ⥤ Type}
    (s : Cone F) (M : ModuleCat.{0} S) (b : s.pt ≃ AdicCompletion Ih M)
    (d : ∀ m : ℕ, F.obj (Opposite.op m) ≃ (M ⧸ (Ih ^ m • (⊤ : Submodule S M))))
    (hd : ∀ m x, d m (s.π.app (Opposite.op m) x) = (b x).val m) :
    Nonempty (IsLimit s) := by
  apply (Types.isLimit_iff s).mpr
  intro u hu
  let a : AdicCompletion Ih M := ⟨fun m ↦ d m (u (Opposite.op m)), by
    intro m n hmn
    let f := (homOfLE hmn).op
    obtain ⟨w, hw⟩ := AdicCompletion.eval_surjective Ih M n (d n (u (Opposite.op n)))
    let v := b.symm w
    have hn : s.π.app (Opposite.op n) v = u (Opposite.op n) :=
      (d n).injective ((hd n v).trans ((congrArg (AdicCompletion.eval Ih M n)
        (b.apply_symm_apply w)).trans hw))
    have hm : s.π.app (Opposite.op m) v = u (Opposite.op m) := by
      have he : F.map f (s.π.app (Opposite.op n) v) = s.π.app (Opposite.op m) v :=
        ConcreteCategory.congr_hom (s.w f) v
      exact he.symm.trans ((congrArg (F.map f) hn).trans (hu f))
    exact (congrArg (AdicCompletion.transitionMap Ih M hmn) ((hd n v).symm.trans
      (congrArg (d n) hn))).symm.trans ((b v).property hmn |>.trans
        ((hd m v).symm.trans (congrArg (d m) hm)))⟩
  have hx (m : ℕ) : s.π.app (Opposite.op m) (b.symm a) = u (Opposite.op m) :=
    (d m).injective ((hd m _).trans (congrArg (fun z : AdicCompletion Ih M ↦ z.val m)
      (b.apply_symm_apply a)))
  refine ⟨b.symm a, fun j ↦ hx j.unop, fun y hy ↦ b.injective ?_⟩
  apply AdicCompletion.ext
  intro m
  exact ((hd m y).symm.trans (congrArg (d m) ((hy _).trans (hx m).symm))).trans (hd m _)

private theorem sw340_r31_chart_target_zero {Ch : Choices} (R : AffObj) (m : ℕ) (i : ℤ)
    (hi : ∀ n : ℕ, (e).f n ≠ i) :
    IsZero (((sw340_r31_chartTower (Ch := Ch) R).obj (Opposite.op m)).X i) :=
  (ModuleCat.restrictScalars (shToSm m)).map_isZero
    ((lComplex m (Ch.chart R)).isZero_extend_X e i hi)

private def sw340_r31_chartLimit {Ch : Choices} (R : AffObj) :
    IsLimit (sw340_r31_chartCone (Ch := Ch) R) := by
  classical
  let T := sw340_r31_chartTower (Ch := Ch) R
  let s := sw340_r31_chartCone (Ch := Ch) R
  apply HomologicalComplex.isLimitOfEval T s
  intro i
  let E := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) i
  let U := CategoryTheory.forget (ModuleCat.{0} Sh)
  let sc := E.mapCone s
  let : ReflectsLimit (T ⋙ E) U := reflectsLimit_of_reflectsIsomorphisms (T ⋙ E) U
  apply isLimitOfReflects U
  apply Classical.choice
  by_cases hi : ∃ n : ℕ, (e).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let C := (Ch.chart R).complex
    let b := ((sw340_r31_completeNat C).extendXIso e (rfl : (n : ℤ) = n)).toLinearEquiv
    let a (m : ℕ) := ((lComplex m (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)).toLinearEquiv
    apply (sw340_r31_isLimit_evaluations (U.mapCone sc) (C.X n) b.toEquiv
      (fun m ↦ (a m).toEquiv.trans (sw340_r31_evalEquiv m (C.X n)).symm.toEquiv))
    intro m x
    have hp := sw340_r31_proj_eval R m n x
    exact (congrArg (fun y ↦ (sw340_r31_evalEquiv m (C.X n)).symm (a m y)) hp).trans
      ((congrArg (sw340_r31_evalEquiv m (C.X n)).symm ((a m).apply_symm_apply _)).trans
        ((sw340_r31_evalEquiv m (C.X n)).symm_apply_apply _))
  · apply (Types.isLimit_iff (U.mapCone sc)).mpr
    intro u hu
    have hz := ModuleCat.isZero_iff_subsingleton.mp
      ((sw340_r31_completeNat (Ch.chart R).complex).isZero_extend_X e i fun n hn ↦ hi ⟨n, hn⟩)
    let z : sc.pt := 0
    refine ⟨z, ?_, fun y _ ↦ @Subsingleton.elim _ hz y z⟩
    intro j
    have hsub := ModuleCat.isZero_iff_subsingleton.mp
      (sw340_r31_chart_target_zero (Ch := Ch) R j.unop i fun n hn ↦ hi ⟨n, hn⟩)
    exact @Subsingleton.elim _ hsub _ _

private theorem sw340_r31_proj_epi {Ch : Choices} (R : AffObj) (m : ℕ) :
    Epi (sw340_r31_proj m (Ch.chart R).complex) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases hi : ∃ n : ℕ, (e).f n = i
  · obtain ⟨n, rfl⟩ := hi
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let C := (Ch.chart R).complex
    let a := (lComplex m (Ch.chart R)).extendXIso e (rfl : (n : ℤ) = n)
    let b := (sw340_r31_completeNat C).extendXIso e (rfl : (n : ℤ) = n)
    obtain ⟨x, hx⟩ := sw340_r31_termProj_surjective m (C.X n) (a.hom z)
    refine ⟨b.inv x, (sw340_r31_proj_eval R m n (b.inv x)).trans ?_⟩
    have hb := congrArg (fun f ↦ f x) b.inv_hom_id
    exact (congrArg (fun x ↦ a.inv (sw340_r31_termProj m (C.X n) x)) hb).trans
      ((congrArg (fun y ↦ a.inv y) hx).trans (congrArg (fun f ↦ f z) a.hom_inv_id))
  · exact (sw340_r31_chart_target_zero R m i fun n hn ↦ hi ⟨n, hn⟩).epi _

/-- Exactness of products and the mapping-cone triangle transport levelwise quasi-isomorphisms. -/
private theorem sw340_r31_milnorMap_quasiIso
    {F G : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (f : F ⟶ G)
    (hf : ∀ n : ℕ, QuasiIso (f.app (Opposite.op n))) : QuasiIso (milnorMap f) := by
  let P := Limits.Pi.map fun n : ℕ ↦ f.app (Opposite.op n)
  let hP : QuasiIso P := by
    let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
      (A := ModuleCat.{0} Sh) (I := ℕ)
    let a : Discrete.functor (fun m : ℕ ↦ F.obj (Opposite.op m)) ⟶
        Discrete.functor (fun m : ℕ ↦ G.obj (Opposite.op m)) :=
      Discrete.natTrans fun n ↦ f.app (Opposite.op n.as)
    exact MorphismProperty.limMap
      (W := HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (.up ℤ)) a (fun n ↦ hf n.as)
  let T := CochainComplex.mappingCone.triangleMap (towerShift F) (towerShift G) P P
    (towerShift_naturality f)
  have hk : IsIso (DerivedCategory.Q.map P) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hP
  have hq : QuasiIso (CochainComplex.mappingCone.map _ _ P P (towerShift_naturality f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map T)
        (DerivedCategory.mappingCone_triangle_distinguished (towerShift F))
        (DerivedCategory.mappingCone_triangle_distinguished (towerShift G)) hk hk)
  exact (CochainComplex.quasiIso_shift_iff _ (-1 : ℤ)).mpr hq

end ChartLimit

section DerivedChartReduction

open HomologicalComplex CochainComplex
open CochainComplex.DerivedExtensionScalars
open scoped Pointwise

local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "t" => (algebraMap S Sh h)
local notation "emb" => ComplexShape.embeddingUpNat

private theorem sw340_r31_tensorUnit_exact {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (r : A)
    (hk : RingHom.ker f = Ideal.span {r}) (M : ModuleCat.{0} A) :
    let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app M
    Function.Exact (fun x : M ↦ r • x) u ∧ Function.Surjective u := by
  dsimp only
  let e := sw340_r31_tensorQuotient f hf M
  constructor
  · intro x
    rw [← e.map_eq_zero_iff, sw340_r31_tensorQuotient_unit, Submodule.Quotient.mk_eq_zero,
      hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((sw340_r31_tensorQuotient_unit f hf M x).trans hx)⟩

private theorem sw340_r31_eval_exact (m : ℕ) (M : ModuleCat.{0} S) :
    Function.Exact (fun x : (Masullo.ADII.ToricPresentation.hCompletion.obj M) ↦ t ^ m • x)
      (sw340_r31_termProj m M) := by
  intro x
  let y : AdicCompletion Ih M := x
  have hker := AdicCompletion.pow_smul_top_eq_ker_eval (I := Ih) (M := M) (n := m)
    (Submodule.fg_span_singleton h)
  have he : sw340_r31_termProj m M x = 0 ↔ y ∈ (AdicCompletion.eval Ih M m).ker :=
    (sw340_r31_evalEquiv m M).map_eq_zero_iff
  have hpow : Ih ^ m = Ideal.span (Set.singleton (h ^ m)) := Ideal.span_singleton_pow h m
  have hsmul : Ideal.span (Set.singleton (h ^ m)) • (⊤ : Submodule S (AdicCompletion Ih M)) =
      h ^ m • (⊤ : Submodule S (AdicCompletion Ih M)) :=
    Submodule.ideal_span_singleton_smul _ _
  rw [he, ← hker, hpow, hsmul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Set.mem_range]
  exact exists_congr (fun z : AdicCompletion Ih M ↦ by
    have hz : t ^ m • z = h ^ m • z := by rw [← map_pow, IsScalarTower.algebraMap_smul]
    exact Eq.congr hz.symm rfl)

private theorem sw340_r31_chart_regular {Ch : Choices} (R : AffObj) (i : ℤ) :
    IsSMulRegular (((sw340_r31_completeNat (Ch.chart R).complex).extend emb).X i) t := by
  let C := (Ch.chart R).complex
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    have := (Ch.chart R).smooth
    have hr : IsSMulRegular R.ring (h : S) :=
      Module.Flat.isSMulRegular_of_isRegular (Polynomial.monic_X_sub_C 1).isRegular
    have hr' := ((isSMulRegular_algebraMap_iff R.ring).mpr hr).adicCompletion
    have hterm : IsSMulRegular (C.X n) h :=
      IsSMulRegular.pi (fun _ ↦ (isSMulRegular_algebraMap_iff R.ring).mp hr')
    have hct : IsSMulRegular (AdicCompletion Ih (C.X n)) t :=
      (isSMulRegular_algebraMap_iff Sh).mpr hterm.adicCompletion
    exact (((sw340_r31_completeNat C).extendXIso emb hn).toLinearEquiv.isSMulRegular_congr t).mpr hct
  · have := ModuleCat.isZero_iff_subsingleton.mp
      ((sw340_r31_completeNat C).isZero_extend_X emb i fun n hn ↦ hi ⟨n, hn⟩)
    exact fun _ _ _ ↦ Subsingleton.elim _ _

private theorem sw340_r31_chart_proj_exact {Ch : Choices} (R : AffObj) (m : ℕ) (i : ℤ) :
    Function.Exact (fun x : ((sw340_r31_completeNat (Ch.chart R).complex).extend emb).X i ↦
      t ^ m • x) ((sw340_r31_proj m (Ch.chart R).complex).f i) := by
  let C := (Ch.chart R).complex
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, rfl⟩ := hi
    let a := (sw340_r31_completeNat C).extendXIso emb (rfl : (n : ℤ) = n)
    let b := (ModuleCat.restrictScalars (shToSm m)).mapIso
      (((toSmC m).obj C).extendXIso emb (rfl : (n : ℤ) = n))
    intro x
    have he := sw340_r31_proj_eval R m n x
    have h₀ : (sw340_r31_proj m C).f (n : ℤ) x = 0 ↔
        sw340_r31_termProj m (C.X n) (a.hom x) = 0 :=
      (Iff.of_eq (congrArg (· = 0) he)).trans b.symm.toLinearEquiv.map_eq_zero_iff
    refine h₀.trans ((sw340_r31_eval_exact m (C.X n) (a.hom x)).trans ?_)
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨a.inv y, a.toLinearEquiv.injective ?_⟩
      exact (map_smul a.hom.hom _ _).trans
        ((congrArg (t ^ m • ·) (a.toLinearEquiv.apply_symm_apply y)).trans hy)
    · rintro ⟨y, rfl⟩
      exact ⟨a.hom y, (map_smul a.hom.hom _ _).symm⟩
  · intro x
    have hY := ModuleCat.isZero_iff_subsingleton.mp
      (sw340_r31_chart_target_zero (Ch := Ch) R m i fun n hn ↦ hi ⟨n, hn⟩)
    have hX := ModuleCat.isZero_iff_subsingleton.mp
      ((sw340_r31_completeNat C).isZero_extend_X emb i fun n hn ↦ hi ⟨n, hn⟩)
    exact ⟨fun _ ↦ ⟨x, @Subsingleton.elim _ hX _ _⟩, fun _ ↦ @Subsingleton.elim _ hY _ _⟩

/-- An injective scalar action and its termwise quotient form a short exact sequence of complexes. -/
private theorem sw340_r31_shortExact_of_scalar {P Z : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (r : Sh) (π : P ⟶ Z) (hP : ∀ i, IsSMulRegular (P.X i) r)
    (hπ : ∀ i, Function.Exact (fun x : P.X i ↦ r • x) (π.f i))
    (hs : ∀ i, Function.Surjective (π.f i)) :
    ∃ w : (r • 𝟙 P) ≫ π = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (r • 𝟙 P) ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (hπ i _).mpr ⟨x, rfl⟩
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_⟩
  exact ModuleCat.shortComplex_shortExact _ (hπ i) (hP i) (hs i)

/-- Compare the quotient of a K-flat resolution with the given scalar quotient. -/
private theorem sw340_r31_derived_of_exact (m : ℕ)
    {P : CochainComplex (ModuleCat.{0} Sh) ℤ} {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (π : P ⟶ (resShZ m).obj Y)
    (hP : ∀ i, IsSMulRegular (P.X i) (t ^ m))
    (hπ : ∀ i, Function.Exact (fun x : P.X i ↦ t ^ m • x) (π.f i))
    (hs : ∀ i, Function.Surjective (π.f i)) :
    IsIso ((totalDerivedExtensionScalars (shToSm m)).comparison.app P ≫
      DerivedCategory.Q.map (extTranspose m π)) := by
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)
  let U := ModuleCat.restrictScalars (shToSm m)
  obtain ⟨B, q, hB, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution P
  let η : B ⟶ (resShZ m).obj ((extShZ m).obj B) :=
    ((ModuleCat.extendRestrictScalarsAdj (shToSm m)).unit.mapHomologicalComplex (.up ℤ)).app B
  let a := extTranspose m (q ≫ π)
  have hu (i : ℤ) := sw340_r31_tensorUnit_exact (shToSm m) (shToSm_witness m).1 _
    (shToSm_witness m).2 (B.X i)
  have hr : IsRegular (t ^ m) := ((Polynomial.monic_X_sub_C (1 : ℤ)).isRegular.adicCompletion).pow m
  have hb (i : ℤ) : IsSMulRegular (B.X i) (t ^ m) :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular hr
  obtain ⟨wB, hSB⟩ := sw340_r31_shortExact_of_scalar (t ^ m) η hb
    (fun i ↦ (hu i).1) (fun i ↦ (hu i).2)
  obtain ⟨wP, hSP⟩ := sw340_r31_shortExact_of_scalar (t ^ m) π hP hπ hs
  let α : ShortComplex.mk _ _ wB ⟶ ShortComplex.mk _ _ wP :=
    { τ₁ := q
      τ₂ := q
      τ₃ := (resShZ m).map a
      comm₁₂ := by
        show q ≫ (t ^ m • 𝟙 P) = (t ^ m • 𝟙 B) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        apply HomologicalComplex.hom_ext
        intro i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (extTranspose_spec m (q ≫ π) i x).symm }
  have hi : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have ha : QuasiIso ((resShZ m).map a) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map hSB hSP α)
      (DerivedCategory.triangleOfSES_distinguished hSB)
      (DerivedCategory.triangleOfSES_distinguished hSP) hi hi)
  have ha' : IsIso (DerivedCategory.Q.map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology a U).mp ha)
  have he : (extShZ m).map q ≫ extTranspose m π = a := by
    apply (exists_extTranspose m (q ≫ π)).unique
    · intro i x
      exact extTranspose_spec m π i (q.f i x)
    · exact extTranspose_spec m (q ≫ π)
  have hBiso := D.comparison_isIso_of_kFlat B hB
  have hm : DerivedCategory.Q.map ((extShZ m).map q) ≫
      DerivedCategory.Q.map (extTranspose m π) = DerivedCategory.Q.map a :=
    (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg (fun g ↦ DerivedCategory.Q.map g) he)
  have hcomp : (DerivedCategory.Q ⋙ D.functor).map q ≫
      (D.comparison.app P ≫ DerivedCategory.Q.map (extTranspose m π)) =
      D.comparison.app B ≫ DerivedCategory.Q.map a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (D.comparison.naturality q)).trans
      ((Category.assoc _ _ _).trans (congrArg (D.comparison.app B ≫ ·) hm)))
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) := D.functor.map_isIso (DerivedCategory.Q.map q)
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫
      (D.comparison.app P ≫ DerivedCategory.Q.map (extTranspose m π))) :=
    hcomp.symm ▸ IsIso.comp_isIso' hBiso ha'
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

end DerivedChartReduction
section ReductionProjection

open HomologicalComplex
open CochainComplex.DerivedExtensionScalars

local notation "e" => ComplexShape.embeddingUpNat

private def sw340_r31_chartToCompletion (R : AffObj) :
    (sw340_r31_completeNat (Ch.chart R).complex).extend e ⟶ (completedCh K).obj R :=
  (CountableMilnorTower.TowerAugmentation.ofCone (sw340_r31_chartCone (Ch := Ch) R)).augmentationMap ≫
    milnorMap (sw340_r31_singletonTowerMap K R)

private theorem sw340_r31_chartToCompletion_quasiIso (R : AffObj) :
    QuasiIso (sw340_r31_chartToCompletion K R) := by
  let s := sw340_r31_chartCone (Ch := Ch) R
  let T := sw340_r31_chartTower (Ch := Ch) R
  have hE (m : ℕ) : Epi (T.map (homOfLE (Nat.le_succ m)).op) := by
    let := sw340_r31_proj_epi (Ch := Ch) R m
    have he : Epi (s.π.app (Opposite.op m)) := ‹Epi (sw340_r31_proj m (Ch.chart R).complex)›
    have h := s.w (homOfLE (Nat.le_succ m)).op
    have : Epi (s.π.app (Opposite.op (m + 1)) ≫ T.map (homOfLE (Nat.le_succ m)).op) := h.symm ▸ he
    exact epi_of_epi (s.π.app (Opposite.op (m + 1))) _
  have h₁ := CountableMilnorTower.quasiIso_augmentationMap_ofCone s (sw340_r31_chartLimit R)
  have h₂ : QuasiIso (milnorMap (sw340_r31_singletonTowerMap K R)) := by
    apply sw340_r31_milnorMap_quasiIso
    intro m
    let a := sw340_r31_lastObjectToKan K (singleton R) m
    let : QuasiIso a := sw340_r31_lastObjectToKan_quasiIso K (singleton R) m
    exact HomologicalComplex.quasiIso_map_of_preservesHomology a (ModuleCat.restrictScalars (shToSm m))
  change QuasiIso ((CountableMilnorTower.TowerAugmentation.ofCone s).augmentationMap ≫
    milnorMap (sw340_r31_singletonTowerMap K R))
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := h₂)

private theorem sw340_r31_milnorProj_nat
    {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y) (m : ℕ) :
    milnorMap α ≫ milnorProj Y m = milnorProj X m ≫ α.app (Opposite.op m) := by
  let p := Limits.Pi.map fun n : ℕ ↦ α.app (Opposite.op n)
  have h := sec4n_c_fst_nat (towerShift X) (towerShift Y) p p (towerShift_naturality α)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Pi.π _ m) h).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (CochainComplex.mappingCocone.fst (towerShift X) ≫ ·)
        (Limits.Pi.map_π (fun n : ℕ ↦ α.app (Opposite.op n)) m)).trans
          (Category.assoc _ _ _).symm)))

/-- The Milnor comparison carries the projection to the chart quotient followed by the singleton map. -/
private theorem sw340_r31_chartToCompletion_proj (R : AffObj) (m : ℕ) :
    sw340_r31_chartToCompletion K R ≫ completedProj K m R =
      sw340_r31_proj m (Ch.chart R).complex ≫
        (resShZ m).map (sw340_r31_lastObjectToKan K (singleton R) m) := by
  let s := CountableMilnorTower.TowerAugmentation.ofCone (sw340_r31_chartCone (Ch := Ch) R)
  let α := sw340_r31_singletonTowerMap K R
  have h := sw340_r31_milnorProj_nat α m
  exact (Category.assoc _ _ _).trans ((congrArg (s.augmentationMap ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.app (Opposite.op m))
      (CountableMilnorTower.TowerAugmentation.augmentationMap_projection s m))))

private theorem sw340_r31_ext_chartToCompletion (R : AffObj) (m : ℕ) :
    (extShZ m).map (sw340_r31_chartToCompletion K R) ≫ extTranspose m (completedProj K m R) =
      extTranspose m (sw340_r31_proj m (Ch.chart R).complex) ≫
        sw340_r31_lastObjectToKan K (singleton R) m := by
  refine (exists_extTranspose m
    (sw340_r31_proj m (Ch.chart R).complex ≫
      (resShZ m).map (sw340_r31_lastObjectToKan K (singleton R) m))).unique ?_ ?_
  · intro i x
    exact (extTranspose_spec m (completedProj K m R) i
      ((sw340_r31_chartToCompletion K R).f i x)).trans
        (congrArg (fun g ↦ g.f i x) (sw340_r31_chartToCompletion_proj K R m))
  · intro i x
    exact congrArg (fun y ↦ (sw340_r31_lastObjectToKan K (singleton R) m).f i y)
      (extTranspose_spec m (sw340_r31_proj m (Ch.chart R).complex) i x)

end ReductionProjection

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The comparison is an equivalence at every
term ("the calculation at `R` proves it is an equivalence at every term"). The printed
statement is for `m ≥ 1`; for `m = 0` both sides vanish. -/
theorem isIso_reductionMap (m : ℕ) (R : AffObj) : IsIso (reductionMap K m R) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)
  let q := sw340_r31_chartToCompletion K R
  let π := sw340_r31_proj m (Ch.chart R).complex
  let a := sw340_r31_lastObjectToKan K (singleton R) m
  have hD : IsIso (D.comparison.app _ ≫ DerivedCategory.Q.map (extTranspose m π)) :=
    sw340_r31_derived_of_exact m π
      (fun i ↦ (sw340_r31_chart_regular (Ch := Ch) R i).pow m)
      (sw340_r31_chart_proj_exact (Ch := Ch) R m)
      (fun i ↦ (ModuleCat.epi_iff_surjective _).mp
        (let := sw340_r31_proj_epi (Ch := Ch) R m; inferInstance : Epi (π.f i)))
  have ha : IsIso (DerivedCategory.Q.map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (sw340_r31_lastObjectToKan_quasiIso K (singleton R) m)
  let : QuasiIso q := sw340_r31_chartToCompletion_quasiIso K R
  have hq : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    D.functor.map_isIso (DerivedCategory.Q.map q)
  have hh : (DerivedCategory.Q ⋙ D.functor).map q ≫ reductionMap K m R =
      (D.comparison.app _ ≫ DerivedCategory.Q.map (extTranspose m π)) ≫ DerivedCategory.Q.map a := by
    have hn := D.comparison.naturality q
    have hco : DerivedCategory.Q.map ((extShZ m).map q) ≫
        DerivedCategory.Q.map (extTranspose m (completedProj K m R)) =
          DerivedCategory.Q.map (extTranspose m π) ≫ DerivedCategory.Q.map a :=
      (DerivedCategory.Q.map_comp _ _).symm.trans
        ((congrArg (fun g ↦ DerivedCategory.Q.map g) (sw340_r31_ext_chartToCompletion K R m)).trans
          (DerivedCategory.Q.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (D.comparison.app _ ≫ ·) hco).trans (Category.assoc _ _ _).symm)))
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ reductionMap K m R) :=
    hh.symm ▸ IsIso.comp_isIso' hD ha
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The natural equivalence of diagrams
`𝒬 ⊗^L_Ŝ S_m ≃ 𝒬_m`. -/
def completedReduction (m : ℕ) : completedDiagram K ⋙ derivedReduction m ≅ qm K m :=
  NatIso.ofComponents (fun R ↦ @asIso _ _ _ _ (reductionMap K m R) (isIso_reductionMap K m R))
    (fun f ↦ reductionMap_naturality K m f)

/-- Paper: Complete Proposition A.4.2.18, p. 521. At each term `R` with étale coordinates `g`, `𝒬(R)` is
computed by `q-Ω^•_{R,g}`. -/
theorem completedDiagram_obj_iso (R : AffObj) :
    Nonempty ((completedDiagram K).obj R ≅ overHat.obj (Ch.chart R).complex) := by
  have hq := sw340_r31_chartToCompletion_quasiIso K R
  exact ⟨(asIso (DerivedCategory.Q.map (sw340_r31_chartToCompletion K R))).symm⟩

/-- Paper: Complete Proposition A.4.2.18, p. 521. Non-vacuity: on the polynomial line `𝒬(S[x])` and its
reduction `𝒬(S[x]) ⊗^L_Ŝ S₁` are nonzero. -/
theorem completedDiagram_witness : ∃ R : AffObj, ¬ IsZero ((completedDiagram K).obj R) ∧
    ¬ IsZero ((derivedReduction 1).obj ((completedDiagram K).obj R)) := by
  obtain ⟨R, hR⟩ := qm_witness K
  have hiso := isIso_reductionMap K 1 R
  have h2 : ¬ IsZero ((derivedReduction 1).obj ((completedDiagram K).obj R)) := fun hz ↦
    hR (hz.of_iso (@asIso _ _ _ _ (reductionMap K 1 R) hiso).symm)
  have hadd : (derivedReduction 1).Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
      (shToSm 1)).additive
  exact ⟨R, fun hz ↦ h2 ((derivedReduction 1).map_isZero hz), h2⟩

end Completed

end Masullo.ADI.AffineDiagram
