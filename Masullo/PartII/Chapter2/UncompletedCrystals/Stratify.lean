module

public import Masullo.PartII.Chapter2.UncompletedCrystals.ConnectionTransport
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! # The stratification of a cartesian module

Complete, Part II, Proposition II.2.2.1.1 and its proof, pp. 160-161. A module `M` over the diagram
of rings `(c, [a]) ↦ B^a_c` whose transition maps become isomorphisms after scalar extension
restricts to the system `N_c = M_{c,0}`. "The two crystal identifications in degree one give `ε`,
and functoriality gives both identities": with `θ_i : p_i^*N → M_{c,1}` we have `ε = θ₀⁻¹ ∘ θ₁`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

variable {K : Type v} [Category.{w} K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
variable {c c' c'' : K}

/-! ### Modules over the whole diagram -/

namespace Cosimplicial

/-- The module `M_{c,a}` over `B^a_c`. -/
@[expose] def value (M : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ) :
    ModuleCat.{u} (degRing O c a) := M.obj (op (op (c, SimplexCategory.mk a)))

/-- The arrow of the diagram given by a change of `c` and a simplicial operator. -/
@[reducible, expose] def arrow (g : c ⟶ c') {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    (op (op (c, SimplexCategory.mk a)) : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ) ⟶
      op (op (c', SimplexCategory.mk b)) :=
  Quiver.Hom.op (Quiver.Hom.op
    ((g, θ) : ((c, SimplexCategory.mk a) : K × SimplexCategory) ⟶ (c', SimplexCategory.mk b)))

/-- The transition map `M_{c,a} → M_{c',b}`. -/
@[expose] def trans (M : PresheafOfModulesOfCommRing.{u} O) (g : c ⟶ c') {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    value M c a →ₛₗ[degMap O g θ] value M c' b where
  toFun := PresheafOfModules.map M (arrow g θ)
  map_add' := map_add (PresheafOfModules.map M (arrow g θ)).hom
  map_smul' := PresheafOfModules.map_smul M (arrow g θ)

/-- The transition maps compose. -/
theorem trans_trans (M : PresheafOfModulesOfCommRing.{u} O) (g : c ⟶ c') (g' : c' ⟶ c'') {a b d : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (θ' : SimplexCategory.mk b ⟶ SimplexCategory.mk d) (x : value M c a) :
    trans M g' θ' (trans M g θ x) = trans M (g ≫ g') (θ ≫ θ') x :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp (arrow g θ) (arrow g' θ')) x).symm

/-- The transition maps preserve identities. -/
theorem trans_id (M : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ) (x : value M c a) :
    trans M (𝟙 c) (𝟙 (SimplexCategory.mk a)) x = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op (op (c, SimplexCategory.mk a)))) x

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The value `N_c = M_{c,0}` "on one copy of the
ambient affine space", as a tensor functor of `M`. -/
@[expose] def inZero : PresheafOfModulesOfCommRing.{u} O ⥤ DegreeZeroSystem O :=
  PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) O

/-- Restriction to degree zero is a tensor functor. -/
instance instMonoidalInZero : (inZero O).Monoidal :=
  inferInstanceAs (PresheafOfModules.pushforward₀OfCommRingCat (zeroIndex K) O).Monoidal

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The map `θ_i : p_i^*N_c → M_{c,a}` for the
position `i`. -/
@[expose] def position (M : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ) (i : Fin (a + 1)) :
    Pull (posMap O c a i) (((inZero O).obj M).value c) ⟶ value M c a :=
  pullLift _ (trans M (𝟙 c)
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i))

/-- Characterizing lemma for `position`. -/
theorem position_gen (M : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ) (i : Fin (a + 1))
    (v : ((inZero O).obj M).value c) : position M c a i (pullGen _ _ v) = trans M (𝟙 c)
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i) v :=
  pullLift_gen _ _ v

/-- `θ_i` is the scalar extension of the transition map along the position `i`. -/
theorem position_eq_chartPullback (M : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ)
    (i : Fin (a + 1)) : position M c a i = chartPullback O M
      (arrow (𝟙 c) (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i)) :=
  pull_hom_ext fun v => (position_gen M c a i v).trans (chartPullback_one_tmul O M (arrow (𝟙 c)
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i)) v).symm

/-- For a cartesian module the maps `θ_i` are isomorphisms. -/
theorem position_isIso {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K)
    (a : ℕ) (i : Fin (a + 1)) : IsIso (position M c a i) := by
  rw [position_eq_chartPullback]
  exact hM.2 _

/-- The maps `θ_i` are compatible with the transition maps. -/
theorem position_square (M : PresheafOfModulesOfCommRing.{u} O) (g : c ⟶ c') {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (i : Fin (a + 1))
    (x : Pull (posMap O c a i) (((inZero O).obj M).value c)) :
    position M c' b (θ.toOrderHom i)
        (pullSquare (degMap O g θ) (degMap_posMap O g θ i) (((inZero O).obj M).trans g) x) =
      trans M g θ (position M c a i x) := by
  refine pull_induction _ _ (P := fun x => position M c' b (θ.toOrderHom i)
    (pullSquare (degMap O g θ) (degMap_posMap O g θ i) (((inZero O).obj M).trans g) x) =
      trans M g θ (position M c a i x)) (fun r v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, pullSquare_gen, position_gen, position_gen]
    refine congrArg (degMap O g θ r • ·) ?_
    refine (trans_trans M g (𝟙 c') (𝟙 _) _ v).trans (Eq.trans ?_ (trans_trans M (𝟙 c) g _ θ v).symm)
    rw [Category.id_comp, Category.comp_id, Category.id_comp]
    rfl
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The maps `θ_i` are compatible with the simplicial operators. -/
theorem position_base (M : PresheafOfModulesOfCommRing.{u} O) (c : K) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (i : Fin (a + 1)) {l : Fin (b + 1)}
    (hl : θ.toOrderHom i = l) (h : (degMap O (𝟙 c) θ).comp (posMap O c a i) = posMap O c b l)
    (x : Pull (posMap O c a i) (((inZero O).obj M).value c)) :
    position M c b l (pullBase (degMap O (𝟙 c) θ) h _ x) =
      trans M (𝟙 c) θ (position M c a i x) := by
  subst hl
  refine pull_induction _ _ (P := fun x => position M c b (θ.toOrderHom i)
    (pullBase (degMap O (𝟙 c) θ) h _ x) = trans M (𝟙 c) θ (position M c a i x))
      (fun r v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, pullBase_gen, position_gen, position_gen]
    refine congrArg (degMap O (𝟙 c) θ r • ·) ?_
    refine Eq.trans ?_ (trans_trans M (𝟙 c) (𝟙 c) _ θ v).symm
    rw [Category.id_comp]
    rfl
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The maps `θ_i` are natural in `M`. -/
theorem position_map {M M' : PresheafOfModulesOfCommRing.{u} O} (φ : M ⟶ M') (c : K) (a : ℕ)
    (i : Fin (a + 1)) : pullMap _ (DegreeZeroSystem.component ((inZero O).map φ) c) ≫
      position M' c a i = position M c a i ≫ φ.app (op (op (c, SimplexCategory.mk a))) := by
  refine pull_hom_ext fun v => ?_
  refine (congrArg (position M' c a i) (pullMap_gen _ _ v)).trans ?_
  refine (position_gen M' c a i _).trans (Eq.trans ?_ (congrArg _ (position_gen M c a i v)).symm)
  exact (PresheafOfModules.naturality_apply φ (arrow (𝟙 c)
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i)) v).symm

/-! ### The isomorphism `ε` -/

/-- Paper: Complete Proposition II.2.2.1.1 (proof), p. 160. The isomorphism
`ε = θ₀⁻¹ ∘ θ₁ : p₁^*N → p₀^*N`. -/
@[expose] def edge {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K) :
    Pull (posMap O c 1 1) (((inZero O).obj M).value c) ⟶
      Pull (posMap O c 1 0) (((inZero O).obj M).value c) :=
  letI := position_isIso hM c 1 0
  position M c 1 1 ≫ inv (position M c 1 0)

/-- Characterizing lemma for `edge`: `θ₀ ∘ ε = θ₁`. -/
theorem position_edge {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K)
    (x) : position M c 1 0 (edge hM c x) = position M c 1 1 x := by
  have := position_isIso hM c 1 0
  have h : edge hM c ≫ position M c 1 0 = position M c 1 1 := by
    rw [edge, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact congrArg (fun t => t.hom x) h

/-- `ε` is an isomorphism. -/
theorem edge_isIso {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K) :
    IsIso (edge hM c) := by
  have := position_isIso hM c 1 0
  have := position_isIso hM c 1 1
  rw [edge]
  infer_instance

/-- The maps `θ_i` are injective for a cartesian module. -/
theorem position_injective {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M)
    (c : K) (a : ℕ) (i : Fin (a + 1)) : Function.Injective (position M c a i) := by
  have := position_isIso hM c a i
  exact (ConcreteCategory.bijective_of_isIso (position M c a i)).1

/-- The pullback of `ε` along a simplicial operator `θ` compares the positions `θ(0)` and
`θ(1)`. -/
theorem position_edgePull {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K)
    {b : ℕ} (θ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk b) {l l' : Fin (b + 1)}
    (hl : θ.toOrderHom (0 : Fin 2) = l) (hl' : θ.toOrderHom (1 : Fin 2) = l')
    (h₀ : (degMap O (𝟙 c) θ).comp (posMap O c 1 0) = posMap O c b l)
    (h₁ : (degMap O (𝟙 c) θ).comp (posMap O c 1 1) = posMap O c b l')
    (x : Pull (posMap O c b l') (((inZero O).obj M).value c)) :
    position M c b l (edgePull (degMap O (𝟙 c) θ) h₀ h₁ (edge hM c) x) =
      position M c b l' x := by
  have key : edgePull (degMap O (𝟙 c) θ) h₀ h₁ (edge hM c) ≫ position M c b l =
      position M c b l' := by
    refine pull_hom_ext fun v => ?_
    refine (congrArg (position M c b l) (edgePull_gen _ h₀ h₁ (edge hM c) v)).trans ?_
    refine (position_base M c θ 0 hl h₀ _).trans ?_
    rw [position_edge, ← position_base M c θ 1 hl' h₁, pullBase_gen]
  exact congrArg (fun t => t.hom x) key

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The finite projective modules over the diagram
whose transition maps induce isomorphisms after extension of scalars along every arrow. -/
@[expose] def IsCartesian : ObjectProperty (PresheafOfModulesOfCommRing.{u} O) := FiniteCartesian O

/-- `s^*ε = 1`, with the target written over any copy of the identity of `B^0`. -/
theorem edge_unit {M : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M) (c : K)
    {q : degRing O c 0 →+* degRing O c 0} (hq : posMap O c 0 0 = q)
    (h₀ : (degenMap O c).comp (posMap O c 1 0) = q)
    (h₁ : (degenMap O c).comp (posMap O c 1 1) = q) :
    edgePull (degenMap O c) h₀ h₁ (edge hM c) = 𝟙 _ := by
  subst hq
  refine pull_hom_ext fun v => position_injective hM c 0 0 ?_
  exact position_edgePull hM c (SimplexCategory.σ (n := 0) 0) (Subsingleton.elim (α := Fin 1) _ _)
    (Subsingleton.elim (α := Fin 1) _ _) h₀ h₁ _

/-- Paper: Complete Proposition II.2.2.1.1 (proof), p. 160. The system with transport given by a
cartesian module: "The two crystal identifications in degree one give `ε`, and functoriality gives
both identities." -/
@[expose] def toTransport (M : PresheafOfModulesOfCommRing.{u} O) (hM : FiniteCartesian O M) :
    Transport O where
  system := (inZero O).obj M
  map := edge hM
  natural {c c'} g v := by
    refine position_injective hM c' 1 0 ?_
    refine (position_square M g (𝟙 _) 0 _).trans ?_
    refine (congrArg (trans M g (𝟙 _)) (position_edge hM c _)).trans ?_
    refine Eq.trans ?_ (position_edge hM c' _).symm
    refine (position_square M g (𝟙 _) 1 _).symm.trans ?_
    exact congrArg (position M c' 1 1) (pullSquare_gen _ _ _ v)
  unit c := edge_unit hM c (degMap_id O c 0 ▸ congrArg (degMap O (𝟙 c))
    (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _))) _ _
  cocycle c := by
    refine pull_hom_ext fun v => position_injective hM c 2 0 ?_
    refine (position_edgePull hM c (SimplexCategory.δ (n := 1) 2) (l := (0 : Fin 3))
      (l' := (1 : Fin 3)) rfl rfl (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl) _).trans ?_
    refine (position_edgePull hM c (SimplexCategory.δ (n := 1) 0) (l := (1 : Fin 3))
      (l' := (2 : Fin 3)) rfl rfl (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl) _).trans ?_
    exact (position_edgePull hM c (SimplexCategory.δ (n := 1) 1) (l := (0 : Fin 3))
      (l' := (2 : Fin 3)) rfl rfl (edgeMap_posMap O c 1 0 (l := 0) rfl)
        (edgeMap_posMap O c 1 1 (l := 2) rfl) _).symm

/-- Maps of cartesian modules commute with `ε`. -/
theorem edge_naturality {M M' : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M)
    (hM' : FiniteCartesian O M') (φ : M ⟶ M') (c : K) :
    pullMap _ (DegreeZeroSystem.component ((inZero O).map φ) c) ≫ edge hM' c =
      edge hM c ≫ pullMap _ (DegreeZeroSystem.component ((inZero O).map φ) c) := by
  refine pull_hom_ext fun v => position_injective hM' c 1 0 ?_
  have e (i : Fin 2) (x) := congrArg (fun t => t.hom x) (position_map φ c 1 i)
  refine (position_edge hM' c _).trans ((e 1 _).trans ?_)
  refine (congrArg (φ.app _) (position_edge hM c _).symm).trans ?_
  exact (e 0 _).symm

instance instIsMonoidalIsCartesian : (IsCartesian O).IsMonoidal := finiteCartesian_isMonoidal O

private theorem ii22_smul_tmul_smul {S : Type u} [CommRing S] (M N : ModuleCat.{u} S) (r r' : S)
    (x : M) (y : N) : r' • r • (x ⊗ₜ[S] y : (M ⊗ N : ModuleCat.{u} S)) =
      ((r • x) ⊗ₜ[S] (r' • y) : (M ⊗ N : ModuleCat.{u} S)) := by
  refine Eq.trans ?_ (TensorProduct.tmul_smul r' _ _).symm
  exact congrArg (r' • ·) (TensorProduct.smul_tmul' r x y)

/-- The maps `θ_i` of a tensor product. -/
theorem position_mul (M M' : PresheafOfModulesOfCommRing.{u} O) (c : K) (a : ℕ) (i : Fin (a + 1))
    (x : Pull (posMap O c a i) (((inZero O).obj M).value c))
    (y : Pull (posMap O c a i) (((inZero O).obj M').value c)) :
    position (M ⊗ M') c a i (pullMul _ (((inZero O).obj M).value c)
      (((inZero O).obj M').value c) x y) =
        (position M c a i x ⊗ₜ[degRing O c a] position M' c a i y :
          (value M c a ⊗ value M' c a : ModuleCat _)) := by
  refine pull_induction _ _ (P := fun x => position (M ⊗ M') c a i
    (pullMul _ (((inZero O).obj M).value c) (((inZero O).obj M').value c) x y) =
      (position M c a i x ⊗ₜ[degRing O c a] position M' c a i y :
        (value M c a ⊗ value M' c a : ModuleCat _))) (fun r v => ?_) (fun x x' hx hx' => ?_) x
  · refine pull_induction _ _ (P := fun y => position (M ⊗ M') c a i
      (pullMul _ (((inZero O).obj M).value c) (((inZero O).obj M').value c)
        (r • pullGen _ _ v) y) =
        (position M c a i (r • pullGen _ _ v) ⊗ₜ[degRing O c a] position M' c a i y :
          (value M c a ⊗ value M' c a : ModuleCat _))) (fun r' w => ?_) (fun y y' hy hy' => ?_) y
    · have e₁ : position M c a i (r • pullGen _ _ v) = r • position M c a i (pullGen _ _ v) :=
        map_smul (position M c a i).hom r _
      have e₂ : position M' c a i (r' • pullGen _ _ w) = r' • position M' c a i (pullGen _ _ w) :=
        map_smul (position M' c a i).hom r' _
      rw [e₁, e₂, map_smul, map_smul, LinearMap.smul_apply, pullMul_gen, position_gen M,
        position_gen M']
      refine (map_smul (position (M ⊗ M') c a i).hom r' _).trans ?_
      refine (congrArg (r' • ·) (map_smul (position (M ⊗ M') c a i).hom r _)).trans ?_
      refine (congrArg (fun z => r' • r • z) (position_gen (M ⊗ M') c a i _)).trans ?_
      exact ii22_smul_tmul_smul (value M c a) (value M' c a) r r' _ _
    · rw [map_add, map_add]
      refine Eq.trans ?_ (TensorProduct.tmul_add _ _ _).symm
      exact (map_add (position (M ⊗ M') c a i).hom _ _).trans (congrArg₂ (· + ·) hy hy')
  · rw [map_add, map_add]
    refine Eq.trans ?_ (TensorProduct.add_tmul _ _ _).symm
    exact (map_add (position (M ⊗ M') c a i).hom _ _).trans (congrArg₂ (· + ·) hx hx')

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. "On tensor products the isomorphism is"
`ε ⊗ ε'`. -/
theorem edge_tensor {M M' : PresheafOfModulesOfCommRing.{u} O} (hM : FiniteCartesian O M)
    (hM' : FiniteCartesian O M') (c : K) :
    edge (finiteCartesian_tensor O hM hM') c = edgeTensor (edge hM c) (edge hM' c) := by
  refine pull_tensor_ext fun v w =>
    position_injective (finiteCartesian_tensor O hM hM') c 1 0 ?_
  refine (position_edge (finiteCartesian_tensor O hM hM') c _).trans ?_
  refine Eq.trans ?_ (congrArg (position (M ⊗ M') c 1 0)
    (edgeTensor_gen (edge hM c) (edge hM' c) v w)).symm
  refine Eq.trans ?_ (position_mul M M' c 1 0 _ _).symm
  rw [position_edge, position_edge]
  exact (congrArg (position (M ⊗ M') c 1 1) (pullMul_gen _ _ _ v w)).symm.trans
    (position_mul M M' c 1 1 _ _)

end Cosimplicial

open Cosimplicial

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The functor from cartesian modules to systems
with transport. -/
@[expose] def stratify : (IsCartesian O).FullSubcategory ⥤ Transport O where
  obj M := toTransport M.obj M.property
  map {M M'} φ := ⟨(inZero O).map φ.hom, edge_naturality M.property M'.property φ.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Characterizing lemma for `stratify`: `ε = θ₀⁻¹ ∘ θ₁`. -/
theorem stratify_map (M : (IsCartesian O).FullSubcategory) (c : K) :
    ((stratify O).obj M).map c = edge M.property c := by rfl

/-- The comparison `N ⊗ N' ≅ (M ⊗ M')_0` of systems with transport. -/
@[expose] def stratifyTensor (M M' : (IsCartesian O).FullSubcategory) :
    (stratify O).obj M ⊗ (stratify O).obj M' ≅ (stratify O).obj (M ⊗ M') :=
  Transport.isoMk (X := (stratify O).obj M ⊗ (stratify O).obj M') (Y := (stratify O).obj (M ⊗ M'))
    (Functor.Monoidal.μIso (inZero O) M.obj M'.obj) fun c x => by
      refine (congrArg (fun t => t.hom (pullGen _ _ x))
        (edge_tensor M.property M'.property c)).trans ?_
      exact (congrArg (fun t => t.hom (edgeTensor (edge M.property c) (edge M'.property c)
        (pullGen _ _ x))) ((extendScalars (posMap O c 1 0)).map_id _)).symm

end Masullo.PartII.Chapter2
