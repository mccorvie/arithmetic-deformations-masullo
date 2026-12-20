module

public import Masullo.PartII.Chapter2.UncompletedCrystals.Transport
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # The tensor category of stratified systems

Complete, Part II, Proposition II.2.2.1.1, p. 160 and Theorem II.2.2.2.2, p. 162. The tensor product
of two systems with transport is `N ⊗ N'` with `ε ⊗ ε'`; the unit is the system `B^0_c` with the
canonical identification of its two pullbacks. All the constraints are those of the modules `N_c`.
Stratified systems (`IsStratified`) are closed under tensor products. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

section Algebra

variable {S T : Type u} [CommRing S] [CommRing T]

/-- Base change of a tensor product of linear maps, on products. -/
theorem pullMap_mul (p : S →+* T) {M N M' N' : ModuleCat.{u} S} (g : M ⟶ M') (h : N ⟶ N')
    (x : Pull p M) (y : Pull p N) : pullMap p (g ⊗ₘ h) (pullMul p M N x y) =
      pullMul p M' N' (pullMap p g x) (pullMap p h y) := by
  refine pull_induction p M (P := fun x => pullMap p (g ⊗ₘ h) (pullMul p M N x y) =
    pullMul p M' N' (pullMap p g x) (pullMap p h y)) (fun b v => ?_) (fun x x' hx hx' => ?_) x
  · refine pull_induction p N (P := fun y => pullMap p (g ⊗ₘ h)
      (pullMul p M N (b • pullGen p M v) y) =
      pullMul p M' N' (pullMap p g (b • pullGen p M v)) (pullMap p h y))
      (fun c w => ?_) (fun y y' hy hy' => ?_) y
    · simp only [map_smul, LinearMap.smul_apply, pullMul_gen, pullMap_gen]
      rfl
    · simp only [map_add, hy, hy']
  · simp only [map_add, LinearMap.add_apply, hx, hx']

/-- The products `p^*M × p^*N → p^*(M ⊗ N)` are associative. -/
theorem pullMap_associator (p : S →+* T) {L M N : ModuleCat.{u} S} (x : Pull p L) (y : Pull p M)
    (z : Pull p N) : pullMap p (α_ L M N).hom (pullMul p (L ⊗ M) N (pullMul p L M x y) z) =
      pullMul p L (M ⊗ N) x (pullMul p M N y z) := by
  refine pull_induction p L (P := fun x => pullMap p (α_ L M N).hom
    (pullMul p (L ⊗ M) N (pullMul p L M x y) z) =
      pullMul p L (M ⊗ N) x (pullMul p M N y z)) (fun b u => ?_) (fun x x' hx hx' => ?_) x
  · refine pull_induction p M (P := fun y => pullMap p (α_ L M N).hom
      (pullMul p (L ⊗ M) N (pullMul p L M (b • pullGen p L u) y) z) =
        pullMul p L (M ⊗ N) (b • pullGen p L u) (pullMul p M N y z))
      (fun c v => ?_) (fun y y' hy hy' => ?_) y
    · refine pull_induction p N (P := fun z => pullMap p (α_ L M N).hom
        (pullMul p (L ⊗ M) N (pullMul p L M (b • pullGen p L u) (c • pullGen p M v)) z) =
          pullMul p L (M ⊗ N) (b • pullGen p L u) (pullMul p M N (c • pullGen p M v) z))
        (fun d w => ?_) (fun z z' hz hz' => ?_) z
      · simp only [map_smul, LinearMap.smul_apply, pullMul_gen, pullMap_gen]
        rfl
      · simp only [map_add, hz, hz']
    · simp only [map_add, LinearMap.add_apply, hy, hy']
  · simp only [map_add, LinearMap.add_apply, hx, hx']

/-- The generator `1 ⊗ 1` of `p^*S = T`. -/
@[expose] def pullOne (p : S →+* T) : Pull p (𝟙_ (ModuleCat.{u} S)) := pullGen p _ (1 : S)

/-- The generators of `p^*S = T` are the multiples `p(b) (1 ⊗ 1)`. -/
theorem pullGen_unit (p : S →+* T) (b : S) :
    pullGen p (𝟙_ (ModuleCat.{u} S)) b = p b • pullOne p := by
  rw [pullOne, ← map_smulₛₗ]
  exact congrArg _ (mul_one b).symm

/-- Multiplication by `1 ⊗ 1` on the left is the left unitor. -/
theorem pullMap_leftUnitor (p : S →+* T) {N : ModuleCat.{u} S} (y : Pull p N) :
    pullMap p (λ_ N).hom (pullMul p (𝟙_ (ModuleCat.{u} S)) N (pullOne p) y) = y := by
  refine pull_induction p N (P := fun y => pullMap p (λ_ N).hom
    (pullMul p (𝟙_ (ModuleCat.{u} S)) N (pullOne p) y) = y) (fun c w => ?_)
    (fun y y' hy hy' => ?_) y
  · rw [map_smul, pullOne, pullMul_gen, map_smul, pullMap_gen]
    exact congrArg (fun t => c • pullGen p N t) (one_smul S w)
  · rw [map_add, map_add, hy, hy']

/-- Multiplication by `1 ⊗ 1` on the right is the right unitor. -/
theorem pullMap_rightUnitor (p : S →+* T) {N : ModuleCat.{u} S} (x : Pull p N) :
    pullMap p (ρ_ N).hom (pullMul p N (𝟙_ (ModuleCat.{u} S)) x (pullOne p)) = x := by
  refine pull_induction p N (P := fun x => pullMap p (ρ_ N).hom
    (pullMul p N (𝟙_ (ModuleCat.{u} S)) x (pullOne p)) = x) (fun c w => ?_)
    (fun y y' hy hy' => ?_) x
  · rw [map_smul, LinearMap.smul_apply, pullOne, pullMul_gen, map_smul, pullMap_gen]
    exact congrArg (fun t => c • pullGen p N t) (one_smul S w)
  · rw [map_add, LinearMap.add_apply, map_add, hy, hy']

/-- The `p₁`-semilinear map `S → p₀^*S`, `b ↦ p₁(b) (1 ⊗ 1)`. -/
@[expose] def unitSemilinear (p₀ p₁ : S →+* T) :
    (𝟙_ (ModuleCat.{u} S)) →ₛₗ[p₁] Pull p₀ (𝟙_ (ModuleCat.{u} S)) where
  toFun := fun b : S => p₁ b • pullOne p₀
  map_add' := fun b c => (congrArg (· • pullOne p₀) (map_add p₁ b c)).trans (add_smul _ _ _)
  map_smul' := fun b c => (congrArg (· • pullOne p₀) (map_mul p₁ b c)).trans (mul_smul _ _ _)

/-- The canonical identification `p₁^*S = T = p₀^*S`, with `1 ⊗ 1 ↦ 1 ⊗ 1`. -/
@[expose] def unitEdge (p₀ p₁ : S →+* T) :
    Pull p₁ (𝟙_ (ModuleCat.{u} S)) ⟶ Pull p₀ (𝟙_ (ModuleCat.{u} S)) :=
  pullLift p₁ (unitSemilinear p₀ p₁)

/-- Characterizing lemma for `unitEdge`. -/
theorem unitEdge_gen (p₀ p₁ : S →+* T) (b : S) :
    unitEdge p₀ p₁ (pullGen p₁ (𝟙_ (ModuleCat.{u} S)) b) = p₁ b • pullOne p₀ :=
  pullLift_gen p₁ (unitSemilinear p₀ p₁) b

/-- Characterizing lemma for `unitEdge` on `1 ⊗ 1`. -/
theorem unitEdge_one (p₀ p₁ : S →+* T) : unitEdge p₀ p₁ (pullOne p₁) = pullOne p₀ := by
  refine (unitEdge_gen p₀ p₁ 1).trans ?_
  rw [map_one, one_smul]

/-- The canonical identification commutes with pullback. -/
theorem edgePull_unitEdge {T' : Type u} [CommRing T'] {p₀ p₁ : S →+* T} {q₀ q₁ : S →+* T'}
    (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁) :
    edgePull t h₀ h₁ (unitEdge p₀ p₁) = unitEdge q₀ q₁ := by
  refine pull_hom_ext fun b => ?_
  refine (edgePull_gen t h₀ h₁ _ b).trans (Eq.trans ?_ (unitEdge_gen q₀ q₁ b).symm)
  rw [unitEdge_gen, map_smulₛₗ, pullOne, pullBase_gen, ← h₁]
  rfl

/-- The canonical identification of a single pullback is the identity. -/
theorem unitEdge_self (p : S →+* T) : unitEdge p p = 𝟙 _ := by
  refine pull_hom_ext fun b => ?_
  exact (unitEdge_gen p p b).trans (pullGen_unit p b).symm

/-- The canonical identifications compose. -/
theorem unitEdge_comp (p₀ p₁ p₂ : S →+* T) :
    unitEdge p₁ p₂ ≫ unitEdge p₀ p₁ = unitEdge p₀ p₂ := by
  refine pull_hom_ext fun b => ?_
  refine (congrArg (unitEdge p₀ p₁) (unitEdge_gen p₁ p₂ b)).trans ?_
  rw [map_smul, unitEdge_one]
  exact (unitEdge_gen p₀ p₂ b).symm

/-- Linear maps out of `p^*((L ⊗ M) ⊗ N)` agree if they agree on simple tensors. -/
theorem pull_tensor_ext₃ {p : S →+* T} {L M N : ModuleCat.{u} S} {P : ModuleCat.{u} T}
    {g g' : Pull p ((L ⊗ M) ⊗ N) ⟶ P} (h : ∀ (u : L) (v : M) (w : N),
      g (pullGen p ((L ⊗ M) ⊗ N) ((u ⊗ₜ[S] v : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w)) =
        g' (pullGen p ((L ⊗ M) ⊗ N) ((u ⊗ₜ[S] v : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w))) :
    g = g' := by
  refine pull_tensor_ext fun x w => ?_
  refine TensorProduct.inductionOn (motive := fun x : L ⊗[S] M =>
    g (pullGen p ((L ⊗ M) ⊗ N) ((x : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w)) =
      g' (pullGen p ((L ⊗ M) ⊗ N) ((x : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w))) x
    (fun u v => h u v w) (fun x y hx hy => ?_)
  have e : pullGen p ((L ⊗ M) ⊗ N) (((x + y : L ⊗[S] M) : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w) =
      pullGen p ((L ⊗ M) ⊗ N) ((x : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w) +
        pullGen p ((L ⊗ M) ⊗ N) ((y : (L ⊗ M : ModuleCat.{u} S)) ⊗ₜ[S] w) :=
    (congrArg (pullGen p ((L ⊗ M) ⊗ N)) (TensorProduct.add_tmul x y w)).trans (map_add _ _ _)
  rw [e, map_add, map_add, hx, hy]

end Algebra

section Constraints

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem ii22_associator_refl (X Y Z : C) :
    (((Iso.refl ((X ⊗ Y) ⊗ Z)).symm ≪≫ ((Iso.refl (X ⊗ Y)).symm ⊗ᵢ .refl Z)) ≪≫ α_ X Y Z ≪≫
      ((.refl X ⊗ᵢ Iso.refl (Y ⊗ Z)) ≪≫ Iso.refl (X ⊗ (Y ⊗ Z)))).hom = (α_ X Y Z).hom := by
  simp

private theorem ii22_leftUnitor_refl (X : C) :
    (((Iso.refl (𝟙_ C ⊗ X)).symm ≪≫ ((Iso.refl (𝟙_ C)).symm ⊗ᵢ .refl X)) ≪≫ λ_ X).hom =
      (λ_ X).hom := by
  simp

private theorem ii22_rightUnitor_refl (X : C) :
    (((Iso.refl (X ⊗ 𝟙_ C)).symm ≪≫ (.refl X ⊗ᵢ (Iso.refl (𝟙_ C)).symm)) ≪≫ ρ_ X).hom =
      (ρ_ X).hom := by
  simp

end Constraints

variable {K : Type v} [Category.{w} K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}

namespace Transport

open DegreeZeroSystem

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The unit: the system of the rings `B^0_c`, with
the canonical identification of the two pullbacks. -/
@[expose] def unitObj : Transport O where
  system := 𝟙_ (DegreeZeroSystem O)
  map c := unitEdge (posMap O c 1 0) (posMap O c 1 1)
  natural {c c'} g b := by
    refine (congrArg _ (unitEdge_gen (posMap O c 1 0) (posMap O c 1 1) b)).trans ?_
    refine ((map_smulₛₗ _ _ _).trans ?_).trans
      (unitEdge_gen (posMap O c' 1 0) (posMap O c' 1 1)
        ((degMap O g (𝟙 (SimplexCategory.mk 0))) b)).symm
    have h₁ := pullSquare_gen (degMap O g (𝟙 (SimplexCategory.mk 1)))
      (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0) ((𝟙_ (DegreeZeroSystem O)).trans g)
      (1 : degRing O c 0)
    refine congrArg₂ (· • ·) (RingHom.congr_fun (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 1) b)
      (h₁.trans ?_)
    exact congrArg (pullGen (posMap O c' 1 0) (𝟙_ (ModuleCat.{u} (degRing O c' 0))))
      (map_one (degMap O g (𝟙 (SimplexCategory.mk 0))))
  unit c := (edgePull_unitEdge _ _ _).trans (unitEdge_self _)
  cocycle c := by
    refine (congrArg₂ (· ≫ ·) (edgePull_unitEdge _ _ _) (edgePull_unitEdge _ _ _)).trans ?_
    exact (unitEdge_comp _ _ _).trans (edgePull_unitEdge _ _ _).symm

/-- The tensor product of two maps of systems with transport. -/
@[expose] def tensorMap {X Y X' Y' : Transport O} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensor X X' ⟶ tensor Y Y' where
  hom := f.hom ⊗ₘ g.hom
  comm c := by
    refine pull_tensor_ext fun v w => ?_
    refine (congrArg (edgeTensor (Y.map c) (Y'.map c))
      (pullMap_gen _ (component f.hom c ⊗ₘ component g.hom c) (v ⊗ₜ w))).trans ?_
    refine ((edgeTensor_gen (Y.map c) (Y'.map c) (component f.hom c v)
      (component g.hom c w)).trans ?_).trans
        (congrArg (pullMap _ (component f.hom c ⊗ₘ component g.hom c))
          (edgeTensor_gen (X.map c) (X'.map c) v w)).symm
    refine Eq.trans ?_ (pullMap_mul _ _ _ _ _).symm
    exact congrArg₂ (fun x y => pullMul _ _ _ x y) ((comm_iff f.hom c).1 (f.comm c) v)
      ((comm_iff g.hom c).1 (g.comm c) w)

/-- The associator commutes with `ε`. -/
theorem associator_comm (X Y Z : Transport O) (c : K) :
    pullMap _ (α_ (X.system.value c) (Y.system.value c) (Z.system.value c)).hom ≫
        edgeTensor (X.map c) (edgeTensor (Y.map c) (Z.map c)) =
      edgeTensor (edgeTensor (X.map c) (Y.map c)) (Z.map c) ≫
        pullMap _ (α_ (X.system.value c) (Y.system.value c) (Z.system.value c)).hom := by
  refine pull_tensor_ext₃ fun u v w => ?_
  refine (congrArg (edgeTensor (X.map c) (edgeTensor (Y.map c) (Z.map c)))
    (pullMap_gen _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (pullMap _ _) (edgeTensor_gen (edgeTensor (X.map c) (Y.map c))
    (Z.map c) _ w)).symm
  refine Eq.trans ?_ (pullMap_associator _ (X.map c (pullGen _ _ u)) (Y.map c (pullGen _ _ v))
    (Z.map c (pullGen _ _ w))).symm
  rfl

/-- The left unitor commutes with `ε`. -/
theorem leftUnitor_comm (X : Transport O) (c : K) :
    pullMap _ (λ_ (X.system.value c)).hom ≫ X.map c =
      edgeTensor (unitEdge (posMap O c 1 0) (posMap O c 1 1)) (X.map c) ≫
        pullMap _ (λ_ (X.system.value c)).hom := by
  refine pull_tensor_ext fun b v => ?_
  refine (congrArg (X.map c) (pullMap_gen _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (pullMap _ _)
    (edgeTensor_gen (unitEdge (posMap O c 1 0) (posMap O c 1 1)) (X.map c) b v)).symm
  rw [unitEdge_gen, map_smul, LinearMap.smul_apply, map_smul, pullMap_leftUnitor, ← map_smul,
    ← map_smulₛₗ]
  rfl

/-- The right unitor commutes with `ε`. -/
theorem rightUnitor_comm (X : Transport O) (c : K) :
    pullMap _ (ρ_ (X.system.value c)).hom ≫ X.map c =
      edgeTensor (X.map c) (unitEdge (posMap O c 1 0) (posMap O c 1 1)) ≫
        pullMap _ (ρ_ (X.system.value c)).hom := by
  refine pull_tensor_ext fun v b => ?_
  refine (congrArg (X.map c) (pullMap_gen _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (pullMap _ _)
    (edgeTensor_gen (X.map c) (unitEdge (posMap O c 1 0) (posMap O c 1 1)) v b)).symm
  rw [unitEdge_gen, map_smul, map_smul, pullMap_rightUnitor, ← map_smul, ← map_smulₛₗ]
  rfl

/-- The operations of the tensor category of systems with transport. The constraints are those of
the underlying systems of modules. -/
instance instMonoidalStructTransport : MonoidalCategoryStruct (Transport O) where
  tensorObj := tensor
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f X := tensorMap f (𝟙 X)
  tensorHom := tensorMap
  tensorUnit := unitObj O
  associator X Y Z := isoMk (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z))
    (α_ X.system Y.system Z.system) fun c v =>
      (comm_iff (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z))
        (α_ X.system Y.system Z.system).hom c).1 (associator_comm X Y Z c) v
  leftUnitor X := isoMk (X := tensor (unitObj O) X) (λ_ X.system) fun c v =>
      (comm_iff (X := tensor (unitObj O) X) (λ_ X.system).hom c).1 (leftUnitor_comm X c) v
  rightUnitor X := isoMk (X := tensor X (unitObj O)) (ρ_ X.system) fun c v =>
      (comm_iff (X := tensor X (unitObj O)) (ρ_ X.system).hom c).1 (rightUnitor_comm X c) v

/-- The constraints are induced from the systems of modules. -/
@[expose] def inducing : Monoidal.InducingFunctorData (forget O) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact id_tensorHom X.system f.hom
  whiskerRight_eq f X := by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact tensorHom_id f.hom X.system
  tensorHom_eq f g := ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq X Y Z := by exact (ii22_associator_refl X.system Y.system Z.system).symm
  leftUnitor_eq X := by exact (ii22_leftUnitor_refl X.system).symm
  rightUnitor_eq X := by exact (ii22_rightUnitor_refl X.system).symm

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The tensor category of systems with
transport. -/
instance instMonoidalTransport : MonoidalCategory (Transport O) :=
  Monoidal.induced (forget O) inducing

/-- The underlying system is compatible with tensor products. -/
instance instMonoidalForget : (forget O).Monoidal :=
  Monoidal.fromInducedMonoidal (forget O) inducing

/-- The system underlying a tensor product. -/
theorem tensor_system (X Y : Transport O) : (X ⊗ Y).system = X.system ⊗ Y.system := by rfl

/-- The map `ε` of a tensor product is `ε ⊗ ε'`. -/
theorem tensor_map (X Y : Transport O) (c : K) :
    (X ⊗ Y).map c = edgeTensor (X.map c) (Y.map c) := by rfl

end Transport

end Masullo.PartII.Chapter2
