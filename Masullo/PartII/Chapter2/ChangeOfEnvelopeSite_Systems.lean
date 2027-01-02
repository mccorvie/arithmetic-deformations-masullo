module

public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal

/-!
# Stratified systems under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147, and Proposition II.2.2.1.1, p. 160. Let
`β : O ≅ O'` be an isomorphism of diagrams `(c, [a]) ↦ B^a_c` of rings. A system of modules `N_c`
over the rings `B'^0_c` with a transport `ε : p₁^*N → p₀^*N` is, by restriction of scalars along
`β`, a system over the rings `B^0_c` with the same modules; the isomorphisms
`p_i^*(N|_{B^0}) ≅ p_i^*N` over `B^1_c ≅ B'^1_c` carry its transport to `ε`. This gives an
equivalence of the categories of systems with transport, which is compatible with the passage from
cartesian modules to stratified systems and with the operators `∇`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open CategoryTheory Opposite ModuleCat Masullo.ADIV Masullo.PartII.Chapter2
open DegreeZeroSystem

universe u v w

/-! ### Semilinear maps between scalar extensions -/

section Squares

variable {S S₁ S₂ S' T T₁ T₂ T' : Type u} [CommRing S] [CommRing S₁] [CommRing S₂] [CommRing S']
  [CommRing T] [CommRing T₁] [CommRing T₂] [CommRing T']

/-- Two composites of maps of scalar extensions agree if they agree on rings and on modules. -/
theorem pullSquare_comm {p : S →+* T} {p₁ : S₁ →+* T₁} {p₂ : S₂ →+* T₂} {p' : S' →+* T'}
    {r₁ : S →+* S₁} {r₂ : S →+* S₂} {s₁ : S₁ →+* S'} {s₂ : S₂ →+* S'}
    (t₁ : T →+* T₁) (t₂ : T →+* T₂) (z₁ : T₁ →+* T') (z₂ : T₂ →+* T')
    (h₁ : t₁.comp p = p₁.comp r₁) (h₂ : t₂.comp p = p₂.comp r₂)
    (k₁ : z₁.comp p₁ = p'.comp s₁) (k₂ : z₂.comp p₂ = p'.comp s₂)
    {N : ModuleCat.{u} S} {N₁ : ModuleCat.{u} S₁} {N₂ : ModuleCat.{u} S₂} {N' : ModuleCat.{u} S'}
    (φ₁ : N →ₛₗ[r₁] N₁) (φ₂ : N →ₛₗ[r₂] N₂) (ψ₁ : N₁ →ₛₗ[s₁] N') (ψ₂ : N₂ →ₛₗ[s₂] N')
    (hT : z₁.comp t₁ = z₂.comp t₂) (hN : ∀ v, ψ₁ (φ₁ v) = ψ₂ (φ₂ v)) (x : Pull p N) :
    pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ x) = pullSquare z₂ k₂ ψ₂ (pullSquare t₂ h₂ φ₂ x) := by
  refine pull_induction p N (P := fun x => pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ x) =
    pullSquare z₂ k₂ ψ₂ (pullSquare t₂ h₂ φ₂ x)) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, pullSquare_gen, pullSquare_gen,
      pullSquare_gen, pullSquare_gen, hN]
    exact congrArg (· • _) (RingHom.congr_fun hT b)
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- A map of scalar extensions which is the identity on rings and modules is the identity. -/
theorem pullSquare_comp_eq_self {p : S →+* T} {p₁ : S₁ →+* T₁} {r₁ : S →+* S₁} {s₁ : S₁ →+* S}
    (t₁ : T →+* T₁) (z₁ : T₁ →+* T) (h₁ : t₁.comp p = p₁.comp r₁) (k₁ : z₁.comp p₁ = p.comp s₁)
    {N : ModuleCat.{u} S} {N₁ : ModuleCat.{u} S₁} (φ₁ : N →ₛₗ[r₁] N₁) (ψ₁ : N₁ →ₛₗ[s₁] N)
    (hT : z₁.comp t₁ = RingHom.id T) (hN : ∀ v, ψ₁ (φ₁ v) = v) (x : Pull p N) :
    pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ x) = x := by
  refine pull_induction p N (P := fun x => pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ x) = x)
    (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smulₛₗ, pullSquare_gen, pullSquare_gen, hN]
    exact congrArg (· • _) (RingHom.congr_fun hT b)
  · rw [map_add, map_add, hx, hy]

/-- Changing the module by a linear map, and then the rings back and forth, is the identity if the
maps of rings and of modules compose to the identity. -/
theorem pullSquare_comp_pullMap {p : S →+* T} {p₁ : S₁ →+* T₁} {r₁ : S →+* S₁} {s₁ : S₁ →+* S}
    (t₁ : T →+* T₁) (z₁ : T₁ →+* T) (h₁ : t₁.comp p = p₁.comp r₁) (k₁ : z₁.comp p₁ = p.comp s₁)
    {N N₂ : ModuleCat.{u} S} {N₁ : ModuleCat.{u} S₁} (g : N ⟶ N₂) (φ₁ : N₂ →ₛₗ[r₁] N₁)
    (ψ₁ : N₁ →ₛₗ[s₁] N) (hT : z₁.comp t₁ = RingHom.id T) (hN : ∀ v, ψ₁ (φ₁ (g v)) = v)
    (x : Pull p N) : pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ (pullMap p g x)) = x := by
  refine pull_induction p N (P := fun x =>
    pullSquare z₁ k₁ ψ₁ (pullSquare t₁ h₁ φ₁ (pullMap p g x)) = x)
    (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, pullMap_gen, pullSquare_gen, pullSquare_gen, hN]
    exact congrArg (· • _) (RingHom.congr_fun hT b)
  · rw [map_add, map_add, map_add, hx, hy]

/-- Maps of scalar extensions are natural in linear maps of the modules. -/
theorem pullSquare_pullMap {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {M N : ModuleCat.{u} S} {M' N' : ModuleCat.{u} S'}
    (φ : M →ₛₗ[r] M') (ψ : N →ₛₗ[r] N') (g : M ⟶ N) (g' : M' ⟶ N') (w : ∀ v, ψ (g v) = g' (φ v))
    (x : Pull p M) : pullSquare t h ψ (pullMap p g x) = pullMap p' g' (pullSquare t h φ x) := by
  refine pull_induction p M (P := fun x => pullSquare t h ψ (pullMap p g x) =
    pullMap p' g' (pullSquare t h φ x)) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, pullMap_gen, pullSquare_gen, pullSquare_gen,
      pullMap_gen, w]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- A map of scalar extensions after a linear map of the modules. -/
theorem pullSquare_of_comp {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {M N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'}
    (φ : M →ₛₗ[r] N') (ψ : N →ₛₗ[r] N') (g : M ⟶ N) (w : ∀ v, ψ (g v) = φ v) (x : Pull p M) :
    pullSquare t h ψ (pullMap p g x) = pullSquare t h φ x := by
  refine pull_induction p M (P := fun x => pullSquare t h ψ (pullMap p g x) =
    pullSquare t h φ x) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, pullMap_gen, pullSquare_gen, pullSquare_gen, w]
  · rw [map_add, map_add, map_add, hx, hy]

/-- Maps of scalar extensions commute with the change of the larger ring. -/
theorem pullSquare_pullBase {p : S →+* T} {q : S →+* T₁} {p' : S' →+* T'} {q' : S' →+* T₂}
    {r : S →+* S'} (z : T →+* T') (z₁ : T₁ →+* T₂) (k : z.comp p = p'.comp r)
    (l : z₁.comp q = q'.comp r) (t : T →+* T₁) (t' : T' →+* T₂) (ht : z₁.comp t = t'.comp z)
    (h : t.comp p = q) (h' : t'.comp p' = q') {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'}
    (φ : N →ₛₗ[r] N') (x : Pull p N) :
    pullSquare z₁ l φ (pullBase t h N x) = pullBase t' h' N' (pullSquare z k φ x) := by
  refine pull_induction p N (P := fun x => pullSquare z₁ l φ (pullBase t h N x) =
    pullBase t' h' N' (pullSquare z k φ x)) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, pullSquare_gen, pullBase_gen,
      pullBase_gen, pullSquare_gen]
    exact congrArg (· • pullGen q' N' (φ v)) (RingHom.congr_fun ht b)
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Maps of scalar extensions carry `t^*ε` to `t'^*ε'` if they carry `ε` to `ε'`. -/
theorem pullSquare_edgePull {p₀ p₁ : S →+* T} {q₀ q₁ : S →+* T₁} {p₀' p₁' : S' →+* T'}
    {q₀' q₁' : S' →+* T₂} {r : S →+* S'} (z : T →+* T') (z₁ : T₁ →+* T₂)
    (k₀ : z.comp p₀ = p₀'.comp r) (k₁ : z.comp p₁ = p₁'.comp r)
    (l₀ : z₁.comp q₀ = q₀'.comp r) (l₁ : z₁.comp q₁ = q₁'.comp r)
    (t : T →+* T₁) (t' : T' →+* T₂) (ht : z₁.comp t = t'.comp z)
    (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁) (h₀' : t'.comp p₀' = q₀') (h₁' : t'.comp p₁' = q₁')
    {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N')
    (ε : Pull p₁ N ⟶ Pull p₀ N) (ε' : Pull p₁' N' ⟶ Pull p₀' N')
    (hε : ∀ x, pullSquare z k₀ φ (ε x) = ε' (pullSquare z k₁ φ x)) (x : Pull q₁ N) :
    pullSquare z₁ l₀ φ (edgePull t h₀ h₁ ε x) =
      edgePull t' h₀' h₁' ε' (pullSquare z₁ l₁ φ x) := by
  refine pull_induction q₁ N (P := fun x => pullSquare z₁ l₀ φ (edgePull t h₀ h₁ ε x) =
    edgePull t' h₀' h₁' ε' (pullSquare z₁ l₁ φ x)) (fun b v => ?_) (fun x y hx hy => ?_) x
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, pullSquare_gen, edgePull_gen, edgePull_gen,
      ← pullSquare_gen z k₁ φ v, ← hε, pullSquare_pullBase z z₁ k₀ l₀ t t' ht h₀ h₀' φ]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- A linear map, conjugated by semilinear maps over inverse maps of rings. -/
@[expose] def conjugate {z : T →+* T'} {z' : T' →+* T} (hz : z'.comp z = RingHom.id T)
    {P Q : ModuleCat.{u} T} {P' Q' : ModuleCat.{u} T'} (F : P →ₛₗ[z] P') (E : Q' →ₛₗ[z'] Q)
    (ε : P' ⟶ Q') : P ⟶ Q :=
  ModuleCat.ofHom
    { toFun := fun x => E (ε (F x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun b x => by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ]
        exact congrArg (· • E (ε (F x))) (RingHom.congr_fun hz b) }

/-- The value of `conjugate`. -/
theorem conjugate_apply {z : T →+* T'} {z' : T' →+* T} (hz : z'.comp z = RingHom.id T)
    {P Q : ModuleCat.{u} T} {P' Q' : ModuleCat.{u} T'} (F : P →ₛₗ[z] P') (E : Q' →ₛₗ[z'] Q)
    (ε : P' ⟶ Q') (x : P) : conjugate hz F E ε x = E (ε (F x)) := by rfl

end Squares

/-! ### Restriction of scalars along an isomorphism of diagrams of rings -/

section Scalars

/-- Restriction of scalars along an isomorphism of rings preserves finite projective modules. -/
theorem finite_projective_restrictScalars {S T : Type u} [CommRing S] [CommRing T] (t : S ≃+* T)
    (N : ModuleCat.{u} T) (h : Module.Finite T N ∧ Module.Projective T N) :
    Module.Finite S ((restrictScalars t.toRingHom).obj N) ∧
      Module.Projective S ((restrictScalars t.toRingHom).obj N) := by
  have h₁ := h.1
  have h₂ := h.2
  let _ := RingHomInvPair.of_ringEquiv t
  let _ := RingHomInvPair.symm (t : S →+* T) (t.symm : T →+* S)
  let e : N ≃ₛₗ[(t.symm : T →+* S)] (restrictScalars t.toRingHom).obj N :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => congrArg (fun z : T => z • (show N from x))
        (t.apply_symm_apply b).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    Module.Projective.of_equiv e⟩

variable {C : Type v} [Category.{w} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Restriction of scalars of modules over a diagram of rings along an isomorphism. -/
@[expose] def scalarsChange (β : R ≅ R') :
    PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.restrictScalars (Functor.whiskerRight β.hom (forget₂ CommRingCat RingCat))

/-- The modules do not change. -/
theorem scalarsChange_obj (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) (i : Cᵒᵖ) :
    (((scalarsChange β).obj M).obj i : Type u) = M.obj i := by rfl

/-- The maps of the system do not change. -/
theorem scalarsChange_map (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j)
    (x : M.obj i) : ((scalarsChange β).obj M).map g x = M.map g x := by rfl

/-- The identity map from the restriction of scalars of a module to the module. -/
@[expose] def scalarsTo (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) (i : Cᵒᵖ) :
    LinearMap (σ := (β.hom.app i).hom) (M := (show ModuleCat (R.obj i) from
      ((scalarsChange β).obj M).obj i)) (M₂ := (show ModuleCat (R'.obj i) from M.obj i)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity map from a module to its restriction of scalars. -/
@[expose] def scalarsFrom (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) (i : Cᵒᵖ) :
    LinearMap (σ := (β.inv.app i).hom) (M := (show ModuleCat (R'.obj i) from M.obj i))
      (M₂ := (show ModuleCat (R.obj i) from ((scalarsChange β).obj M).obj i)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' b x := congrArg (fun t => HSMul.hSMul (α := R'.obj i) (β := M.obj i) t x)
    (ConcreteCategory.congr_hom (β.inv_hom_id_app i) b).symm

/-- The isomorphism of scalar extensions along an arrow of the diagrams of rings. -/
@[expose] def scalarsPull (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j) :
    Pull (R.map g).hom (((scalarsChange β).obj M).obj i) →ₛₗ[(β.hom.app j).hom]
      Pull (R'.map g).hom (M.obj i) :=
  pullSquare (β.hom.app j).hom (congrArg CommRingCat.Hom.hom (β.hom.naturality g))
    (scalarsTo β M i)

/-- `scalarsPull` is bijective. -/
theorem scalarsPull_bijective (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j) :
    Function.Bijective (scalarsPull β M g) := by
  let E : Pull (R'.map g).hom (M.obj i) →ₛₗ[(β.inv.app j).hom]
      Pull (R.map g).hom (((scalarsChange β).obj M).obj i) :=
    pullSquare (β.inv.app j).hom (congrArg CommRingCat.Hom.hom (β.inv.naturality g))
      (scalarsFrom β M i)
  exact Function.bijective_iff_has_inverse.2 ⟨E,
    fun x => pullSquare_comp_eq_self _ _ _ _ _ _
      (congrArg CommRingCat.Hom.hom (β.hom_inv_id_app j)) (fun _ => rfl) x,
    fun x => pullSquare_comp_eq_self _ _ _ _ _ _
      (congrArg CommRingCat.Hom.hom (β.inv_hom_id_app j)) (fun _ => rfl) x⟩

/-- The scalar extension of a restriction map, before and after restriction of scalars. -/
theorem chartPullback_scalarsChange (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j)
    (x : Pull (R.map g).hom (((scalarsChange β).obj M).obj i)) :
    (chartPullback R ((scalarsChange β).obj M) g x : M.obj j) =
      chartPullback R' M g (scalarsPull β M g x) := by
  let F := scalarsPull β M g
  refine pull_induction _ _ (P := fun x =>
    (chartPullback R ((scalarsChange β).obj M) g x : M.obj j) = chartPullback R' M g (F x))
      (fun b v => ?_) (fun x y hx hy => ?_) x
  · have h₁ : (chartPullback R ((scalarsChange β).obj M) g) (b • pullGen (R.map g).hom _ v) =
        b • ((scalarsChange β).obj M).map g v :=
      (map_smul (chartPullback R ((scalarsChange β).obj M) g).hom b _).trans
        (congrArg (b • ·) (chartPullback_one_tmul R ((scalarsChange β).obj M) g v))
    have h₂ : F (b • pullGen (R.map g).hom _ v) =
        (β.hom.app j).hom b • pullGen (R'.map g).hom (M.obj i) v :=
      (F.map_smulₛₗ b _).trans (congrArg _ (pullSquare_gen _ _ _ v))
    have h₃ : chartPullback R' M g ((β.hom.app j).hom b • pullGen (R'.map g).hom (M.obj i) v) =
        (β.hom.app j).hom b • M.map g v :=
      (map_smul (chartPullback R' M g).hom _ _).trans
        (congrArg _ (chartPullback_one_tmul R' M g v))
    exact h₁.trans (((congrArg (chartPullback R' M g) h₂).trans h₃).symm)
  · exact (map_add (chartPullback R ((scalarsChange β).obj M) g).hom x y).trans
      ((congrArg₂ (fun a b : M.obj j => a + b) hx hy).trans
        ((congrArg (chartPullback R' M g) (map_add F x y)).trans
          (map_add (chartPullback R' M g).hom (F x) (F y))).symm)

/-- Restriction of scalars along an isomorphism preserves the finite cartesian modules. -/
theorem finiteCartesian_scalarsChange (β : R ≅ R')
    {M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)} (hM : FiniteCartesian R' M) :
    FiniteCartesian R ((scalarsChange β).obj M) := by
  refine ⟨fun i => finite_projective_restrictScalars ((β.app i).commRingCatIsoToRingEquiv)
    (M.obj i) (hM.1 i), fun {i j} g => ?_⟩
  have h' := hM.2 g
  rw [ConcreteCategory.isIso_iff_bijective] at h' ⊢
  have h : (fun x => (chartPullback R ((scalarsChange β).obj M) g x : M.obj j)) =
      chartPullback R' M g ∘ scalarsPull β M g := funext (chartPullback_scalarsChange β M g)
  have h'' : Function.Bijective
      (fun x => (chartPullback R ((scalarsChange β).obj M) g x : M.obj j)) :=
    h.symm ▸ h'.comp (scalarsPull_bijective β M g)
  exact h''

/-- Restriction of scalars along an isomorphism and its inverse is the identity on modules. -/
@[expose] def scalarsUnitApp (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) (i : Cᵒᵖ) :
    M.obj i ≅ ((scalarsChange β.symm).obj ((scalarsChange β).obj M)).obj i where
  hom := ModuleCat.ofHom (X := M.obj i)
    (Y := (restrictScalars (β.inv.app i).hom).obj ((restrictScalars (β.hom.app i).hom).obj
      (M.obj i)))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => congrArg (fun t => HSMul.hSMul (α := R'.obj i) (β := M.obj i) t x)
        (ConcreteCategory.congr_hom (β.inv_hom_id_app i) b).symm }
  inv := ModuleCat.ofHom (Y := M.obj i)
    (X := (restrictScalars (β.inv.app i).hom).obj ((restrictScalars (β.hom.app i).hom).obj
      (M.obj i)))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x => congrArg (fun t => HSMul.hSMul (α := R'.obj i) (β := M.obj i) t x)
        (ConcreteCategory.congr_hom (β.inv_hom_id_app i) b) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A module over a diagram of rings, and its restriction of scalars along an isomorphism and its
inverse. -/
@[expose] def scalarsUnit (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) :
    M ≅ (scalarsChange β.symm).obj ((scalarsChange β).obj M) :=
  PresheafOfModules.isoMk (scalarsUnitApp β M) fun _ _ _ => rfl

/-- The isomorphism `scalarsUnit` is the identity on elements. -/
theorem scalarsUnit_apply (β : R ≅ R')
    (M : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)) (i : Cᵒᵖ) (x : M.obj i) :
    (scalarsUnit β M).hom.app i x = x := by rfl

end Scalars

/-! ### Systems with transport -/

section Transport

variable {K : Type v} [Category.{w} K] {O O' : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
variable {c c' : K}

/-- The isomorphism `B^a_c ≅ B'^a_c`, as a map of rings. -/
@[expose] def degChange (β : O ≅ O') (c : K) (a : ℕ) : degRing O c a →+* degRing O' c a :=
  (β.hom.app (op (op (c, SimplexCategory.mk a)))).hom

/-- The isomorphisms of rings commute with the maps of the diagrams. -/
theorem degChange_degMap (β : O ≅ O') (g : c ⟶ c') {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    (degChange β c' b).comp (degMap O g θ) = (degMap O' g θ).comp (degChange β c a) :=
  congrArg CommRingCat.Hom.hom (β.hom.naturality (Quiver.Hom.op (Quiver.Hom.op
    ((g, θ) : ((c, SimplexCategory.mk a) : K × SimplexCategory) ⟶ (c', SimplexCategory.mk b)))))

/-- The map of rings given by the inverse isomorphism of diagrams is the inverse. -/
theorem degChange_symm_comp (β : O ≅ O') (c : K) (a : ℕ) :
    (degChange β.symm c a).comp (degChange β c a) = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (β.hom_inv_id_app (op (op (c, SimplexCategory.mk a))))

/-- The map of rings given by the inverse isomorphism of diagrams is the inverse. -/
theorem degChange_comp_symm (β : O ≅ O') (c : K) (a : ℕ) :
    (degChange β c a).comp (degChange β.symm c a) = RingHom.id _ :=
  degChange_symm_comp β.symm c a

/-- The isomorphisms of rings commute with the positions `p_i : B^0 → B^a`. -/
theorem degChange_posMap (β : O ≅ O') (c : K) (a : ℕ) (i : Fin (a + 1)) :
    (degChange β c a).comp (posMap O c a i) = (posMap O' c a i).comp (degChange β c 0) :=
  degChange_degMap β _ _

/-- Restriction of scalars of systems `N_c` along `B^0_c ≅ B'^0_c`. -/
@[expose] def systemChange (β : O ≅ O') : DegreeZeroSystem O' ⥤ DegreeZeroSystem O :=
  scalarsChange (Functor.isoWhiskerLeft (zeroIndex K).op β)

/-- The identity map from the restriction of scalars of `N_c` to `N_c`. -/
@[expose] def valueTo (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) :
    ((systemChange β).obj X).value c →ₛₗ[degChange β c 0] X.value c where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity map from `N_c` to its restriction of scalars. -/
@[expose] def valueFrom (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) :
    X.value c →ₛₗ[degChange β.symm c 0] ((systemChange β).obj X).value c where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' b x := congrArg (fun t => HSMul.hSMul (α := degRing O' c 0) (β := X.value c) t x)
    (RingHom.congr_fun (degChange_comp_symm β c 0) b).symm

/-- The map `p_i^*(N_c|_{B^0}) → p_i^*N_c`, `b ⊗ v ↦ β(b) ⊗ v`. -/
@[expose] def pullTo (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1)) :
    Pull (posMap O c a i) (((systemChange β).obj X).value c) →ₛₗ[degChange β c a]
      Pull (posMap O' c a i) (X.value c) :=
  pullSquare (degChange β c a) (degChange_posMap β c a i) (valueTo β X c)

/-- The map `p_i^*N_c → p_i^*(N_c|_{B^0})`, `b ⊗ v ↦ β⁻¹(b) ⊗ v`. -/
@[expose] def pullFrom (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1)) :
    Pull (posMap O' c a i) (X.value c) →ₛₗ[degChange β.symm c a]
      Pull (posMap O c a i) (((systemChange β).obj X).value c) :=
  pullSquare (degChange β.symm c a) (degChange_posMap β.symm c a i) (valueFrom β X c)

/-- The value of `pullTo` on the generators. -/
theorem pullTo_gen (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1))
    (v : X.value c) : pullTo β X c a i (pullGen (posMap O c a i)
      (((systemChange β).obj X).value c) v) = pullGen (posMap O' c a i) (X.value c) v :=
  pullSquare_gen _ _ _ _

/-- `pullFrom` is inverse to `pullTo`. -/
theorem pullFrom_pullTo (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1))
    (x : Pull (posMap O c a i) (((systemChange β).obj X).value c)) :
    pullFrom β X c a i (pullTo β X c a i x) = x :=
  pullSquare_comp_eq_self _ _ _ _ _ _ (degChange_symm_comp β c a) (fun _ => rfl) x

/-- `pullTo` is inverse to `pullFrom`. -/
theorem pullTo_pullFrom (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1))
    (x : Pull (posMap O' c a i) (X.value c)) :
    pullTo β X c a i (pullFrom β X c a i x) = x :=
  pullSquare_comp_eq_self _ _ _ _ _ _ (degChange_comp_symm β c a) (fun _ => rfl) x

/-- `pullTo` is injective. -/
theorem pullTo_injective (β : O ≅ O') (X : DegreeZeroSystem O') (c : K) (a : ℕ) (i : Fin (a + 1)) :
    Function.Injective (pullTo β X c a i) :=
  Function.LeftInverse.injective (pullFrom_pullTo β X c a i)

/-- The transport `ε` of a system, on the restrictions of scalars: the map
`p₁^*(N_c|_{B^0}) ≅ p₁^*N_c → p₀^*N_c ≅ p₀^*(N_c|_{B^0})`. -/
@[expose] def transportMapChange (β : O ≅ O') (X : Transport O') (c : K) :
    Pull (posMap O c 1 1) (((systemChange β).obj X.system).value c) ⟶
      Pull (posMap O c 1 0) (((systemChange β).obj X.system).value c) :=
  conjugate (degChange_symm_comp β c 1) (pullTo β X.system c 1 1) (pullFrom β X.system c 1 0)
    (X.map c)

/-- The isomorphisms of scalar extensions carry the transport of the restriction of scalars to
`ε`. -/
theorem pullTo_transportMapChange (β : O ≅ O') (X : Transport O') (c : K)
    (x : Pull (posMap O c 1 1) (((systemChange β).obj X.system).value c)) :
    pullTo β X.system c 1 0 (transportMapChange β X c x) =
      X.map c (pullTo β X.system c 1 1 x) :=
  (congrArg (pullTo β X.system c 1 0) (conjugate_apply _ _ _ _ x)).trans
    (pullTo_pullFrom β X.system c 1 0 _)

/-- The maps `pullTo` commute with the maps of the systems. -/
theorem pullTo_trans (β : O ≅ O') (X : DegreeZeroSystem O') (g : c ⟶ c')
    (x : Pull (posMap O c 1 0) (((systemChange β).obj X).value c)) :
    pullTo β X c' 1 0 (pullSquare (degMap O g (𝟙 (SimplexCategory.mk 1)))
      (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0) (((systemChange β).obj X).trans g) x) =
    pullSquare (degMap O' g (𝟙 (SimplexCategory.mk 1)))
      (degMap_posMap O' g (𝟙 (SimplexCategory.mk 1)) 0) (X.trans g) (pullTo β X c 1 0 x) :=
  pullSquare_comm (degMap O g (𝟙 (SimplexCategory.mk 1))) (degChange β c 1) (degChange β c' 1)
    (degMap O' g (𝟙 (SimplexCategory.mk 1))) (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0)
    (degChange_posMap β c 1 0) (degChange_posMap β c' 1 0)
    (degMap_posMap O' g (𝟙 (SimplexCategory.mk 1)) 0) (((systemChange β).obj X).trans g)
    (valueTo β X c) (valueTo β X c') (X.trans g) (degChange_degMap β g _) (fun _ => rfl) x

/-- The unit condition for the restriction of scalars. -/
theorem transportMapChange_unit (β : O ≅ O') (X : Transport O') (c : K) :
    edgePull (degenMap O c) (degenMap_posMap O c 0) (degenMap_posMap O c 1)
      (transportMapChange β X c) = 𝟙 _ := by
  have l : (degChange β c 0).comp (RingHom.id _) = (RingHom.id _).comp (degChange β c 0) :=
    (RingHom.comp_id _).trans (RingHom.id_comp _).symm
  have l' : (degChange β.symm c 0).comp (RingHom.id _) =
      (RingHom.id _).comp (degChange β.symm c 0) :=
    (RingHom.comp_id _).trans (RingHom.id_comp _).symm
  have hi : Function.Injective (pullSquare (degChange β c 0) l (valueTo β X.system c)) :=
    Function.LeftInverse.injective (g := pullSquare (degChange β.symm c 0) l'
      (valueFrom β X.system c)) fun x =>
        pullSquare_comp_eq_self _ _ _ _ _ _ (degChange_symm_comp β c 0) (fun _ => rfl) x
  refine ModuleCat.hom_ext (LinearMap.ext fun x => hi ?_)
  refine (pullSquare_edgePull (degChange β c 1) (degChange β c 0) (degChange_posMap β c 1 0)
    (degChange_posMap β c 1 1) l l (degenMap O c) (degenMap O' c) (degChange_degMap β (𝟙 c) _)
    (degenMap_posMap O c 0) (degenMap_posMap O c 1) (degenMap_posMap O' c 0)
    (degenMap_posMap O' c 1) (valueTo β X.system c) (transportMapChange β X c) (X.map c)
    (pullTo_transportMapChange β X c) x).trans ?_
  exact congrArg (fun t => t.hom (pullSquare (degChange β c 0) l (valueTo β X.system c) x))
    (X.unit c)

/-- Pullback of the restriction of scalars of `ε` along the three maps `B^1 → B^2`. -/
theorem pullTo_edgePull (β : O ≅ O') (X : Transport O') (c : K) (i : Fin 3) {l₀ l₁ : Fin 3}
    (h₀ : i.succAbove (0 : Fin 2) = l₀) (h₁ : i.succAbove (1 : Fin 2) = l₁)
    (x : Pull (posMap O c 2 l₁) (((systemChange β).obj X.system).value c)) :
    pullTo β X.system c 2 l₀ (edgePull (edgeMap O c i) (edgeMap_posMap O c i 0 h₀)
      (edgeMap_posMap O c i 1 h₁) (transportMapChange β X c) x) =
    edgePull (edgeMap O' c i) (edgeMap_posMap O' c i 0 h₀) (edgeMap_posMap O' c i 1 h₁) (X.map c)
      (pullTo β X.system c 2 l₁ x) :=
  pullSquare_edgePull (degChange β c 1) (degChange β c 2) (degChange_posMap β c 1 0)
    (degChange_posMap β c 1 1) (degChange_posMap β c 2 l₀) (degChange_posMap β c 2 l₁)
    (edgeMap O c i) (edgeMap O' c i) (degChange_degMap β (𝟙 c) _)
    (edgeMap_posMap O c i 0 h₀) (edgeMap_posMap O c i 1 h₁) (edgeMap_posMap O' c i 0 h₀)
    (edgeMap_posMap O' c i 1 h₁) (valueTo β X.system c) (transportMapChange β X c) (X.map c)
    (pullTo_transportMapChange β X c) x

/-- The cocycle condition for the restriction of scalars. -/
theorem transportMapChange_cocycle (β : O ≅ O') (X : Transport O') (c : K) :
    edgePull (edgeMap O c 0) (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl) (transportMapChange β X c) ≫
      edgePull (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl) (transportMapChange β X c) =
    edgePull (edgeMap O c 1) (edgeMap_posMap O c 1 0 (l := 0) rfl)
      (edgeMap_posMap O c 1 1 (l := 2) rfl) (transportMapChange β X c) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => pullTo_injective β X.system c 2 0 ?_)
  refine (pullTo_edgePull β X c 2 (l₀ := 0) (l₁ := 1) rfl rfl _).trans ?_
  refine (congrArg _ (pullTo_edgePull β X c 0 (l₀ := 1) (l₁ := 2) rfl rfl x)).trans ?_
  refine Eq.trans ?_ (pullTo_edgePull β X c 1 (l₀ := 0) (l₁ := 2) rfl rfl x).symm
  exact congrArg (fun t => t.hom (pullTo β X.system c 2 2 x)) (X.cocycle c)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the systems of Proposition II.2.2.1.1, p. 160.
Restriction of scalars of a system with transport along an isomorphism of the diagrams of rings. -/
@[expose] def transportChangeObj (β : O ≅ O') (X : Transport O') : Transport O where
  system := (systemChange β).obj X.system
  map := transportMapChange β X
  natural {c c'} g v := by
    refine pullTo_injective β X.system c' 1 0 ?_
    refine (pullTo_trans β X.system g _).trans ?_
    refine (congrArg _ (pullTo_transportMapChange β X c _)).trans ?_
    refine Eq.trans ?_ (pullTo_transportMapChange β X c' _).symm
    refine (congrArg (fun t => pullSquare (degMap O' g (𝟙 (SimplexCategory.mk 1)))
      (degMap_posMap O' g (𝟙 (SimplexCategory.mk 1)) 0) (X.system.trans g) (X.map c t))
        (pullTo_gen β X.system c 1 1 v)).trans ?_
    exact (X.natural g v).trans (congrArg (X.map c')
      (pullTo_gen β X.system c' 1 1 (X.system.trans g v))).symm
  unit := transportMapChange_unit β X
  cocycle := transportMapChange_cocycle β X

/-- The maps `pullTo` are natural in the system. -/
theorem pullTo_pullMap (β : O ≅ O') {X Y : DegreeZeroSystem O'} (φ : X ⟶ Y) (c : K) (a : ℕ)
    (i : Fin (a + 1)) (x : Pull (posMap O c a i) (((systemChange β).obj X).value c)) :
    pullTo β Y c a i (pullMap _ (component ((systemChange β).map φ) c) x) =
      pullMap _ (component φ c) (pullTo β X c a i x) :=
  pullSquare_pullMap (degChange β c a) (degChange_posMap β c a i) (valueTo β X c) (valueTo β Y c)
    (component ((systemChange β).map φ) c) (component φ c) (fun _ => rfl) x

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the systems of Proposition II.2.2.1.1, p. 160.
Restriction of scalars of systems with transport, as a functor. -/
@[expose] def transportChange (β : O ≅ O') : Transport O' ⥤ Transport O where
  obj := transportChangeObj β
  map {X Y} φ := ⟨(systemChange β).map φ.hom, fun c => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => pullTo_injective β Y.system c 1 0 ?_)
    refine (pullTo_transportMapChange β Y c _).trans ?_
    refine (congrArg (Y.map c) (pullTo_pullMap β φ.hom c 1 1 x)).trans ?_
    refine Eq.trans ?_ (pullTo_pullMap β φ.hom c 1 0 _).symm
    refine Eq.trans ?_ (congrArg (pullMap _ _) (pullTo_transportMapChange β X c x)).symm
    exact congrArg (fun t => t.hom (pullTo β X.system c 1 1 x)) (φ.comm c)⟩
  map_id X := Transport.hom_ext ((systemChange β).map_id X.system)
  map_comp φ ψ := Transport.hom_ext ((systemChange β).map_comp φ.hom ψ.hom)

/-- The system of modules under restriction of scalars. -/
theorem transportChange_system (β : O ≅ O') (X : Transport O') :
    ((transportChange β).obj X).system = (systemChange β).obj X.system := by rfl

/-- The transport `ε` under restriction of scalars. -/
theorem transportChange_map (β : O ≅ O') (X : Transport O') (c : K)
    (x : Pull (posMap O c 1 1) (((systemChange β).obj X.system).value c)) :
    pullTo β X.system c 1 0 (((transportChange β).obj X).map c x) =
      X.map c (pullTo β X.system c 1 1 x) :=
  pullTo_transportMapChange β X c x

/-- A system with transport, and its restriction of scalars along an isomorphism of the diagrams of
rings and its inverse. -/
@[expose] def transportUnit (β : O ≅ O') (X : Transport O') :
    X ≅ (transportChange β.symm).obj ((transportChange β).obj X) :=
  Transport.isoMk (X := X) (Y := (transportChange β.symm).obj ((transportChange β).obj X))
    (scalarsUnit (Functor.isoWhiskerLeft (zeroIndex K).op β) X.system) fun c v => by
      let W := (transportChange β).obj X
      let e := scalarsUnit (Functor.isoWhiskerLeft (zeroIndex K).op β) X.system
      refine pullTo_injective β.symm W.system c 1 0 (pullTo_injective β X.system c 1 0 ?_)
      refine (congrArg (pullTo β X.system c 1 0) (transportChange_map β.symm W c _)).trans ?_
      refine (transportChange_map β X c _).trans ?_
      refine (congrArg (fun t => X.map c (pullTo β X.system c 1 1 t))
        (pullTo_gen β.symm W.system c 1 1 v)).trans ?_
      refine (congrArg (X.map c) (pullTo_gen β X.system c 1 1 v)).trans ?_
      exact (pullSquare_comp_pullMap (degChange β.symm c 1) (degChange β c 1)
        (degChange_posMap β.symm c 1 0) (degChange_posMap β c 1 0) (component e.hom c)
        (valueTo β.symm W.system c) (valueTo β X.system c) (degChange_comp_symm β c 1)
        (fun _ => rfl) _).symm

/-- The isomorphisms `transportUnit` are natural. -/
theorem transportUnit_natural (β : O ≅ O') {X Y : Transport O'} (φ : X ⟶ Y) :
    φ ≫ (transportUnit β Y).hom =
      (transportUnit β X).hom ≫ (transportChange β.symm).map ((transportChange β).map φ) :=
  Transport.hom_ext (PresheafOfModules.hom_ext fun _ => rfl)

/-- The inverses of the isomorphisms `transportUnit` are natural. -/
theorem transportUnit_inv_natural (β : O ≅ O') {X Y : Transport O'} (φ : X ⟶ Y) :
    (transportChange β.symm).map ((transportChange β).map φ) ≫ (transportUnit β Y).inv =
      (transportUnit β X).inv ≫ φ := by
  rw [Iso.comp_inv_eq, Category.assoc, transportUnit_natural, Iso.inv_hom_id_assoc]

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the systems of Proposition II.2.2.1.1, p. 160.
The categories of systems with transport over isomorphic diagrams of rings are equivalent. -/
@[expose] def transportEquivalence (β : O ≅ O') : Transport O' ≌ Transport O where
  functor := transportChange β
  inverse := transportChange β.symm
  unitIso := NatIso.ofComponents (transportUnit β) (transportUnit_natural β)
  counitIso := NatIso.ofComponents (fun X => (transportUnit β.symm X).symm)
    (transportUnit_inv_natural β.symm)
  functor_unitIso_comp _ := Transport.hom_ext (PresheafOfModules.hom_ext fun _ => rfl)

/-- The change of rings is an equivalence on systems with transport. -/
instance instIsEquivalenceTransportChange (β : O ≅ O') : (transportChange β).IsEquivalence :=
  (transportEquivalence β).isEquivalence_functor

/-- The transport of the restriction of scalars is an isomorphism exactly when `ε` is. -/
theorem transportChange_isIso_iff (β : O ≅ O') (X : Transport O') (c : K) :
    IsIso (((transportChange β).obj X).map c) ↔ IsIso (X.map c) := by
  have h₁ : Function.Bijective (pullTo β X.system c 1 1) :=
    Function.bijective_iff_has_inverse.2 ⟨_, pullFrom_pullTo β X.system c 1 1,
      pullTo_pullFrom β X.system c 1 1⟩
  have h₀ : Function.Bijective (pullTo β X.system c 1 0) :=
    Function.bijective_iff_has_inverse.2 ⟨_, pullFrom_pullTo β X.system c 1 0,
      pullTo_pullFrom β X.system c 1 0⟩
  have h : pullTo β X.system c 1 0 ∘ ((transportChange β).obj X).map c =
      X.map c ∘ pullTo β X.system c 1 1 := funext (transportChange_map β X c)
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff' h₀ _).symm.trans ?_
  rw [h]
  exact Function.Bijective.of_comp_iff _ h₁

/-! ### Stratified systems and cartesian modules -/

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the stratified systems of
Proposition II.2.2.1.1, p. 160. Restriction of scalars of stratified systems. -/
@[expose] def stratifiedChange (β : O ≅ O') :
    (IsStratified O').FullSubcategory ⥤ (IsStratified O).FullSubcategory :=
  (IsStratified O).lift ((IsStratified O').ι ⋙ transportChange β) fun X =>
    ⟨finiteCartesian_scalarsChange (Functor.isoWhiskerLeft (zeroIndex K).op β) X.property.1,
      fun c => (transportChange_isIso_iff β X.obj c).2 (X.property.2 c)⟩

/-- The categories of stratified systems over isomorphic diagrams of rings are equivalent. -/
@[expose] def stratifiedEquivalence (β : O ≅ O') :
    (IsStratified O').FullSubcategory ≌ (IsStratified O).FullSubcategory where
  functor := stratifiedChange β
  inverse := stratifiedChange β.symm
  unitIso := NatIso.ofComponents (fun X => (IsStratified O').isoMk (transportUnit β X.obj))
    fun φ => ObjectProperty.hom_ext _ (transportUnit_natural β φ.hom)
  counitIso := NatIso.ofComponents
    (fun X => (IsStratified O).isoMk (transportUnit β.symm X.obj).symm)
    fun φ => ObjectProperty.hom_ext _ (transportUnit_inv_natural β.symm φ.hom)
  functor_unitIso_comp X := ObjectProperty.hom_ext _
    ((transportEquivalence β).functor_unitIso_comp X.obj)

/-- The change of rings is an equivalence on stratified systems. -/
instance instIsEquivalenceStratifiedChange (β : O ≅ O') : (stratifiedChange β).IsEquivalence :=
  (stratifiedEquivalence β).isEquivalence_functor

/-- Restriction of scalars of cartesian modules. -/
@[expose] def cartesianChange (β : O ≅ O') :
    (Cosimplicial.IsCartesian O').FullSubcategory ⥤ (Cosimplicial.IsCartesian O).FullSubcategory :=
  (Cosimplicial.IsCartesian O).lift ((Cosimplicial.IsCartesian O').ι ⋙ scalarsChange β) fun M =>
    finiteCartesian_scalarsChange β M.property

/-- The categories of cartesian modules over isomorphic diagrams of rings are equivalent. -/
@[expose] def cartesianEquivalence (β : O ≅ O') :
    (Cosimplicial.IsCartesian O').FullSubcategory ≌
      (Cosimplicial.IsCartesian O).FullSubcategory where
  functor := cartesianChange β
  inverse := cartesianChange β.symm
  unitIso := NatIso.ofComponents
    (fun M => (Cosimplicial.IsCartesian O').isoMk (scalarsUnit β M.obj))
    fun _ => ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun M => (Cosimplicial.IsCartesian O).isoMk (scalarsUnit β.symm M.obj).symm)
    fun _ => ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun _ => rfl)
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun _ => rfl)

/-- The change of rings is an equivalence on cartesian modules. -/
instance instIsEquivalenceCartesianChange (β : O ≅ O') : (cartesianChange β).IsEquivalence :=
  (cartesianEquivalence β).isEquivalence_functor

/-- The maps `θ_i : p_i^*N_c → M_{c,a}` before and after restriction of scalars. -/
theorem position_scalarsChange (β : O ≅ O') (M : PresheafOfModulesOfCommRing.{u} O') (c : K) (a : ℕ)
    (i : Fin (a + 1)) (x : Pull (posMap O c a i)
      (((systemChange β).obj ((Cosimplicial.inZero O').obj M)).value c)) :
    (Cosimplicial.position ((scalarsChange β).obj M) c a i x : Cosimplicial.value M c a) =
      Cosimplicial.position M c a i (pullTo β ((Cosimplicial.inZero O').obj M) c a i x) := by
  rw [Cosimplicial.position_eq_chartPullback, Cosimplicial.position_eq_chartPullback]
  exact chartPullback_scalarsChange β M _ x

/-- The isomorphism `ε = θ₀⁻¹ ∘ θ₁` of a cartesian module commutes with restriction of scalars. -/
theorem pullTo_edge (β : O ≅ O') (M : (Cosimplicial.IsCartesian O').FullSubcategory) (c : K)
    (x : Pull (posMap O c 1 1)
      (((systemChange β).obj ((Cosimplicial.inZero O').obj M.obj)).value c)) :
    pullTo β ((Cosimplicial.inZero O').obj M.obj) c 1 0
        (Cosimplicial.edge ((cartesianChange β).obj M).property c x) =
      Cosimplicial.edge M.property c (pullTo β ((Cosimplicial.inZero O').obj M.obj) c 1 1 x) := by
  refine Cosimplicial.position_injective M.property c 1 0 ?_
  refine (position_scalarsChange β M.obj c 1 0 _).symm.trans ?_
  refine (Cosimplicial.position_edge ((cartesianChange β).obj M).property c x).trans ?_
  refine (position_scalarsChange β M.obj c 1 1 x).trans ?_
  exact (Cosimplicial.position_edge M.property c _).symm

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the construction of `ε` in
Proposition II.2.2.1.1, p. 160. The passage from cartesian modules to stratified systems commutes
with restriction of scalars along an isomorphism of the diagrams of rings. -/
@[expose] def stratificationChange (β : O ≅ O') :
    cartesianChange β ⋙ stratification O ≅ stratification O' ⋙ stratifiedChange β :=
  NatIso.ofComponents (fun M => (IsStratified O).isoMk (Transport.isoMk
    (X := (stratify O).obj ((cartesianChange β).obj M))
    (Y := (transportChange β).obj ((stratify O').obj M)) (Iso.refl _) fun c v => by
      refine pullTo_injective β ((Cosimplicial.inZero O').obj M.obj) c 1 0 ?_
      refine (transportChange_map β ((stratify O').obj M) c _).trans ?_
      refine (pullTo_edge β M c _).symm.trans ?_
      exact congrArg (pullTo β ((Cosimplicial.inZero O').obj M.obj) c 1 0)
        (congrArg (fun t => t.hom (Cosimplicial.edge ((cartesianChange β).obj M).property c
          (pullGen _ _ v))) ((extendScalars (posMap O c 1 0)).map_id _)).symm))
    fun φ => ObjectProperty.hom_ext _ (Transport.hom_ext (PresheafOfModules.hom_ext fun _ => rfl))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the connection of Theorem II.2.2.2.2, p. 162.
The operators `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v` before and after restriction of scalars, in
`p₀^*N_c`. -/
theorem pullTo_operator (β : O ≅ O') (X : Transport O') (c : K) (v : X.system.value c) :
    pullTo β X.system c 1 0 (idealIncl (posMap O c 1 0) _ _
      (((transportChange β).obj X).operator c v)) =
        idealIncl (posMap O' c 1 0) _ _ (X.operator c v) := by
  refine (congrArg (pullTo β X.system c 1 0)
    (Transport.incl_operator ((transportChange β).obj X) c v)).trans ?_
  refine Eq.trans ?_ (Transport.incl_operator X c v).symm
  refine (map_sub (pullTo β X.system c 1 0) _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact (transportChange_map β X c _).trans
      (congrArg (X.map c) (pullTo_gen β X.system c 1 1 v))
  · exact pullTo_gen β X.system c 1 0 v

end Transport

end Masullo.PartII.Chapter2.ChangeOfEnvelope
