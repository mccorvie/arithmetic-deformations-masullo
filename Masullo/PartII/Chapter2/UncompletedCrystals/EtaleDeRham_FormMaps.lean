module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal
public import Masullo.GeneralBases.Sec6_SlotTower

/-! # Maps between PD de Rham complexes

The chart base may change under restriction. Transport first-order
principal parts and their differentials semilinearly and extend to exterior
powers. A horizontal map on coefficients gives a chain map.
-/

noncomputable section
namespace Masullo.FactorialForms
open CategoryTheory CategoryTheory.Limits Opposite Crystalline ADIV.FibreConnection
open scoped TensorProduct Pointwise
universe u
variable {A : DividedPowerRing.{u}} {S S' : CrisBase A}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType A S'.R] {X : Cris S} {Y : Cris S'}
private theorem principalMap (φ : X.B →+* Y.B) (hpd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers φ)
    (τ : X.Omega →ₛₗ[φ] Y.Omega) :
    ∃ g : X.principalParts →+* Y.principalParts,
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (φ (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism Y.principalParts.dividedPowers g := by
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega :=
    φ.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (φ (e y).1, τ (e y).2) :=
    e'.apply_symm_apply _
  have he : e (1 : X.principalParts) = (1, 0) :=
    (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans (hsection 1)
  have he' : e' (1 : Y.principalParts) = (1, 0) :=
    (congrArg e' ((q'.comp (Y.inclusion .right)).map_one).symm).trans (hsection' 1)
  let g : X.principalParts →+* Y.principalParts :=
    { g₀ with
      map_one' := e'.injective (by
        show e' (g₀ 1) = e' 1
        rw [hg, he, he', map_one, map_zero])
      map_mul' := fun x y ↦ e'.injective (by
        show e' (g₀ (x * y)) = e' (g₀ x * g₀ y)
        rw [hg, hmul, hmul', hg, hg]
        exact Prod.ext (φ.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (φ (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (φ (e y).1),
        Y.B.dividedPowers.dpow k (φ (e y).1) • τ (e y).2) := by
    have hmem : φ (e y).1 ∈ Y.B.ideal :=
      hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
    have h := Y.principalParts_dpow (φ (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (φ (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (hpd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (hpd.dpow_comp _ ((hideal y).mp hy)))

private theorem principalProjection_coord {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (p : X.firstOrder ⟶ X)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (y : X.firstOrder.B) : p.hom y = (X.exists_principalParts_coordinates.choose y).1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (DFunLike.congr_fun hp z).trans (X.exists_principalParts_coordinates.choose_spec.1 z).symm

private theorem principalLeftCoordinates {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (b : X.B) :
    X.exists_principalParts_coordinates.choose
      (Ideal.Quotient.mk X.dividedSquare (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨h, hd⟩ := X.d_apply b
  let z : X.iOne.carrier := ⟨_, h⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  show e (q (X.inclusion .left b)) = _
  have hq : e (q z) = (0, X.d b) :=
    (X.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w ↦ ((0 : X.B), w)) hd.symm)
  have hr : e (q (X.inclusion .right b)) = (b, 0) :=
    X.exists_principalParts_coordinates.choose_spec.2.1 b
  rw [← hz, q.map_add, e.map_add, hq, hr]
  exact Prod.ext (zero_add _) (add_zero _)

public theorem coord (T : Cris S) (s : WalkingPair) (x : T.B) :
    T.exists_principalParts_coordinates.choose ((face T s).hom x) =
      (x, s.casesOn (T.d x) 0) := by
  refine (congrArg T.exists_principalParts_coordinates.choose
    (DFunLike.congr_fun (T.firstOrder_sections.choose_spec.2 s).choose_spec.1 x)).trans ?_
  cases s
  · exact principalLeftCoordinates T x
  · exact T.exists_principalParts_coordinates.choose_spec.2.1 x

public theorem jet (φ : X.B →+* Y.B) (hp : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers φ)
    (τ : X.Omega →ₛₗ[φ] Y.Omega) (hd : ∀ b, τ (X.d b) = Y.d (φ b)) :
    ∃ g : X.firstOrder.B →+* Y.firstOrder.B,
      X.firstOrder.B.dividedPowers.IsDPMorphism Y.firstOrder.B.dividedPowers g ∧
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (φ (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      ∀ s b, g ((face X s).hom b) = (face Y s).hom (φ b) := by
  obtain ⟨g, hg, hp⟩ := principalMap (X := X) (Y := Y) φ hp τ
  let e' := Y.exists_principalParts_coordinates.choose
  refine ⟨g, hp, hg, fun s b => ?_⟩
  refine e'.injective ((hg _).trans (Eq.trans ?_ (coord Y s _).symm))
  rw [coord]
  cases s
  · exact Prod.ext rfl (hd b)
  · exact Prod.ext rfl τ.map_zero

@[expose] public def diag (T : Cris S) := T.firstOrder_sections.choose

public theorem diag_eq (T : Cris S) (y : T.firstOrder.B) :
    (diag T).hom y = (T.exists_principalParts_coordinates.choose y).1 :=
  principalProjection_coord T _ T.firstOrder_sections.choose_spec.1 y
private theorem coords_dpow (X : Cris S) {b : X.firstOrder.B}
    (hb : b ∈ X.firstOrder.B.ideal) (k : ℕ) :
    let e := X.exists_principalParts_coordinates.choose
    e (X.firstOrder.B.dividedPowers.dpow (k+1) b) =
      (X.B.dividedPowers.dpow (k+1) (e b).1, X.B.dividedPowers.dpow k (e b).1 • (e b).2) := by
  intro e
  have hx := (X.exists_principalParts_coordinates.choose_spec.2.2.2.1 b).mp hb
  have h := X.principalParts_dpow _ hx (e b).2 k
  change e (X.firstOrder.B.dividedPowers.dpow (k+1) (e.symm (e b))) = _ at h
  erw [LinearEquiv.symm_apply_apply] at h
  exact h

/-- The universal PD derivation gives the vertical component of the
differential on the first-order neighbourhood. -/
public theorem vertical (X : Cris S) :
    ∃ v : X.firstOrder.Omega →ₛₗ[(diag X).hom.toRingHom] X.Omega,
      ∀ b, v (X.firstOrder.d b) = (X.exists_principalParts_coordinates.choose b).2 := by
  let p : X.firstOrder.B →+* X.B := (diag X).hom.toRingHom
  let : Module X.firstOrder.B X.Omega := Module.compHom _ p
  let e := X.exists_principalParts_coordinates.choose
  let l := (LinearMap.snd X.B X.B X.Omega).comp e.toLinearMap
  let D : DividedPowerDerivation A X.firstOrder.B (algebraMap A _) X.Omega :=
    { toDerivation := Derivation.mk' l.toAddMonoidHom.toIntLinearMap fun b c ↦ by
        exact (congrArg Prod.snd (X.exists_principalParts_coordinates.choose_spec.2.2.2.2 b c)).trans
          (congrArg₂ (· + ·) (congrArg (· • (e c).2) (diag_eq X b).symm)
            (congrArg (· • (e b).2) (diag_eq X c).symm))
      map_ringHom' := fun a ↦ by
        have ha : (face X .right).hom (algebraMap A X.B a) =
            algebraMap A X.firstOrder.B a :=
          (X.firstOrder_sections.choose_spec.2 .right).choose.hom.commutes a
        exact congrArg Prod.snd ((congrArg e ha.symm).trans (coord X .right _))
      map_dpow' := fun n hn b hb ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        have h := (diag X).pd.dpow_comp (n := k) b hb
        exact (congrArg Prod.snd (coords_dpow X hb k)).trans (congrArg (· • (e b).2)
          ((congrArg (X.B.dividedPowers.dpow k) (diag_eq X b).symm).trans h)) }
  obtain ⟨v, hv, _⟩ := X.firstOrder.d_universal D
  exact ⟨{ __ := v : _ →ₛₗ[p] _ }, hv⟩

public theorem omegaMap (f : X.B →ₐ[A] Y.B) (hp : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f.toRingHom) :
    ∃ g : X.Omega →ₛₗ[f.toRingHom] Y.Omega, ∀ b, g (X.d b) = Y.d (f b) := by
  let φ := f.toRingHom
  let : Algebra X.B Y.B := φ.toAlgebra
  let : Module X.B Y.Omega := Module.compHom Y.Omega φ
  let : IsScalarTower X.B Y.B Y.Omega := IsScalarTower.of_compHom X.B Y.B Y.Omega
  let D : DividedPowerDerivation A X.B (algebraMap A X.B) Y.Omega :=
    { toDerivation := Y.d.toDerivation.compAlgebraMap X.B
      map_ringHom' := fun a ↦ (congrArg Y.d (f.commutes a)).trans (Y.d.map_ringHom a)
      map_dpow' := fun n hn x hx ↦
        (congrArg Y.d (hp.map_dpow hx)).trans
          ((Y.d.map_dpow n hn (φ x) (hp.ideal_comp (Ideal.mem_map_of_mem φ hx))).trans
            (congrArg (· • Y.d (φ x)) (hp.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := X.d_universal D
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem exteriorMap (f : X.B →ₐ[A] Y.B)
    (τ : X.Omega →ₛₗ[f.toRingHom] Y.Omega) (k : ℕ) :
    ∃ g : X.forms k →ₛₗ[f.toRingHom] Y.forms k,
      ∀ ω, g (X.wedge ω) = Y.wedge (fun i ↦ τ (ω i)) := by
  let g₀ := (Y.alternatingRelations k).mkQ.comp (PiTensorProduct.map (fun _ : Fin k ↦ τ))
  have hK : X.alternatingRelations k ≤ LinearMap.ker g₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, h⟩, rfl⟩
    refine LinearMap.mem_ker.mpr ((congrArg (Y.alternatingRelations k).mkQ
      (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω)).trans ?_)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨_, ⟨i, j, hij, congrArg τ h⟩, rfl⟩)
  exact ⟨(X.alternatingRelations k).liftQ g₀ hK, fun ω ↦
    ((X.alternatingRelations k).liftQ_apply g₀ _).trans
      (congrArg (Y.alternatingRelations k).mkQ (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω))⟩

public theorem rowMap (F : Crystal S) (F' : Crystal S')
    (f : X.B →ₐ[A] Y.B) (r : F.value X →ₛₗ[f.toRingHom] F'.value Y)
    (τ : X.Omega →ₛₗ[f.toRingHom] Y.Omega) (k : ℕ) :
    ∃ q : X.formsWith (F.value X) k ⟶ Y.formsWith (F'.value Y) k,
      ∀ m ω, q (m ⊗ₜ[X.B] X.wedge ω) = r m ⊗ₜ[Y.B] Y.wedge (fun i ↦ τ (ω i)) := by
  obtain ⟨σ,hσ⟩ := exteriorMap (X := X) (Y := Y) f τ k
  let t := TensorProduct.map r σ
  let q : X.formsWith (F.value X) k ⟶ Y.formsWith (F'.value Y) k :=
    ModuleCat.ofHom (X := X.formsWith (F.value X) k) (Y := Y.formsWith (F'.value Y) k)
      { toFun := t
        map_add' := t.map_add
        map_smul' := fun a v ↦ (t.map_smulₛₗ (algebraMap A X.B a) v).trans
          (congrArg (· • t v) (f.commutes a)) }
  exact ⟨q, fun m ω ↦ (TensorProduct.map_tmul r σ m _).trans
    (congrArg (r m ⊗ₜ[Y.B] ·) (hσ ω))⟩

public theorem form_ext (F : Crystal S) (X : Cris S) (k : ℕ) {M : ModuleCat.{u} A}
    {r s : X.formsWith (F.value X) k ⟶ M}
    (h : ∀ m w, r (Slot.word F X m w) = s (Slot.word F X m w)) : r = s :=
  ModuleCat.hom_ext (LinearMap.ext fun z => DFunLike.congr_fun
    (Slot.word_ext F X k (f := r.hom.toAddMonoidHom) (g := s.hom.toAddMonoidHom) h) z)

public theorem drMap (F : Crystal S) (F' : Crystal S')
    (f : X.B →ₐ[A] Y.B) (hp : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers f.toRingHom)
    (r : F.value X →ₛₗ[f.toRingHom] F'.value Y)
    (hh : ∀ (τ : X.Omega →ₛₗ[f.toRingHom] Y.Omega), (∀ b, τ (X.d b) = Y.d (f b)) →
      ∀ m, TensorProduct.map r τ (F.connection X m) = F'.connection Y (r m)) :
    ∃ g : F.deRhamComplex X ⟶ F'.deRhamComplex Y,
      ∀ (k : ℕ) (m : F.value X) (b : Fin k → X.B),
        g.f k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
          r m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f (b i))) := by
  obtain ⟨τ, hτ⟩ := omegaMap (X := X) (Y := Y) f hp
  choose σ hσ using exteriorMap (X := X) (Y := Y) f τ
  let t k := TensorProduct.map r (σ k)
  let q k : X.formsWith (F.value X) k ⟶ Y.formsWith (F'.value Y) k :=
    ModuleCat.ofHom (X := X.formsWith (F.value X) k) (Y := Y.formsWith (F'.value Y) k)
      { toFun := t k
        map_add' := (t k).map_add
        map_smul' := fun a v ↦ ((t k).map_smulₛₗ (algebraMap A X.B a) v).trans
          (congrArg (· • t k v) (f.commutes a)) }
  have hq k (m : F.value X) (ω : Fin k → X.Omega) :
      q k (m ⊗ₜ[X.B] X.wedge ω) =
        r m ⊗ₜ[Y.B] Y.wedge (fun i ↦ τ (ω i)) :=
    (TensorProduct.map_tmul r (σ k) m _).trans
      (congrArg (r m ⊗ₜ[Y.B] ·) (hσ k ω))
  have hqb k (m : F.value X) (b : Fin k → X.B) :
      q k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
        r m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f (b i))) :=
    (hq k m _).trans (congrArg (fun ω ↦ r m ⊗ₜ[Y.B] Y.wedge ω)
      (funext fun i ↦ hτ (b i)))
  refine ⟨CochainComplex.ofHom q ?_, hqb⟩
  intro k
  have hdx : (F.deRhamComplex X).d k (k+1) = X.covariantDifferential (F.connection X) k :=
    CochainComplex.of_d _ _ k
  have hdy : (F'.deRhamComplex Y).d k (k+1) = Y.covariantDifferential (F'.connection Y) k :=
    CochainComplex.of_d _ _ k
  rw [hdx, hdy]
  apply form_ext F X k

  intro m b
  unfold Slot.word
  let ω := fun i ↦ X.d (b i)
  let ω' := fun i ↦ Y.d (f (b i))
  let w := (X.exists_wedgeLeft ω).choose
  let w' := (Y.exists_wedgeLeft ω').choose
  have ht (v : F.value X ⊗[X.B] X.Omega) :
      q (k+1) (w.lTensor (F.value X) v) =
        w'.lTensor (F'.value Y) ((TensorProduct.map r τ) v) := by
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
        have hv₁ : t (k+1) (w.lTensor (F.value X) v) =
            w'.lTensor (F'.value Y) ((TensorProduct.map r τ) v) := hv
        have hv₂ : t (k+1) (w.lTensor (F.value X) v') =
            w'.lTensor (F'.value Y) ((TensorProduct.map r τ) v') := hv'
        show t (k+1) (w.lTensor (F.value X) (v + v')) = _
        rw [map_add, map_add, map_add, map_add, hv₁, hv₂]
    | tmul n a =>
        rw [LinearMap.lTensor_tmul, (X.exists_wedgeLeft ω).choose_spec a, hq, TensorProduct.map_tmul,
          LinearMap.lTensor_tmul, (Y.exists_wedgeLeft ω').choose_spec (τ a)]
        have hω : (τ ∘ ω) = ω' := funext fun i ↦ hτ (b i)
        have hcons : (fun i ↦ τ ((Fin.cons a ω : Fin (k+1) → X.Omega) i)) = Fin.cons (τ a) ω' := by
          calc
            _ = Fin.cons (τ a) (τ ∘ ω) := Fin.comp_cons τ a ω
            _ = _ := by rw [hω]
        exact congrArg (fun v ↦ r n ⊗ₜ[Y.B] Y.wedge v) hcons
  have hd := (X.existsUnique_covariantDifferential (F.connection X) k).exists.choose_spec m b
  have hd' := (Y.existsUnique_covariantDifferential (F'.connection Y) k).exists.choose_spec
    (r m) (fun i ↦ f (b i))
  exact (congrArg (q (k+1)) hd).trans
    ((ht _).trans ((congrArg (w'.lTensor (F'.value Y)) (hh τ hτ m)).trans
      (hd'.symm.trans (congrArg (Y.covariantDifferential (F'.connection Y) k) (hqb k m b).symm))))

end Masullo.FactorialForms
