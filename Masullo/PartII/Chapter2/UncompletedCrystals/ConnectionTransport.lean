module

public import Masullo.PartII.Chapter2.UncompletedCrystals.Connection

/-! # Connections and transports

Complete, Part II, Theorem II.2.2.2.2 and its proof, p. 162. The formula
`∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v` identifies the systems with connection with the systems with
transport: the Leibniz rule is the `B^1`-linearity of `ε`, and integrability is the cocycle
condition. Both directions are constructed here and shown to be inverse to each other. The tensor
product of systems with connection is the one of transports; its operator is
`∇v ⊗ w + v ⊗ ∇'w + ∇v ⊗ ∇'w` (`DiagonalConnection.incl_nabla_tensor`). -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

variable {K : Type v} [Category.{w} K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
variable {c c' : K}

open DegreeZeroSystem

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. If `T(1 ⊗_{p₁} v) = 1 ⊗_{p₀} v + ∇v`, then
"the value of `T₀₁T₁₂ - T₀₂` on `1 ⊗_{p₂} v` is the left hand side of (II.2.2.2.3)". -/
theorem cocycle_apply {N : ModuleCat.{u} (degRing O c 0)} (nabla : N →+ DiagTensor O c N)
    (T : Pull (posMap O c 1 1) N ⟶ Pull (posMap O c 1 0) N)
    (hT : ∀ v, T (pullGen _ _ v) = pullGen _ _ v + idealIncl (posMap O c 1 0) _ N (nabla v))
    (v : N) {n : ℕ} (u : Fin n → diagIdeal O c) (w : Fin n → N)
    (h : nabla v = ∑ l, idealTmul (posMap O c 1 0) _ (u l) (w l)) :
    edgePull (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl) T
      (edgePull (edgeMap O c 0) (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl) T (pullGen _ _ v)) =
    edgePull (edgeMap O c 1) (edgeMap_posMap O c 1 0 (l := 0) rfl)
      (edgeMap_posMap O c 1 1 (l := 2) rfl) T (pullGen _ _ v) + flatness O c nabla u w := by
  have hi : idealIncl (posMap O c 1 0) _ N (nabla v) =
      ∑ l, (u l : degRing O c 1) • pullGen (posMap O c 1 0) N (w l) := by
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun l _ => idealIncl_tmul _ _ _ _
  rw [edgePull_gen, edgePull_gen, hT, hi]
  simp only [map_add, map_sum, map_smulₛₗ, pullBase_gen, edgePull_gen, hT, hi,
    RingHom.id_apply, smul_add, Finset.sum_add_distrib, flatness, sub_smul, add_smul,
    Finset.sum_sub_distrib]
  abel

namespace DiagonalConnection

/-- Maps of systems with connection agree if the maps of systems agree. -/
theorem idealMap_id {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) (H : Ideal T)
    (N : ModuleCat.{u} S) (x : IdealPull p H N) : idealMap p H (𝟙 N) x = x := by
  refine idealPull_induction p (P := fun x => idealMap p H (𝟙 N) x = x) (fun u v => ?_)
    (fun x y hx hy => ?_) x
  · exact idealMap_tmul p (𝟙 N) u v
  · rw [map_add, hx, hy]

/-- `idealMap` is functorial. -/
theorem idealMap_comp {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) (H : Ideal T)
    {L M N : ModuleCat.{u} S} (g : L ⟶ M) (h : M ⟶ N) (x : IdealPull p H L) :
    idealMap p H (g ≫ h) x = idealMap p H h (idealMap p H g x) := by
  refine idealPull_induction p (P := fun x => idealMap p H (g ≫ h) x =
    idealMap p H h (idealMap p H g x)) (fun u v => ?_) (fun x y hx hy => ?_) x
  · rw [idealMap_tmul, idealMap_tmul, idealMap_tmul]
    rfl
  · rw [map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The category of systems with connection. -/
instance instCategoryDiagonalConnection : Category (DiagonalConnection O) where
  Hom := Hom
  id X := ⟨𝟙 _, fun c v => idealMap_id _ _ _ (X.nabla c v)⟩
  comp {X _ _} f g := ⟨f.hom ≫ g.hom, fun c v =>
    (idealMap_comp _ _ (component f.hom c) (component g.hom c) (X.nabla c v)).trans
      ((congrArg _ (f.comm c v)).trans (g.comm c _))⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Maps of systems with connection agree if the maps of systems agree. -/
theorem hom_ext {X Y : DiagonalConnection O} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

variable (O) in
/-- The system of modules underlying a system with connection. -/
@[expose] def forget : DiagonalConnection O ⥤ DegreeZeroSystem O where
  obj X := X.system
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Two connections on the same system that agree give isomorphic objects. -/
@[expose] def isoOfEq {X Y : DiagonalConnection O} (e : X.system ≅ Y.system)
    (h : ∀ c v, idealMap (posMap O c 1 0) _ (component e.hom c) (X.nabla c v) =
      Y.nabla c (component e.hom c v)) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c v => by
    have e₁ : component e.inv c ≫ component e.hom c = 𝟙 _ :=
      congrArg (component · c) e.inv_hom_id
    have e₂ : component e.hom c ≫ component e.inv c = 𝟙 _ :=
      congrArg (component · c) e.hom_inv_id
    have hv : component e.hom c (component e.inv c v) = v := congrArg (fun t => t.hom v) e₁
    refine (congrArg (fun z => idealMap (posMap O c 1 0) _ (component e.inv c) (Y.nabla c z))
      hv.symm).trans ?_
    rw [← h, ← idealMap_comp, e₂, idealMap_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-! ### From connections to transports -/

variable (X : DiagonalConnection O)

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The Leibniz rule "says precisely that
`v ↦ 1 ⊗_{p₀} v + ∇v` extends to a `B^1`-linear map `T : p₁^*N → p₀^*N`". -/
@[expose] def taylor (c : K) :
    X.system.value c →ₛₗ[posMap O c 1 1] Pull (posMap O c 1 0) (X.system.value c) where
  toFun v := pullGen _ _ v + idealIncl (posMap O c 1 0) _ _ (X.nabla c v)
  map_add' v w := by
    rw [map_add, map_add, map_add]
    abel
  map_smul' b v := by
    rw [X.leibniz, map_add, idealIncl_tmul, map_smulₛₗ, map_smul, smul_add, diff_coe, sub_smul]
    abel

/-- Characterizing lemma for `taylor`. -/
theorem taylor_apply (c : K) (v : X.system.value c) : X.taylor c v =
    pullGen _ _ v + idealIncl (posMap O c 1 0) _ _ (X.nabla c v) := by rfl

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The map `T : p₁^*N → p₀^*N` given by a
connection: `T(1 ⊗_{p₁} v) = 1 ⊗_{p₀} v + ∇v`. -/
@[expose] def transportMap (c : K) :
    Pull (posMap O c 1 1) (X.system.value c) ⟶ Pull (posMap O c 1 0) (X.system.value c) :=
  pullLift _ (X.taylor c)

/-- Characterizing lemma for `transportMap`. -/
theorem transportMap_gen (c : K) (v : X.system.value c) : X.transportMap c (pullGen _ _ v) =
    pullGen _ _ v + idealIncl (posMap O c 1 0) _ _ (X.nabla c v) :=
  pullLift_gen _ (X.taylor c) v

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The system with transport given by a
connection. -/
@[expose] def toTransport : Transport O where
  system := X.system
  map := X.transportMap
  natural {c c'} g v := by
    rw [transportMap_gen, transportMap_gen, map_add, pullSquare_gen, ← X.natural g v]
    exact congrArg (_ + ·) (idealIncl_square _ _ (diagIdeal_le O g) _ _).symm
  unit c := by
    refine pull_hom_ext fun v => ?_
    rw [edgePull_gen, transportMap_gen, map_add, pullBase_gen, pullBase_incl, add_zero]
    rfl
  cocycle c := by
    refine pull_hom_ext fun v => ?_
    obtain ⟨n, u, w, h⟩ := exists_sum_idealTmul _ _ (X.nabla c v)
    refine (cocycle_apply (X.nabla c) (X.transportMap c) (X.transportMap_gen c) v u w h).trans ?_
    rw [X.integrable c v n u w h, add_zero]

end DiagonalConnection

/-! ### From transports to connections -/

namespace Transport

variable (Y : Transport O)

/-- Paper: Complete Equation (II.2.2.2.4), p. 162. The operator `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v`
with values in `H ⊗_{B^0,p₀} N`. It is written by means of the projection
`b ⊗ v ↦ (b - p₀(s(b))) ⊗ v`
of `p₀^*N` onto `H ⊗ N`; by `incl_operator` this is the difference indicated. -/
@[expose] def operator (c : K) : Y.system.value c →+ DiagTensor O c (Y.system.value c) :=
  (idealProj (degenMap O c) (degenMap_posMap O c 0) (Y.system.value c)).comp
    ((Y.map c).hom.toAddMonoidHom.comp (pullGen (posMap O c 1 1) _).toAddMonoidHom)

/-- Paper: Complete Theorem II.2.2.2.2, p. 162, equation (II.2.2.2.4): "the connection associated to
a crystal with stratification `ε` is given by `∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v`", an equality in
`p₀^*N ⊇ H ⊗_{B^0,p₀} N`. -/
theorem incl_operator (c : K) (v : Y.system.value c) :
    idealIncl (posMap O c 1 0) _ _ (Y.operator c v) =
      Y.map c (pullGen _ _ v) - pullGen _ _ v := by
  refine (idealIncl_proj (degenMap O c) (degenMap_posMap O c 0) (Y.system.value c) _).trans ?_
  have h := congrArg (fun t => t.hom (pullGen _ _ v)) (Y.unit c)
  have h' : pullBase (degenMap O c) (degenMap_posMap O c 0) _ (Y.map c (pullGen _ _ v)) =
      pullGen _ _ v := (edgePull_gen _ _ _ (Y.map c) v).symm.trans h
  exact congrArg (Y.map c (pullGen _ _ v) - ·) ((congrArg _ h').trans (pullBase_gen _ _ _ v))

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The system with connection given by a
system with transport. "`B^1`-linearity of `ε` gives the Leibniz rule", and the cocycle condition
gives integrability. -/
@[expose] def toConnection : DiagonalConnection O where
  system := Y.system
  nabla := Y.operator
  leibniz c b v := by
    refine idealIncl_injective (degenMap O c) (degenMap_posMap O c 0) _ ?_
    have e₁ : Y.map c (pullGen (posMap O c 1 1) _ (b • v)) =
        posMap O c 1 1 b • Y.map c (pullGen _ _ v) :=
      (congrArg _ ((pullGen (posMap O c 1 1) (Y.system.value c)).map_smulₛₗ b v)).trans
        (map_smul (Y.map c).hom _ _)
    have e₂ := (pullGen (posMap O c 1 0) (Y.system.value c)).map_smulₛₗ b v
    have e₃ := (map_add (idealIncl (posMap O c 1 0) (diagIdeal O c) (Y.system.value c))
      (idealTmul (posMap O c 1 0) _ (diff O c b) v) (posMap O c 1 1 b • Y.operator c v)).trans
        (congrArg₂ (· + ·) (idealIncl_tmul _ _ _ _) ((map_smul (idealIncl _ _ _) _ _).trans
          (congrArg (posMap O c 1 1 b • ·) (Y.incl_operator c v))))
    refine (Y.incl_operator c _).trans (Eq.trans ?_ e₃.symm)
    rw [e₁, e₂, diff_coe, sub_smul, smul_sub]
    abel
  natural {c c'} g v := by
    refine idealIncl_injective (degenMap O c') (degenMap_posMap O c' 0) _ ?_
    refine (idealIncl_square _ _ (diagIdeal_le O g) _ _).trans ?_
    refine (congrArg _ (Y.incl_operator c v)).trans ?_
    refine Eq.trans ?_ (Y.incl_operator c' _).symm
    exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (Y.natural g v) (pullSquare_gen _ _ _ _))
  integrable c v n u w h := by
    have e := cocycle_apply (Y.operator c) (Y.map c)
      (fun v => by rw [incl_operator, add_sub_cancel]) v u w h
    have h' := congrArg (fun t => t.hom (pullGen _ _ v)) (Y.cocycle c)
    exact add_eq_left.1 (e.symm.trans h')

end Transport

/-! ### The equivalence -/

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. Connections give transports, functorially:
"a homomorphism commutes with the connections if and only if it respects the isomorphisms `T`". -/
@[expose] def connectionToTransport : DiagonalConnection O ⥤ Transport O where
  obj X := X.toTransport
  map {X Y} f := ⟨f.hom, fun c => (Transport.comm_iff (X := X.toTransport) (Y := Y.toTransport)
    f.hom c).2 fun v => by
      refine (Y.transportMap_gen c _).trans ?_
      refine Eq.trans ?_ (congrArg (pullMap _ _) (X.transportMap_gen c v)).symm
      exact (congrArg₂ (· + ·) (pullMap_gen _ _ _) ((idealIncl_map _ _ _).symm.trans
        (congrArg _ (f.comm c v)))).symm.trans (map_add (pullMap _ _).hom _ _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. Transports give connections,
functorially. -/
@[expose] def transportToConnection : Transport O ⥤ DiagonalConnection O where
  obj Y := Y.toConnection
  map {X Y} f := ⟨f.hom, fun c v => by
    refine idealIncl_injective (degenMap O c) (degenMap_posMap O c 0) _ ?_
    refine (idealIncl_map _ _ _).trans ?_
    refine Eq.trans ?_ (Y.incl_operator c (component f.hom c v)).symm
    refine (congrArg (pullMap _ _) (X.incl_operator c v)).trans ?_
    exact (map_sub (pullMap _ _).hom _ _).trans (congrArg₂ (· - ·)
      ((Transport.comm_iff f.hom c).1 (f.comm c) v).symm (pullMap_gen _ _ _))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The transport recovered from the connection
of a transport is the given one. -/
theorem Transport.toConnection_transportMap (Y : Transport O) (c : K) (v : Y.system.value c) :
    Y.toConnection.transportMap c (pullGen (posMap O c 1 1) (Y.system.value c) v) =
      Y.map c (pullGen _ _ v) := by
  refine (DiagonalConnection.transportMap_gen Y.toConnection c v).trans ?_
  exact (congrArg (pullGen (posMap O c 1 0) (Y.system.value c) v + ·) (Y.incl_operator c v)).trans
    (add_sub_cancel _ _)

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The connection recovered from the transport
of a connection is the given one. -/
theorem DiagonalConnection.toTransport_operator (X : DiagonalConnection O) (c : K)
    (v : X.system.value c) : X.toTransport.operator c v = X.nabla c v := by
  refine idealIncl_injective (degenMap O c) (degenMap_posMap O c 0) _ ?_
  exact (X.toTransport.incl_operator c v).trans (sub_eq_of_eq_add' (X.transportMap_gen c v))

/-- The isomorphism of a transport with the one recovered from its connection; the identity on the
modules `N_c`. -/
@[expose] def transportUnit (Y : Transport O) : Y ≅ Y.toConnection.toTransport :=
  Transport.isoMk (X := Y) (Y := Y.toConnection.toTransport) (Iso.refl Y.system) fun c v =>
    (Y.toConnection_transportMap c v).trans (congrArg (fun t => t.hom (Y.map c (pullGen _ _ v)))
      ((extendScalars (posMap O c 1 0)).map_id (Y.system.value c))).symm

/-- The isomorphism of a connection with the one recovered from its transport; the identity on the
modules `N_c`. -/
@[expose] def connectionCounit (X : DiagonalConnection O) : X.toTransport.toConnection ≅ X :=
  DiagonalConnection.isoOfEq (X := X.toTransport.toConnection) (Y := X) (Iso.refl X.system)
    fun c v => (DiagonalConnection.idealMap_id _ _ _ _).trans (X.toTransport_operator c v)

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The two constructions are inverse to each
other, with the identity on the modules `N_c`. -/
@[expose] def transportEquivConnection : Transport O ≌ DiagonalConnection O where
  functor := transportToConnection
  inverse := connectionToTransport
  unitIso := NatIso.ofComponents (fun Y => transportUnit Y)
    fun f => Transport.hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  counitIso := NatIso.ofComponents (fun X => connectionCounit X)
    fun f => DiagonalConnection.hom_ext
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  functor_unitIso_comp Y := DiagonalConnection.hom_ext (Category.id_comp (𝟙 Y.system))

/-! ### Tensor products -/

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. The tensor category of systems with connection. The
tensor product of `(N, ∇)` and `(N', ∇')` is `N ⊗ N'` with the operator of the transport
`T ⊗ T'`. -/
instance instMonoidalDiagonalConnection : MonoidalCategory (DiagonalConnection O) :=
  Monoidal.transport transportEquivConnection

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. The passage from transports to connections is a
tensor functor. -/
instance instMonoidalTransportToConnection :
    (transportToConnection (O := O)).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported transportEquivConnection).functor.Monoidal

namespace DiagonalConnection

/-- The system underlying a tensor product. -/
theorem tensor_system (X Y : DiagonalConnection O) :
    (X ⊗ Y).system = X.system ⊗ Y.system := by rfl

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The formula
`∇_{N⊗N'}(v ⊗ w) = ∇v ⊗ w + v ⊗ ∇'w + ∇v ⊗ ∇'w`, "where in the last term we multiply the
coefficients in `B^1`"; an equality in `p₀^*(N ⊗ N') ⊇ H ⊗ (N ⊗ N')`. -/
theorem incl_nabla_tensor (X Y : DiagonalConnection O) (c : K) (v : X.system.value c)
    (w : Y.system.value c) :
    idealIncl (posMap O c 1 0) _ (X.system.value c ⊗ Y.system.value c)
        ((X ⊗ Y).nabla c (v ⊗ₜ[degRing O c 0] w :
          (X.system.value c ⊗ Y.system.value c : ModuleCat _))) =
      pullMul _ _ _ (idealIncl (posMap O c 1 0) _ _ (X.nabla c v)) (pullGen _ _ w) +
        pullMul _ _ _ (pullGen _ _ v) (idealIncl (posMap O c 1 0) _ _ (Y.nabla c w)) +
        pullMul _ _ _ (idealIncl (posMap O c 1 0) _ _ (X.nabla c v))
          (idealIncl (posMap O c 1 0) _ _ (Y.nabla c w)) := by
  have e₁ := (edgeTensor_gen (X.transportMap c) (Y.transportMap c) v w).trans
    (congrArg₂ (fun x y => pullMul (posMap O c 1 0) _ _ x y) (X.transportMap_gen c v)
      (Y.transportMap_gen c w))
  have e₂ : pullGen (posMap O c 1 0) (X.system.value c ⊗ Y.system.value c)
      (v ⊗ₜ[degRing O c 0] w) = pullMul _ _ _ (pullGen _ _ v) (pullGen _ _ w) :=
    (pullMul_gen _ _ _ v w).symm
  refine ((X.toTransport ⊗ Y.toTransport).incl_operator c _).trans ((congrArg₂
    (fun a b : Pull (posMap O c 1 0) (X.system.value c ⊗ Y.system.value c) => a - b)
      e₁ e₂).trans ?_)
  simp only [map_add, LinearMap.add_apply]
  abel

end DiagonalConnection

end Masullo.PartII.Chapter2
