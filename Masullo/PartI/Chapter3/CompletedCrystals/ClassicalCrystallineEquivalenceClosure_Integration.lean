module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalenceClosure_Series
public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalenceClosure_Descent

/-! # The ordinary Taylor equivalence
Read both edges in the same Taylor coordinates. This identifies their
intertwiners and gives the unit and counit on the original modules. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.UncompletedCrystalline
open scoped Simplicial TensorProduct NewtonTensor
open ModuleCat PowerSeries TensorProduct
namespace ClassicalSite

variable {F : Frame}

local notation "R(" F ")" => (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "A(" F ")" => PowerSeries R(F)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "D(" F ")" => PDnerve (Frame.R F) (Frame.R F) rfl
local notation "q(" F "," n ")" => CommRingCat.Hom.hom (NatTrans.app (frameProjection F) ⦋n⦌)
local notation "P(" F "," n ")" => (Functor.obj D(F) ⦋n⦌ : CommRingCat)
local notation "cc(" F ")" => constantCoeff (R := ↑R(F))
local notation "V(" F "," M ")" => (Functor.obj (restrictScalars cc(F)) M : ModuleCat A(F))
local notation "T(" F "," n "," M ")" => B(F,n) ⊗[A(F)] V(F,M)

open PDDescent
local notation "p(" F "," i ")" => CommRingCat.Hom.hom (CategoryTheory.Functor.map D(F)
  (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
local notation "N(" F "," M ")" => (Functor.obj (restrictScalars q(F,0)) M : ModuleCat B(F,0))
local notation "Coord(" F "," M "," W ")" =>
  V(F,M) ≃ₛₗ[RingEquiv.toRingHom (RingEquiv.symm (vertexIso F))] N(F,W)
local notation "U(" F "," M ")" => (Functor.obj (restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (vertexEquiv F)))) M : ModuleCat P(F,0))
local notation "Z(" F "," W ")" => (Functor.obj (restrictScalars
  (RingEquiv.toRingHom (vertexEquiv F))) W : ModuleCat R(F))

section Vertex

private theorem quotient_scalar (a : A(F)) :
    q(F,0) (F.vertexIso.symm a) = vertexEquiv F (constantCoeff a) := by
  have he : q(F,0) (F.vertexIso.symm (C (constantCoeff a))) =
      vertexEquiv F (constantCoeff a) := by
    rw [vertexIso_symm_apply, powerAnchor_C, vertexEquiv_apply]
    exact PDFrame.frameEquiv_vertex F ⦋0⦌ 0 _
  rw [← he, ← sub_eq_zero, ← map_sub, (frameProjection_quot F ⦋0⦌).ker, ← map_sub,
    ← powerAnchor_X, ← vertexIso_symm_apply, map_dvd_iff F.vertexIso.symm,
    X_dvd_iff, map_sub, constantCoeff_C, sub_self]

private def incoming (F : Frame) (W : ModuleCat.{0} P(F,0)) : Coord(F,Z(F,W),W) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    change vertexEquiv F (constantCoeff a) • (show W from v) =
      q(F,0) (F.vertexIso.symm a) • (show W from v)
    rw [quotient_scalar]

/-- View a module over the smooth ring in the two sets of vertex coordinates. -/
@[expose] def pdOutgoing (F : Frame) (M : ModuleCat.{0} R(F)) : Coord(F,M,U(F,M)) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    change constantCoeff a • (show M from v) =
      (vertexEquiv F).symm (q(F,0) (F.vertexIso.symm a)) • (show M from v)
    rw [quotient_scalar, RingEquiv.symm_apply_apply]

local instance pdVertexInv (F : Frame) :
    RingHomInvPair (vertexEquiv F).toRingHom (vertexEquiv F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (vertexEquiv F)

local instance pdVertexInvSymm (F : Frame) :
    RingHomInvPair (vertexEquiv F).symm.toRingHom (vertexEquiv F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (vertexEquiv F)

private def onVertex (F : Frame) (M : ModuleCat.{0} R(F)) :
    M ≃ₛₗ[(vertexEquiv F).toRingHom] U(F,M) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    change a • v = (vertexEquiv F).symm (vertexEquiv F a) • v
    rw [RingEquiv.symm_apply_apply]

private theorem vertex_finite (M : F.Ordinary) : Module.Finite P(F,0) U(F,M.M) := by
  have := M.finite
  exact Module.Finite.of_surjective (onVertex F M.M).toLinearMap (onVertex F M.M).surjective

private theorem vertex_projective (M : F.Ordinary) : Module.Projective P(F,0) U(F,M.M) := by
  have := M.projective
  exact Module.Projective.of_equiv (onVertex F M.M)

end Vertex

section Coordinates
variable {M : ModuleCat.{0} R(F)} {W : ModuleCat.{0} P(F,0)} (e : Coord(F,M,W))

/-- Taylor coordinates mapped to the PD pullback at position zero. -/
def pdTaylorTensor : T(F,1,M) →+ pull D(F) (0 : Fin 2) W :=
  ((pdPull F W 0).hom.hom.toAddMonoidHom.comp (asPull e 1).toLinearMap.toAddMonoidHom :
    T(F,1,M) →+ (restrictScalars q(F,1)).obj (pull D(F) (0 : Fin 2) W))

/-- The map on pure tensors is induced by the quotient of the diagonal. -/
theorem pdTaylorTensor_tmul (b : B(F,1)) (v : V(F,M)) :
    pdTaylorTensor e (b ⊗ₜ[A(F)] v) = q(F,1) b • gen p(F,0) (M := W) (e v) := by
  change (pdPull F W 0).hom (asPull e 1 (b ⊗ₜ[A(F)] v)) = _
  erw [asPull_tmul, pt_eq, map_smul, pdPull_gen]
  rfl

private theorem read_pure {D : SimplexCategory ⥤ CommRingCat.{0}} (c : EdgeCoefficient D)
    (W : ModuleCat.{0} (D.obj ⦋0⦌)) (b : D.obj ⦋1⦌) (x : W)
    (z : pull D (0 : Fin 2) W)
    (h : z = b • gen (D.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).hom x) :
    c.withModule W z = c.read b • x := h.symm ▸ c.withModule_pure b x

private theorem identify_first (i : Fin F.dim) (z : T(F,1,M)) :
    (pdCoefficient F i).withModule W (pdTaylorTensor e z) =
      e (coeff₀ z (lastSucc i (0 : Fin 1 → I(F)) 0)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy, coeff_add, map_add]; rfl
  | tmul b v =>
    have h (μ : Fin 1 → I(F)) : (fun _ : Fin 1 => μ 0) = μ :=
      funext fun j => congrArg μ (Subsingleton.elim _ _)
    have hh := read_pure (D := D(F)) (pdCoefficient F i) W (q(F,1) b) (e v) _
      (pdTaylorTensor_tmul e b v)
    refine hh.trans ?_
    have he : (pdCoefficient F i).read (q(F,1) b) =
        q(F,0) (F.vertexIso.symm (F.taylorCoeff 1 b (lastSucc i 0))) :=
      (pdCoefficient_apply F i b).trans (congrArg q(F,0) (jacksonCoefficient_taylor F i b))
    erw [he, coeff_tmul, h, map_smulₛₗ]
    rfl

/-- The edge on generators is the image of the given Taylor series. -/
@[expose] def PDTaylorFormula (T : Stratification D(F) W) (L : Edge F V(F,M)) : Prop :=
  ∀ v, T.ε.hom (gen p(F,1) (M := W) (e v)) = pdTaylorTensor e (L.val v)

private theorem presents_of_match (T : Stratification D(F) W)
    (S : Stratification F.completedDiagonal N(F,W))
    (h : ∀ z, (pdPull F W 0).hom (S.ε.hom z) = T.ε.hom ((pdPull F W 1).hom z))
    {L : Edge F V(F,M)} (hr : Realizes e S.ε L) : PDTaylorFormula e T L := by
  intro v
  have hw := h (pt e 1 v)
  erw [hr v, pt_eq, pdPull_gen] at hw
  exact hw.symm

private theorem presents_op {X : Strat D(F)} (e : Coord(F,M,X.M)) {L : Edge F V(F,M)}
    (h : PDTaylorFormula e X.σ L) (i : Fin F.dim) (v : V(F,M)) :
    edgeOperator (pdCoefficient F i) X (e v) = e (L.op i v) := by
  erw [edgeOperator_apply, h v, identify_first, Edge.op_apply, coeff_diff i _ (0 : Fin 1 → I(F))]

end Coordinates

section Objects
variable (M : F.Ordinary)

/-- The supported edge has the sum of the ordered iterates as its value. -/
theorem pdEdge_val (v : V(F,M.M)) : (pdEdge M).val v = pdSeries M v := by
  have := M.finite
  have := M.projective
  apply pdCoeff_ext
  intro ν
  exact (pdEdge_coeff M v ν).trans (pdSeries_coeff M v ν).symm

/-- The supported isomorphism before descent of scalars. -/
def supportedTaylor : Stratification F.completedDiagonal N(F,U(F,M.M)) :=
  let e := pdOutgoing F M.M
  let h := pdEdge_normal M
  let t := pdEdge_triangle M
  let w := realizes_iso e (pdEdge M) h t
  ⟨edgeIso e (pdEdge M) h t, (TaylorEquivalence.normal_iff e w).mpr h, (triangle_iff e w).mpr t⟩

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–94. The ordinary PD
stratification obtained by summing the Taylor series. -/
@[expose] def pdStratify : Strat D(F) where
  M := U(F,M.M)
  fin := by exact vertex_finite M
  proj := by exact vertex_projective M
  σ := (descends F U(F,M.M) (supportedTaylor M)).choose

/-- Paper: Complete (I.3.4.2.4), p. 94, at q = 1. The PD edge on a
generator is the image of the convergent sum in `pdSeries_sums`.
Use `pdEdge_val` to write the formula in terms of `pdSeries`. -/
theorem pdStratify_taylor :
    PDTaylorFormula (pdOutgoing F M.M) (pdStratify M).σ (pdEdge M) :=
  presents_of_match _ _ (supportedTaylor M)
    (descends F U(F,M.M) (supportedTaylor M)).choose_spec
    (realizes_iso _ _ (pdEdge_normal M) (pdEdge_triangle M))

/-- Differentiating the integrated PD edge gives the specified operators. -/
theorem pdStratify_nabla (i : Fin F.dim) (v : M.M) :
    edgeOperator (pdCoefficient F i) (pdStratify M) v = M.nabla i v := by
  have h := presents_op (X := pdStratify M) _ (pdStratify_taylor M) i v
  erw [Edge.op_apply, coeff_diff i _ (0 : Fin 1 → I(F)), pdEdge_coeff,
    ordered_step M.nabla M.commute, ordered_zero] at h
  exact h

variable (X : Strat D(F))

private theorem recover {L : Edge F V(F,Z(F,X.M))} (h : PDTaylorFormula (incoming F X.M) X.σ L)
    (hn : L.Normal) (ht : L.Triangle) (v : V(F,Z(F,X.M))) :
    L.val v = (pdEdge (pdOrdinary F X)).val v := by
  have := (pdOrdinary F X).finite
  have := (pdOrdinary F X).projective
  apply pdCoeff_ext (M := (pdOrdinary F X).M)
  intro ν
  erw [L.coefficient hn ht, pdEdge_coeff]
  exact ordered_map L.op (pdOrdinary F X).nabla (fun z => z)
    (fun i z => (presents_op (X := X) _ h i z).symm) ν v

private theorem ordinary_presents :
    PDTaylorFormula (incoming F X.M) X.σ (pdEdge (pdOrdinary F X)) := by
  obtain ⟨S,hS⟩ := restricts F X.M X.σ
  let e := incoming F X.M
  have hr := realizes_read e S.ε
  have h := presents_of_match e _ S hS hr
  intro v
  exact (h v).trans (congrArg (pdTaylorTensor e) (recover X h
    ((TaylorEquivalence.normal_iff e hr).mp S.normalized) ((triangle_iff e hr).mp S.cocycle) v))

end Objects

section Morphisms
variable {M N : F.Ordinary} {X Y : Strat D(F)}

private theorem identify_map (e : Coord(F,M.M,X.M)) (e' : Coord(F,N.M,Y.M))
    (f : X.M ⟶ Y.M) (g : M ⟶ N) (h : ∀ v, f (e v) = e' (g.linear v))
    (z : T(F,1,M.M)) :
    pullMap (B := D(F)) (0 : Fin 2) f (pdTaylorTensor e z) =
      pdTaylorTensor e' (((restrictScalars cc(F)).map g.linear).hom.lTensor B(F,1) z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul b v =>
    erw [pdTaylorTensor_tmul, map_smul, map_gen p(F,0) f, h v, LinearMap.lTensor_tmul, pdTaylorTensor_tmul]
    rfl

private theorem iterate_map (g : M ⟶ N) (v : V(F,M.M)) :
    ((restrictScalars cc(F)).map g.linear).hom.lTensor B(F,1) ((pdEdge M).val v) =
      (pdEdge N).val (g.linear v) := by
  have := N.finite
  have := N.projective
  apply pdCoeff_ext
  intro ν
  erw [TaylorEquivalence.coeff_map, pdEdge_coeff, pdEdge_coeff]
  exact ordered_map M.nabla N.nabla g.linear g.horizontal ν v

private theorem comm_gen {D : SimplexCategory ⥤ CommRingCat.{0}} {X Y : Strat D}
    (f : X.M ⟶ Y.M) {I : Type} (s : I → X.M) (hs : Function.Surjective s)
    (he : ∀ v, Y.σ.ε.hom (gen (D.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (f (s v))) =
      pullMap (B := D) (0 : Fin 2) f
        (X.σ.ε.hom (gen (D.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (s v)))) :
    pullMap (B := D) 1 f ≫ Y.σ.ε.hom = X.σ.ε.hom ≫ pullMap (B := D) 0 f := by
  apply ExtendScalars.hom_ext
  intro x
  obtain ⟨v,rfl⟩ := hs x
  exact (congrArg Y.σ.ε.hom (map_gen _ f (s v))).trans (he v)

private theorem intertwines (e : Coord(F,M.M,X.M)) (e' : Coord(F,N.M,Y.M))
    (a : PDTaylorFormula e X.σ (pdEdge M)) (b : PDTaylorFormula e' Y.σ (pdEdge N))
    (f : X.M ⟶ Y.M) (g : M ⟶ N) (h : ∀ v, f (e v) = e' (g.linear v)) :
    pullMap (B := D(F)) 1 f ≫ Y.σ.ε.hom = X.σ.ε.hom ≫ pullMap (B := D(F)) 0 f := by
  refine comm_gen (X := X) (Y := Y) f e e.surjective (fun v => ?_)
  have hl := (congrArg Y.σ.ε.hom (congrArg (gen p(F,1) (M := Y.M)) (h v))).trans
    (b (g.linear v))
  have hr := (congrArg (pullMap (B := D(F)) (0 : Fin 2) f) (a v)).trans
    ((identify_map (X := X) (Y := Y) e e' f g h _).trans
      (congrArg (pdTaylorTensor e') (iterate_map g v)))
  exact hl.trans hr.symm

end Morphisms

section Equivalence

private def integratedMap {M N : F.Ordinary} (g : M ⟶ N) : pdStratify M ⟶ pdStratify N := by
  let f : (pdStratify M).M ⟶ (pdStratify N).M :=
    (restrictScalars (vertexEquiv F).symm.toRingHom).map g.linear
  exact ⟨f, intertwines (X := pdStratify M) (Y := pdStratify N)
    (M := M) (N := N) _ _ (pdStratify_taylor M) (pdStratify_taylor N) f g (fun _ => rfl)⟩

private theorem strat_ext {D : SimplexCategory ⥤ CommRingCat.{0}} {X Y : Strat D}
    {a b : X ⟶ Y} (h : ∀ x, a.hom x = b.hom x) : a = b :=
  Strat.Hom.ext (ModuleCat.hom_ext (LinearMap.ext h))

private theorem ordinary_ext {M N : F.Ordinary} {a b : M ⟶ N}
    (h : ∀ x, a.linear x = b.linear x) : a = b :=
  Ordinary.Hom.ext (ModuleCat.hom_ext (LinearMap.ext h))

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–94. Integration by the
divided-power Taylor series, acting on horizontal maps by their vertex maps. -/
def pdIntegrate (F : Frame) : F.Ordinary ⥤ Strat D(F) where
  obj := pdStratify
  map g := integratedMap g
  map_id _ := strat_ext (fun _ => rfl)
  map_comp _ _ := strat_ext (fun _ => rfl)

/-- Object formula for integration. -/
theorem pdIntegrate_obj (M : F.Ordinary) : (pdIntegrate F).obj M = pdStratify M := by rfl

private def unitAt (X : Strat D(F)) : X ≅ pdStratify (pdOrdinary F X) :=
  let u := (restrictScalarsEquivalenceOfRingEquiv (vertexEquiv F)).unitIso.app X.M
  Strat.isoMk u (intertwines (X := X) (Y := pdStratify (pdOrdinary F X))
    (M := pdOrdinary F X) (N := pdOrdinary F X) _ _ (ordinary_presents X) (pdStratify_taylor _) u.hom (𝟙 _) (fun _ => rfl))

private def ordinaryIso {M N : F.Ordinary} (u : M.M ≅ N.M)
    (h : ∀ i v, u.hom (M.nabla i v) = N.nabla i (u.hom v)) : M ≅ N where
  hom := ⟨u.hom, h⟩
  inv := ⟨u.inv, fun i v => by
    apply u.toLinearEquiv.injective
    exact (u.toLinearEquiv.apply_symm_apply _).trans ((h i _).trans
      (congrArg (N.nabla i) (u.toLinearEquiv.apply_symm_apply v))).symm⟩
  hom_inv_id := Ordinary.Hom.ext u.hom_inv_id
  inv_hom_id := Ordinary.Hom.ext u.inv_hom_id

private def counitAt (M : F.Ordinary) : pdOrdinary F (pdStratify M) ≅ M :=
  ordinaryIso (M := pdOrdinary F (pdStratify M)) (N := M)
    ((restrictScalarsEquivalenceOfRingEquiv (vertexEquiv F)).counitIso.app M.M)
    (fun i v => pdStratify_nabla M i v)

/-- The cocycle recovers every higher coefficient from the linear ones. -/
def pdUnit (F : Frame) : 𝟭 (Strat D(F)) ≅ pdDifferentiate F ⋙ pdIntegrate F :=
  NatIso.ofComponents (fun X => unitAt (F := F) X)
    (fun _ => strat_ext (fun _ => rfl))

/-- The coefficient of the first divided power recovers the connection. -/
def pdCounit (F : Frame) : pdIntegrate F ⋙ pdDifferentiate F ≅ 𝟭 F.Ordinary :=
  NatIso.ofComponents (fun M => counitAt M)
    (fun _ => ordinary_ext (fun _ => rfl))

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Equivalence on the completed
ordinary PD nerve of the identity presentation. -/
@[expose] def pdTaylorEquiv (F : Frame) : Strat D(F) ≌ F.Ordinary where
  functor := pdDifferentiate F
  inverse := pdIntegrate F
  unitIso := pdUnit F
  counitIso := pdCounit F
  functor_unitIso_comp _ := by exact ordinary_ext (fun _ => rfl)

instance pdDifferentiate_isEquivalence (F : Frame) : (pdDifferentiate F).IsEquivalence :=
  (pdTaylorEquiv F).isEquivalence_functor

end Equivalence
end ClassicalSite
end Masullo.Complete.Crystals
