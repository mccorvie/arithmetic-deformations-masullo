module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge_Connection

/-! # Naturality of Taylor coordinates

The Taylor edge is characterized using the semilinear vertex equivalences,
whereas the functor on maps is restriction of scalars. We need a *natural*
system of coordinates to compare tensors. We prove this from the public
intertwiner criterion, without unfolding the choice of vertex equivalence.

A change of coordinates preserving horizontal maps takes every graph from
a free plane to itself. Indeed, use the direct sum connection in the graph
splitting and vary the connection on the plane by elementary changes of
basis. The resulting two differences on basis vectors span the plane.
Testing the two columns separately shows that on a sufficiently large direct
sum the coordinate change acts by a common scalar. Projecting back gives
a horizontal correction on each summand, normalized on the scalar ring. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FrameChange
open CategoryTheory Masullo.ADII.Site Masullo.ADII.Site.Lifting
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped Simplicial TensorProduct NewtonTensor
open MonoidalCategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
variable {F : Frame}

section Changes
variable (M N : F.Connection)

/-- The vertex coordinate map as an automorphism of the underlying module. -/
def vertexLinear (F : Frame) (V : ModuleCat.{0} A(F)) : V ≃ₗ[A(F)] V where
  toFun x := toVertex F V x
  invFun x := (toVertex F V).symm x
  left_inv x := (toVertex F V).symm_apply_apply x
  right_inv x := (toVertex F V).apply_symm_apply x
  map_add' := map_add (toVertex F V)
  map_smul' a x := by
    have h := map_smulₛₗ (toVertex F V) a x
    refine h.trans ?_
    change F.vertexIso (F.vertexIso.symm a) • (show V from toVertex F V x) = _
    rw [RingEquiv.apply_symm_apply]
    rfl

private def Hor (f : M.M →ₗ[A(F)] N.M) : Prop := ∀ i v, f (M.D i v) = N.D i (f v)

private theorem twist_iff (f : M.M →ₗ[A(F)] N.M) :
    Hor M N f ↔ Hor M N ((vertexLinear F N.M).symm.toLinearMap.comp
      (f.comp (vertexLinear F M.M).toLinearMap)) := by
  let u := (ModuleCat.restrictScalars F.vertexIso.toRingHom).map (ModuleCat.ofHom f)
  have e := comm_iff (X := stratify M) (Y := stratify N) (M := M) (N := N)
    _ _ (realize_stratify M) (realize_stratify N) u
    (ModuleCat.ofHom ((vertexLinear F N.M).symm.toLinearMap.comp
      (f.comp (vertexLinear F M.M).toLinearMap)))
    (fun v => ((toVertex F N.M).apply_symm_apply (u (toVertex F M.M v))).symm)
  constructor
  · intro h
    exact e.mp (stratifyMap (M := M) (N := N) ⟨ModuleCat.ofHom f, h⟩).comm
  · intro h
    let g : stratify M ⟶ stratify N := ⟨u, e.mpr h⟩
    obtain ⟨l, hl⟩ := (taylorEquiv F).inverse.map_surjective (X := M) (Y := N) g
    have he : l.linear.hom = f := LinearMap.ext fun x =>
      CategoryTheory.congr_fun (congrArg Strat.Hom.hom hl) x
    rw [← he]
    exact l.horizontal

private def direct : F.Connection where
  M := ModuleCat.of A(F) (M.M × N.M)
  finite := by
    have := M.finite
    have := N.finite
    exact inferInstanceAs (Module.Finite A(F) (M.M × N.M))
  projective := by
    have := M.projective
    have := N.projective
    exact inferInstanceAs (Module.Projective A(F) (M.M × N.M))
  D i := (M.D i).prodMap (N.D i)
  scalar i a x := Prod.ext (M.scalar i a x.1) (N.scalar i a x.2)
  leibniz i a x := Prod.ext (M.leibniz i a x.1) (N.leibniz i a x.2)
  commute i j x := Prod.ext (M.commute i j x.1) (N.commute i j x.2)
  quasiNilpotent x i n := by
    obtain ⟨s,hs⟩ := M.quasiNilpotent x.1 i n
    obtain ⟨t,ht⟩ := N.quasiNilpotent x.2 i n
    refine ⟨max s t, fun k hk => ?_⟩
    obtain ⟨w,z,hw⟩ := hs k (le_trans (le_max_left _ _) hk)
    obtain ⟨w',z',hw'⟩ := ht k (le_trans (le_max_right _ _) hk)
    refine ⟨(w,w'),(z,z'), Prod.ext (Eq.trans ?_ hw) (Eq.trans ?_ hw')⟩
    · exact (show Function.Semiconj (Prod.fst : M.M × N.M → M.M)
        ((M.D i).prodMap (N.D i)) (M.D i) from fun _ => rfl).iterate_right k x
    · exact (show Function.Semiconj (Prod.snd : M.M × N.M → N.M)
        ((M.D i).prodMap (N.D i)) (N.D i) from fun _ => rfl).iterate_right k x

private def changeBasis (e : M.M ≃ₗ[A(F)] M.M) : F.Connection where
  M := M.M
  finite := M.finite
  projective := M.projective
  D i := e.toLinearMap.toAddMonoidHom.comp ((M.D i).comp e.symm.toLinearMap.toAddMonoidHom)
  scalar i a x := by
    change e (M.D i (e.symm (_ • x))) = _ • e (M.D i (e.symm x))
    rw [map_smul, M.scalar, map_smul]
  leibniz i a x := by
    change e (M.D i (e.symm (a • x))) = _ + _ • e (M.D i (e.symm x))
    rw [map_smul, M.leibniz, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply]
  commute i j x := by
    change e (M.D i (e.symm (e (M.D j (e.symm x))))) = e (M.D j (e.symm (e (M.D i (e.symm x)))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, M.commute i j (e.symm x)]
  quasiNilpotent x i n := by
    let d := e.toLinearMap.toAddMonoidHom.comp ((M.D i).comp e.symm.toLinearMap.toAddMonoidHom)
    have h : Function.Semiconj e.symm d (M.D i) := fun y => e.symm_apply_apply _
    obtain ⟨s,hs⟩ := M.quasiNilpotent (e.symm x) i n
    refine ⟨s, fun k hk => ?_⟩
    obtain ⟨w,z,hw⟩ := hs k hk
    refine ⟨e w,e z,e.symm.injective ?_⟩
    rw [map_add, map_nsmul, map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (h.iterate_right k x).trans hw

end Changes

section Plane
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]

private theorem graph_scalar (T : ((R × R) × X) →ₗ[R] ((R × R) × X))
    (u : X) (hu : ∀ r : R, r • u = 0 → r = 0)
    (h : ∀ (L : R × R →ₗ[R] X) z, (T (z,L z)).2 = L (T (z,L z)).1)
    (x : X) : T (0,x) = (0,(T ((1,0),0)).1.1 • x) := by
  let col (v w : X) : R × R →ₗ[R] X :=
    (LinearMap.fst R R R).smulRight v + (LinearMap.snd R R R).smulRight w
  have eq (z : R × R) (v w : X) (y : X) (hy : z.1 • v + z.2 • w = y) :
      (T (z,y)).2 = (T (z,y)).1.1 • v + (T (z,y)).1.2 • w := by
    subst y
    exact h (col v w) z
  have h₁ (y : X) : (T ((1,0),y)).1.2 = 0 := by
    apply hu
    have e := (eq (1,0) y u y (by simp)).symm.trans (eq (1,0) y 0 y (by simp))
    rwa [smul_zero, add_zero, add_eq_left] at e
  have h₂ (y : X) : (T ((0,1),y)).1.1 = 0 := by
    apply hu
    have e := (eq (0,1) u y y (by simp)).symm.trans (eq (0,1) 0 y y (by simp))
    rwa [smul_zero, zero_add, add_eq_right] at e
  have hadd (z : R × R) : T (z,x) = T (z,0) + T (0,x) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have ht : (T (0,x)).1 = 0 := by
    have e₁ := h₁ x
    have e₂ := h₂ x
    rw [hadd, Prod.fst_add, Prod.snd_add, h₁, zero_add] at e₁
    rw [hadd, Prod.fst_add, Prod.fst_add, h₂, zero_add] at e₂
    exact Prod.ext e₂ e₁
  refine Prod.ext ht ?_
  have hz := eq (1,0) (0 : X) 0 0 (by simp)
  rw [smul_zero, smul_zero, add_zero] at hz
  have e := eq (1,0) x 0 x (by simp)
  rw [smul_zero, add_zero, hadd, Prod.snd_add, hz, zero_add, Prod.fst_add, ht, add_zero] at e
  exact e

private def shear (L : R × R →ₗ[R] X) : ((R × R) × X) ≃ₗ[R] ((R × R) × X) :=
  (LinearEquiv.refl R _).skewProd (LinearEquiv.refl R _) L

private def graph (L : R × R →ₗ[R] X) : R × R →ₗ[R] ((R × R) × X) :=
  LinearMap.id.prod L

private def defect (L : R × R →ₗ[R] X) : ((R × R) × X) →ₗ[R] X :=
  LinearMap.snd _ _ _ - L.comp (LinearMap.fst _ _ _)

end Plane

section Detect
local notation "V(" F ")" => direct (scalarConnection F) (scalarConnection F)
local notation "Plane(" F ")" => (A(F) × A(F))

private theorem probe (P : F.Connection) (L : Plane(F) →ₗ[A(F)] P.M)
    (b : Plane(F) ≃ₗ[A(F)] Plane(F)) :
    let D := changeBasis V(F) b
    let T := (vertexLinear F (direct V(F) P).M).symm.toLinearMap
    let g := (defect L).comp (T.comp ((graph L).comp (vertexLinear F V(F).M).toLinearMap))
    Hor D P g := by
  let D := changeBasis V(F) b
  let N := changeBasis (direct D P) (shear L)
  have hin : Hor D N (graph L) := by
    intro i z
    change (D.D i z, L (D.D i z)) =
      (D.D i z, P.D i (L z - L z) + L (D.D i z))
    rw [sub_self, map_zero, zero_add]
  have hout : Hor N P (defect L) := by
    intro i z
    change P.D i (z.2 - L z.1) + L (D.D i z.1) - L (D.D i z.1) = P.D i (z.2 - L z.1)
    rw [add_sub_cancel_right]
  have ht := (twist_iff D N (graph L)).mp hin
  intro _ _ _ i z
  exact (congrArg (defect L) (ht i z)).trans (hout i _)

private theorem partial_x (F : Frame) (i : Fin F.dim) : F.partialOp i (F.x i) = 1 := by
  have reg : IsSMulRegular A(F) (PowerSeries.X * F.x i) := by
    intro a b hab
    have hD : F.partialOp i + AddMonoidHom.mulRight (a - b) = F.partialOp i :=
      (F.exists_partial i).unique (fun t => by
        rw [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, mul_add, F.partial_spec,
          mul_left_comm, mul_sub, show PowerSeries.X * F.x i * a =
            PowerSeries.X * F.x i * b from hab, sub_self, mul_zero, add_zero]) (F.partial_spec i)
    have h := DFunLike.congr_fun hD 1
    simpa only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, one_mul, add_eq_left,
      sub_eq_zero] using h
  apply reg
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, F.partial_spec, (F.shift_spec i).2.2, ite_eq_left rfl]
  ring

private theorem scalar_one (F : Frame) (i : Fin F.dim) :
    (scalarConnection F).D i (1 : A(F)) = (0 : A(F)) := by
  have e := (scalarConnection F).leibniz i 1 (1 : A(F))
  let d : A(F) →+ A(F) := (scalarConnection F).D i
  change d (1 * 1) = F.partialOp i 1 * 1 + F.shift i 1 * d 1 at e
  have h1 : d 1 = F.partialOp i 1 := scalarConnection_D _ _
  rw [mul_one, mul_one, map_one (F.shift i), one_mul, ← h1, left_eq_add] at e
  exact e

private theorem no_probe (i : Fin F.dim) (P : F.Connection) (g : Plane(F) →ₗ[A(F)] P.M)
    (h : ∀ b : Plane(F) ≃ₗ[A(F)] Plane(F), Hor (changeBasis V(F) b) P g)
    (z : Plane(F)) : g z = 0 := by
  let D : A(F) →+ A(F) := (scalarConnection F).D i
  have d₁ : D 1 = 0 := scalar_one F i
  have dx : D (F.x i) = 1 := (scalarConnection_D _ _).trans (partial_x F i)
  let b : Plane(F) ≃ₗ[A(F)] Plane(F) :=
    (LinearEquiv.refl _ _).skewProd (LinearEquiv.refl _ _) (LinearMap.mul A(F) A(F) (F.x i))
  have hb : ∀ (t : Plane(F) ≃ₗ[A(F)] Plane(F)) (v : Plane(F)),
      g (t (D (t.symm v).1, D (t.symm v).2)) = g (D v.1,D v.2) :=
    fun t v => (h t i v).trans (h (LinearEquiv.refl _ _) i v).symm
  have e := hb b (1,0)
  have e' := hb (b.trans (LinearEquiv.prodComm _ _ _)) (0,1)
  change g (D 1, D (0 - F.x i * 1) + F.x i * D 1) = g (D 1,D 0) at e
  change g (D (0 - F.x i * 1) + F.x i * D 1,D 1) = g (D 0,D 1) at e'
  simp only [d₁, mul_one, zero_sub, map_neg, dx, mul_zero, add_zero, map_zero] at e e'
  have e₁ : g ((-1 : A(F)),0) = 0 := e'.trans (map_zero g)
  have e₂ : g (0,(-1 : A(F))) = 0 := e.trans (map_zero g)
  have hz : z = (-z.1) • ((-1 : A(F)), (0 : A(F))) + (-z.2) • ((0 : A(F)), (-1 : A(F))) := by
    ext <;> simp
  rw [hz, map_add, map_smul, map_smul, e₁, e₂, smul_zero, smul_zero, add_zero]

end Detect

section Normalize
local notation "V(" F ")" => direct (scalarConnection F) (scalarConnection F)
local notation "Plane(" F ")" => (A(F) × A(F))

/-- The common normalization is the image of the scalar 1. -/
def vertexFactor (F : Frame) : A(F) :=
  vertexLinear F (scalarConnection F).M (1 : A(F))

private theorem graph_invariant (i : Fin F.dim) (P : F.Connection)
    (L : Plane(F) →ₗ[A(F)] P.M) (z : Plane(F)) :
    let T : (Plane(F) × P.M) →ₗ[A(F)] (Plane(F) × P.M) :=
      (vertexLinear F (direct V(F) P).M).symm.toLinearMap
    (T (z,L z)).2 = L (T (z,L z)).1 := by
  let T : (Plane(F) × P.M) →ₗ[A(F)] (Plane(F) × P.M) :=
    (vertexLinear F (direct V(F) P).M).symm.toLinearMap
  let c : Plane(F) ≃ₗ[A(F)] Plane(F) := vertexLinear F V(F).M
  let g := (defect L).comp (T.comp ((graph L).comp c.toLinearMap))
  have e := no_probe i P g (fun b => probe P L b) (c.symm z)
  change defect L (T (graph L (c (c.symm z)))) = 0 at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact sub_eq_zero.mp e

private theorem common_scalar (M : F.Connection) (i : Fin F.dim) :
    ∃ z : A(F), ∀ x : M.M × A(F),
      (vertexLinear F (direct V(F) (direct M (scalarConnection F))).M).symm
        ((0 : Plane(F)), x) = ((0 : Plane(F)), z • x) := by
  let P := direct M (scalarConnection F)
  let T : (Plane(F) × (M.M × A(F))) →ₗ[A(F)] (Plane(F) × (M.M × A(F))) :=
    (vertexLinear F (direct V(F) P).M).symm.toLinearMap
  refine ⟨(T ((1,0),0)).1.1, graph_scalar T (0,1) ?_ (graph_invariant i P)⟩
  intro r h
  have e : r * 1 = 0 := congrArg Prod.snd h
  rwa [mul_one] at e

private theorem normalize (M : F.Connection) :
    Hor M M (vertexFactor F • (vertexLinear F M.M).symm.toLinearMap) := by
  by_cases hd : Nonempty (Fin F.dim)
  case neg => exact fun i => (hd ⟨i⟩).elim
  obtain ⟨z,hz⟩ := common_scalar M hd.some
  let S := scalarConnection F
  let N := direct V(F) (direct M S)
  let ι : S.M →ₗ[A(F)] N.M := (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)
  let j : M.M →ₗ[A(F)] N.M := (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
  let π : N.M →ₗ[A(F)] M.M := (LinearMap.fst A(F) M.M A(F)).comp
    (LinearMap.snd A(F) Plane(F) (M.M × A(F)))
  have hi : Hor S N ι := by
    intro i x
    exact Prod.ext (map_zero (V(F).D i)).symm (Prod.ext (map_zero (M.D i)).symm rfl)
  have hj : Hor M N j := by
    intro i x
    exact Prod.ext (map_zero (V(F).D i)).symm (Prod.ext rfl (map_zero (S.D i)).symm)
  have hp : Hor N M π := fun _ _ => rfl
  have hconst (i : Fin F.dim) : F.partialOp i (z * vertexFactor F) = 0 := by
    have h := (twist_iff S N ι).mp hi i (1 : A(F))
    have hs : S.D i (1 : A(F)) = 0 := scalar_one F i
    rw [hs, map_zero] at h
    have e : (vertexLinear F N.M).symm (ι (vertexLinear F S.M (1 : A(F)))) =
        ((0 : Plane(F)),z • ((0 : M.M), vertexFactor F)) := hz _
    change 0 = N.D i ((vertexLinear F N.M).symm (ι (vertexLinear F S.M (1 : A(F))))) at h
    rw [e] at h
    exact (scalarConnection_D i _).symm.trans (congrArg (fun y : N.M => y.2.2) h.symm)
  let a := vertexFactor F • (vertexLinear F M.M).symm.toLinearMap
  have ha : Hor M N (j.comp a) := by
    apply (twist_iff M N _).mpr
    let t := (vertexLinear F N.M).symm.toLinearMap.comp
      ((j.comp a).comp (vertexLinear F M.M).toLinearMap)
    have ht (x : M.M) : t x = j ((z * vertexFactor F) • x) := by
      change (vertexLinear F N.M).symm (j (vertexFactor F •
        (vertexLinear F M.M).symm (vertexLinear F M.M x))) = _
      rw [LinearEquiv.symm_apply_apply, mul_smul]
      exact (hz (vertexFactor F • x,0)).trans (by
        change ((0 : Plane(F)), z • vertexFactor F • x,z • (0 : A(F))) =
          ((0 : Plane(F)),z • vertexFactor F • x,(0 : A(F)))
        rw [smul_zero])
    intro i x
    change t (M.D i x) = N.D i (t x)
    have hs := F.partial_spec i (z * vertexFactor F)
    rw [hconst, mul_zero, eq_comm, sub_eq_zero] at hs
    rw [ht, ht, ← hj, M.leibniz, hconst, zero_smul, zero_add, hs]
  intro i x
  exact (congrArg π (ha i x)).trans (hp i _)

end Normalize

section Natural
open ModuleCat
local notation "R(" F "," M ")" =>
  (CategoryTheory.Functor.obj (restrictScalars (RingEquiv.toRingHom (vertexIso F))) M : ModuleCat B(F,0))

def vertexFactorInv (F : Frame) : A(F) :=
  (vertexLinear F (scalarConnection F).M).symm (1 : A(F))

private theorem factor_inv (F : Frame) :
    vertexFactor F * vertexFactorInv F = 1 := by
  let b : A(F) ≃ₗ[A(F)] A(F) := vertexLinear F (scalarConnection F).M
  change b 1 * b.symm 1 = 1
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]

/-- A system of semilinear coordinates natural for restriction of scalars. -/
@[expose] def coord (F : Frame) (M : ModuleCat.{0} A(F)) :
    M ≃ₛₗ[F.vertexIso.symm.toRingHom] R(F,M) where
  toFun x := vertexFactor F • x
  invFun y := vertexFactorInv F •
    (show M from y)
  left_inv x := by
    change vertexFactorInv F • vertexFactor F • x = x
    rw [smul_smul, mul_comm, factor_inv, one_smul]
  right_inv y := by
    change vertexFactor F • vertexFactorInv F • (show M from y) = (show M from y)
    rw [smul_smul, factor_inv, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' a x := by
    change vertexFactor F • (a • x) = F.vertexIso (F.vertexIso.symm a) • (vertexFactor F • x)
    rw [RingEquiv.apply_symm_apply, smul_comm]

theorem coord_natural {M N : F.Connection} (g : M ⟶ N) (v : M.M) :
    (stratifyMap g).hom (coord F M.M v) = coord F N.M (g.linear v) :=
  map_smul g.linear.hom (vertexFactor F) v

private def correction (M : F.Connection) : M ⟶ M :=
  ⟨ofHom _, normalize M⟩

private theorem correction_coord (M : F.Connection) (v : M.M) :
    (stratifyMap (correction M)).hom (toVertex F M.M v) = coord F M.M v := by
  change vertexFactor F • (vertexLinear F M.M).symm (vertexLinear F M.M v) = vertexFactor F • v
  rw [LinearEquiv.symm_apply_apply]

private theorem correction_pull (M : F.Connection) (z : B(F,1) ⊗[A(F)] M.M) :
    pullMap (B := F.completedDiagonal) (0 : Fin 2) (stratifyMap (correction M)).hom
      (asPull (toVertex F M.M) 1 z) = asPull (coord F M.M) 1 z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg (pullMap (B := F.completedDiagonal) (0 : Fin 2)
      (stratifyMap (correction M)).hom) (map_add (asPull (toVertex F M.M) 1) x y)).trans
      ((map_add (pullMap (B := F.completedDiagonal) (0 : Fin 2)
        (stratifyMap (correction M)).hom).hom _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add (asPull (coord F M.M) 1) x y).symm))
  | tmul b v =>
    erw [asPull_tmul, asPull_tmul, map_smul]
    exact congrArg (b • ·) (pt_map (toVertex F M.M) (coord F M.M) (0 : Fin 2)
      (stratifyMap (correction M)).hom id (correction_coord M) v)

/-- The actual inverse Taylor edge in natural coordinates. -/
theorem coord_edge (M : F.Connection) (v : M.M) :
    (stratify M).σ.ε.hom (pt (coord F M.M) 1 v) = asPull (coord F M.M) 1 (E M v) := by
  let f := stratifyMap (correction M)
  have h := CategoryTheory.congr_fun f.comm (pt (toVertex F M.M) (1 : Fin 2) v)
  have he := pt_map (toVertex F M.M) (coord F M.M) (1 : Fin 2) f.hom id (correction_coord M) v
  have hp := congrArg (pullMap (B := F.completedDiagonal) (0 : Fin 2) f.hom)
    (inverse_on_generator M v)
  exact (congrArg (stratify M).σ.ε.hom he.symm).trans (h.trans (hp.trans (correction_pull M _)))

end Natural
end Masullo.Complete.Crystals.FrameChange
