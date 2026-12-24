module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorDescent
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorTensor

/-! The Taylor equivalence of Complete Lemma I.3.4.2.3, pp. 94–95.
The two functors change scalars on the vertex along the mutually inverse
ring maps. In both directions the action on generators is the Taylor series,
with no factorial correction to the coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

open TensorProduct
open ModuleCat Lifting

local notation "Coord(" F "," M "," V ")" => M ≃ₛₗ[RingEquiv.toRingHom (RingEquiv.symm (vertexIso F))] V

section Maps
variable {X Y : Strat F.completedDiagonal} {M N : F.Connection}

private theorem map_tensor (e : Coord(F,M.M,X.M)) (e' : Coord(F,N.M,Y.M))
    (f : X.M ⟶ Y.M) (g : M.M ⟶ N.M) (h : ∀ v, f (e v) = e' (g v)) (z : T(F,M.M)) :
    pullMap (B := F.completedDiagonal) (0 : Fin 2) f (asPull e 1 z) =
      asPull e' 1 (g.hom.lTensor B(F,1) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b v => rw [asPull_tmul, map_smul, pt_map e e' _ f g h, LinearMap.lTensor_tmul, asPull_tmul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem diff_map (g : M.M ⟶ N.M) (i : Fin F.dim) (z : T(F,M.M)) :
    diff i (g.hom.lTensor B(F,1) z) = g.hom.lTensor B(F,1) (diff i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b v => rw [LinearMap.lTensor_tmul, diff_tmul, diff_tmul, LinearMap.lTensor_tmul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem horizontal_iff (g : M.M ⟶ N.M) :
    (∀ v, E N (g v) = g.hom.lTensor B(F,1) (E M v)) ↔
    ∀ i v, g (M.D i v) = N.D i (g v) := by
  constructor
  · intro h i v
    have he := congrArg (fun z => coeff₀ (diff i z) 0) (h v)
    rw [E_diff, E_eval, diff_map (M := M) (N := N), E_diff, coeff_map, E_eval] at he
    exact he.symm
  · intro h v
    have := N.finite
    have := N.projective
    apply coeff_ext
    intro ν
    rw [coeff_map, E_coeff, E_coeff]
    exact (ordered_map M.D N.D g h ν v).symm

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. An intertwiner is exactly a
horizontal linear map in vertex coordinates. -/
theorem comm_iff (e : Coord(F,M.M,X.M)) (e' : Coord(F,N.M,Y.M))
    (u : Realizes e X.σ.ε (taylorEdge M)) (u' : Realizes e' Y.σ.ε (taylorEdge N))
    (f : X.M ⟶ Y.M) (g : M.M ⟶ N.M) (h : ∀ v, f (e v) = e' (g v)) :
    pullMap (B := F.completedDiagonal) 1 f ≫ Y.σ.ε.hom =
      X.σ.ε.hom ≫ pullMap (B := F.completedDiagonal) 0 f ↔
    ∀ i v, g (M.D i v) = N.D i (g v) := by
  rw [← horizontal_iff (M := M) (N := N)]
  have left (v : M.M) :
      (pullMap (B := F.completedDiagonal) 1 f ≫ Y.σ.ε.hom) (pt e 1 v) =
        asPull e' 1 (E N (g v)) := by
    rw [ModuleCat.comp_apply, pt_map e e' _ f g h, u', taylorEdge_val]
  have right (v : M.M) :
      (X.σ.ε.hom ≫ pullMap (B := F.completedDiagonal) 0 f) (pt e 1 v) =
        asPull e' 1 (g.hom.lTensor B(F,1) (E M v)) := by
    rw [ModuleCat.comp_apply, u, taylorEdge_val, map_tensor (X := X) (Y := Y) (M := M) (N := N) e e' f g h]
  constructor
  · intro he v
    apply (asPull e' 1).injective
    rw [← left, he, right]
  · intro he
    apply pt_ext e
    intro v
    rw [left, right, he]

end Maps

section Objects

local notation "toA(" F "," V ")" => (CategoryTheory.Functor.obj
  (ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm (vertexIso F)))) V : ModuleCat A(F))
local notation "toV(" F "," M ")" => (CategoryTheory.Functor.obj
  (ModuleCat.restrictScalars (RingEquiv.toRingHom (vertexIso F))) M : ModuleCat B(F,0))

def fromVertex (F : Frame) (V : ModuleCat.{0} B(F,0)) : Coord(F,toA(F,V),V) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toVertex (F : Frame) (M : ModuleCat.{0} A(F)) : Coord(F,M,toV(F,M)) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    change a • v = F.vertexIso (F.vertexIso.symm a) • v
    rw [RingEquiv.apply_symm_apply]

variable (X : Strat F.completedDiagonal) (M : F.Connection)

theorem finiteA : Module.Finite A(F) (toA(F,X.M)) := by
  have := X.fin
  exact Module.Finite.of_surjective (fromVertex F X.M).symm.toLinearMap
    (fromVertex F X.M).symm.surjective

theorem projectiveA : Module.Projective A(F) (toA(F,X.M)) := by
  have := X.proj
  exact Module.Projective.of_equiv (fromVertex F X.M).symm

theorem finiteV : Module.Finite B(F,0) (toV(F,M.M)) := by
  have := M.finite
  exact Module.Finite.of_surjective (toVertex F M.M).toLinearMap (toVertex F M.M).surjective

theorem projectiveV : Module.Projective B(F,0) (toV(F,M.M)) := by
  have := M.projective
  exact Module.Projective.of_equiv (toVertex F M.M)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The connection obtained by
differentiating the given stratification in its second position. -/
@[expose] def differentiate : F.Connection :=
  let e := fromVertex F X.M
  let L := readEdge e X.σ.ε
  let h := realizes_read e X.σ.ε
  Edge.connection L (finiteA X) (projectiveA X)
    ((normal_iff e h).mp X.σ.normalized) ((triangle_iff e h).mp X.σ.cocycle)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The stratification on the
vertex module obtained by summing the Taylor series. -/
@[expose] def stratify : Strat F.completedDiagonal where
  M := toV(F,M.M)
  fin := finiteV M
  proj := projectiveV M
  σ :=
    let e := toVertex F M.M
    let h := taylorEdge_normal M
    let t := taylorEdge_triangle M
    let u := realizes_iso e (taylorEdge M) h t
    ⟨edgeIso e (taylorEdge M) h t, (normal_iff e u).mpr h, (triangle_iff e u).mpr t⟩

theorem realize_stratify :
    Realizes (toVertex F M.M) (stratify M).σ.ε (taylorEdge M) :=
  realizes_iso _ _ (taylorEdge_normal M) (taylorEdge_triangle M)

theorem realize_differentiate :
    Realizes (fromVertex F X.M) X.σ.ε (taylorEdge (differentiate X)) := by
  let e := fromVertex F X.M
  let L := readEdge e X.σ.ε
  have u := realizes_read e X.σ.ε
  intro v
  refine (u v).trans (congrArg (asPull e 1) ?_)
  exact ((taylorEdge_val (differentiate X) v).trans
    (Edge.recover L (finiteA X) (projectiveA X) ((normal_iff e u).mp X.σ.normalized)
      ((triangle_iff e u).mp X.σ.cocycle) v)).symm

end Objects

section Functors

/-- The underlying linear map of a stratification morphism in vertex coordinates. -/
@[expose] def differentiateMap {X Y : Strat F.completedDiagonal} (f : X ⟶ Y) :
    differentiate X ⟶ differentiate Y :=
  ⟨(restrictScalars F.vertexIso.symm.toRingHom).map f.hom, by
    exact (comm_iff (X := X) (Y := Y) (M := differentiate X) (N := differentiate Y)
      (fromVertex F X.M) (fromVertex F Y.M) (realize_differentiate X) (realize_differentiate Y)
      f.hom ((restrictScalars F.vertexIso.symm.toRingHom).map f.hom) (fun _ => rfl)).mp f.comm⟩

/-- The intertwiner induced by a horizontal linear map. -/
@[expose] def stratifyMap {M N : F.Connection} (g : M ⟶ N) : stratify M ⟶ stratify N :=
  ⟨(restrictScalars F.vertexIso.toRingHom).map g.linear, by
    exact (comm_iff (X := stratify M) (Y := stratify N) (M := M) (N := N)
      (toVertex F M.M) (toVertex F N.M) (realize_stratify M) (realize_stratify N)
      ((restrictScalars F.vertexIso.toRingHom).map g.linear) g.linear (fun _ => rfl)).mpr g.horizontal⟩

/-- Differentiate the edge and restrict the vertex scalars along A → D⁰. -/
@[expose] def toConnection (F : Frame) : Strat F.completedDiagonal ⥤ F.Connection where
  obj X := differentiate X
  map {X Y} f := differentiateMap (F := F) (X := X) (Y := Y) f
  map_id _ := Connection.Hom.ext rfl
  map_comp f g := Connection.Hom.ext ((restrictScalars F.vertexIso.symm.toRingHom).map_comp f.hom g.hom)

/-- Sum the Taylor series and restrict the vertex scalars along D⁰ → A. -/
@[expose] def toStrat (F : Frame) : F.Connection ⥤ Strat F.completedDiagonal where
  obj M := stratify M
  map {M N} g := stratifyMap (F := F) (M := M) (N := N) g
  map_id _ := Strat.Hom.ext rfl
  map_comp f g := Strat.Hom.ext ((restrictScalars F.vertexIso.toRingHom).map_comp f.linear g.linear)

private def unitAt (X : Strat F.completedDiagonal) : X ≅ stratify (differentiate X) :=
  let u := (restrictScalarsEquivalenceOfRingEquiv F.vertexIso.symm).unitIso.app X.M
  Strat.isoMk u ((comm_iff (X := X) (Y := stratify (differentiate X))
    (M := differentiate X) (N := differentiate X) _ _ (realize_differentiate X)
    (realize_stratify _) u.hom (𝟙 _) (fun _ => rfl)).mpr (fun _ _ => rfl))

private def counitAt (M : F.Connection) : differentiate (stratify M) ≅ M :=
  let u := (restrictScalarsEquivalenceOfRingEquiv F.vertexIso.symm).counitIso.app M.M
  let h := realize_differentiate (stratify M)
  let t := realize_stratify M
  { hom := ⟨u.hom, (comm_iff (X := stratify M) (Y := stratify M)
      (M := differentiate (stratify M)) (N := M) _ _ h t (𝟙 _) u.hom
      (fun _ => rfl)).mp (Strat.Hom.comm (𝟙 (stratify M)))⟩
    inv := ⟨u.inv, (comm_iff (X := stratify M) (Y := stratify M)
      (M := M) (N := differentiate (stratify M)) _ _ t h (𝟙 _) u.inv
      (fun _ => rfl)).mp (Strat.Hom.comm (𝟙 (stratify M)))⟩
    hom_inv_id := Connection.Hom.ext u.hom_inv_id
    inv_hom_id := Connection.Hom.ext u.inv_hom_id }

def vertexUnit (F : Frame) :
    𝟭 (Strat F.completedDiagonal) ≅ toConnection F ⋙ toStrat F :=
  NatIso.ofComponents (fun x => unitAt (F := F) x)
    (fun _ => by exact Strat.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

def vertexCounit (F : Frame) :
    toStrat F ⋙ toConnection F ≅ 𝟭 F.Connection :=
  NatIso.ofComponents (fun x => counitAt (F := F) x)
    (fun _ => by exact Connection.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. Finite projective stratifications
on the completed framed diagonal are equivalent to integrable factorially
quasi-nilpotent framed connections. The inverse acts from position one to zero. -/
@[expose] def taylorEquiv (F : Frame) : Strat F.completedDiagonal ≌ F.Connection where
  functor := toConnection F
  inverse := toStrat F
  unitIso := vertexUnit F
  counitIso := vertexCounit F
  functor_unitIso_comp _ := by
    exact Connection.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Paper: Complete (I.3.4.2.4), p. 94. The inverse equivalence has value E on
the generator at position one, under the canonical vertex identification. -/
theorem inverse_on_generator (M : F.Connection) (v : M.M) :
    ((taylorEquiv F).inverse.obj M).σ.ε.hom (pt (toVertex F M.M) 1 v) =
      asPull (toVertex F M.M) 1 (E M v) :=
  (realize_stratify M v).trans (congrArg (asPull (toVertex F M.M) 1) (taylorEdge_val M v))

end Functors

end Masullo.ADII.Site.Frame.TaylorEquivalence
