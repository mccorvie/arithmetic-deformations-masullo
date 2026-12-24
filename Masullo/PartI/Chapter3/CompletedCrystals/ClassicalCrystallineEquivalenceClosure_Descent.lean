module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence

/-! # Descent of supported stratifications

The quotient is by the same parameter at every position. The pullbacks of
a module on the quotient can therefore be computed over the original rings.
We compare the normalized edges and triangles in both directions. -/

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

local notation "D(" F ")" => PDnerve (Frame.R F) (Frame.R F) rfl
local notation "q(" F "," n ")" => CommRingCat.Hom.hom (NatTrans.app (frameProjection F) ⦋n⦌)
local notation "P(" F "," n ")" => (Functor.obj D(F) ⦋n⦌ : CommRingCat)

namespace PDDescent
open ListDescent
local notation "Δ" => SimplexCategory

-- Scalar calculation as in ClassicalCrystallineEquivalence_Restriction.
section Scalar
variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

private theorem gen_inj (p : R →+* S) (hp : Function.Surjective p) (M : ModuleCat.{0} R)
    (h : ∀ t, p t = 0 → ∀ x : M, t • x = 0) :
    Function.Injective (gen p (M := M)) := by
  let a := algebraMap R (Module.End R M)
  have ha : RingHom.ker p ≤ RingHom.ker a := fun t ht => LinearMap.ext (h t ht)
  let u := (p.liftOfSurjective hp) ⟨a,ha⟩
  let b : S →+ M →+ M := AddMonoidHom.mk' (fun s => (u s).toAddMonoidHom)
    (fun x y => by rw [map_add]; rfl)
  have hb (r : R) (x : M) : b (p r) x = r • x :=
    LinearMap.congr_fun (p.liftOfSurjective_comp_apply hp ⟨a,ha⟩ r) x
  let := p.toAlgebra
  have hd (r : R) (s : S) (x : M) : b (r • s) x = b s (r • x) := by
    obtain ⟨t,rfl⟩ := hp s
    change b (p r * p t) x = _
    rw [← map_mul, hb, hb, mul_comm, mul_smul]
  have hl (x : M) : TensorProduct.liftAddHom b hd (gen p x) = x := by
    change b 1 x = x
    rw [← map_one p, hb, one_smul]
  exact Function.LeftInverse.injective hl

private theorem restrBase (p : R →+* S) (hp : Function.Surjective p) (N : ModuleCat.{0} S) :
    Base p (M := (restrictScalars p).obj N) (N := N) (fun x => x) := by
  let M := (restrictScalars p).obj N
  let e := ((extendRestrictScalarsAdj p).homEquiv M N).symm (𝟙 M)
  have he (x : M) : e (gen p x) = x :=
    congrArg (fun a => a x) (((extendRestrictScalarsAdj p).homEquiv M N).apply_symm_apply (𝟙 M))
  have hi : IsIso e := (ConcreteCategory.isIso_iff_bijective e).mpr (by
    constructor
    · intro x y w
      obtain ⟨x,rfl⟩ := Step.gen_onto hp M x
      obtain ⟨y,rfl⟩ := Step.gen_onto hp M y
      exact congrArg (gen p) ((he x).symm.trans (w.trans (he y)))
    · exact fun y => ⟨gen p (M := M) y, he y⟩)
  exact ⟨asIso e, he⟩

private theorem restrictBase (p : R →+* S) (q : T →+* U) (f : R →+* T) (g : S →+* U)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (w : g.comp p = q.comp f) (h : ∀ t, q t = 0 → ∃ r, p r = 0 ∧ f r ∣ t)
    {M : ModuleCat.{0} S} {N : ModuleCat.{0} U} {v : M → N} (hv : Base g v) :
    Base f (M := (restrictScalars p).obj M) (N := (restrictScalars q).obj N) (fun x => v x) := by
  let V := (restrictScalars p).obj M
  let W := (extendScalars f).obj V
  obtain ⟨e, he⟩ := (restrBase p hp M).comp hv w
  let k := (extendScalarsComp f q).app V
  let d := ((extendRestrictScalarsAdj q).homEquiv W N) (k.inv ≫ e.hom)
  have hkill (t) (ht : q t = 0) (z : W) : t • z = 0 := by
    obtain ⟨r,hr,b,rfl⟩ := h t ht
    have m (x : V) : r • x = 0 := by
      change p r • (x : M) = 0
      rw [hr, zero_smul]
    rw [mul_comm, mul_smul]
    suffices f r • z = 0 by rw [this, smul_zero]
    let := f.toAlgebra
    change T ⊗[R] V at z
    change f r • (z : T ⊗[R] V) = (0 : T ⊗[R] V)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | tmul b x =>
      rw [TensorProduct.smul_tmul', ← show r • b = f r • b by rfl, TensorProduct.smul_tmul,
        m, TensorProduct.tmul_zero]
  have hd : IsIso d := (ConcreteCategory.isIso_iff_bijective d).mpr
    ((k.symm ≪≫ e).toLinearEquiv.bijective.comp ⟨gen_inj q hq W hkill, Step.gen_onto hq W⟩)
  refine ⟨asIso d, fun x => ?_⟩
  have hk : k.hom (gen (q.comp f) (M := V) x) = gen q (gen f (M := V) x) :=
    extendScalarsComp_hom_app_one_tmul f q V x
  exact (congrArg (k.inv ≫ e.hom) hk.symm).trans
    ((CategoryTheory.congr_fun (k.hom_inv_id_assoc e.hom) _).trans (he x))

end Scalar

private theorem full_restriction {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
    (hp : Function.Surjective p) : (restrictScalars.{0} p).Full where
  map_surjective {M N} f := by
    let g : M →ₗ[S] N :=
      { toFun := f
        map_add' := fun x y => map_add f.hom (show (restrictScalars p).obj M from x) y
        map_smul' := fun s x => by
          obtain ⟨a,rfl⟩ := hp s
          exact map_smul f.hom a (show (restrictScalars p).obj M from x) }
    exact ⟨ofHom g, ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

section Faces
variable {A B D : CommRingCat.{0}}
private theorem comp_gen (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem pull_gen {C : SimplexCategory ⥤ CommRingCat.{0}} {n : ℕ}
    (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) (V : ModuleCat.{0} (C.obj ⦋0⦌)) (x : V) :
    (pullTrans C θ i V).inv (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x) =
      gen (C.map θ).hom (M := pull C i V)
        (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x) := by
  have h : C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ C.map θ =
      C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i)) := by rw [← C.map_comp]; rfl
  exact comp_gen _ _ _ h V x

variable {C : SimplexCategory ⥤ CommRingCat.{0}} {n : ℕ}
    (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) (V : ModuleCat.{0} (C.obj ⦋0⦌))
private def raise : pull C i V →+ pull C (θ.toOrderHom i) V :=
  AddMonoidHom.mk' (fun z => (pullTrans C θ i V).hom (gen (C.map θ).hom z))
    (fun z w => by rw [gen_add, map_add])

private theorem raise_gen (x : V) :
    raise (C := C) θ i V (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x) =
      gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x := by
  rw [raise, AddMonoidHom.mk'_apply, ← pull_gen (C := C) θ i V x]
  exact congrArg (fun a => a (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).hom x))
    (pullTrans C θ i V).inv_hom_id

private theorem raise_smul (b : C.obj ⦋1⦌) (z : pull C i V) :
    raise (C := C) θ i V (b • z) = (C.map θ).hom b • raise (C := C) θ i V z := by
  rw [raise, AddMonoidHom.mk'_apply, gen_smul, map_smul]

private theorem along (ε : pull C (1 : Fin 2) V ≅ pull C (0 : Fin 2) V) (x : V) :
    ((pullTrans C θ 1 V).inv ≫ (extendScalars (C.map θ).hom).map ε.hom ≫
      (pullTrans C θ 0 V).hom)
      (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom 1))).hom x) =
      raise (C := C) θ 0 V (ε.hom (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom x)) := by
  exact congrArg (pullTrans C θ 0 V).hom
    ((congrArg ((extendScalars (C.map θ).hom).map ε.hom) (pull_gen (C := C) θ 1 V x)).trans
      (map_gen (C.map θ).hom ε.hom _))

end Faces

section Comparison
variable {B D : Δ ⥤ CommRingCat.{0}} (u : B ⟶ D)
local notation "s(" u "," n ")" => CommRingCat.Hom.hom (NatTrans.app u ⦋n⦌)
local notation "pos(" n "," i ")" => SimplexCategory.const ⦋0⦌ ⦋n⦌ i
local notation "res(" u "," M ")" => Functor.obj (restrictScalars s(u,0)) M

private structure Compatible : Prop where
  onto (n : ℕ) : Function.Surjective s(u,n)
  ker (n : ℕ) (i : Fin (n+1)) (t) : s(u,n) t = 0 →
    ∃ r, s(u,0) r = 0 ∧ (B.map pos(n,i)).hom r ∣ t

variable {u}
variable {n : ℕ}

private theorem base_at (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) (i : Fin (n+1)) :
    Base (B.map pos(n,i)).hom (M := res(u,M)) (N := (restrictScalars s(u,n)).obj (pull D i M))
      (fun x => gen (D.map pos(n,i)).hom (M := M) x) :=
  restrictBase _ _ _ (D.map pos(n,i)).hom (h.onto 0) (h.onto n)
    (congrArg CommRingCat.Hom.hom (u.naturality pos(n,i)).symm) (h.ker n i)
    (v := gen (D.map pos(n,i)).hom (M := M)) ⟨Iso.refl _, fun _ => rfl⟩

private def link (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) (i : Fin (n+1)) : pull B i res(u,M) ≅
    (restrictScalars s(u,n)).obj (pull D i M) :=
  (base_at h M i).choose

private theorem link_gen (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) (i : Fin (n+1)) (x : M) :
    (link h M i).hom (gen (B.map pos(n,i)).hom (M := res(u,M)) x) =
      gen (D.map pos(n,i)).hom x := (base_at h M i).choose_spec x

private def Matches (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) {i j : Fin (n+1)}
    (f : pull B i res(u,M) ⟶ pull B j res(u,M))
    (g : pull D i M ⟶ pull D j M) : Prop :=
  ∀ z, (link h M j).hom (f z) = g ((link h M i).hom z)

private theorem matches_comp (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) {i j k : Fin (n+1)}
    {f : pull B i res(u,M) ⟶ pull B j res(u,M)} {g : pull D i M ⟶ pull D j M}
    {f' : pull B j res(u,M) ⟶ pull B k res(u,M)} {g' : pull D j M ⟶ pull D k M}
    (a : Matches h M f g) (b : Matches h M f' g') : Matches h M (f ≫ f') (g ≫ g') :=
  fun z => (b _).trans (congrArg g' (a z))

private theorem matches_iff (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌)) {i j : Fin (n+1)}
    {f f' : pull B i res(u,M) ⟶ pull B j res(u,M)} {g g' : pull D i M ⟶ pull D j M}
    (a : Matches h M f g) (b : Matches h M f' g') : f = f' ↔ g = g' := by
  constructor
  · rintro rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (link h M i).toLinearEquiv.surjective x
    exact (a z).symm.trans (b z)
  · rintro rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun z =>
      (link h M j).toLinearEquiv.injective ((a z).trans (b z).symm))

private theorem gen_induct {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
    (N : ModuleCat.{0} R) (P : (extendScalars p).obj N → Prop)
    (pure : ∀ (b : S) (v : N), P (b • gen p v))
    (add : ∀ x y, P x → P y → P (x+y)) (x) : P x := by
  let := p.toAlgebra
  change S ⊗[R] N at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul b v =>
    have hb : b • gen p v = (b ⊗ₜ[R] v : S ⊗[R] N) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' b (1 : S) v).trans (by rw [smul_eq_mul, mul_one])
    exact hb ▸ pure b v

private theorem link_pure (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌))
    (i : Fin (n+1)) (b : B.obj ⦋n⦌) (v : M) :
    (link h M i).hom (b • gen (B.map pos(n,i)).hom (M := res(u,M)) v) =
      s(u,n) b • gen (D.map pos(n,i)).hom (M := M) v := by
  erw [map_smul, link_gen]
  rfl

-- Compatibility with a face is checked on scalar multiples of generators.
private theorem link_raise (h : Compatible u) (M : ModuleCat.{0} (D.obj ⦋0⦌))
    (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) (z : pull B i res(u,M)) :
    (link h M (θ.toOrderHom i)).hom (raise (C := B) θ i res(u,M) z) =
      raise (C := D) θ i M ((link h M i).hom z) := by
  induction z using gen_induct (B.map pos(1,i)).hom res(u,M) with
  | add x y hx hy => erw [map_add, map_add, hx, hy, map_add, map_add]; rfl
  | pure b v =>
    have hn : s(u,n) ((B.map θ).hom b) = (D.map θ).hom (s(u,1) b) :=
      CategoryTheory.congr_fun (u.naturality θ) b
    erw [raise_smul θ i res(u,M), raise_gen θ i res(u,M), link_pure h M, link_pure h M]
    erw [raise_smul θ i M, raise_gen θ i M, hn]
    rfl

variable {M : ModuleCat.{0} (D.obj ⦋0⦌)} {e : pull B (1 : Fin 2) res(u,M) ≅ pull B (0 : Fin 2) res(u,M)}
    {d : pull D (1 : Fin 2) M ≅ pull D (0 : Fin 2) M}

private theorem matches_along (h : Compatible u) (a : Matches h M e.hom d.hom) (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    Matches h M ((pullTrans B θ 1 _).inv ≫ (extendScalars (B.map θ).hom).map e.hom ≫
      (pullTrans B θ 0 _).hom)
    ((pullTrans D θ 1 _).inv ≫ (extendScalars (D.map θ).hom).map d.hom ≫
      (pullTrans D θ 0 _).hom) := by
  let f := (pullTrans B θ 1 _).inv ≫ (extendScalars (B.map θ).hom).map e.hom ≫
    (pullTrans B θ 0 _).hom
  let g := (pullTrans D θ 1 _).inv ≫ (extendScalars (D.map θ).hom).map d.hom ≫
    (pullTrans D θ 0 _).hom
  suffices f ≫ (link h M (θ.toOrderHom 0)).hom =
      (link h M (θ.toOrderHom 1)).hom ≫ (restrictScalars s(u,n)).map g from
    fun x => CategoryTheory.congr_fun this x
  apply ExtendScalars.hom_ext
  intro x
  exact (congrArg (link h M _).hom (along θ _ e x)).trans
    ((link_raise h M θ 0 _).trans ((congrArg (raise (C := D) θ 0 M) (a _)).trans
      ((congrArg (fun z => raise (C := D) θ 0 M (d.hom z)) (link_gen h M 1 x)).trans
      ((along θ M d x).symm.trans (congrArg g (link_gen h M _ x).symm)))))

private theorem laws (h : Compatible u) (a : Matches h M e.hom d.hom) :
    (StratNormalized B e ↔ StratNormalized D d) ∧ (StratCocycle B e ↔ StratCocycle D d) :=
  ⟨matches_iff h M (matches_along h a (SimplexCategory.σ (0 : Fin 1))) (fun _ => rfl),
    matches_iff h M (matches_comp h M (matches_along h a (SimplexCategory.δ (0 : Fin 3)))
      (matches_along h a (SimplexCategory.δ (2 : Fin 3))))
      (matches_along h a (SimplexCategory.δ (1 : Fin 3)))⟩

private theorem lower (h : Compatible u) (S : Stratification B res(u,M)) :
    ∃ T : Stratification D M, Matches h M S.ε.hom T.ε.hom := by
  let G := restrictScalars s(u,1)
  have : G.Full := full_restriction _ (h.onto 1)
  let a := link h M (1 : Fin 2)
  let b := link h M (0 : Fin 2)
  let d := G.preimageIso (a.symm ≪≫ S.ε ≪≫ b)
  have w : Matches h M S.ε.hom d.hom := by
    have hw : G.map d.hom = a.inv ≫ S.ε.hom ≫ b.hom := G.map_preimage _
    have hw' : S.ε.hom ≫ b.hom = a.hom ≫ G.map d.hom := by rw [hw, Iso.hom_inv_id_assoc]
    exact fun z => CategoryTheory.congr_fun hw' z
  have hw := laws (e := S.ε) (d := d) h w
  exact ⟨⟨d, hw.1.mp S.normalized, hw.2.mp S.cocycle⟩, w⟩

private theorem upper (h : Compatible u) (T : Stratification D M) :
    ∃ S : Stratification B res(u,M), Matches h M S.ε.hom T.ε.hom := by
  let G := restrictScalars s(u,1)
  let a := link h M (1 : Fin 2)
  let b := link h M (0 : Fin 2)
  let e := a ≪≫ G.mapIso T.ε ≪≫ b.symm
  have w : Matches h M e.hom T.ε.hom := by
    have hw : e.hom ≫ b.hom = a.hom ≫ G.map T.ε.hom := by
      change (a.hom ≫ G.map T.ε.hom ≫ b.inv) ≫ b.hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact fun z => CategoryTheory.congr_fun hw z
  have hw := laws (e := e) (d := T.ε) h w
  exact ⟨⟨e, hw.1.mpr T.normalized, hw.2.mpr T.cocycle⟩, w⟩

end Comparison

private theorem compatible (F : Frame) : Compatible (frameProjection F) where
  onto n := (frameProjection_quot F ⦋n⦌).onto
  ker n i t ht := by
    refine ⟨_, (frameProjection_quot F ⦋0⦌).zero, ?_⟩
    have he : F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
        (F.completedDiagonalParameter ⦋0⦌) = F.completedDiagonalParameter ⦋n⦌ := by
      rw [← powerAnchor_X, ← vertexIso_symm_apply, ← powerEndpoint_vertex, powerEndpoint_X]
    rw [show (F.completedDiagonal.map _).hom _ = _ from he]
    exact ((frameProjection_quot F ⦋n⦌).ker t).mp ht

local notation "N(" F "," M ")" => Functor.obj (restrictScalars q(F,0)) M
variable (F : Frame) (M : ModuleCat.{0} P(F,0))

/-- Identify the endpoint pullbacks over the two diagonals. -/
def pdPull (i : Fin 2) :
    pull F.completedDiagonal i N(F,M) ≅ (restrictScalars q(F,1)).obj (pull D(F) i M) :=
  link (compatible F) M i

theorem pdPull_gen (i : Fin 2) (x : M) :
    (pdPull F M i).hom (gen (F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
      (M := N(F,M)) x) = gen ((D(F)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x :=
  link_gen (compatible F) M i x

/-- A normalized edge on a supported module descends to the PD nerve. -/
theorem descends (S : Stratification F.completedDiagonal N(F,M)) :
    ∃ T : Stratification D(F) M, ∀ z, (pdPull F M 0).hom (S.ε.hom z) =
      T.ε.hom ((pdPull F M 1).hom z) :=
  lower (compatible F) S

/-- Conversely we may read every PD edge on the completed diagonal. -/
theorem restricts (T : Stratification D(F) M) :
    ∃ S : Stratification F.completedDiagonal N(F,M), ∀ z, (pdPull F M 0).hom (S.ε.hom z) =
      T.ε.hom ((pdPull F M 1).hom z) :=
  upper (compatible F) T

end PDDescent
end ClassicalSite
end Masullo.Complete.Crystals
