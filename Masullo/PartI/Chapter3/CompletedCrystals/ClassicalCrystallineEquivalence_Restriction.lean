module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Descent

/-! # Restriction along a compatible quotient of cosimplicial rings

A PD stratification over the special fibre also gives a normalized edge
over the original ring diagram on a module annihilated by h. No projectivity
over the original rings is required. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame classicalBundles)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.UncompletedCrystalline
open scoped Simplicial TensorProduct NewtonTensor
local notation "Sm" => smoothRings.FullSubcategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "CrisLF(" U ")" => ObjectProperty.FullSubcategory (classicalBundles
  (integralSituation (AlgebraicGeometry.Spec (ObjectProperty.FullSubcategory.obj U))))
local notation "Hat(" U ")" => HatCrys (smoothSpec.obj (op U))

namespace ClassicalSite
open ModuleCat ListDescent
local notation "Δ" => SimplexCategory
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

-- The endpoint calculation in CompletedStratificationNerve works also for
-- cartesian systems whose modules are not projective over the ambient ring.
section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]

private theorem gen_ext₂ (p : S →+* T) (s : T →+* U)
    {L : ModuleCat.{0} S} {N : ModuleCat.{0} U}
    {g h : (extendScalars s).obj ((extendScalars p).obj L) ⟶ N}
    (w : ∀ x : L, g (gen s (gen p x)) = h (gen s (gen p x))) : g = h := by
  apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
  apply Step.gen_ext p
  exact w

private theorem adj_gen (p : S →+* T) {L : ModuleCat.{0} S} {N : ModuleCat.{0} T}
    (m : L ⟶ (restrictScalars p).obj N) (x : L) :
    ((extendRestrictScalarsAdj p).homEquiv _ _).symm m (gen p x) = m x :=
  congrArg (fun a => a x) (((extendRestrictScalarsAdj p).homEquiv L N).apply_symm_apply m)

end

section
variable {A B D : CommRingCat.{0}}

private theorem comp_gen (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem comp_gen_hom (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).hom (gen g.hom (gen f.hom x)) = gen k.hom x := by
  rw [← comp_gen f g k h M x]
  exact congrArg (fun a => a (gen k.hom x)) (pullComp f g k h M).inv_hom_id

end

section
variable {D E : Type*} [Category* D] [Category* E]
variable {A B C T L' : D} {L M N : E}
private theorem eps_cancel (p : A ≅ C) (q : B ≅ C) :
    (p ≪≫ q.symm).hom ≫ q.hom = p.hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eps_pull (F : D ⥤ E) (p : A ≅ C) (q : B ≅ C)
    (a : F.obj A ≅ L) (b : F.obj B ≅ M) (u : L ≅ N) (v : M ≅ N)
    (r : F.obj C ⟶ N) (e : A ≅ B) (he : e.hom ≫ q.hom = p.hom)
    (ha : a.hom ≫ u.hom = F.map p.hom ≫ r) (hb : b.hom ≫ v.hom = F.map q.hom ≫ r) :
    a.inv ≫ F.map e.hom ≫ b.hom ≫ v.hom = u.hom := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ha, hb, ← Category.assoc, ← F.map_comp, he]

private theorem eps_normal (a : A ≅ B) (b : B ⟶ C) (c : C ≅ A) (v : A ≅ L')
    (h : a.hom ≫ b ≫ c.hom ≫ v.hom = v.hom) :
    a.hom ≫ b ≫ c.hom = 𝟙 A := by
  rw [← cancel_mono v.hom, Category.assoc, Category.assoc, h, Category.id_comp]

private theorem eps_cocycle (u : A ≅ T) (v : B ≅ T) (w : C ≅ T) (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C)
    (ha : a ≫ v.hom = u.hom) (hb : b ≫ w.hom = v.hom) (hc : c ≫ w.hom = u.hom) :
    a ≫ b = c := by
  rw [← cancel_mono w.hom, Category.assoc, hb, ha, hc]

end

open Masullo.ADII.Site (Cartesian)
private structure SystemOn (B : Δ ⥤ CommRingCat.{0}) where
  obj : PresheafOfModulesOfCommRing.{0} (onNerve B)
  cart : Cartesian _ obj

section Nerve
variable {B : Δ ⥤ CommRingCat.{0}}
local notation "atΔ" t:arg => op (op t)
private def sysValue (B : Δ ⥤ CommRingCat.{0}) (sys : SystemOn B) (t : Δ) :
    ModuleCat.{0} (B.obj t) := sys.obj.obj (atΔ t)

variable {M : ModuleCat.{0} (B.obj ⦋0⦌)}

private def sysVertex (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    {n : ℕ} (i : Fin (n+1)) : pull B i M ≅ sysValue B sys ⦋n⦌ :=
  pullMapIso (B := B) i origin ≪≫ cartIso sys.cart (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op

private theorem cart_gen (sys : SystemOn B) {t u : Δ} (f : t ⟶ u) (x : sysValue B sys t) :
    (cartIso sys.cart f.op.op).hom (gen (B.map f).hom x) = sys.obj.map f.op.op x :=
  adj_gen _ _ _

private theorem sysVertex_gen (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    {n : ℕ} (i : Fin (n+1)) (x : M) :
    (sysVertex sys origin i).hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x) =
      sys.obj.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op (origin.hom x) :=
  (congrArg (cartIso sys.cart (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op).hom
    (Step.map_gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom origin.hom x)).trans (cart_gen sys _ _)

private theorem cart_after (sys : SystemOn B) {t u : Δ} (f : t ⟶ u) {L : ModuleCat.{0} (B.obj t)}
    (k : L ⟶ sysValue B sys t) (x : L) :
    (cartIso sys.cart f.op.op).hom ((extendScalars (B.map f).hom).map k
      (gen (B.map f).hom x)) = sys.obj.map f.op.op (k x) :=
  (congrArg (cartIso sys.cart f.op.op).hom (Step.map_gen (B.map f).hom k x)).trans
    (cart_gen sys f (k x))

private theorem sysVertex_trans (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    (pullTrans B θ i M).hom ≫ (sysVertex sys origin (θ.toOrderHom i)).hom =
      (extendScalars (B.map θ).hom).map (sysVertex sys origin i).hom ≫ (cartIso sys.cart θ.op.op).hom := by
  let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i)
  have w : B.map f ≫ B.map θ = B.map g := by rw [← B.map_comp]; rfl
  apply gen_ext₂ (B.map f).hom (B.map θ).hom
  intro x
  have left := (congrArg (sysVertex sys origin (θ.toOrderHom i)).hom
    (comp_gen_hom (B.map f) (B.map θ) (B.map g) w M x)).trans (sysVertex_gen sys origin (θ.toOrderHom i) x)
  have right := (cart_after sys θ (sysVertex sys origin i).hom (gen (B.map f).hom x)).trans
    (congrArg (sys.obj.map θ.op.op) (sysVertex_gen sys origin i x))
  exact left.trans ((sys.obj.map_comp_apply f.op.op θ.op.op (origin.hom x)).trans right.symm)

variable {ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}

private theorem sysVertex_edge (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    (he : ε.hom ≫ (sysVertex sys origin (0 : Fin 2)).hom = (sysVertex sys origin 1).hom)
    {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    (pullTrans B θ 1 M).inv ≫ (extendScalars (B.map θ).hom).map ε.hom ≫
      (pullTrans B θ 0 M).hom ≫ (sysVertex sys origin (θ.toOrderHom 0)).hom =
        (sysVertex sys origin (θ.toOrderHom 1)).hom :=
  eps_pull (extendScalars (B.map θ).hom) (sysVertex sys origin (1 : Fin 2))
    (sysVertex sys origin (0 : Fin 2)) (pullTrans B θ 1 _) (pullTrans B θ 0 _)
    (sysVertex sys origin (θ.toOrderHom 1)) (sysVertex sys origin (θ.toOrderHom 0))
    (cartIso sys.cart θ.op.op).hom ε he (sysVertex_trans sys origin θ 1) (sysVertex_trans sys origin θ 0)

private theorem sysVertex_normal (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    (he : ε.hom ≫ (sysVertex sys origin (0 : Fin 2)).hom = (sysVertex sys origin 1).hom) :
    StratNormalized B ε := by
  let θ := SimplexCategory.σ (0 : Fin 1)
  exact eps_normal (pullTrans B θ 1 M).symm ((extendScalars (B.map θ).hom).map ε.hom)
    (pullTrans B θ 0 _) (sysVertex sys origin (0 : Fin 1)) (sysVertex_edge sys origin he θ)

private theorem sysVertex_along (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    (he : ε.hom ≫ (sysVertex sys origin (0 : Fin 2)).hom = (sysVertex sys origin 1).hom)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3} (hi : i = θ.toOrderHom 1) (hj : θ.toOrderHom 0 = j) :
    (pullCongr B hi _ ≪≫ stratAlong B ε θ ≪≫ pullCongr B hj _).hom ≫ (sysVertex sys origin j).hom =
      (sysVertex sys origin i).hom := by
  subst i j
  simp only [pullCongr, eqToIso_refl, Iso.refl_trans, Iso.trans_refl, stratAlong,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact sysVertex_edge sys origin he θ

private theorem sysVertex_cocycle (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌)
    (he : ε.hom ≫ (sysVertex sys origin (0 : Fin 2)).hom = (sysVertex sys origin 1).hom) :
    StratCocycle B ε :=
  eps_cocycle (sysVertex sys origin (2 : Fin 3)) (sysVertex sys origin (1 : Fin 3)) (sysVertex sys origin (0 : Fin 3))
    (stratEps12 B ε).hom (stratEps01 B ε).hom (stratEps02 B ε).hom
    (sysVertex_along sys origin he (SimplexCategory.δ (0 : Fin 3)) rfl rfl)
    (sysVertex_along sys origin he (SimplexCategory.δ (2 : Fin 3)) rfl rfl)
    (sysVertex_along sys origin he (SimplexCategory.δ (1 : Fin 3)) rfl rfl)

private def restrictedStrat (sys : SystemOn B) (origin : M ≅ sysValue B sys ⦋0⦌) : Stratification B M :=
  let e := sysVertex sys origin (1 : Fin 2) ≪≫ (sysVertex sys origin (0 : Fin 2)).symm
  have w : e.hom ≫ (sysVertex sys origin (0 : Fin 2)).hom = (sysVertex sys origin 1).hom := eps_cancel _ _
  ⟨e, sysVertex_normal sys origin w, sysVertex_cocycle sys origin w⟩

end Nerve

section Reduction
variable {F : Frame}
local notation "D(" F ")" => PDnerve (Frame.R F) (Frame.R F)
local notation "q(" F "," a ")" => CommRingCat.Hom.hom (NatTrans.app (frameProjection F) a)

private theorem parameter {a b : Δ} (f : a ⟶ b) :
    F.completedDiagonal.map f (F.completedDiagonalParameter a) =
      F.completedDiagonalParameter b := by
  rw [completedDiagonalParameter_def, completedDiagonalParameter_def]
  refine (F.completedDiagonal_map_polynomial f _).trans ?_
  rw [polySimplexMap_coeff, AlgHom.commutes]

end Reduction

section Quotient
variable {B D : Δ ⥤ CommRingCat.{0}} (u : B ⟶ D)

private def Compatible : Prop :=
  ∀ ⦃a b : Δ⦄ (f : a ⟶ b), Function.Surjective (u.app a).hom ∧
    Function.Surjective (u.app b).hom ∧ ∀ x, (u.app b).hom x = 0 →
      ∃ r, (u.app a).hom r = 0 ∧ (B.map f).hom r ∣ x

local notation "s(" u "," a ")" => CommRingCat.Hom.hom (NatTrans.app u a)

private def restrictNerve (hu : Compatible u) (X : Strat D) : SystemOn B where
  obj := (PresheafOfModulesOfCommRing.restrictScalars
    (CategoryTheory.Functor.whiskerLeft (opOpEquivalence Δ).functor u)).obj
      ((Site.Lifting.nerveEquiv _).functor.obj X).obj
  cart := by
    intro i j r
    let t := r.unop.unop
    let Z := (Site.Lifting.nerveEquiv _).functor.obj X
    obtain ⟨hp,hq,hk⟩ := hu t
    apply (base_iff _ _).mp
    refine restrictBase s(u,i.unop.unop) s(u,j.unop.unop) (B.map t).hom
      ((D).map t).hom hp hq
      (congrArg CommRingCat.Hom.hom (u.naturality t).symm) ?_
      ((base_iff _ (Z.obj.map r)).mpr (Z.property.1 r))
    exact hk

/-- Restrict a PD stratification to the original rings. Its vertex is
annihilated by h and need not be projective over the larger ring. -/
private def torsionStrat (hu : Compatible u) (X : Strat D) :
    Stratification B ((restrictScalars s(u,⦋0⦌)).obj X.M) :=
  restrictedStrat (restrictNerve u hu X) ((restrictScalars s(u,⦋0⦌)).mapIso (nerveVertex X))

local notation "V(" u "," X ")" => (Functor.obj (restrictScalars s(u,⦋0⦌)) (Strat.M X))
local notation "pos(" i ")" => SimplexCategory.const ⦋0⦌ ⦋1⦌ i

private def onPull (hu : Compatible u) (X : Strat D) (i : Fin 2) :
    pull B i V(u,X) ≅
    (restrictScalars s(u,⦋1⦌)).obj (pull D i X.M) :=
  sysVertex (restrictNerve u hu X) ((restrictScalars s(u,⦋0⦌)).mapIso (nerveVertex X)) i ≪≫
    ((restrictScalars s(u,⦋1⦌)).mapIso (nerveAt X i)).symm

private theorem onPull_gen (hu : Compatible u) (X : Strat D) (i : Fin 2) (x : X.M) :
    (onPull u hu X i).hom (gen (B.map pos(i)).hom (M := V(u,X)) x) =
      gen ((D).map pos(i)).hom x := by
  let k := (restrictScalars s(u,⦋0⦌)).mapIso (nerveVertex X)
  refine (congrArg (nerveAt X i).inv (sysVertex_gen (restrictNerve u hu X) k i x)).trans ?_
  exact (congrArg (nerveAt X i).inv (nerveAt_gen X i x).symm).trans
    (CategoryTheory.congr_fun (nerveAt X i).hom_inv_id _)

private theorem cancelSquare {C : Type*} [Category* C] {A B D E K : C}
    (p : A ≅ K) (r : B ≅ K) (a : D ≅ K) (b : E ≅ K) (g : D ⟶ E)
    (h : g ≫ b.hom = a.hom) :
    (p.hom ≫ r.inv) ≫ r.hom ≫ b.inv = (p.hom ≫ a.inv) ≫ g := by
  rw [← cancel_mono b.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, h]

private theorem onPull_edge (hu : Compatible u) (X : Strat D) :
    (torsionStrat u hu X).ε.hom ≫ (onPull u hu X 0).hom =
      (onPull u hu X 1).hom ≫ (restrictScalars s(u,⦋1⦌)).map X.σ.ε.hom := by
  let k := (restrictScalars s(u,⦋0⦌)).mapIso (nerveVertex X)
  let p := sysVertex (restrictNerve u hu X) k (1 : Fin 2)
  let r := sysVertex (restrictNerve u hu X) k (0 : Fin 2)
  let L := restrictScalars s(u,⦋1⦌)
  let a := L.mapIso (nerveAt X 1)
  let b := L.mapIso (nerveAt X (0 : Fin 2))
  have h : L.map X.σ.ε.hom ≫ b.hom = a.hom :=
    (L.map_comp _ _).symm.trans (congrArg L.map (nerveAt_edge X))
  exact cancelSquare p r a b _ h

/-- The restricted edge has exactly the original PD coefficient. -/
private theorem torsionStrat_coefficient (hu : Compatible u) (X : Strat D)
    (c : EdgeCoefficient B) (d : EdgeCoefficient D)
    (hd : ∀ b, d.read (s(u,⦋1⦌) b) = s(u,⦋0⦌) (c.read b)) (x : X.M) :
    c.withModule V(u,X) ((torsionStrat u hu X).ε.hom
      (gen (B.map pos(1)).hom (M := V(u,X)) x)) =
      edgeOperator d X x := by
  let p := (B.map pos(0)).hom
  have h (z : pull B (0 : Fin 2) V(u,X)) :
      c.withModule V(u,X) z =
        d.withModule X.M ((onPull u hu X 0).hom z) := by
    let := p.toAlgebra
    let M := V(u,X)
    change (B.obj ⦋1⦌) ⊗[(B.obj ⦋0⦌)] M at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => erw [map_add, hx, hy, map_add, map_add]; rfl
    | tmul b v =>
      have hb : b • gen p v = (b ⊗ₜ[(B.obj ⦋0⦌)] v : (B.obj ⦋1⦌) ⊗[(B.obj ⦋0⦌)] M) := by
        rw [gen, extendRestrictScalarsAdj_unit_app_apply]
        exact (TensorProduct.smul_tmul' b (1 : (B.obj ⦋1⦌)) v).trans (by rw [smul_eq_mul, mul_one])
      erw [← hb, EdgeCoefficient.withModule_pure, map_smul, onPull_gen u hu X]
      exact (d.withModule_pure (M := X.M) (s(u,⦋1⦌) b) v |>.trans
        (congrArg (fun a => a • (v : X.M)) (hd b))).symm
  refine (h _).trans ?_
  rw [edgeOperator_apply]
  apply congrArg (d.withModule X.M)
  exact (CategoryTheory.congr_fun (onPull_edge u hu X) _).trans
    (congrArg X.σ.ε.hom (onPull_gen u hu X 1 x))

end Quotient

section Coefficient
variable {F : Frame}
local notation "D(" F ")" => PDnerve (Frame.R F) (Frame.R F)
local notation "q(" F "," a ")" => CommRingCat.Hom.hom (NatTrans.app (frameProjection F) a)
local notation "V(" F "," X ")" => (Functor.obj (restrictScalars q(F,⦋0⦌)) (Strat.M X))

private theorem projection_compatible (F : Frame) : Compatible (frameProjection F) := by
  intro a b t
  let hp := frameProjection_quot F a
  let hq := frameProjection_quot F b
  refine ⟨hp.onto, hq.onto, fun x hx => ⟨_, hp.zero, ?_⟩⟩
  rw [show (F.completedDiagonal.map t).hom (F.completedDiagonalParameter _) = _ from parameter t]
  exact (hq.ker x).mp hx

/-- View the classical stratification as one on a module supported at h = 0. -/
def supportedStrat (X : Strat D(F)) : Stratification F.completedDiagonal V(F,X) :=
  torsionStrat _ (projection_compatible F) X

/-- Restriction identifies the first Jackson coefficient with the ordinary PD one. -/
theorem supportedStrat_coefficient (X : Strat D(F)) (i : Fin F.dim) (x : X.M) :
    (jacksonCoefficient F i).withModule V(F,X) ((supportedStrat (F := F) X).ε.hom
      (gen (F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (M := V(F,X)) x)) =
      edgeOperator (pdCoefficient F i) X x :=
  torsionStrat_coefficient _ (projection_compatible F) X _ _ (pdCoefficient_apply F i) x

end Coefficient

end ClassicalSite
end Masullo.Complete.Crystals
