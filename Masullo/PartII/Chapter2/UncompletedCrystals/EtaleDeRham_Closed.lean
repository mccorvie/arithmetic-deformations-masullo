module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Collapse
import Mathlib.CategoryTheory.Adjunction.Additive
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Etale
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms
import Masullo.GeneralBases.Sec6_SlotInterior

/-! # Identifying the de Rham complex on the closed fibre

The evaluation of the crystal at the first level is compared to the specified
module with connection. The identification extends to exterior powers. The
differential is checked on words using the spanning differentials and the
formula defining an étale model. The resulting chart isomorphisms commute
with restriction since the level-one comparison does.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

variable (F : (IsFacCrystal f N k).FullSubcategory)

section
private theorem pullAlt {R B W M N : Type u} [CommRing R] [CommRing B] [AddCommGroup W]
    [Module R W] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    {f : R →+* B} (k : ℕ) (v : W →ₛₗ[f] M) (a : M [⋀^Fin k]→ₗ[B] N) :
    ∃ g : (⋀[R]^k W) →ₛₗ[f] N, ∀ w, g (exteriorPower.ιMulti R k w) = a (v ∘ w) := by
  let : Module R N := Module.compHom _ f
  let b : W [⋀^Fin k]→ₗ[R] N := {
    toFun := fun w ↦ a (v ∘ w)
    map_update_add' := fun w i x y ↦ by
      simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
    map_update_smul' := fun w i r x ↦ by
      simp only [Function.comp_update, map_smulₛₗ, AlternatingMap.map_update_smul]
      rfl
    map_eq_zero_of_eq' := fun w i j h e ↦ a.map_eq_zero_of_eq _ (congrArg v h) e }
  let g := exteriorPower.alternatingMapLinearEquiv b
  exact ⟨{toFun := g, map_add' := g.map_add, map_smul' := g.map_smul},
    fun w ↦ exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b w⟩

private theorem exterior {R B W M : Type u} [CommRing R] [CommRing B] [AddCommGroup W]
    [Module R W] [AddCommGroup M] [Module B M] (q : R ≃+* B) (k : ℕ) :
    letI : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
    letI : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
    ∀ v : W ≃ₛₗ[q.toRingHom] M, ∃ g : (⋀[R]^k W) ≃ₛₗ[q.toRingHom] ⋀[B]^k M,
      ∀ w, g (exteriorPower.ιMulti R k w) = exteriorPower.ιMulti B k (v ∘ w) := by
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  intro v
  obtain ⟨f,hf⟩ := pullAlt k v.toLinearMap (exteriorPower.ιMulti B k)
  obtain ⟨g,hg⟩ := pullAlt k v.symm.toLinearMap (exteriorPower.ιMulti R k)
  have hgf : (g.comp f : (⋀[R]^k W) →ₗ[R] ⋀[R]^k W) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    exact AlternatingMap.ext fun w => (congrArg g (hf w)).trans ((hg _).trans
      (congrArg (exteriorPower.ιMulti R k) (funext fun i => v.symm_apply_apply _)))
  have hfg : (f.comp g : (⋀[B]^k M) →ₗ[B] ⋀[B]^k M) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    exact AlternatingMap.ext fun w => (congrArg f (hg w)).trans ((hf _).trans
      (congrArg (exteriorPower.ιMulti B k) (funext fun i => v.apply_symm_apply _)))
  exact ⟨LinearEquiv.ofLinearMap f g hfg hgf, hf⟩

variable {R : DividedPowerRing.{u}} {S : CrisBase R} [Algebra.FiniteType R S.R]
private theorem exteriorClosed (B : Cris S) (M : Crystal S) (hB : Function.Bijective B.augmentation)
    (L : ModuleCat.{u} S.R) (a : M.value B ≃+ L)
    (ha : ∀ b m, a (b • m) = B.augmentation b • a m) (p : ℕ) :
    ∃ e : (M.value B ⊗[B.B] B.forms p) ≃+ (L ⊗[S.R] ⋀[S.R]^p (KaehlerDifferential R S.R)),
      (∀ b v, e (b • v) = B.augmentation b • e v) ∧
      ∀ m (t : Fin p → B.B), e (Slot.word M B m t) =
        a m ⊗ₜ[S.R] exteriorPower.ιMulti S.R p
          (fun i => KaehlerDifferential.D R S.R (B.augmentation (t i))) := by
  let q := RingEquiv.ofBijective B.augmentation.toRingHom hB
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  have ht : B.B.ideal = ⊥ := B.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot B.augmentation.toRingHom).mp hB.1)
  obtain ⟨l,hl⟩ := omega B (RingHom.id R) Function.surjective_id q B.augmentation.commutes ht
  obtain ⟨v,hv⟩ := exterior q p l
  obtain ⟨j,hj⟩ := Slot.formsEquivExteriorPower B p
  let u : M.value B ≃ₛₗ[q.toRingHom] L := { a with map_smul' := ha }
  let e := TensorProduct.congr u (j.trans v)
  refine ⟨e.toAddEquiv, fun b z => e.map_smulₛₗ b z, fun m t => ?_⟩
  let w := fun i => B.d (t i)
  have eq : v.toAddEquiv (j (B.wedge w)) = exteriorPower.ιMulti S.R p
      (fun i => KaehlerDifferential.D R S.R (B.augmentation (t i))) :=
    (congrArg v.toAddEquiv (hj w)).trans ((hv w).trans
      (congrArg (exteriorPower.ιMulti S.R p) (funext fun i => hl (t i))))
  exact (TensorProduct.congr_tmul u (j.trans v) m (B.wedge w)).trans
    (congrArg (a m ⊗ₜ[S.R] ·) eq)
end

private theorem aug_nat {C D : Chart f} (g : C ⟶ D) (x : (T f ((atZero f).obj C)).B) :
    (T f ((atZero f).obj D)).augmentation (ring f ((atZero f).map g) x) =
      g.base.left.unop ((T f ((atZero f).obj C)).augmentation x) := by
  let B := T f ((atZero f).obj C)
  let Z := T f ((atZero f).obj D)
  let p := Z.augmentation.toRingHom.comp (ring f ((atZero f).map g))
  let q := g.base.left.unop.hom.comp B.augmentation.toRingHom
  have ht : B.B.ideal = ⊥ := B.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot B.augmentation.toRingHom).mp (special C (.mk 0)).1)
  have dp (a : B.B →+* D.U.left.unop) : B.B.dividedPowers.IsDPMorphism
      (botDPRing D.U.left.unop).dividedPowers a :=
    (dpMorphismToBot _ _ (fun y hy => (congrArg a (Ideal.mem_bot.mp (ht ▸ hy))).trans a.map_zero)).isDPMorphism
  refine RingHom.congr_fun (ext_q C (.mk 0) (n := 0) (Z := botDPRing D.U.left.unop)
    (dp p) (dp q) ?_ ?_) x
  · intro z
    exact ((Z.augmentation.comp (alg f ((atZero f).map g))).commutes z).trans
      ((RingHom.congr_fun (chartScalars_comp f g.base) z).symm.trans
        (congrArg g.base.left.unop (B.augmentation.commutes z)).symm)
  · intro i
    exact (congrArg Z.augmentation ((on_generators f ((atZero f).map g)).2.2 i)).trans
      ((var_aug D (.mk 0) 0 _).trans (congrArg g.base.left.unop (var_aug C (.mk 0) 0 i)).symm)

variable (H : EtaleMIC f) (K : EtaleDR f H)

local notation "z(" C ")" => Functor.obj (atZero f) C
local notation "B(" C ")" => T f (z(C))
local notation "M(" C ")" => Crystal.value (E F C) (B(C))
local notation "aug(" C ")" => Cris.augmentation (B(C))
local notation "pt(" C ")" => point f N k (z(C))

private theorem coefficient (C : Chart f)
    (e : degRing (levelRings f N k) (C,toDual (1 : ℕ+)) 0 ≃+* C.U.left.unop)
    (he : ∀ x, e (poly N k C 0 1 x) = C.evaluation 0 x)
    (q : ((facConnection f N k).obj F).obj.system.value (C,toDual (1 : ℕ+)) ≃+ fiber H.M C.U)
    (hq : ∀ b x, q (b • x) = e b • q x)
    (hD : ∃ s, ReadsJets (F := F) (C := C) s (fiber H.M C.U) (H.D C.U) q) :
    letI := (chartScalars f C.U).toAlgebra
    ∃ l : M(C) ≃+ fiber H.M C.U,
      (∀ b m, l (b • m) = (show C.U.left.unop from (aug(C)) b) • l m) ∧
      (∀ m, l (ev F (pt(C)) m) = q m) ∧
      ∃ w : M(C) ⊗[(B(C)).B] (B(C)).Omega →+
          fiber H.M C.U ⊗[C.U.left.unop] KaehlerDifferential S₀ C.U.left.unop,
        (∀ m b, w (m ⊗ₜ[(B(C)).B] (B(C)).d b) =
          l m ⊗ₜ[C.U.left.unop] KaehlerDifferential.D S₀ C.U.left.unop ((aug(C)) b)) ∧
        ∀ m, w ((E F C).connection (B(C)) m) = H.D C.U (l m) := by
  let := (chartScalars f C.U).toAlgebra
  let T := B(C)
  let E := E F C
  let P := realization F C
  let L := fiber H.M C.U
  have hT : Function.Bijective T.augmentation := special C (.mk 0)
  obtain ⟨a, ha, has⟩ := vertex_equiv P T hT e he
  let l : E.value T ≃+ L := a.symm.trans q
  let g : T.B ≃+* C.U.left.unop := RingEquiv.ofBijective T.augmentation.toRingHom hT
  have hl (b : T.B) (m : E.value T) : l (b • m) = g b • l m := by
    obtain ⟨v, rfl⟩ := a.surjective m
    obtain ⟨x, hx⟩ := e.surjective (g b)
    have hb : a (x • v) = b • a v := by
      exact (has x v).trans (congrArg (· • a v)
        ((congrArg g.symm hx).trans (g.symm_apply_apply b)))
    have hv (z) : l (a z) = q z := congrArg q (a.symm_apply_apply _)
    exact (congrArg l hb.symm).trans ((hv _).trans ((hq _ _).trans
      (congrArg₂ (fun z : C.U.left.unop => fun w : L => z • w) hx (hv v).symm)))
  have hv (m) : l (evaluate P (vertex N k T hT 1) m) = q m :=
    congrArg l (ha m).symm |>.trans (congrArg q (a.symm_apply_apply _))

  obtain ⟨s, hs⟩ := hD
  refine ⟨l, hl, fun m => ?_, agreement P T hT L (H.D C.U) q s hs l hl hv⟩
  let u := vertex N k T hT 1
  let v := pt(C)
  have hx : ∀ i x, v.x i x = u.x i x :=
    fun i x => hT.1 ((v.lifts i x).trans (u.lifts i x).symm)
  have h : ev F u m = ev F v (along F u v (𝟙 C) (𝟙 _) le_rfl m) :=
    (E.obj.map_id_apply (op (op T)) (ev F u m)).symm.trans
      (ev_map F u v (𝟙 T) (𝟙 _) le_rfl hx m)
  have he' : ev F u m = ev F v m := h.trans (congrArg (ev F v) (along_id F u m))
  exact (congrArg l he'.symm).trans (hv m)

private theorem term (C : Chart f) (l : M(C) ≃+ fiber H.M C.U)
    (hl : ∀ b m, l (b • m) = (show C.U.left.unop from (aug(C)) b) • l m) (p : ℕ) :
    ∃ e : (forms f N k F (z(C))).X p ≅ (K.K.X p).obj.obj (op C.U),
      ∀ m (v : Fin p → (B(C)).B), e.hom (word f N k F (z(C)) m v) =
        (K.s C.U p).symm (monoForm f H C.U (l m) ((aug(C)) ∘ v)) := by
  let := (chartScalars f C.U).toAlgebra
  obtain ⟨a,ha,hv⟩ := exteriorClosed (B(C)) (E F C) (special C (.mk 0)) (fiber H.M C.U) l hl p
  let b : (forms f N k F (z(C))).X p ≃+ (K.K.X p).obj.obj (op C.U) :=
    a.trans (K.s C.U p).symm
  have h (x : S₀) (y : (forms f N k F (z(C))).X p) : b (x • y) = x • b y := by
    apply (K.s C.U p).injective
    have he (t) : K.s C.U p (b t) = a t := (K.s C.U p).apply_symm_apply _
    rw [K.scalar, he, he]
    exact (ha (algebraMap (botDPRing S₀) (B(C)).B x) y).trans
      (congrArg (fun z : (base (z(C)).1.1).R => z • a y) ((aug(C)).commutes x))
  let c : (forms f N k F (z(C))).X p ≃ₗ[S₀] (K.K.X p).obj.obj (op C.U) :=
    { b with map_smul' := h }
  exact ⟨c.toModuleIso, fun m v => congrArg (K.s C.U p).symm (hv m v)⟩

open ADIV.TwistedComparison

private theorem chartIso (C : Chart f)
    (e : degRing (levelRings f N k) (C,toDual (1 : ℕ+)) 0 ≃+* C.U.left.unop)
    (he : ∀ x, e (poly N k C 0 1 x) = C.evaluation 0 x)
    (q : ((facConnection f N k).obj F).obj.system.value (C,toDual (1 : ℕ+)) ≃+ fiber H.M C.U)
    (hq : ∀ b x, q (b • x) = e b • q x)
    (hD : ∃ s, ReadsJets (F := F) (C := C) s (fiber H.M C.U) (H.D C.U) q) :
    ∃ a : (bottom f N k F).obj C ≅ (direct f K).obj C,
      ∀ p m (v : Fin p → (B(C)).B), a.hom.f p (word f N k F (z(C)) (ev F (pt(C)) m) v) =
        (K.s C.U p).symm (monoForm f H C.U (q m) ((aug(C)) ∘ v)) := by
  let := (chartScalars f C.U).toAlgebra
  obtain ⟨l,hl,hm,w,hw,hd⟩ := coefficient f N k F H C e he q hq hD
  choose a ha using term f N k F H K C l hl
  refine ⟨HomologicalComplex.Hom.isoOfComponents a ?_, fun p m v =>
    (ha p _ v).trans (congrArg (fun y => (K.s C.U p).symm
      (monoForm f H C.U y ((aug(C)) ∘ v))) (hm m))⟩
  intro p j h
  change p + 1 = j at h
  subst j
  apply ext f N k F (i := z(C)) (p := p)
  intro m v
  let X := B(C)
  let M := E F C
  let t : Fin p → C.U.left.unop := (aug(C)) ∘ v
  let ω := fun i => X.d (v i)
  let u := (X.exists_wedgeLeft ω).choose
  obtain ⟨r,hr,hr'⟩ := K.differential C.U p t
  let b := (a (p+1)).hom.hom.toAddMonoidHom
  let d := u.lTensor (M.value X)
  have hbr : b.comp d.toAddMonoidHom = r.comp w := by
    apply tensor_addHom_ext_of_span X.d (d_span X)
    intro y z
    have hx : d (y ⊗ₜ[X.B] X.d z) =
        word f N k F (z(C)) y (Fin.cons z v) := by
      rw [show d = LinearMap.lTensor _ u from rfl, LinearMap.lTensor_tmul,
        (X.exists_wedgeLeft ω).choose_spec]
      exact congrArg (fun W => y ⊗ₜ[X.B] X.wedge W)
        (Fin.comp_cons X.d z v).symm
    refine Eq.trans ?_ (congrArg r (hw y z).symm)
    refine (congrArg b hx).trans ((ha (p+1) _ _).trans ?_)
    apply (K.s C.U (p+1)).injective
    exact ((K.s C.U (p+1)).apply_symm_apply _).trans
      ((congrArg (monoForm f H C.U (l y)) (Fin.comp_cons (aug(C)) z v)).trans
        (hr (l y) ((aug(C)) z)).symm)
  have hdx : (M.deRhamComplex X).d p (p+1) = X.covariantDifferential (M.connection X) p :=
    CochainComplex.of_d _ _ p
  have hx : (M.deRhamComplex X).d p (p+1) (word f N k F (z(C)) m v) = d (M.connection X m) :=
    (ConcreteCategory.congr_hom hdx _).trans
      ((X.existsUnique_covariantDifferential (M.connection X) p).exists.choose_spec m v)
  exact (congrArg ((K.K.d p (p+1)).hom.app (op C.U)) (ha p m v)).trans
    ((hr' _).trans ((congrArg r (hd m).symm).trans
      ((DFunLike.congr_fun hbr (M.connection X m)).symm.trans (congrArg b hx.symm))))

private theorem bottom_iso
    (e : ∀ C : Chart f, degRing (levelRings f N k) (C,toDual (1 : ℕ+)) 0 ≃+* C.U.left.unop)
    (he : ∀ C x, e C (poly N k C 0 1 x) = C.evaluation 0 x)
    (q : ∀ C : Chart f, ((facConnection f N k).obj F).obj.system.value (C,toDual (1 : ℕ+)) ≃+
      fiber H.M C.U)
    (hq : ∀ C b x, q C (b • x) = e C b • q C x)
    (ht : ∀ {C D : Chart f} (g : C ⟶ D) m, q D (((facConnection f N k).obj F).obj.system.trans
      (c := (C,toDual (1 : ℕ+))) (c' := (D,toDual (1 : ℕ+))) (g,𝟙 _) m) =
      H.M.map g.base.op (q C m))
    (hD : ∀ C, ∃ s, ReadsJets (F := F) (C := C) s (fiber H.M C.U) (H.D C.U) (q C)) :
    Nonempty (bottom f N k F ≅ direct f K) := by
  choose a ha using fun C => chartIso f N k F H K C (e C) (he C) (q C) (hq C) (hD C)
  refine ⟨NatIso.ofComponents a ?_⟩
  intro C D g
  apply HomologicalComplex.hom_ext
  intro p
  apply ext f N k F (i := z(C)) (p := p)
  intro m v
  obtain ⟨y,rfl⟩ := onto f N k F (z(C)) m
  let r := (atZero f).map g
  let y' := along F (pt(C)) (pt(D)) g (𝟙 _) le_rfl y
  let b := (a D).hom.f p
  have h : q D y' = H.M.map g.base.op (q C y) := ht g y
  have hw : ((aug(D)) ∘ (ring f r ∘ v)) =
      (fun i => g.base.left.unop (((aug(C)) ∘ v) i)) := funext fun i => aug_nat f g (v i)
  refine (congrArg b (map_word f N k F r p _ v)).trans ?_
  refine (congrArg (fun x => b (word f N k F (z(D)) x (ring f r ∘ v)))
    (sections_ev f N k F r y)).trans ((ha D p y' _).trans ?_)
  refine Eq.trans ?_ (congrArg ((K.K.X p).obj.map g.base.op) (ha C p y v).symm)
  apply (K.s D.U p).injective
  rw [AddEquiv.apply_symm_apply, K.res, h]
  exact congrArg (monoForm f H D.U _) hw

open ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] diagram_injectives HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Compute the crystalline reduction via the closed chart complex and identify
its chartwise coefficient, connection and restriction maps with the given ones. -/
public theorem compare_all (hc : G.IsICrystalline)
    (e : ∀ C : Chart f, degRing (levelRings f N k) (C,toDual (1 : ℕ+)) 0 ≃+* C.U.left.unop)
    (he : ∀ C x, e C (poly N k C 0 1 x) = C.evaluation 0 x)
    (q : ∀ C : Chart f, ((facConnection f N k).obj F).obj.system.value (C,toDual (1 : ℕ+)) ≃+
      fiber H.M C.U)
    (hq : ∀ C b x, q C (b • x) = e C b • q C x)
    (ht : ∀ {C D : Chart f} (g : C ⟶ D) m, q D (((facConnection f N k).obj F).obj.system.trans
      (c := (C,toDual (1 : ℕ+))) (c' := (D,toDual (1 : ℕ+))) (g,𝟙 _) m) =
      H.M.map g.base.op (q C m))
    (hD : ∀ C, ∃ s, ReadsJets (F := F) (C := C) s (fiber H.M C.U) (H.D C.U) (q C)) :
    Nonempty (EtaleDR f H) ∧ ∀ K : EtaleDR f H,
      Nonempty ((reduceToBase G.I).obj (facCohomology f N k F) ≅ etaleDRSections f K) := by
  obtain ⟨S,hS⟩ := ADIV.TwistedComparison.comparison f H
  obtain ⟨a⟩ := cohomology f N k F hc
  obtain ⟨b⟩ := bottom_iso f N k F H S e he q hq ht hD
  let c := Functor.isoWhiskerLeft (equivSmallModel.{u} (Chart f)).inverse b
  obtain ⟨d⟩ := PDProjection.derivedDiagram_quasiIso c.hom (fun i => by infer_instance)
  exact ⟨⟨S⟩, fun K => ⟨a ≪≫ d ≪≫ (hS K).some⟩⟩

end Masullo.PartII.Chapter2.PDNerve
