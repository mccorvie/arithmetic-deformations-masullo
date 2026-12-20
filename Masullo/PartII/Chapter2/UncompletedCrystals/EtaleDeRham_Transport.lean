module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Affine
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_FormMaps

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Double
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine

/-! # Transport of ordinary crystalline evaluations

Compare lists of lifts along morphisms of charts. Compatibility with
first-order evaluations on two blocks of lifts proves horizontality of
the coefficient maps, including when the underlying affine changes.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.TransportTests
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry
open FactorialTower (base)
open AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {N : Normalized G} {k : Choice} {C D : Chart f}
  {T : Cris (base C)} {U : Cris (base D)}
local notation "S₀" => A ⧸ G.I

@[expose] public def idx (s : Test N k C T) : (Chart f × ℕ+ᵒᵈ) × SimplexCategory :=
  ((C, OrderDual.toDual s.r), s.a)

@[expose] public def arrow (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) : idx s ⟶ idx t :=
  ((g, homOfLE hr), θ)

variable (F : (IsFacCrystal f N k).FullSubcategory)

@[expose] public def along (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) :
    testModule F s →ₛₗ[(Chart.levelMap N k g θ hr).hom.toRingHom] testModule F t where
  toFun := ((facRestrict f N k).obj F.obj).map (arrow s t g θ hr).op.op
  map_add' := map_add (((facRestrict f N k).obj F.obj).map (arrow s t g θ hr).op.op).hom
  map_smul' := ((facRestrict f N k).obj F.obj).map_smul (arrow s t g θ hr).op.op

variable {F}
private theorem square (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) (q : T.B →ₐ[botDPRing S₀] U.B)
    (hpd : T.B.dividedPowers.IsDPMorphism U.B.dividedPowers q.toRingHom)
    (hx : ∀ i (v : C.V), t.x (θ.toOrderHom i) ⟨g.base.left.unop v.val, g.labels _ v.property⟩ = q (s.x i v)) :
    q.toRingHom.comp s.map = t.map.comp (Chart.levelMap N k g θ hr).hom.toRingHom := by
  let := (chartScalars f C.U).toAlgebra
  let := (chartScalars f D.U).toAlgebra
  let b : C.U.left.unop →ₐ[S₀] D.U.left.unop :=
    { g.base.left.unop.hom with commutes' := RingHom.congr_fun (chartScalars_comp f g.base) }
  let σ : Substitution (coefficientPresentation f (C,s.a)) (coefficientPresentation f (D,t.a)) :=
    Substitution.rename b (Chart.substitute g θ) (fun _ => rfl)
  obtain ⟨e, he, h⟩ := s.eval
  obtain ⟨e', he', h'⟩ := t.eval
  have hm : e'.toRingHom.comp σ.pdMap = q.toRingHom.comp e.toRingHom := by
    apply FactorialTower.pdEnvelopeHom_ext (envelope C s.a) (T := U.B)
      (e'.isDPMorphism.comp _ σ.pdMap_isDPMorphism) (hpd.comp _ e.isDPMorphism)
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
    · exact (congrArg e'.toRingHom ((RingHom.congr_fun σ.pdMap_comp_algebraMap
        (MvPolynomial.C z)).trans (congrArg (envelope D t.a).algebraMap.toRingHom
        (σ.reducedHom_C z)))).trans
        (((RingHom.congr_fun he' (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)).trans
        ((congrArg q ((RingHom.congr_fun he (MvPolynomial.C z)).trans
          (MvPolynomial.eval₂Hom_C _ _ _))).trans (q.commutes z)).symm)
    · have hσ : σ.reducedHom (MvPolynomial.X i) =
          MvPolynomial.X (Chart.substitute g θ i) := by
        simp only [Substitution.reducedHom, MvPolynomial.eval₂Hom_X', σ,
          Substitution.rename, MvPolynomial.rename_X, MvPolynomial.map_X]
      exact (congrArg e'.toRingHom ((RingHom.congr_fun σ.pdMap_comp_algebraMap
        (MvPolynomial.X i)).trans (congrArg (envelope D t.a).algebraMap.toRingHom hσ))).trans
        (((RingHom.congr_fun he' (MvPolynomial.X (Chart.substitute g θ i))).trans
          (MvPolynomial.eval₂Hom_X' _ _ _)).trans ((hx i.1 i.2).trans
          (congrArg q ((RingHom.congr_fun he (MvPolynomial.X i)).trans (MvPolynomial.eval₂Hom_X' _ _ _))).symm))
  symm
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun z => ?_
  exact (h' (N.adamsMap k (Chart.substitute g θ)
    (Chart.kernel_substitute g θ) z)).trans
    ((congrArg e'.toRingHom (σ.pdMap_comp_reduction N k (red N k C s.a)
      (red N k D t.a) z)).trans ((RingHom.congr_fun hm _).trans (congrArg q (h z)).symm))

public theorem ft (C : Chart f) : Algebra.FiniteType (botDPRing S₀) (base C).R := by
  let := (chartScalars f C.U).toAlgebra
  have : Algebra.Smooth S₀ C.U.left.unop := (coefficientPresentation f (C, SimplexCategory.mk 0)).smooth
  exact inferInstanceAs (Algebra.FiniteType S₀ C.U.left.unop)

attribute [local instance] ft

public def E (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) : Crystal (base C) :=
  (crystal_exists N k C F).choose

public def realization (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) :
    Realization (lists N k C) (restrict N k C F) (E F C).obj :=
  (crystal_exists N k C F).choose_spec.some

@[expose] public def ev (F : (IsFacCrystal f N k).FullSubcategory) (s : Test N k C T) :=
  evaluate (realization F C) s

public theorem compare (F : (IsFacCrystal f N k).FullSubcategory)
    (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) (q : T.B →ₐ[botDPRing S₀] U.B)
    (hpd : T.B.dividedPowers.IsDPMorphism U.B.dividedPowers q.toRingHom)
    (hx : ∀ i (v : C.V), t.x (θ.toOrderHom i) ⟨g.base.left.unop v.val, g.labels _ v.property⟩ = q (s.x i v)) :
    ∃ r : (E F C).value T →ₛₗ[q.toRingHom] (E F D).value U, ∀ m,
      r (ev F s m) = ev F t (along F s t g θ hr m) := by
  let i := isoAt (realization F C) s
  let j := isoAt (realization F D) t
  let h := square s t g θ hr q hpd hx
  let a := pullSquare q.toRingHom h (along F s t g θ hr)
  refine ⟨j.hom.hom.comp (a.comp i.inv.hom), fun m => ?_⟩
  have hu : i.inv (ev F s m) = pullGen s.map (testModule F s) m :=
    (congrArg i.inv (isoAt_gen (realization F C) s m).symm).trans
      (i.toLinearEquiv.symm_apply_apply _)
  change j.hom (a (i.inv (ev F s m))) = _
  rw [hu]
  exact (congrArg j.hom (pullSquare_gen _ h (along F s t g θ hr) m)).trans
    (isoAt_gen (realization F D) t _)

section
variable (F)

public theorem ev_surj (s : Test N k C T) (hs : Function.Surjective s.map) :
    Function.Surjective (ev F s) := by
  let p := s.map
  let M := testModule F s
  let e := isoAt (realization F C) s
  intro y
  obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
  suffices ∃ z, pullGen p M z = x by
    obtain ⟨z,rfl⟩ := this
    exact ⟨z,(isoAt_gen (realization F C) s z).symm⟩
  refine pull_induction p M (P := fun x => ∃ z, pullGen p M z = x)
    (fun b v => ?_) (fun _ _ ha hb => ?_) x
  · obtain ⟨u,rfl⟩ := hs b
    exact ⟨u • v, map_smulₛₗ (pullGen p M) _ _⟩
  · obtain ⟨r,rfl⟩ := ha
    obtain ⟨t,rfl⟩ := hb
    exact ⟨r+t, map_add _ _ _⟩

public theorem ev_map {Z : Cris (base C)}
    (s : Test N k C T) (t : Test N k C Z) (q : T ⟶ Z)
    (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = q.hom (s.x i v)) (x) :
    (E F C).obj.map q.op.op (ev F s x) = ev F t (along F s t (𝟙 C) θ hr x) :=
  compatibleAt (realization F C) s t q θ hr hx x

public theorem along_comp {C' : Chart f} {W : Cris (base C')}
    (s : Test N k C T) (t : Test N k D U) (v : Test N k C' W)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (g' : D ⟶ C') (θ' : t.a ⟶ v.a) (hr' : v.r ≤ t.r) (x) :
    along F t v g' θ' hr' (along F s t g θ hr x) =
    along F s v (g ≫ g') (θ ≫ θ') (hr'.trans hr) x :=
  (((facRestrict f N k).obj F.obj).map_comp_apply (arrow s t g θ hr).op.op
    (arrow t v g' θ' hr').op.op x).symm

public theorem along_id (s : Test N k C T) (x) : along F s s (𝟙 C) (𝟙 s.a) le_rfl x = x :=
  ((facRestrict f N k).obj F.obj).map_id_apply (op (op (idx s))) x

private theorem along_surj (s t : Test N k C T) (h : t.r ≤ s.r) (θ : s.a ⟶ t.a)
    (hh : s.a = t.a) (ht : θ = eqToHom hh) : Function.Surjective (along F s t (𝟙 C) θ h) := by
  have hs (a : SimplexCategory) :
      Function.Surjective (Chart.levelMap N k (𝟙 C) (𝟙 a) h).hom := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    refine (Chart.levelMap_mk N k (𝟙 C) (𝟙 a) h x).trans
      (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
    exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val
  apply ADIV.CoefficientReduction.restriction_surjective
    (facRestrict_finiteCartesian f N k F.property) (arrow s t (𝟙 C) θ h).op.op
  change Function.Surjective (Chart.levelMap N k (𝟙 C) θ h).hom
  rw [ht]
  exact (show ∀ a b : SimplexCategory, ∀ w : a = b,
    Function.Surjective (Chart.levelMap N k (𝟙 C) (eqToHom w) h).hom from
      fun a b w => by subst b; exact hs a) _ _ hh

end

open Double

private def jetX (s : Test N k C T) (i : Fin ((two s.a).len+1)) (v : C.V) :
    T.firstOrder.B :=
  both s.a (fun a i => (face T a).hom (s.x i v)) i

private theorem jetX_incl (s : Test N k C T) (b : WalkingPair) (i : Fin (s.a.len+1)) (v : C.V) :
    jetX s ((incl s.a b).toOrderHom i) v = (face T b).hom (s.x i v) :=
  both_incl s.a (fun a i => (face T a).hom (s.x i v)) b i

private def jetTest (s : Test N k C T) (m : ℕ+)
    (hm : (pdSystem T.firstOrder.B.dividedPowers).level m.val = ⊥) :
    Test N k C T.firstOrder :=
  make N k C T.firstOrder (two s.a) m hm (jetX s) (by
    intro i v
    obtain ⟨b,i,rfl⟩ := cases_incl s.a i
    exact (congrArg T.firstOrder.augmentation (jetX_incl s b i v)).trans
      ((AlgHom.congr_fun (face T b).over _).trans (s.lifts i v)))

private theorem raise (T : Cris (base C)) (m : ℕ+) (h : (bound T).choose ≤ m) :
    (pdSystem T.B.dividedPowers).level m.val = ⊥ :=
  le_bot_iff.mp (((pdSystem T.B.dividedPowers).anti h).trans_eq (bound T).choose_spec)

section
private theorem commute
    (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) (q : T.B →ₐ[botDPRing S₀] U.B)
    (F : (IsFacCrystal f N k).FullSubcategory)
    (m : ℕ+) (hm : (pdSystem T.firstOrder.B.dividedPowers).level m.val = ⊥)
    (hn : (pdSystem U.firstOrder.B.dividedPowers).level m.val = ⊥)
    (hz : (pdSystem T.B.dividedPowers).level m.val = ⊥)
    (hw : (pdSystem U.B.dividedPowers).level m.val = ⊥)
    (h : s.r ≤ m) (hs : Function.Surjective s.map)
    (r : (E F C).value T →ₛₗ[q.toRingHom] (E F D).value U)
    (he : ∀ x, r (ev F s x) = ev F t (along F s t g θ hr x))
    (j : T.firstOrder.B →ₐ[botDPRing S₀] U.firstOrder.B)
    (a : (E F C).value T.firstOrder →ₛₗ[j.toRingHom] (E F D).value U.firstOrder)
    (ha : ∀ x, a (ev F (jetTest s m hm) x) =
      ev F (jetTest t m hn) (along F (jetTest s m hm) (jetTest t m hn) g (twice θ) le_rfl x)) :
    ∀ b y, a (pull (E F C) T b y) = pull (E F D) U b (r y) := by
  let S := make N k C T s.a m hz s.x s.lifts
  let L := jetTest s m hm
  let R := jetTest t m hn
  intro b y
  obtain ⟨x,rfl⟩ := ev_surj F s hs y
  obtain ⟨z,rfl⟩ := along_surj F S s h (𝟙 s.a) rfl rfl x
  have eu : ev F S z = ev F s (along F S s (𝟙 C) (𝟙 s.a) h z) :=
    ((E F C).obj.map_id_apply (op (op T)) (ev F S z)).symm.trans
      (ev_map F S s (𝟙 T) (𝟙 s.a) h (fun _ _ => rfl) z)
  have el : pull (E F C) T b (ev F S z) = ev F L (along F S L (𝟙 C) (incl s.a b) le_rfl z) :=
    ev_map F S L (face T b) (incl s.a b) le_rfl (jetX_incl s b) z
  let V := make N k D U t.a m hw t.x t.lifts
  have er (w) : pull (E F D) U b (ev F V w) =
      ev F R (along F V R (𝟙 D) (incl t.a b) le_rfl w) :=
    ev_map F V R (face U b) (incl t.a b) le_rfl (jetX_incl t b) w
  have et : ev F t (along F s t g θ hr (along F S s (𝟙 C) (𝟙 s.a) h z)) =
      ev F V (along F S V g θ le_rfl z) := by
    have hv (w) : ev F V w = ev F t (along F V t (𝟙 D) (𝟙 t.a) (hr.trans h) w) :=
      ((E F D).obj.map_id_apply (op (op U)) (ev F V w)).symm.trans
        (ev_map F V t (𝟙 U) (𝟙 t.a) (hr.trans h) (fun _ _ => rfl) w)
    rw [hv]
    apply congrArg (ev F t)
    refine (along_comp F S s t (𝟙 C) (𝟙 s.a) h g θ hr z).trans (Eq.trans ?_
      (along_comp F S V t g θ le_rfl (𝟙 D) (𝟙 t.a) (hr.trans h) z).symm)
    exact congrArg₂ (fun (u : C ⟶ D) (v : s.a ⟶ t.a) => along F S t u v (hr.trans h) z)
      ((Category.id_comp _).trans (Category.comp_id _).symm) ((Category.id_comp _).trans (Category.comp_id _).symm)
  rw [he, et, ← eu, el, ha, er]
  apply congrArg (ev F R)
  refine (along_comp F S L R (𝟙 C) (incl s.a b) le_rfl g (twice θ) le_rfl z).trans (Eq.trans ?_
    (along_comp F S V R g θ le_rfl (𝟙 D) (incl t.a b) le_rfl z).symm)
  rw [Category.id_comp, Category.comp_id]
  have hi : incl s.a b ≫ twice θ = θ ≫ incl t.a b := by
    apply SimplexCategory.Hom.ext
    ext i : 2
    exact twice_incl θ b i
  exact congrArg (fun β : s.a ⟶ two t.a => along F S R g β le_rfl z) hi

public theorem horizontalAt
    (s : Test N k C T) (t : Test N k D U)
    (g : C ⟶ D) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r) (q : T.B →ₐ[botDPRing S₀] U.B)
    (hpd : T.B.dividedPowers.IsDPMorphism U.B.dividedPowers q.toRingHom)
    (hx : ∀ i (v : C.V), t.x (θ.toOrderHom i) ⟨g.base.left.unop v.val, g.labels _ v.property⟩ = q (s.x i v))
    (F : (IsFacCrystal f N k).FullSubcategory)
    (hs : Function.Surjective s.map)
    (r : (E F C).value T →ₛₗ[q.toRingHom] (E F D).value U)
    (he : ∀ x, r (ev F s x) = ev F t (along F s t g θ hr x))
    (τ : T.Omega →ₛₗ[q.toRingHom] U.Omega) (hd : ∀ b, τ (T.d b) = U.d (q b)) :
    ∀ y, TensorProduct.map r τ ((E F C).connection T y) = (E F D).connection U (r y) := by
  obtain ⟨j,hj,_,hjf⟩ := FactorialForms.jet (X := T) (Y := U) q.toRingHom hpd τ hd
  let J : T.firstOrder.B →ₐ[botDPRing S₀] U.firstOrder.B :=
    { j with
      commutes' := fun z => by
        exact (congrArg j ((face T .left).hom.commutes z).symm).trans
          ((hjf _ _).trans ((congrArg (face U .left).hom (q.commutes z)).trans
          ((face U .left).hom.commutes _))) }
  let m := max s.r (max (max (bound T).choose (bound U).choose)
    (max (bound T.firstOrder).choose (bound U.firstOrder).choose))
  have hm := raise T.firstOrder m ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hn := raise U.firstOrder m ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hz := raise T m ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hw := raise U m ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hh (i : Fin ((two s.a).len+1)) (v : C.V) :
      jetX t ((twice θ).toOrderHom i) ⟨g.base.left.unop v.val, g.labels _ v.property⟩ =
        j (jetX s i v) := by
    obtain ⟨b,i,rfl⟩ := cases_incl s.a i
    rw [twice_incl, jetX_incl, jetX_incl, hjf, hx]
    rfl
  obtain ⟨a,ha⟩ := compare F (jetTest s m hm) (jetTest t m hn) g (twice θ) le_rfl J hj hh
  exact horizontal (E F C) T (E F D) U q.toRingHom j r.toAddMonoidHom a.toAddMonoidHom
    (fun x v => a.map_smulₛₗ x v) hjf
    (commute s t g θ hr q F m hm hn hz hw (le_max_left _ _) hs r he J a ha)
    (TensorProduct.map r τ).toAddMonoidHom
    (fun v x => (TensorProduct.map_tmul r τ v _).trans (congrArg (r v ⊗ₜ[U.B] ·) (hd x)))

end

end Masullo.PartII.Chapter2.TransportTests
