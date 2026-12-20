module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Final

/-! # Projection of the de Rham tower to the closed fibre

The general affine comparison identifies this projection as an objectwise
quasi-isomorphism. The augmentation is natural in both chart and simplex.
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

@[expose] public def limits : (Pairs) ⥤ CochainComplex (ModuleCat.{u} S₀) ℕ :=
  Functor.curry.obj (diagram f N k F) ⋙ lim

@[expose] public def atZero : Chart f ⥤ (Grid) where
  obj C := ((C,.mk 0), toDual 0)
  map g := ((g, 𝟙 _), 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Prod.ext rfl (Category.id_comp _).symm) rfl

@[expose] public def bottom : Chart f ⥤ CochainComplex (ModuleCat.{u} S₀) ℕ :=
  atZero f ⋙ diagram f N k F

@[expose] public def toZero (c : Pairs) (r : ℕᵒᵈ) :
    ((c,r) : Grid) ⟶ (atZero f).obj c.1 :=
  ((𝟙 _, SimplexCategory.const _ _ 0), homOfLE (Nat.zero_le _))

@[expose] public def augment : limits f N k F ⟶ CategoryTheory.Prod.fst (Chart f) SimplexCategory ⋙ bottom f N k F where
  app c := limit.π ((Functor.curry.obj (diagram f N k F)).obj c) (toDual 0) ≫
    (diagram f N k F).map (toZero f c (toDual 0))
  naturality c d g := by
    let L := Functor.curry.obj (diagram f N k F)
    change lim.map (L.map g) ≫ _ = _ ≫ (diagram f N k F).map ((atZero f).map g.1)
    erw [limit.map_π_assoc (L.map g), Category.assoc]
    change _ ≫ (diagram f N k F).map (Prod.mkHom g (𝟙 (toDual 0))) ≫ _ = _
    erw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (fun w => limit.π (L.obj c) (toDual 0) ≫ (diagram f N k F).map w)
    exact Prod.ext (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl) rfl

section
variable {C : Chart f} {a b : SimplexCategory} {n m : ℕ}

@[expose] public def fixedArr (θ : a ⟶ b) (h : m ≤ n) :
    (((C,a),toDual n) : Grid) ⟶ ((C,b),toDual m) :=
  ((𝟙 _,θ),homOfLE h)

public theorem fixed_ring (θ : a ⟶ b) (h : m ≤ n) :
    ring f (fixedArr f (C := C) θ h) = (sub C θ h).hom.toRingHom := by
  let g := fixedArr f (C := C) θ h
  obtain ⟨hp,hc,hx⟩ := on_generators f g
  exact ext_q C a (Z := (obj C b m).B) hp (sub C θ h).pd
    (fun z => (hc z).trans ((sub C θ h).hom.commutes z).symm)
    (fun i => (hx i).trans (sub_var C θ h i).symm)

public theorem fixed_sections (θ : a ⟶ b) (h : m ≤ n) (y) :
    sections f N k F (fixedArr f (C := C) θ h) y =
      (E F C).obj.map (sub C θ h).op.op y := by
  let i : Grid := ((C,a),toDual n)
  let j : Grid := ((C,b),toDual m)
  obtain ⟨v,rfl⟩ := onto f N k F i y
  exact (sections_ev f N k F _ _).trans
    (ev_map F (point f N k i) (point f N k j) (sub C θ h) θ (Nat.succ_le_succ h)
      (fun x w => (sub_var C θ h (x,w)).symm) v).symm

end

private theorem isoConst {B : Type*} [Category* B] (Z : B) (L : ℕᵒᵖ ⥤ B)
    [HasLimit L] (he : L = (Functor.const ℕᵒᵖ).obj Z) :
    IsIso (limit.π L (op 0)) := by
  subst L
  let t := isLimitConstCone ℕᵒᵖ Z
  let e := (limit.isLimit _).conePointUniqueUpToIso t
  have h := (limit.isLimit _).conePointUniqueUpToIso_hom_comp t (op 0)
  change e.hom ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  change e.hom = limit.π ((Functor.const ℕᵒᵖ).obj Z) (op 0) at h
  rw [← h]; infer_instance

public theorem augment_quasiIso (c : Pairs) : QuasiIso ((augment f N k F).app c) := by
  let C := c.1
  let a := c.2
  have : Algebra.Smooth (botDPRing S₀) (base C).R := by
    let := (chartScalars f C.U).toAlgebra
    exact (coefficientPresentation f (C, SimplexCategory.mk 0)).smooth
  let V (X : Cris (base C)) : CochainComplex (ModuleCat.{u} S₀) ℕ := (E F C).deRhamComplex X
  obtain ⟨M,e,he⟩ : ∃ M : Cris (base C) ⥤ CochainComplex (ModuleCat.{u} S₀) ℕ,
      ∃ e : ∀ X, M.obj X ≅ V X,
        ∀ {X Y : Cris (base C)} (p : X ⟶ Y) (k : ℕ) (m : (E F C).value X) (b : Fin k → X.B),
        ((e X).inv ≫ M.map p ≫ (e Y).hom).f k (Slot.word (E F C) X m b) =
          Slot.word (E F C) Y ((E F C).obj.map p.op.op m) (p.hom ∘ b) :=
    Crystal.exists_deRhamFunctor (E F C)
  have he' {u v : SimplexCategory} {n m : ℕ} (θ : u ⟶ v) (h : m ≤ n) :
      M.map (sub C θ h) ≫ (e _).hom =
        (e _).hom ≫ (diagram f N k F).map (fixedArr f (C := C) θ h) := by
    apply (cancel_epi (e (obj C u n)).inv).mp
    erw [Iso.inv_hom_id_assoc]
    apply HomologicalComplex.hom_ext
    intro p
    apply ext f N k F (i := ((C,u),toDual n)) (p := p)
    intro r w
    refine (he (sub C θ h) p r w).trans (Eq.trans ?_ (map_word f N k F (fixedArr f (C := C) θ h) p r w).symm)
    exact congrArg₂ (word f N k F ((C,v),toDual m)) (fixed_sections f N k F (C := C) θ h r).symm
      (funext fun i => (RingHom.congr_fun (fixed_ring f (C := C) θ h) (w i)).symm)
  let L := (Functor.curry.obj (diagram f N k F)).obj c
  let d := (orderDualEquivalence ℕ).inverse
  let j : tower C a ⋙ M ≅ d ⋙ L :=
    NatIso.ofComponents (fun i => e (obj C a i.unop)) (fun {i j} g => he' (𝟙 a) (leOfHom g.unop))
  have : HasLimitsOfShape ℕᵒᵖ (CochainComplex (ModuleCat.{u} S₀) ℕ) := inferInstance
  let q := Functor.whiskerRight (augmap C a) M
  have hq : QuasiIso (lim.map q) := local_quasiIso C a (E F C) M e he
  let z := limit.π ((Functor.const ℕᵒᵖ).obj (closed C) ⋙ M) (op 0)
  have hz : IsIso z := isoConst (M.obj (closed C)) ((Functor.const ℕᵒᵖ).obj (closed C) ⋙ M) (by exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; simp))
  have hj : IsIso (limit.pre L d) := inferInstance
  let b := (asIso (limit.pre L d)) ≪≫ (lim.mapIso j).symm
  let y : limit (tower C a ⋙ M) ⟶ M.obj (closed C) := lim.map q ≫ z
  have h : (augment f N k F).app c =
      b.hom ≫ y ≫ (e (closed C)).hom := by
    have u : lim.map q ≫ z = limit.π (tower C a ⋙ M) (op 0) ≫ M.map ((augmap C a).app (op 0)) :=
      limit.map_π q (op 0)
    unfold y
    erw [u, Category.assoc]
    have w := he' (SimplexCategory.const a (.mk 0) 0) (le_refl 0)
    change _ = b.hom ≫ limit.π (tower C a ⋙ M) (op 0) ≫ M.map (sub C (SimplexCategory.const a (.mk 0) 0) (le_refl 0)) ≫ (e _).hom
    erw [w]
    simp only [b, Iso.trans_hom, asIso_hom, Iso.symm_hom, Functor.mapIso_inv]
    erw [Category.assoc, limit.map_π_assoc, limit.pre_π_assoc]
    change _ = _ ≫ (e (obj C a 0)).inv ≫ (e (obj C a 0)).hom ≫ _
    erw [Iso.inv_hom_id_assoc]
    rfl
  have hy : QuasiIso y := by unfold y; infer_instance
  rw [h]
  exact (quasiIso_iff_comp_left b.hom (y ≫ (e (closed C)).hom)).mpr
    ((quasiIso_iff_comp_right y (e (closed C)).hom).mpr hy)

end Masullo.PartII.Chapter2.PDNerve
