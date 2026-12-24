module

public import Masullo.PartI.Chapter2.Crystals.Systems
import Masullo.PartI.Chapter2.Crystals.ConnectionComparison_Cocycle
import Masullo.PartI.Chapter2.Crystals.ConnectionComparison_Collisions
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter2.CrystallineSite.Diagram
import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra

/-! Transport and differentiation of compatible edge sections under changes of
labels (Complete Theorem I.2.2.3.3, pp. 61–62). -/

noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Opposite ModuleCat Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site Masullo.Complete.Globalisation
  Masullo.ADII.Scholze.RelativeNerve Masullo.PartII.Chapter2
open scoped Simplicial Classical

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}

private def resB (ℓ : Label R) (a : ℕ) (r : ℕ+) :
    BV (labelPresentation ℓ) a →+* (cosimp R ⟨ℓ, r⟩).obj ⦋a⦌ :=
  Ideal.Quotient.mk (((labelPresentation ℓ).blocks a).fractional.G r.val)

/-- Scalar extension and reduction of sections in any degree along a chart arrow,
using the Cartesian identification in degree zero. -/
@[expose] public def powChartTrans (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (a : ℕ) :
    powModule M c'.label a c'.r →+ powModule M c.label a c.r :=
  ((pullSwap (cosimpMap R f) (M' := M.obj (op c')) (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R c) (0 : Fin (a + 1)) (cartIso cart.1 f.op)).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R f).app ⦋a⦌).hom).unit.app
      (powModule M c'.label a c'.r)).hom.toAddMonoidHom)

/-- Transport sends each tensor generator to the image of its module section. -/
public theorem powChartTrans_unit (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (a : ℕ) (v : systemModule M c'.label c'.r) :
    powChartTrans cart f a (powUnit M c'.label a c'.r v) =
      powUnit M c.label a c.r ((M.map f.op).hom v) := by
  let α := cosimpMap R f
  let B := cosimp R c
  let P := M.obj (op c')
  let Q := M.obj (op c)
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ 0
  let adj := extendRestrictScalarsAdj (α.app ⦋0⦌).hom
  let bc := (adj.homEquiv P Q).symm (M.map f.op)
  have hbc : bc.hom (pullGen (α.app ⦋0⦌).hom P v) = (M.map f.op).hom v :=
    (extendRestrictScalarsAdj_homEquiv_apply bc v).symm.trans
      (congrArg (fun k => k.hom v) ((adj.homEquiv P Q).apply_symm_apply _))
  let b := (extendScalars (B.map θ).hom).map bc
  have he := congrArg b.hom (comparison_swap_gen α 0 P v)
  exact he.trans (congrArg (fun w : Q => powUnit M c.label a c.r w) hbc)

/-- Chart transport is semilinear for the corresponding map on chart rings. -/
private theorem powChartTrans_smul (cart : finiteCartesian (chartRings0 R) M)
    {c c' : Chart R} (f : c ⟶ c') (a : ℕ)
    (b : (cosimp R c').obj ⦋a⦌) (z : powModule M c'.label a c'.r) :
    powChartTrans cart f a (b • z) = ((cosimpMap R f).app ⦋a⦌).hom b • powChartTrans cart f a z := by
  let α := cosimpMap R f
  let u := ((extendRestrictScalarsAdj (α.app ⦋a⦌).hom).unit.app
    (powModule M c'.label a c'.r)).hom
  let e := (pullSwap α (M' := M.obj (op c')) (0 : Fin (a + 1)) ≪≫
    pullMapIso (B := cosimp R c) (0 : Fin (a + 1)) (cartIso cart.1 f.op)).hom.hom
  exact (congrArg e (u.map_smul b z)).trans (e.map_smul ((α.app ⦋a⦌).hom b) (u z))

private theorem chartPureEq {Q : Type} [AddCommMonoid Q] (ℓ : Label R) (a : ℕ) (r : ℕ+)
    (F G : powModule M ℓ a r →+ Q)
    (hp : ∀ b v, F (pureB M ℓ a r b v) = G (pureB M ℓ a r b v))
    (z : powModule M ℓ a r) : F z = G z :=
  comparison_pure_induction ℓ a r (fun z => F z = G z) hp
    (fun _ _ hx hy => (F.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (G.map_add _ _).symm)) z

private theorem additive_comp_value {X Y Z : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    (f : Y →+ Z) (g : X →+ Y) {x x' : X} {y : Y} {z : Z}
    (hx : x = x') (hy : g x' = y) (hz : f y = z) : (f.comp g) x = z :=
  (congrArg (f.comp g) hx).trans ((congrArg f hy).trans hz)

private theorem powChartTrans_comp_fixed (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ ℓ₂ : Label R} {r₀ r₁ r₂ : ℕ+}
    (f : (⟨ℓ₀, r₀⟩ : Chart R) ⟶ ⟨ℓ₁, r₁⟩) (g : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₂, r₂⟩)
    (a : ℕ) (z : powModule M ℓ₂ a r₂) :
    powChartTrans cart f a (powChartTrans cart g a z) = powChartTrans cart (f ≫ g) a z := by
  let F₀ : powModule M ℓ₁ a r₁ →+ powModule M ℓ₀ a r₀ := powChartTrans cart f a
  let G₀ : powModule M ℓ₂ a r₂ →+ powModule M ℓ₁ a r₁ := powChartTrans cart g a
  let F := F₀.comp G₀
  let G := powChartTrans cart (f ≫ g) a
  change F z = G z
  refine chartPureEq ℓ₂ a r₂ F G ?_ z
  intro b v
  let t := resB ℓ₂ a r₂ b
  let α := (cosimpMap R f).app ⦋a⦌
  let β := (cosimpMap R g).app ⦋a⦌
  let γ := (cosimpMap R (f ≫ g)).app ⦋a⦌
  have hring : β ≫ α = γ := by
    have he := Index.ringMap_comp (Index.chartMap R f ⦋a⦌) (Index.chartMap R g ⦋a⦌)
    have hidx : Index.chartMap R f ⦋a⦌ ≫ Index.chartMap R g ⦋a⦌ =
        Index.chartMap R (f ≫ g) ⦋a⦌ := Index.Hom.ext rfl (Category.id_comp _)
    exact he.symm.trans (congrArg Index.ringMap hidx)
  have hv := PresheafOfModules.map_comp_apply M g.op f.op v
  have h₁ : F (pureB M ℓ₂ a r₂ b v) =
      α.hom (β.hom t) • powUnit M ℓ₀ a r₀ ((M.map f.op).hom ((M.map g.op).hom v)) := by
    let w : systemModule M ℓ₁ r₁ := (M.map g.op).hom v
    have h₁ : G₀ (t • powUnit M ℓ₂ a r₂ v) = β.hom t • powUnit M ℓ₁ a r₁ w :=
      (powChartTrans_smul cart g a t (powUnit M ℓ₂ a r₂ v)).trans
      (congrArg (β.hom t • ·) (powChartTrans_unit cart g a v))
    have h₂ : F₀ (β.hom t • powUnit M ℓ₁ a r₁ w) =
        α.hom (β.hom t) • powUnit M ℓ₀ a r₀ ((M.map f.op).hom w) :=
      (powChartTrans_smul cart f a (β.hom t) (powUnit M ℓ₁ a r₁ w)).trans
      (congrArg (α.hom (β.hom t) • ·) (powChartTrans_unit cart f a w))
    have hp : pureB M ℓ₂ a r₂ b v = t • powUnit M ℓ₂ a r₂ v := pureB_def (M := M) ℓ₂ a r₂ b v
    exact additive_comp_value F₀ G₀ hp h₁ h₂
  have h₂ : G (pureB M ℓ₂ a r₂ b v) =
      γ.hom t • powUnit M ℓ₀ a r₀ ((M.map (f ≫ g).op).hom v) := by
    exact (powChartTrans_smul cart (f ≫ g) a t (powUnit M ℓ₂ a r₂ v)).trans
      (congrArg (γ.hom t • ·) (powChartTrans_unit cart (f ≫ g) a v))
  have hs : α.hom (β.hom t) = γ.hom t :=
    congrArg (fun k : (cosimp R (⟨ℓ₂, r₂⟩ : Chart R)).obj ⦋a⦌ ⟶ (cosimp R (⟨ℓ₀, r₀⟩ : Chart R)).obj ⦋a⦌ => k.hom t) hring
  exact h₁.trans ((congrArg₂ (fun (b : (cosimp R (⟨ℓ₀, r₀⟩ : Chart R)).obj ⦋a⦌) (z : powModule M ℓ₀ a r₀) => b • z)
    hs (congrArg (powUnit M ℓ₀ a r₀) hv.symm)).trans h₂.symm)

/-- Transport along successive chart arrows agrees with transport along their composite. -/
public theorem powChartTrans_comp (cart : finiteCartesian (chartRings0 R) M)
    {c c' c'' : Chart R} (f : c ⟶ c') (g : c' ⟶ c'') (a : ℕ)
    (z : powModule M c''.label a c''.r) :
    powChartTrans cart f a (powChartTrans cart g a z) = powChartTrans cart (f ≫ g) a z := by
  obtain ⟨ℓ₀, r₀⟩ := c
  obtain ⟨ℓ₁, r₁⟩ := c'
  obtain ⟨ℓ₂, r₂⟩ := c''
  exact powChartTrans_comp_fixed cart f g a z



/-- Transport along a precision arrow agrees with the precision transition of the tower. -/
public theorem powChartTrans_precision (cart : finiteCartesian (chartRings0 R) M)
    (ℓ : Label R) (a : ℕ) {r s : ℕ+} (h : r ≤ s) (z : powModule M ℓ a s) :
    powChartTrans cart (precisionHom ℓ h) a z =
      powTrans ℓ (TowerAt.of_finiteCartesian cart ℓ) a h z := by
  -- Both definitions use the inverse of the same Cartesian base change map.
  rfl

private theorem powChartTrans_comp_eq (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ ℓ₂ : Label R} {r₀ r₁ r₂ : ℕ+}
    (f : (⟨ℓ₀, r₀⟩ : Chart R) ⟶ ⟨ℓ₁, r₁⟩) (g : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₂, r₂⟩)
    (k : (⟨ℓ₀, r₀⟩ : Chart R) ⟶ ⟨ℓ₂, r₂⟩) (hk : f ≫ g = k)
    (a : ℕ) (z : powModule M ℓ₂ a r₂) :
    powChartTrans cart f a (powChartTrans cart g a z) = powChartTrans cart k a z := by
  subst k
  exact powChartTrans_comp_fixed cart f g a z

private theorem powChartTrans_label_comp (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} {r₀ r₁ : ℕ+}
    (f : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩) (a : ℕ) (z : powModule M ℓ₀ a r₀) :
    powChartTrans cart (labelChartHom f.hom r₁) a (powChartTrans cart (precisionHom ℓ₀ f.precision) a z) =
      powChartTrans cart f a z := by
  let g : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₁⟩ := labelChartHom f.hom r₁
  let p : (⟨ℓ₀, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩ := precisionHom ℓ₀ f.precision
  have h : g ≫ p = f := Chart.Hom.ext (Category.id_comp _)
  have hcomp := powChartTrans_comp_eq cart (ℓ₀ := ℓ₁) (ℓ₁ := ℓ₀) (ℓ₂ := ℓ₀)
    (r₀ := r₁) (r₁ := r₁) (r₂ := r₀) g p f h a z
  simpa only [g, p] using hcomp

/-- On a compatible family, a chart arrow acts by the label map at the target
precision. The precision component of the arrow is absorbed by compatibility. -/
public theorem powChartTrans_factor (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} {r₀ r₁ : ℕ+}
    (f : (⟨ℓ₁, r₁⟩ : Chart R) ⟶ ⟨ℓ₀, r₀⟩) (a : ℕ)
    (y : ∀ r, powModule M ℓ₀ a r)
    (hy : powCompat ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) a y) :
    powChartTrans cart f a (y r₀) = powChartTrans cart (labelChartHom f.hom r₁) a (y r₁) := by
  let F : powModule M ℓ₀ a r₁ →+ powModule M ℓ₁ a r₁ := powChartTrans cart (labelChartHom f.hom r₁) a
  let G : powModule M ℓ₀ a r₀ →+ powModule M ℓ₀ a r₁ := powChartTrans cart (precisionHom ℓ₀ f.precision) a
  let H : powModule M ℓ₀ a r₀ →+ powModule M ℓ₁ a r₁ := powChartTrans cart f a
  have h₁ : F (G (y r₀)) = H (y r₀) := powChartTrans_label_comp cart f a (y r₀)
  have hp : G (y r₀) = y r₁ :=
    (powChartTrans_precision cart ℓ₀ a f.precision (y r₀)).trans (hy f.precision).symm
  have h₂ : F (G (y r₀)) = F (y r₁) := congrArg F hp
  exact h₁.symm.trans h₂

private theorem label_precision_comm {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁)
    {r s : ℕ+} (h : r ≤ s) :
    labelChartHom g r ≫ precisionHom ℓ₀ h = precisionHom ℓ₁ h ≫ labelChartHom g s :=
  Chart.Hom.ext (Arrow.ext ((Category.id_comp _).trans (Category.comp_id _).symm))

private theorem powChartTrans_label_precision (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) {r s : ℕ+} (hrs : r ≤ s)
    (z : powModule M ℓ₀ a s) :
    powChartTrans cart (labelChartHom g r) a (powChartTrans cart (precisionHom ℓ₀ hrs) a z) =
      powChartTrans cart (precisionHom ℓ₁ hrs) a (powChartTrans cart (labelChartHom g s) a z) := by
  let f : (⟨ℓ₁, r⟩ : Chart R) ⟶ ⟨ℓ₀, s⟩ := labelChartHom g r ≫ precisionHom ℓ₀ hrs
  let f' : (⟨ℓ₁, r⟩ : Chart R) ⟶ ⟨ℓ₀, s⟩ := precisionHom ℓ₁ hrs ≫ labelChartHom g s
  have h₁ : powChartTrans cart (labelChartHom g r) a (powChartTrans cart (precisionHom ℓ₀ hrs) a z) =
      powChartTrans cart f a z :=
    powChartTrans_comp cart (labelChartHom g r) (precisionHom ℓ₀ hrs) a z
  have h₂ : powChartTrans cart (precisionHom ℓ₁ hrs) a (powChartTrans cart (labelChartHom g s) a z) =
      powChartTrans cart f' a z :=
    powChartTrans_comp cart (precisionHom ℓ₁ hrs) (labelChartHom g s) a z
  have h₃ : powChartTrans cart f a z = powChartTrans cart f' a z :=
    congrArg (fun f : (⟨ℓ₁, r⟩ : Chart R) ⟶ ⟨ℓ₀, s⟩ => powChartTrans cart f a z) (label_precision_comm g hrs)
  exact h₁.trans (h₃.trans h₂.symm)

/-- Substitution maps a compatible family of edge sections to another such family. -/
public theorem powChartTrans_compat (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (a : ℕ)
    (y : ∀ r, powModule M ℓ₀ a r) (hy : powCompat ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) a y) :
    powCompat ℓ₁ (TowerAt.of_finiteCartesian cart ℓ₁) a (fun r => powChartTrans cart (labelChartHom g r) a (y r)) := by
  intro r s hrs
  let f := powChartTrans cart (labelChartHom g r) a
  let z := y s
  have h₁ : f (y r) = f (powChartTrans cart (precisionHom ℓ₀ hrs) a z) :=
    (congrArg f (hy hrs)).trans (congrArg f (powChartTrans_precision cart ℓ₀ a hrs z).symm)
  have h₂ := powChartTrans_label_precision cart g a hrs z
  have h₃ := powChartTrans_precision cart ℓ₁ a hrs (powChartTrans cart (labelChartHom g s) a z)
  exact h₁.trans (h₂.trans h₃)

/-- Restriction to equal positions commutes with substitution of labels. -/
public theorem powChartTrans_eval (cart : finiteCartesian (chartRings0 R) M)
    {ℓ₀ ℓ₁ : Label R} (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (K : LastOps M ℓ₁ 0 0)
    (r : ℕ+) (z : powModule M ℓ₀ 1 r) :
    K.ev r (powChartTrans cart (labelChartHom g r) 1 z) =
      powChartTrans cart (labelChartHom g r) 0 (L.ev r z) := by
  let f := labelChartHom g r
  let F := (K.ev r).comp (powChartTrans cart f 1)
  let G := (powChartTrans cart f 0).comp (L.ev r)
  change F z = G z
  refine chartPureEq ℓ₀ 1 r F G ?_ z
  intro b v
  let B := cosimp R (⟨ℓ₁, r⟩ : Chart R)
  let B' := cosimp R (⟨ℓ₀, r⟩ : Chart R)
  let α := cosimpMap R f
  let τ := SimplexCategory.σ (0 : Fin 1)
  let a := resB ℓ₀ 1 r b
  let w := (M.map f.op).hom v
  obtain ⟨b', hb'⟩ := Index.res_surjective (⟨⟨ℓ₁, r⟩, ⦋1⦌⟩ : Index R) ((α.app ⦋1⦌).hom a)
  have h₁ : F (pureB M ℓ₀ 1 r b v) = (B.map τ).hom ((α.app ⦋1⦌).hom a) • powUnit M ℓ₁ 0 r w := by
    have he : powChartTrans cart f 1 (pureB M ℓ₀ 1 r b v) = pureB M ℓ₁ 1 r b' w :=
      (powChartTrans_smul cart f 1 a _).trans (congrArg₂ (· • ·) hb'.symm (powChartTrans_unit cart f 1 v))
    exact (congrArg (K.ev r) he).trans ((comparison_edge_eval_pure ℓ₁ K r b' w).trans
      (congrArg (fun t => (B.map τ).hom t • powUnit M ℓ₁ 0 r w) hb'))
  have h₂ : G (pureB M ℓ₀ 1 r b v) = (α.app ⦋0⦌).hom ((B'.map τ).hom a) • powUnit M ℓ₁ 0 r w :=
    (congrArg (powChartTrans cart f 0) (comparison_edge_eval_pure ℓ₀ L r b v)).trans
      ((powChartTrans_smul cart f 0 _ _).trans
        (congrArg ((α.app ⦋0⦌).hom ((B'.map τ).hom a) • ·) (powChartTrans_unit cart f 0 v)))
  exact h₁.trans ((congrArg (fun k : B'.obj ⦋1⦌ ⟶ B.obj ⦋0⦌ => k.hom a • powUnit M ℓ₁ 0 r w)
    (α.naturality τ).symm).trans h₂.symm)

end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (ℓ : Label R)

/-- A last-position derivative considered as an additive operator on all precision-indexed
families (and in particular on the compatible families). -/
@[expose] public def familyDiff (L : LastOps M ℓ 0 0) (i : Fin ℓ.generators.val.card) :
    AddMonoid.End (∀ r, powModule M ℓ 1 r) where
  toFun y r := L.diff i r (y (r + 1))
  map_zero' := funext fun r => (L.diff i r).map_zero
  map_add' _ _ := funext fun r => (L.diff i r).map_add _ _

private def precisionAdd (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s) :
    powModule M ℓ 1 s →+ powModule M ℓ 1 r :=
  ((pullSwap (cosimpMap R (precisionHom ℓ h)) (M' := M.obj (op ⟨ℓ, s⟩))
    (0 : Fin 2) ≪≫ pullMapIso (B := cosimp R ⟨ℓ, r⟩) (0 : Fin 2)
      (@asIso _ _ _ _ _ (hM.bc h))).hom.hom.toAddMonoidHom).comp
    (((extendRestrictScalarsAdj ((cosimpMap R (precisionHom ℓ h)).app ⦋1⦌).hom).unit.app
      (powModule M ℓ 1 s)).hom.toAddMonoidHom)

private theorem precisionAdd_apply (hM : TowerAt M ℓ) {r s : ℕ+} (h : r ≤ s)
    (z : powModule M ℓ 1 s) : precisionAdd ℓ hM h z = powTrans ℓ hM 1 h z := rfl

private theorem systemTrans_comp {r s t : ℕ+} (h : r ≤ s) (k : s ≤ t) (v : systemModule M ℓ t) :
    systemTrans M ℓ h (systemTrans M ℓ k v) = systemTrans M ℓ (h.trans k) v := by
  have he : (precisionHom ℓ k).op ≫ (precisionHom ℓ h).op = (precisionHom ℓ (h.trans k)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Chart.Hom.ext (Category.id_comp (𝟙 ℓ)))
  exact (PresheafOfModules.map_comp_apply M (precisionHom ℓ k).op
    (precisionHom ℓ h).op v).symm.trans (M.congr_map_apply he v)

private def fracOp (i : Fin ℓ.generators.val.card) : AddMonoid.End (BV (labelPresentation ℓ) 1) :=
  (fractionPartial ((labelPresentation ℓ).blocks 1) (finProdFinEquiv (Fin.last 1, i))).toAddMonoidHom

private def mixedAt (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0) :
    (l : List (Fin ℓ.generators.val.card)) → (r s : ℕ+) → r.val + l.length ≤ s.val →
      powModule M ℓ 1 s →+ powModule M ℓ 1 r
  | [], r, s, h => precisionAdd ℓ hM (show r ≤ s from (PNat.coe_le_coe _ _).mp (by simpa only [List.length_nil, add_zero] using h))
  | i :: l, r, s, h => (L.diff i r).comp (mixedAt hM L l (r + 1) s (by
      change r.val + 1 + l.length ≤ s.val
      simp only [List.length_cons] at h
      omega))

private theorem mixedAt_compat (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (y : ∀ r, powModule M ℓ 1 r) (hy : powCompat ℓ hM 1 y)
    (l : List (Fin ℓ.generators.val.card)) (r s : ℕ+) (h : r.val + l.length ≤ s.val) :
    mixedAt ℓ hM L l r s h (y s) = (l.map (familyDiff ℓ L)).prod y r := by
  induction l generalizing r with
  | nil => exact (hy (show r ≤ s from (PNat.coe_le_coe _ _).mp (by simpa only [List.length_nil, add_zero] using h))).symm
  | cons i l ih =>
    rw [mixedAt, List.map_cons, List.prod_cons]
    exact congrArg (L.diff i r) (ih (r + 1) (by
      change r.val + 1 + l.length ≤ s.val
      simp only [List.length_cons] at h
      omega))

private theorem mixedAt_pure (hM : TowerAt M ℓ) (L : LastOps M ℓ 0 0)
    (l : List (Fin ℓ.generators.val.card)) (r s : ℕ+) (h : r.val + l.length ≤ s.val)
    (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ s) :
    mixedAt ℓ hM L l r s h (pureB M ℓ 1 s b v) =
      pureB M ℓ 1 r ((l.map (fracOp ℓ)).prod b) (systemTrans M ℓ (show r ≤ s from (PNat.coe_le_coe _ _).mp (by omega)) v) := by
  induction l generalizing r with
  | nil => exact comparison_powTrans_pure ℓ hM 1 _ b v
  | cons i l ih =>
    let hr : r ≤ r + 1 := Nat.le_succ _
    have hs : (r + 1).val + l.length ≤ s.val := by
      change r.val + 1 + l.length ≤ s.val
      simp only [List.length_cons] at h
      omega
    let hsr : r + 1 ≤ s := (PNat.coe_le_coe _ _).mp (by
      change r.val + 1 ≤ s.val
      simp only [List.length_cons] at h
      omega)
    have he := (congrArg (L.diff i r) (ih (r + 1) hs)).trans
      (L.diff_spec i r ((l.map (fracOp ℓ)).prod b) (systemTrans M ℓ hsr v))
    exact he.trans (congrArg (pureB M ℓ 1 r ((List.map (fracOp ℓ) (i :: l)).prod b))
      (systemTrans_comp ℓ hr hsr v))

end

section
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
variable {M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ₀ ℓ₁ : Label R}

private theorem presentationMap_ext {n m : ℕ} {A B : Type} [CommRing A] [Algebra S A]
    [CommRing B] [Algebra S B] {U : ToricPresentation n A} {V : ToricPresentation m B}
    {g g' : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private def chartLabels (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) :
    Fin ((a + 1) * ℓ₀.generators.val.card) → Fin ((a + 1) * ℓ₁.generators.val.card) :=
  fun t => finProdFinEquiv ((finProdFinEquiv.symm t).1, labelFun g (finProdFinEquiv.symm t).2)

private theorem chartLabels_eq (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) (r : ℕ+) :
    Index.Hom.labels (Index.chartMap R (labelChartHom g r) ⦋a⦌) = chartLabels g a := rfl

private theorem labelFrac_exists (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) :
    ∃ f : PresentationMap ((labelPresentation ℓ₀).blocks a).toAmbient ((labelPresentation ℓ₀).blocks a).J
      ((labelPresentation ℓ₁).blocks a).toAmbient ((labelPresentation ℓ₁).blocks a).J,
      f.toRingHom = (MvPolynomial.rename (chartLabels g a) (R := S)).toRingHom := by
  obtain ⟨f, hf, _⟩ := Index.ringMap_spec (Index.chartMap R (labelChartHom g 1) ⦋a⦌)
  exact ⟨f, hf.trans (congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) (chartLabels_eq g a 1))⟩

private def labelFrac (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) : BV (labelPresentation ℓ₀) a →+* BV (labelPresentation ℓ₁) a :=
  ToricPresentation.fractionalMap (labelFrac_exists g a).choose

private theorem label_res (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) (r : ℕ+) (b : BV (labelPresentation ℓ₀) a) :
    ((cosimpMap R (labelChartHom g r)).app ⦋a⦌).hom (resB ℓ₀ a r b) =
      resB ℓ₁ a r (labelFrac g a b) := by
  obtain ⟨f, hf, he⟩ := Index.ringMap_spec (Index.chartMap R (labelChartHom g r) ⦋a⦌)
  have hf' : f = (labelFrac_exists g a).choose := presentationMap_ext
    (hf.trans ((congrArg (fun u => (MvPolynomial.rename u (R := S)).toRingHom) (chartLabels_eq g a r)).trans
      (labelFrac_exists g a).choose_spec.symm))
  subst f
  exact he b

private theorem powChartTrans_pure (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (a : ℕ) (r : ℕ+) (b : BV (labelPresentation ℓ₀) a) (v : systemModule M ℓ₀ r) :
    powChartTrans cart (labelChartHom g r) a (pureB M ℓ₀ a r b v) =
      pureB M ℓ₁ a r (labelFrac g a b) ((M.map (labelChartHom g r).op).hom v) :=
  (powChartTrans_smul cart (labelChartHom g r) a (resB ℓ₀ a r b) _).trans
    (congrArg₂ (· • ·) (label_res g a r b) (powChartTrans_unit cart (labelChartHom g r) a v))

private theorem systemTrans_label (g : ℓ₀ ⟶ ℓ₁) {r s : ℕ+} (hrs : r ≤ s) (v : systemModule M ℓ₀ s) :
    systemTrans M ℓ₁ hrs ((M.map (labelChartHom g s).op).hom v) =
      (M.map (labelChartHom g r).op).hom (systemTrans M ℓ₀ hrs v) := by
  have h₁ := PresheafOfModules.map_comp_apply M (precisionHom ℓ₀ hrs).op (labelChartHom g r).op v
  have h₂ := PresheafOfModules.map_comp_apply M (labelChartHom g s).op (precisionHom ℓ₁ hrs).op v
  have he : (precisionHom ℓ₀ hrs).op ≫ (labelChartHom g r).op =
      (labelChartHom g s).op ≫ (precisionHom ℓ₁ hrs).op := by
    rw [← op_comp, ← op_comp, label_precision_comm g hrs]
  exact h₂.symm.trans ((M.congr_map_apply he v).symm.trans h₁)

private def lastFactor (ℓ : Label R) (i : Fin ℓ.generators.val.card) : BV (labelPresentation ℓ) 1 :=
  algebraMap P[(1 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 1)
    (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)))

private theorem labelFrac_partial (g : ℓ₀ ⟶ ℓ₁) (i : Fin ℓ₁.generators.val.card) (b : BV (labelPresentation ℓ₀) 1) :
    fractionPartial ((labelPresentation ℓ₁).blocks 1) (finProdFinEquiv (Fin.last 1, i)) (labelFrac g 1 b) =
      ∑ t ∈ (Finset.univ : Finset (Finset (Fin ℓ₀.generators.val.card))).filter
        (fun t => t.Nonempty ∧ ∀ j ∈ t, labelFun g j = i),
        lastFactor ℓ₁ i ^ (t.card - 1) * labelFrac g 1 ((t.toList.map (fracOp ℓ₀)).prod b) := by
  let s := Finset.univ.filter (fun j => labelFun g j = i)
  let p : Fin ℓ₀.generators.val.card → Fin ((1 + 1) * ℓ₀.generators.val.card) :=
    fun j => finProdFinEquiv (Fin.last 1, j)
  have hp : Function.Injective p := fun j k he => (Prod.mk.inj (finProdFinEquiv.injective he)).2
  have hf (k : Fin ((1 + 1) * ℓ₀.generators.val.card)) :
      chartLabels g 1 k = finProdFinEquiv (Fin.last 1, i) ↔ ∃ j ∈ s, p j = k := by
    obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [chartLabels, Equiv.symm_apply_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, p, s,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ht, hj⟩
      exact ⟨j, hj, ht.symm, rfl⟩
    · rintro ⟨k, hk, ht, rfl⟩
      exact ⟨ht.symm, hk⟩
  have h := fractional_partial_collision ((labelPresentation ℓ₀).blocks 1)
    ((labelPresentation ℓ₁).blocks 1) p (labelFrac_exists g 1).choose (chartLabels g 1)
    (labelFrac_exists g 1).choose_spec hp s (finProdFinEquiv (Fin.last 1, i)) hf b
  have hs : s.powerset.filter Finset.Nonempty =
      (Finset.univ : Finset (Finset (Fin ℓ₀.generators.val.card))).filter
        (fun t => t.Nonempty ∧ ∀ j ∈ t, labelFun g j = i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ht, hn⟩ => ⟨hn, fun j hj => (Finset.mem_filter.mp (ht hj)).2⟩,
      fun ⟨hn, ht⟩ => ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht j hj⟩, hn⟩⟩
  rw [hs] at h
  exact h

private theorem position_factor (ℓ : Label R) (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r (coeffHX ℓ i)) = resB ℓ 1 r (lastFactor ℓ i) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let f := Index.degMap R (⟨ℓ, r⟩ : Chart R) θ
  let x : P[(0 + 1) * ℓ.generators.val.card] :=
    MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))
  have hproj : coeffProj ℓ r (coeffHX ℓ i) =
      resB ℓ 0 r (algebraMap P[(0 + 1) * ℓ.generators.val.card] (BV (labelPresentation ℓ) 0) x) := rfl
  obtain ⟨g, hg, hr⟩ := Index.ringMap_spec f
  have hlabel : Index.Hom.labels f (finProdFinEquiv ((0 : Fin 1), i)) = finProdFinEquiv (Fin.last 1, i) := by
    let V := ℓ.generators
    have he : (⟨(R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val,
        (𝟙 ℓ : ℓ ⟶ ℓ).labels _ (V.val.equivFin.symm i).2⟩ : V.val) = V.val.equivFin.symm i := by
      apply Subtype.ext
      change (R.map (𝟙 ℓ.chart)).hom.hom (V.val.equivFin.symm i).val = _
      rw [R.map_id]
      rfl
    simp only [Index.Hom.labels, Equiv.symm_apply_apply]
    exact congrArg finProdFinEquiv (Prod.ext rfl
      ((congrArg V.val.equivFin he).trans (V.val.equivFin.apply_symm_apply i)))
  rw [hproj]
  refine (hr _).trans (congrArg (resB ℓ 1 r) ?_)
  let U := labelPresentation ℓ
  let g' : PresentationMap (U.blocks 0).toAmbient (U.blocks 0).J (U.blocks 1).toAmbient (U.blocks 1).J := g
  have hg' : g'.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom := hg
  have he : ToricPresentation.fractionalMap g' (algebraMap P[(0 + 1) * ℓ.generators.val.card]
      ((U.blocks 0).toAmbient.Bf (U.blocks 0).J) x) =
      algebraMap P[(1 + 1) * ℓ.generators.val.card] ((U.blocks 1).toAmbient.Bf (U.blocks 1).J) (g'.toRingHom x) := by
    rw [fractionalMap_eq_tensorMap, g'.tensorMap_algebraMap]
  have hvar : g'.toRingHom x =
      MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv (Fin.last 1, i)) := by
    rw [hg']
    simp only [x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hlabel]
  exact he.trans (congrArg (algebraMap P[(1 + 1) * ℓ.generators.val.card]
    ((U.blocks 1).toAmbient.Bf (U.blocks 1).J)) hvar)

private theorem position_factor_pow (ℓ : Label R) (i : Fin ℓ.generators.val.card) (r : ℕ+) (n : ℕ) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r (coeffHX ℓ i ^ n)) = resB ℓ 1 r (lastFactor ℓ i ^ n) := by
  let p := ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
  let a := coeffProj ℓ r (coeffHX ℓ i)
  exact (congrArg p ((coeffProj ℓ r).map_pow (coeffHX ℓ i) n)).trans
    ((p.map_pow a n).trans ((congrArg (· ^ n) (position_factor ℓ i r)).trans
      ((resB ℓ 1 r).map_pow (lastFactor ℓ i) n).symm))

private theorem pure_factor (ℓ : Label R) (i : Fin ℓ.generators.val.card) (r : ℕ+) (n : ℕ)
    (b : BV (labelPresentation ℓ) 1) (v : systemModule M ℓ r) :
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (coeffProj ℓ r (coeffHX ℓ i ^ n)) • pureB M ℓ 1 r b v =
        pureB M ℓ 1 r (lastFactor ℓ i ^ n * b) v := by
  rw [position_factor_pow]
  exact (smul_smul _ _ _).trans (congrArg (fun t => t • powUnit M ℓ 1 r v) (map_mul (resB ℓ 1 r) _ _).symm)

private def pureAdd (ℓ : Label R) (r : ℕ+) (v : systemModule M ℓ r) :
    BV (labelPresentation ℓ) 1 →+ powModule M ℓ 1 r :=
  { toFun b := pureB M ℓ 1 r b v
    map_zero' := (congrArg (fun b => b • powUnit M ℓ 1 r v) (map_zero (resB ℓ 1 r))).trans (zero_smul _ _)
    map_add' := fun b d => (congrArg (fun b => b • powUnit M ℓ 1 r v)
      (map_add (resB ℓ 1 r) b d)).trans (add_smul _ _ _) }

private def fibreSets (g : ℓ₀ ⟶ ℓ₁) (i : Fin ℓ₁.generators.val.card) :
    Finset (Finset (Fin ℓ₀.generators.val.card)) :=
  Finset.univ.filter (fun E => E.Nonempty ∧ ∀ j ∈ E, labelFun g j = i)

private def positionWeight (ℓ : Label R) (i : Fin ℓ.generators.val.card) (r : ℕ+) (n : ℕ) :
    (cosimp R (⟨ℓ, r⟩ : Chart R)).obj ⦋1⦌ :=
  ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
    (coeffProj ℓ r (coeffHX ℓ i ^ n))

private theorem next_precision_le {r s : ℕ+} {n : ℕ}
    (h : r.val + (n + 1) ≤ s.val) : r + 1 ≤ s :=
  (PNat.coe_le_coe _ _).mp (by change r.val + 1 ≤ s.val; omega)

private theorem set_precision_le {r s : ℕ+} {n : ℕ} (h : r.val + (n + 1) ≤ s.val)
    (E : Finset (Fin n)) : r.val + E.toList.length ≤ s.val := by
  rw [Finset.length_toList]
  have hc := Finset.card_le_univ E
  rw [Fintype.card_fin] at hc
  omega

private theorem substituted_diff_pure (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (K : LastOps M ℓ₁ 0 0)
    (i : Fin ℓ₁.generators.val.card) {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val)
    (b : BV (labelPresentation ℓ₀) 1) (v : systemModule M ℓ₀ s) :
    K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1
      (powTrans ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) 1 (next_precision_le h)
        (pureB M ℓ₀ 1 s b v))) =
      ∑ E ∈ fibreSets g i, positionWeight ℓ₁ i r (E.card - 1) •
        powChartTrans cart (labelChartHom g r) 1
          (mixedAt ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) L E.toList r s
            (set_precision_le h E) (pureB M ℓ₀ 1 s b v)) := by
  let ht := TowerAt.of_finiteCartesian cart ℓ₀
  let hrs : r ≤ s := (PNat.coe_le_coe _ _).mp (by omega)
  let hrs' : r + 1 ≤ s := next_precision_le h
  let hr : r ≤ r + 1 := Nat.le_succ _
  let w := (M.map (labelChartHom g r).op).hom (systemTrans M ℓ₀ hrs v)
  let w' := systemTrans M ℓ₀ hrs' v
  let D := fractionPartial ((labelPresentation ℓ₁).blocks 1) (finProdFinEquiv (Fin.last 1, i))
  have h₁ : K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1
      (powTrans ℓ₀ ht 1 hrs' (pureB M ℓ₀ 1 s b v))) =
        pureB M ℓ₁ 1 r (D (labelFrac g 1 b)) w := by
    have he := (congrArg (powChartTrans cart (labelChartHom g (r + 1)) 1)
        (comparison_powTrans_pure ℓ₀ ht 1 hrs' b v)).trans
      (powChartTrans_pure cart g 1 (r + 1) b w')
    exact (congrArg (K.diff i r) he).trans ((K.diff_spec i r (labelFrac g 1 b) _).trans
      (congrArg (pureB M ℓ₁ 1 r (D (labelFrac g 1 b)))
        ((systemTrans_label g hr w').trans
          (congrArg ((M.map (labelChartHom g r).op).hom) (systemTrans_comp ℓ₀ hr hrs' v)))))
  have hterm (E : Finset (Fin ℓ₀.generators.val.card)) (hE : r.val + E.toList.length ≤ s.val) :
      positionWeight ℓ₁ i r (E.card - 1) •
        powChartTrans cart (labelChartHom g r) 1
          (mixedAt ℓ₀ ht L E.toList r s hE (pureB M ℓ₀ 1 s b v)) =
      pureB M ℓ₁ 1 r (lastFactor ℓ₁ i ^ (E.card - 1) * labelFrac g 1 ((E.toList.map (fracOp ℓ₀)).prod b)) w := by
    have he := (congrArg (powChartTrans cart (labelChartHom g r) 1)
        (mixedAt_pure ℓ₀ ht L E.toList r s hE b v)).trans
      (powChartTrans_pure cart g 1 r _ (systemTrans M ℓ₀ hrs v))
    exact (congrArg (positionWeight ℓ₁ i r (E.card - 1) • ·) he).trans
      (pure_factor ℓ₁ i r (E.card - 1) _ w)
  let q := pureAdd ℓ₁ r w
  have h₂ : q (D (labelFrac g 1 b)) = ∑ E ∈ fibreSets g i,
      q (lastFactor ℓ₁ i ^ (E.card - 1) * labelFrac g 1 ((E.toList.map (fracOp ℓ₀)).prod b)) := by
    have hh := congrArg q (labelFrac_partial g i b)
    exact hh.trans (map_sum q _ _)
  exact h₁.trans (h₂.trans (Finset.sum_congr rfl fun E _ => (hterm E _).symm))

private def substitutedDiffLeft (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (K : LastOps M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card)
    {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val) :
    powModule M ℓ₀ 1 s →+ powModule M ℓ₁ 1 r :=
  (K.diff i r).comp ((powChartTrans cart (labelChartHom g (r + 1)) 1).comp
    (precisionAdd ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) (next_precision_le h)))

private theorem substitutedDiffLeft_apply (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (K : LastOps M ℓ₁ 0 0) (i : Fin ℓ₁.generators.val.card)
    {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val) (z : powModule M ℓ₀ 1 s) :
    substitutedDiffLeft cart g K i h z =
      K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1
        (powTrans ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) 1 (next_precision_le h) z)) := by
  simp only [substitutedDiffLeft, AddMonoidHom.comp_apply, precisionAdd_apply]


private def substitutedDiffTerm (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (i : Fin ℓ₁.generators.val.card)
    {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val)
    (E : Finset (Fin ℓ₀.generators.val.card)) :
    powModule M ℓ₀ 1 s →+ powModule M ℓ₁ 1 r :=
  (smulAddHom _ (powModule M ℓ₁ 1 r) (positionWeight ℓ₁ i r (E.card - 1))).comp
    ((powChartTrans cart (labelChartHom g r) 1).comp
      (mixedAt ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) L E.toList r s (set_precision_le h E)))

private def substitutedDiffRight (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (i : Fin ℓ₁.generators.val.card)
    {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val) :
    powModule M ℓ₀ 1 s →+ powModule M ℓ₁ 1 r :=
  ∑ E ∈ fibreSets g i, substitutedDiffTerm cart g L i h E

private theorem substitutedDiffRight_apply (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (i : Fin ℓ₁.generators.val.card)
    {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val) (z : powModule M ℓ₀ 1 s) :
    substitutedDiffRight cart g L i h z =
      ∑ E ∈ fibreSets g i, positionWeight ℓ₁ i r (E.card - 1) •
        powChartTrans cart (labelChartHom g r) 1
          (mixedAt ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) L E.toList r s (set_precision_le h E) z) := by
  let eval : (powModule M ℓ₀ 1 s →+ powModule M ℓ₁ 1 r) →+ powModule M ℓ₁ 1 r :=
    { toFun f := f z
      map_zero' := rfl
      map_add' _ _ := rfl }
  exact map_sum eval (substitutedDiffTerm cart g L i h) _

private theorem substitutedDiff_maps_pure (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (K : LastOps M ℓ₁ 0 0)
    (i : Fin ℓ₁.generators.val.card) {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val)
    (b : BV (labelPresentation ℓ₀) 1) (v : systemModule M ℓ₀ s) :
    substitutedDiffLeft cart g K i h (pureB M ℓ₀ 1 s b v) =
      substitutedDiffRight cart g L i h (pureB M ℓ₀ 1 s b v) :=
  (substitutedDiffLeft_apply cart g K i h (pureB M ℓ₀ 1 s b v)).trans
    ((substituted_diff_pure cart g L K i h b v).trans
      (substitutedDiffRight_apply cart g L i h (pureB M ℓ₀ 1 s b v)).symm)

private theorem substituted_diff_at (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (K : LastOps M ℓ₁ 0 0)
    (i : Fin ℓ₁.generators.val.card) {r s : ℕ+} (h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val)
    (z : powModule M ℓ₀ 1 s) :
    K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1
      (powTrans ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) 1 (next_precision_le h) z)) =
      ∑ E ∈ fibreSets g i, positionWeight ℓ₁ i r (E.card - 1) •
        powChartTrans cart (labelChartHom g r) 1
          (mixedAt ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) L E.toList r s (set_precision_le h E) z) := by
  have he := chartPureEq ℓ₀ 1 s (substitutedDiffLeft cart g K i h) (substitutedDiffRight cart g L i h)
    (substitutedDiff_maps_pure cart g L K i h) z
  exact (substitutedDiffLeft_apply cart g K i h z).symm.trans
    (he.trans (substitutedDiffRight_apply cart g L i h z))

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. After substituting labels, a
last-position derivative is the sum of the substituted mixed derivatives,
with one factor of the second-position (hX_u) for each extra direction. -/
public theorem powChartTrans_diff (cart : finiteCartesian (chartRings0 R) M)
    (g : ℓ₀ ⟶ ℓ₁) (L : LastOps M ℓ₀ 0 0) (K : LastOps M ℓ₁ 0 0)
    (y : ∀ r, powModule M ℓ₀ 1 r) (hy : powCompat ℓ₀ (TowerAt.of_finiteCartesian cart ℓ₀) 1 y)
    (i : Fin ℓ₁.generators.val.card) (r : ℕ+) :
    K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1 (y (r + 1))) =
      ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ₀.generators.val.card))).filter
        (fun E => E.Nonempty ∧ ∀ j ∈ E, labelFun g j = i),
        ((cosimp R (⟨ℓ₁, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
          (coeffProj ℓ₁ r (coeffHX ℓ₁ i ^ (E.card - 1))) •
        powChartTrans cart (labelChartHom g r) 1 (((E.toList.map (familyDiff ℓ₀ L)).prod y) r) := by
  let ht := TowerAt.of_finiteCartesian cart ℓ₀
  let s : ℕ+ := ⟨r.val + (ℓ₀.generators.val.card + 1), by omega⟩
  have h : r.val + (ℓ₀.generators.val.card + 1) ≤ s.val := le_rfl
  have h₁ := congrArg (fun z => K.diff i r (powChartTrans cart (labelChartHom g (r + 1)) 1 z))
    (hy (next_precision_le h))
  have h₂ := substituted_diff_at cart g L K i h (y s)
  exact h₁.trans (h₂.trans (Finset.sum_congr rfl (fun E _ =>
    congrArg (fun x => positionWeight ℓ₁ i r (E.card - 1) • powChartTrans cart (labelChartHom g r) 1 x)
      (mixedAt_compat ℓ₀ ht L y hy E.toList r s (set_precision_le h E)))))

end
end Masullo.Complete.Crystals
