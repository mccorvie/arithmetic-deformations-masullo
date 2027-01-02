module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Adams
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Example
public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps
import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor

/-!
# The cyclotomic comparison before Taylor completion

Complete II.3.3.3.3, pp. 180–181. We use the left Kan extension of the normalized
positive-precision diagram of II.2.3.1. Its coefficients are in ℤ[q], so the target
is the restriction of the Part I functor along ℤ[q] → ℋ.
-/

public section
noncomputable section
namespace Masullo.ADIV.CyclotomicPartI

open CategoryTheory Limits ADII ADII.Hab ADII.Affine
open Masullo.PartII.Chapter2
open Masullo.PartII.Chapter3.UncompletedHodgeTate (CyclotomicBase envelope_bridge kernel_bridge)
open CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sm" => smoothRings.FullSubcategory

variable {G : AllOrders.Prism S} {N : AllOrders.Normalized G}

local notation "Res" => ModuleCat.restrictScalars (algebraMap S Habiro)
local notation "HMod" => modules Habiro ⋙ Res
local notation "PP" => AllOrders.Choice.primePower

section Presentations

/-- Paper: Complete II.3.3.3.3, p. 180. Evaluate the residue class of q at one. -/
@[expose] def residue (b : CyclotomicBase G N) : (S ⧸ G.I) ≃+* ℤ :=
  (Ideal.quotEquivOfEq (b.equation.trans (by rw [Polynomial.C_1] :
    Ideal.span {(Polynomial.X - 1 : S)} =
      Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)}))).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv

/-- Paper: Complete II.3.3.3.3, p. 180. A smooth ℤ-algebra as a smooth A/I-algebra. -/
@[expose] def base (b : CyclotomicBase G N) (R : Sm) : SmoothAlgebra (S ⧸ G.I) :=
  letI := ((algebraMap ℤ R.obj).comp (residue b).toRingHom).toAlgebra
  ⟨CommAlgCat.of _ R.obj, RingHom.smooth_algebraMap.mp
    ((RingHom.Smooth.of_bijective (residue b).bijective).comp
      (RingHom.smooth_algebraMap.mpr R.property))⟩

/-- Paper: Complete II.3.3.3.3, p. 180. Change the base of the smooth affine diagram. -/
@[expose] def baseFunctor (b : CyclotomicBase G N) : Sm ⥤ SmoothAlgebra (S ⧸ G.I) where
  obj := base b
  map {R T} f := ⟨CommAlgCat.ofHom (R := S ⧸ G.I) (X := (base b R).ring)
    (Y := (base b T).ring) (show (base b R).ring →ₐ[S ⧸ G.I] (base b T).ring from
    { f.hom.hom with commutes' := fun x => map_intCast f.hom.hom (residue b x) })⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete II.3.3.3.3, p. 180. Keep precisely the labels of the constant lift. -/
@[expose] def chart (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    Presentation (S ⧸ G.I) where
  R := base b R
  V := V.val
  generates := by
    let := ((algebraMap ℤ R.obj).comp (residue b).toRingHom).toAlgebra
    let W := Algebra.adjoin (S ⧸ G.I) (V.val : Set R.obj)
    have hw : Algebra.adjoin ℤ (V.val : Set R.obj) ≤ W.restrictScalars ℤ :=
      Algebra.adjoin_le fun _ hx => Algebra.subset_adjoin hx
    intro x
    have h : x ∈ W := hw (V.property.symm ▸ Algebra.mem_top)
    unfold W at h
    rw [Algebra.adjoin_eq_range] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp⟩

variable {R T : Sm}

/-- Paper: Complete II.3.3.3.3, p. 180. Substitutions may identify different labels. -/
@[expose] def relabel (b : CyclotomicBase G N) (f : R ⟶ T)
    (V : generatingSets R.obj) (W : generatingSets T.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) : chart b R V ⟶ chart b T W :=
  ⟨(baseFunctor b).map f, hw⟩

end Presentations

section Fractions

private def labels (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) (a : ℕ) :
    Fin ((a+1)*V.val.card) ≃ (chart b R V).Variables a :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) V.val.equivFin.symm)

private theorem diagonal (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) (a : ℕ) :
    PartII.Chapter3.UncompletedHodgeTate.mixedKernel ((stage R V).blocks a).J =
      ((chart b R V).kernel a).comap (MvPolynomial.rename (R := S) (labels b R V a)) := by
  rw [kernel_bridge b R V a, Presentation.kernel]
  refine Eq.trans (congrArg RingHom.ker ?_) (RingHom.comap_ker ((chart b R V).evaluation a)
    (MvPolynomial.rename (R := S) (labels b R V a)).toRingHom).symm
  apply MvPolynomial.ringHom_ext
  · intro p
    change _ = (chart b R V).evaluation a (MvPolynomial.rename (labels b R V a) (MvPolynomial.C p))
    erw [MvPolynomial.rename_C,
      Presentation.evaluation, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    rfl
  · intro i
    erw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      Presentation.evaluation, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    rfl

private theorem renameFractions {σ τ : Type} {K : Ideal (MvPolynomial σ S)}
    {L : Ideal (MvPolynomial τ S)} (e : σ ≃ τ)
    (hk : K = L.comap (MvPolynomial.rename (R := S) e))
    (hK : G.I.map (algebraMap S _) ≤ K) (hL : G.I.map (algebraMap S _) ≤ L)
    (M : AllOrders.Normalized G) :
    ∃ u : AllOrders.adams M σ PP K ≃+* AllOrders.adams M τ PP L,
      (∀ p : MvPolynomial σ S, u (algebraMap _ _ p) =
        algebraMap _ _ (MvPolynomial.rename e p)) ∧
      ∀ r x, x ∈ M.factorialLevel PP hK r ↔ u x ∈ M.factorialLevel PP hL r := by
  have hi : L ≤ K.comap (MvPolynomial.rename (R := S) e.symm) := by
    intro p hp
    rw [hk]
    change MvPolynomial.rename e (MvPolynomial.rename e.symm p) ∈ L
    rw [MvPolynomial.rename_rename, show e ∘ e.symm = id from funext e.apply_symm_apply,
      MvPolynomial.rename_id_apply]
    exact hp
  let f := M.adamsMap PP e hk.le
  let g := M.adamsMap PP e.symm hi
  have hf (x) : g (f x) = x := by
    apply Subtype.ext
    rw [AllOrders.Normalized.adamsMap_val, AllOrders.Normalized.adamsMap_val,
      ← RingHom.comp_apply, ← AllOrders.Normalized.renameLocalization_comp,
      show e.symm ∘ e = id from funext e.symm_apply_apply,
      AllOrders.Normalized.renameLocalization_id]
    rfl
  have hg (x) : f (g x) = x := by
    apply Subtype.ext
    rw [AllOrders.Normalized.adamsMap_val, AllOrders.Normalized.adamsMap_val,
      ← RingHom.comp_apply, ← AllOrders.Normalized.renameLocalization_comp,
      show e ∘ e.symm = id from funext e.apply_symm_apply,
      AllOrders.Normalized.renameLocalization_id]
    rfl
  refine ⟨{ f.toRingHom with invFun := g, left_inv := hf, right_inv := hg }, ?_, ?_⟩
  · intro p
    exact Subtype.ext (M.renameLocalization_algebraMap e p)
  · intro r x
    refine ⟨fun hx => M.adamsMap_level PP hK hL e hk.le le_rfl hx, fun hx => ?_⟩
    have h : g (f x) ∈ M.factorialLevel PP hK r :=
      M.adamsMap_level PP hL hK e.symm hi le_rfl hx
    rwa [hf] at h

private theorem fractions (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) (a : ℕ) :
    let U := (stage R V).blocks a
    let C := chart b R V
    ∃ e : U.toAmbient.Bf U.J ≃+* AllOrders.adams N (C.Variables a) PP (C.kernel a),
      (∀ p : MvPolynomial (Fin ((a+1)*V.val.card)) S, e (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename (labels b R V a) p)) ∧
      ∀ (r : ℕ+) x, x ∈ U.fractional.G r.val ↔
        e x ∈ N.factorialLevel PP (C.ideal_le_kernel a) r := by
  intro U C
  obtain ⟨e, _, _, he, _⟩ := envelope_bridge b R V a
  have hK : G.I.map (algebraMap S (MvPolynomial (Fin ((a+1)*V.val.card)) S)) ≤
      PartII.Chapter3.UncompletedHodgeTate.mixedKernel U.J := by
    rw [b.equation, Ideal.map_span, Set.image_singleton]
    exact le_sup_left
  obtain ⟨u, hu, hr⟩ := renameFractions (labels b R V a) (diagonal b R V a)
    hK (C.ideal_le_kernel a) N
  refine ⟨e.toRingEquiv.trans u, fun p => ?_, fun r x => (he r x).trans (hr r (e x))⟩
  change u (e (algebraMap _ _ p)) = _
  rw [e.commutes, hu]

end Fractions

section Cofinal

open Ideal.Quotient

/-- Use representatives at precision 3r to pass from the H tower to the G tower.
For the inverse take the residue at n of a representative at precision n+1. -/
private theorem compatibleLifts {B : Type} [CommRing B] (F : Masullo.System B)
    (T : ℕ+ → Type) (m : ∀ r, B → T r)
    (down : ∀ (r : ℕ+) (x y : B), m r x = m r y →
      mk (F.level r.val) x = mk (F.level r.val) y)
    (π : ∀ r, F.limit → T r)
    (leg : ∀ (r : ℕ+) (x : F.limit) z, mk (F.level (3*r.val)) z = x.val (3*r.val) →
      π r x = m r z)
    (s : ∀ r, T r) (z : ℕ+ → B) (hz : ∀ i j, i ≤ j → m i (z j) = s i) :
    ∃! x, ∀ r, π r x = s r := by
  have hd (r : ℕ+) (u v : B) (h : m r u = m r v) (n : ℕ) (hn : n ≤ r.val) :
      mk (F.level n) u = mk (F.level n) v := by
    simpa only [factor_mk] using congrArg (factor (F.anti hn)) (down r u v h)
  let x : F.limit := ⟨fun n => mk _ (z n.succPNat), TauCeti.mem_ringTowerLimit.mpr fun n => by
    change factor _ (mk _ _) = _
    rw [factor_mk]
    exact hd n.succPNat _ _ ((hz _ _ (Nat.le_succ (n+1))).trans
      (hz _ _ le_rfl).symm) n (Nat.le_succ _)⟩
  refine ⟨x, fun r => ?_, fun y hy => ?_⟩
  · rw [leg r x (z (3*r.val).succPNat) rfl]
    exact hz _ _ (show r.val ≤ 3*r.val + 1 by omega)
  · apply Subtype.ext
    funext n
    let r := n.succPNat
    obtain ⟨u, hu⟩ := mk_surjective (y.val (3*r.val))
    have hmu := ((leg r y u hu).symm.trans (hy r)).trans (hz r r le_rfl).symm
    have hn : n ≤ r.val := Nat.le_succ _
    rw [← F.compat y (show n ≤ 3*r.val by omega), ← hu, factor_mk]
    exact hd r _ _ hmu n hn

end Cofinal

section Precision

open Ideal.Quotient
local notation "tower" => Functor.curry.obj (Presentation.levels N PP)

private def component {B : Type} [CommRing B] (F : Masullo.System B) (i : ℕ) :
    F.limit →+* B ⧸ F.level i where
  toFun x := x.val i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def project (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : ℕ) (r : ℕ+) :
    ((stage R V).blocks a).habiroEnvelope →+* (chart b R V).Level N PP a r :=
  let U := (stage R V).blocks a
  let e := (fractions b R V a).choose
  (Ideal.quotientMap (N.factorialLevel PP ((chart b R V).ideal_le_kernel a) r)
    e.toRingHom (show U.fractional.HSystem.level (3*r.val) ≤
      (N.factorialLevel PP ((chart b R V).ideal_le_kernel a) r).comap e.toRingHom from
      fun x hx => ((fractions b R V a).choose_spec.2 r x).mp
        (U.fractional.H_three_le_G r.val hx))).comp (component U.fractional.HSystem _)

private theorem project_mk (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : ℕ) (r : ℕ+) (x : ((stage R V).blocks a).habiroEnvelope)
    (z : ((stage R V).blocks a).Bf ((stage R V).blocks a).J)
    (h : mk _ z = x.val (3*r.val)) :
    project b R V a r x = mk _ ((fractions b R V a).choose z) := by
  unfold project
  erw [RingHom.comp_apply]
  erw [show component ((stage R V).blocks a).fractional.HSystem (3*r.val) x = mk _ z from h.symm,
    Ideal.quotientMap_mk]

private def scalarLeg (X : CommAlgCat.{0} Habiro) (Y : CommAlgCat.{0} S) (f : X →+* Y)
    (hf : ∀ s, f (algebraMap Habiro X (algebraMap S Habiro s)) = algebraMap S Y s) :
    (HMod).obj X ⟶ (algebraModule S).obj Y := by
  refine ModuleCat.ofHom (X := (HMod).obj X) (Y := (algebraModule S).obj Y)
    { f.toAddMonoidHom with map_smul' := ?_ }
  intro s x
  change f ((algebraMap S Habiro s) • (show X from x)) = s • (f x : Y)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf]

private def leg (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : ℕ) (r : ℕ+) :
    (HMod).obj ((stage R V).blocks a).habiroEnvelope ⟶
      (algebraModule S).obj ((chart b R V).Level N PP a r) := by
  let U := (stage R V).blocks a
  let D := (chart b R V).Level N PP a r
  let f := project b R V a r
  refine scalarLeg U.habiroEnvelope D f fun s => ?_
  rw [← U.toHabiroEnvelope_algebraMap]
  let p := algebraMap S (MvPolynomial (Fin ((a+1)*V.val.card)) S) s
  let z := algebraMap (MvPolynomial (Fin ((a+1)*V.val.card)) S) (U.toAmbient.Bf U.J) p
  erw [project_mk b R V a r (U.toHabiroEnvelope z) z rfl,
    (fractions b R V a).choose_spec.1, AlgHom.commutes]
  exact congrArg (mk (N.factorialLevel PP ((chart b R V).ideal_le_kernel a) r))
    (IsScalarTower.algebraMap_apply S (MvPolynomial ((chart b R V).Variables a) S)
      (AllOrders.adams N _ PP ((chart b R V).kernel a)) s).symm

private theorem transition (C : Presentation (S ⧸ G.I)) (M : AllOrders.Normalized G)
    (a : SimplexCategory) {r s : ℕ+} (h : s ≤ r)
    (z : AllOrders.adams M (C.Variables a.len) PP (C.kernel a.len)) :
    (Presentation.levelMap M PP (𝟙 C) (𝟙 a) h).hom (mk _ z) = mk _ z := by
  rw [Presentation.levelMap_mk]
  apply congrArg (mk _)
  exact Subtype.ext (RingHom.congr_fun (M.renameLocalization_id (σ := C.Variables a.len)) z.val)

private def cone (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : SimplexCategory) :
    Cone ((tower).obj (chart b R V,a) ⋙ algebraModule S) where
  pt := (HMod).obj ((stage R V).blocks a.len).habiroEnvelope
  π :=
    { app := fun r => leg b R V a.len (OrderDual.ofDual r)
      naturality := by
        intro i j g
        erw [Functor.const_obj_map, Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        let r := OrderDual.ofDual i
        let s := OrderDual.ofDual j
        let y : ((stage R V).blocks a.len).habiroEnvelope := x
        have h : s ≤ r := leOfHom g
        change project b R V a.len s y =
          (Presentation.levelMap N PP (𝟙 (chart b R V)) (𝟙 a) h).hom (project b R V a.len r y)
        obtain ⟨z, hz⟩ := mk_surjective (y.val (3*r.val))
        have hs : mk _ z = y.val (3*s.val) := by
          rw [← ((stage R V).blocks a.len).fractional.HSystem.compat y
            (Nat.mul_le_mul_left 3 (show s.val ≤ r.val from h)), ← hz, factor_mk]
        rw [project_mk _ _ _ _ _ _ _ hz, project_mk _ _ _ _ _ _ _ hs, transition] }

private theorem cone_limit (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : SimplexCategory) : Nonempty (IsLimit (cone b R V a)) := by
  let U := (stage R V).blocks a.len
  let C := chart b R V
  let B := U.toAmbient.Bf U.J
  let e := (fractions b R V a.len).choose
  let m (r : ℕ+) (z : B) : C.Level N PP a.len r := mk _ (e z)
  have hd (r : ℕ+) (x y : B) (he : m r x = m r y) :
      mk (U.fractional.HSystem.level r.val) x = mk _ y := by
    apply Ideal.Quotient.eq.mpr
    apply U.fractional.G_le_H
    apply ((fractions b R V a.len).choose_spec.2 r _).mpr
    rw [map_sub]
    exact Ideal.Quotient.eq.mp he
  suffices h : Nonempty (IsLimit ((forget (ModuleCat S)).mapCone (cone b R V a))) from
    ⟨isLimitOfReflects _ h.some⟩
  apply (Types.isLimit_iff _).mpr
  intro s hs
  have hsurj (r : ℕ+) : ∃ z, m r z = s (OrderDual.toDual r) := by
    obtain ⟨t, ht⟩ := mk_surjective (s (OrderDual.toDual r) : C.Level N PP a.len r)
    exact ⟨e.symm t, (congrArg (mk _) (e.apply_symm_apply t)).trans ht⟩
  choose z hz using hsurj
  refine compatibleLifts U.fractional.HSystem (fun r => C.Level N PP a.len r) m hd
    (fun r => project b R V a.len r) (project_mk b R V a.len)
    (fun r => s (OrderDual.toDual r)) z ?_
  intro i j h
  have hh : (Presentation.levelMap N PP (𝟙 C) (𝟙 a) h).hom (s (OrderDual.toDual j)) =
      s (OrderDual.toDual i) :=
    hs (homOfLE h : OrderDual.toDual j ⟶ OrderDual.toDual i)
  rw [← hz j] at hh
  exact (transition C N a h (e (z j))).symm.trans hh

private def term (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : SimplexCategory) :
    (HMod).obj ((stage R V).blocks a.len).habiroEnvelope ≅
      (algebraModule S).obj (((Presentation.completedAlgebras N PP).obj (chart b R V)).obj a) :=
  (cone_limit b R V a).some.conePointUniqueUpToIso
    (isLimitOfPreserves (algebraModule S) (limit.isLimit ((tower).obj (chart b R V,a))))

end Precision

section Naturality

open ToricPresentation
open scoped CategoryTheory.Prod
private theorem fraction_ext {P D : Type} [CommRing P] [Algebra S P]
    [CommRing D] (L : Ambient P) (J : Ideal P)
    (f g : L.Bf J →+* D)
    (hfg : ∀ a : P, f (algebraMap P (L.Bf J) a) = g (algebraMap P (L.Bf J) a))
    (hn : ∀ u ∈ Masullo.ADII.adamsDenoms P, IsUnit (f (algebraMap P (L.Bf J) u))) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj (Masullo.ADII.adamsDenoms P) (L.multiplication J x)
  have hx : algebraMap P (L.Bf J) u * x = algebraMap P (L.Bf J) a := by
    apply L.multiplication_injective J
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
    exact hau
  apply (hn u u.property).isRegular.left
  calc
    f (algebraMap P (L.Bf J) u) * f x =
        f (algebraMap P (L.Bf J) a) := by rw [← map_mul, hx]
    _ = g (algebraMap P (L.Bf J) a) := hfg a
    _ = g (algebraMap P (L.Bf J) u) * g x := by rw [← map_mul, hx]
    _ = f (algebraMap P (L.Bf J) u) * g x :=
      congrArg (· * g x) (hfg u).symm

private theorem denominators (b : CyclotomicBase G N) {P : Type} [CommRing P] [Algebra S P]
    {σ : Type} (ρ : P →ₐ[S] MvPolynomial σ S) (x : P) (hx : x ∈ ADII.adamsDenoms P) :
    IsUnit (algebraMap (MvPolynomial σ S)
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ S) N.denoms)) (ρ x)) := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rw [AlgHom.commutes, ← b.generator n hn]
    have hm : algebraMap S (MvPolynomial σ S) (N.d n) ∈
        Algebra.algebraMapSubmonoid (MvPolynomial σ S) N.denoms :=
      ⟨N.d n, Submonoid.subset_closure (Or.inr ⟨n, hn, rfl⟩), rfl⟩
    exact IsLocalization.map_units _ (⟨_, hm⟩ :
      Algebra.algebraMapSubmonoid (MvPolynomial σ S) N.denoms)
  | one => rw [map_one, map_one]; exact isUnit_one
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul hy

variable {R T : Sm} {V : generatingSets R.obj} {W : generatingSets T.obj}
variable {a c : SimplexCategory}

private theorem fraction_square (b : CyclotomicBase G N)
    (g : chart b R V ⟶ chart b T W) (θ : a ⟶ c)
    (p : PresentationMap ((stage R V).blocks a.len).toAmbient ((stage R V).blocks a.len).J
      ((stage T W).blocks c.len).toAmbient ((stage T W).blocks c.len).J)
    (ρ : Fin ((a.len+1)*V.val.card) → Fin ((c.len+1)*W.val.card))
    (hp : p.toRingHom = (MvPolynomial.rename (R := S) ρ).toRingHom)
    (hl : labels b T W c.len ∘ ρ = Presentation.substitute g θ ∘ labels b R V a.len)
    (x : ((stage R V).blocks a.len).Bf ((stage R V).blocks a.len).J) :
    (fractions b T W c.len).choose (fractionalMap p x) =
      N.adamsMap PP (Presentation.substitute g θ) (Presentation.kernel_substitute g θ)
        ((fractions b R V a.len).choose x) := by
  let U := (stage R V).blocks a.len
  let C := chart b T W
  let F := AllOrders.adams N (C.Variables c.len) PP (C.kernel c.len)
  let L := Localization (Algebra.algebraMapSubmonoid (MvPolynomial (C.Variables c.len) S) N.denoms)
  let u := (fractions b R V a.len).choose
  let v := (fractions b T W c.len).choose
  let t := N.adamsMap PP (Presentation.substitute g θ) (Presentation.kernel_substitute g θ)
  let f : U.Bf U.J →+* L :=
    F.val.toRingHom.comp (v.toRingHom.comp (fractionalMap p))
  let k : U.Bf U.J →+* L := F.val.toRingHom.comp (t.toRingHom.comp u.toRingHom)
  let P := MvPolynomial (Fin ((a.len+1)*V.val.card)) S
  have hf (z : P) : f (algebraMap P _ z) =
      algebraMap _ L (MvPolynomial.rename (labels b T W c.len ∘ ρ) z) := by
    change (v (fractionalMap p (algebraMap P _ z))).val = _
    rw [Complete.Globalisation.fractionalMap_eq_tensorMap, PresentationMap.tensorMap_algebraMap,
      hp, ← MvPolynomial.rename_rename]
    exact congrArg Subtype.val ((fractions b T W c.len).choose_spec.1 _)
  have hfk (z : P) : f (algebraMap P _ z) = k (algebraMap P _ z) := by
    rw [hf, hl, ← MvPolynomial.rename_rename]
    change _ = (t (u (algebraMap P _ z))).val
    rw [(fractions b R V a.len).choose_spec.1]
    exact (N.renameLocalization_algebraMap _ _).symm
  have h := fraction_ext U.toAmbient U.J f k hfk fun z hz => by
    rw [hf]
    exact denominators b _ z hz
  exact Subtype.ext (RingHom.congr_fun h x)

local notation "J(" M ")" => Functor.curry.obj (Presentation.levels M PP)

private theorem term_proj (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj)
    (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    (term b R V a).hom ≫ (algebraModule S).map (limit.π ((J(N)).obj (chart b R V,a)) r) =
      leg b R V a.len (OrderDual.ofDual r) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (cone_limit b R V a).some
    (isLimitOfPreserves (algebraModule S) (limit.isLimit ((J(N)).obj (chart b R V,a)))) r

private theorem limit_square {X Y : ModuleCat.{0} S}
    {D E : ℕ+ᵒᵈ ⥤ CommAlgCat.{0} S} (u : D ⟶ E) (v : X ⟶ Y)
    (f : X ⟶ (algebraModule S).obj (limit D)) (k : Y ⟶ (algebraModule S).obj (limit E))
    (p : ∀ j, X ⟶ (algebraModule S).obj (D.obj j))
    (q : ∀ j, Y ⟶ (algebraModule S).obj (E.obj j))
    (hf : ∀ j, f ≫ (algebraModule S).map (limit.π D j) = p j)
    (hk : ∀ j, k ≫ (algebraModule S).map (limit.π E j) = q j)
    (h : ∀ j, v ≫ q j = p j ≫ (algebraModule S).map (u.app j)) :
    v ≫ k = f ≫ (algebraModule S).map (limMap u) := by
  apply (isLimitOfPreserves (algebraModule S) (limit.isLimit E)).hom_ext
  intro j
  change (_ ≫ _) ≫ (algebraModule S).map (limit.π E j) =
    (_ ≫ _) ≫ (algebraModule S).map (limit.π E j)
  rw [Category.assoc, hk, Category.assoc, ← Functor.map_comp, limMap_π,
    Functor.map_comp, ← Category.assoc, hf, h]

private theorem term_square (b : CyclotomicBase G N)
    (g : chart b R V ⟶ chart b T W) (θ : a ⟶ c)
    (p : PresentationMap ((stage R V).blocks a.len).toAmbient ((stage R V).blocks a.len).J
      ((stage T W).blocks c.len).toAmbient ((stage T W).blocks c.len).J)
    (ρ : Fin ((a.len+1)*V.val.card) → Fin ((c.len+1)*W.val.card))
    (hp : p.toRingHom = (MvPolynomial.rename (R := S) ρ).toRingHom)
    (hl : labels b T W c.len ∘ ρ = Presentation.substitute g θ ∘ labels b R V a.len) :
    (HMod).map (habiroEnvelopeMap p) ≫ (term b T W c).hom =
      (term b R V a).hom ≫ (algebraModule S).map (limMap ((J(N)).map (g ×ₘ θ))) := by
  refine limit_square ((J(N)).map (g ×ₘ θ)) ((HMod).map (habiroEnvelopeMap p))
    (term b R V a).hom (term b T W c).hom
    (fun j => leg b R V a.len (OrderDual.ofDual j))
    (fun j => leg b T W c.len (OrderDual.ofDual j))
    (term_proj b R V a) (term_proj b T W c) ?_
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let r := OrderDual.ofDual j
  let U := (stage R V).blocks a.len
  let y : U.habiroEnvelope := x
  change project b T W c.len r (habiroEnvelopeRingHom p y) =
    (Presentation.levelMap N PP g θ (le_refl r)).hom (project b R V a.len r y)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (y.val (3*r.val))
  have hx : Ideal.Quotient.mk _ (fractionalMap p z) =
      (habiroEnvelopeRingHom p y).val (3*r.val) := by
    change _ = Ideal.quotientMap _ (fractionalMap p) (fractionalMap_H p _) (y.val (3*r.val))
    erw [← hz, Ideal.quotientMap_mk]
  rw [project_mk _ _ _ _ _ _ _ hx, project_mk _ _ _ _ _ _ _ hz, Presentation.levelMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (fraction_square b g θ p ρ hp hl z)

/-- Paper: Complete II.3.3.3.3, pp. 180–181. The comparison of the actual
completed diagrams over ℤ[q] for a fixed finite set of generators. -/
def nerve (b : CyclotomicBase G N) (R : Sm) (V : generatingSets R.obj) :
    cech habiroData (stage R V) ⋙ HMod ≅
      (Presentation.completedAlgebras N PP ⋙ cosimplicialModule).obj (chart b R V) :=
  NatIso.ofComponents (term b R V) (by
    intro a c θ
    refine term_square b (𝟙 (chart b R V)) θ (blockPresentationMap (stage R V) θ.toOrderHom)
      _ (blockPresentationMap_toRingHom _ _) ?_
    funext t
    change ((finProdFinEquiv.symm (blockIndex θ.toOrderHom t)).1,
      V.val.equivFin.symm (finProdFinEquiv.symm (blockIndex θ.toOrderHom t)).2) =
      (show Fin (c.len+1) × V.val from Presentation.substitute (𝟙 (chart b R V)) θ
        (labels b R V a.len t))
    simp only [blockIndex, Equiv.symm_apply_apply]
    rfl)

/-- Paper: Complete II.3.3.3.3, p. 180. The comparison intertwines all substitutions,
including changes of ring and enlargements of generating sets. -/
theorem nerve_natural (b : CyclotomicBase G N) (f : R ⟶ T)
    (V : generatingSets R.obj) (W : generatingSets T.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    Functor.whiskerRight (Hab.stageMap habiroData f V W hw) (HMod) ≫ (nerve b T W).hom =
      (nerve b R V).hom ≫
        (Presentation.completedAlgebras N PP ⋙ cosimplicialModule).map (relabel b f V W hw) := by
  apply NatTrans.ext
  funext a
  obtain ⟨p, hp, he, ep⟩ := Hab.substitution_app habiroData (stage R V) (stage T W) _
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) a
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Hab.stageMap, ep]
  refine term_square b (relabel b f V W hw) (𝟙 a) p _ he ?_
  funext t
  let v := labelMap f V W hw
  let i := ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  change ((finProdFinEquiv.symm (finProdFinEquiv i)).1,
    W.val.equivFin.symm (finProdFinEquiv.symm (finProdFinEquiv i)).2) =
    (show Fin (a.len+1) × W.val from Presentation.substitute (relabel b f V W hw) (𝟙 a)
      (labels b R V a.len t))
  simp only [Equiv.symm_apply_apply, i, v, labelMap]
  rfl

end Naturality

end Masullo.ADIV.CyclotomicPartI
