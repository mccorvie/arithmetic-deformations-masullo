module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialChange_Nerve
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialChange_Chart

/-!
# Polynomial change on a mixed chart and its two-order quotients

Complete II.3.5.2.2, pp. 188–189. The comparison allows both base
indices and both fibre indices to vary. The laws on forms are stated
on elements so that iterated restriction needs no equality transports.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange

open AlgebraicGeometry CategoryTheory Crystalline DividedPowers
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift CrisNerve JointForms
open AmbientForms (polynomial label)
open AffineCris

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ

section

variable {B : DividedPowerRing.{u}} {P : Type u} [CommRing P]
  {c : B →+* P} {J : Ideal P}

private theorem extPD {hJ : B.ideal.map c ≤ J}
    (E : DividedPowerEnvelope B c J hJ) {D : DividedPowerRing.{u}}
    {p q : E.object →+* D}
    (hp : E.object.dividedPowers.IsDPMorphism D.dividedPowers p)
    (hq : E.object.dividedPowers.IsDPMorphism D.dividedPowers q)
    (h : p.comp E.algebraMap.toRingHom = q.comp E.algebraMap.toRingHom) : p = q := by
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext E D (.mk' hp) (.mk' hq) ?_ h)
  have hs : p.comp E.structureMap.toRingHom = q.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  exact DPMorphism.ext (funext (RingHom.congr_fun hs))

end

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {M M₁ M₂ : MixedChart g f} {a a₁ a₂ : SimplexCategory} {n n₁ n₂ : ℕ+}
  (e : M ⟶ M₁) (θ : a ⟶ a₁)

attribute [local instance] CrisNerve.finiteType
local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "σ(" i ")" => DPMorphism.toRingHom (baseTruncationMap (MixedChart.Hom.base e) θ i)

local notation "rel(" i ")" => chartRelativeEnvelope M a.len (SimplexCategory.len (Prod.fst i)) n
local notation "target(" i ")" => AffineCris.thickening (Opposite.unop (Functor.obj (site M a n) i))
local notation "prec(" i ")" => (Subtype.mk ((Opposite.unop (Prod.snd i))+1) (Nat.zero_lt_succ _) : ℕ+)
local notation "φ(" i ")" => baseToMixedEnvelope M a.len (SimplexCategory.len (Prod.fst i))
local notation "joint(" i ")" =>
  mixedEnvelope M a.len (SimplexCategory.len (Prod.fst i)) ⧸ mixedOrderIdeal φ(i) n prec(i)
local notation "vertex(" i ")" => nerveFactor (base M a n) (present M a n)
  (present_surjective M a n) i

/-- Paper: Complete II.3.5.2.2, p. 189. Compare a PD map over the prescribed
base change with the map of actual quotients. Both factorial orders can
decrease independently and the simplex operators can identify vertices. -/
theorem levelEquiv_change (hn : n₁ ≤ n) {i j : Idx} (η : i.1 ⟶ j.1) (hk : prec(j) ≤ prec(i))
    (p : (target(i)).B →+* ((site M₁ a₁ n₁).obj j).unop.thickening.B)
    (hp : (target(i)).B.dividedPowers.IsDPMorphism
      ((site M₁ a₁ n₁).obj j).unop.thickening.B.dividedPowers p)
    (hc : ∀ x : Dn, p (algebraMap Dn (target(i)).B x) =
      algebraMap (truncation (baseEnvelope M₁.base a₁.len) n₁)
        ((site M₁ a₁ n₁).obj j).unop.thickening.B
        (σ(hn) x))
    (hx : ∀ l (w : M.fibre.V), p (vertex(i) l (MvPolynomial.X w)) =
      nerveFactor (base M₁ a₁ n₁) (present M₁ a₁ n₁) (present_surjective M₁ a₁ n₁) j
        (η.toOrderHom l) (MvPolynomial.X (label e w)))
    (x : joint(i)) :
    p (levelEquiv M a n i x) =
      levelEquiv M₁ a₁ n₁ j ((chartChange e θ η).twoOrderMap hn hk x) := by
  let c := chartChange e θ η
  let E := rel(i)
  let F := chartRelativeEnvelope M₁ a₁.len j.1.len n₁
  let u := (levelEquiv M a n i).toRingHom.comp (project M a n i)
  let v := (levelEquiv M₁ a₁ n₁ j).toRingHom.comp (project M₁ a₁ n₁ j)
  let r := c.relativeMap hn
  have h : p.comp u = v.comp r.toRingHom := by
    refine extPD E (hp.comp _ (levelEquiv_pd M a n i))
      ((levelEquiv_pd M₁ a₁ n₁ j).comp _ r.isDPMorphism) ?_
    refine MvPolynomial.ringHom_ext (fun y => ?_) (fun ⟨l,w⟩ => ?_)
    · have hs : r.toRingHom (E.structureMap.toRingHom y) =
          F.structureMap.toRingHom ((c.truncationMap hn).toRingHom y) := by
        dsimp only [E, F]
        rw [chartRelativeEnvelope_structureMap, chartRelativeEnvelope_structureMap]
        exact RingHom.congr_fun
          (congrArg DPMorphism.toRingHom (c.relativeMap_structure hn)) y
      have hy := RingHom.congr_fun E.algebraMap_comp y
      exact (congrArg (p.comp u) hy).trans ((congrArg p (levelEquiv_base M a n i y)).trans
        ((hc y).trans (((congrArg (v.comp r.toRingHom) hy).trans
          ((congrArg v hs).trans (levelEquiv_base M₁ a₁ n₁ j _))).symm)))
    · have hz := chartRelativeEnvelope_natural e θ η hn
        (MvPolynomial.X (l,w))
      erw [MvPolynomial.map_X, MvPolynomial.rename_X] at hz
      exact (congrArg p (levelEquiv_X M a n i l w)).trans ((hx l w).trans
        ((congrArg v hz).trans (levelEquiv_X M₁ a₁ n₁ j _ _)).symm)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [c.twoOrderMap_mk hn hk y, ← project_mk M a n i y, ← project_mk M₁ a₁ n₁ j]
  exact RingHom.congr_fun h (Ideal.Quotient.mk (baseIdeal φ(i) n) y)

/-- The PD ring homomorphism on the actual object of the crystalline site. -/
@[expose] def change (hn : n₁ ≤ n) (i : Idx) :
    (target(i)).B →+* ((site M₁ a₁ n₁).obj i).unop.thickening.B :=
  siteMap (block e θ hn) i

theorem change_pd (hn : n₁ ≤ n) (i : Idx) :
    (target(i)).B.dividedPowers.IsDPMorphism
      ((site M₁ a₁ n₁).obj i).unop.thickening.B.dividedPowers (change e θ hn i) :=
  siteMap_pd (block e θ hn) i

/-- The underlying PD homomorphism is over the requested base truncation map. -/
theorem change_base (hn : n₁ ≤ n) (i : Idx) (x : Dn) :
    change e θ hn i (algebraMap Dn (target(i)).B x) =
      algebraMap (truncation (baseEnvelope M₁.base a₁.len) n₁)
        ((site M₁ a₁ n₁).obj i).unop.thickening.B (σ(hn) x) :=
  siteMap_base (block e θ hn) i x

/-- On the closed chart this map is pullback of functions. -/
theorem change_over (hn : n₁ ≤ n) (i : Idx) (x : (target(i)).B) :
    ((site M₁ a₁ n₁).obj i).unop.thickening.augmentation (change e θ hn i x) =
      e.pull.hom ((target(i)).augmentation x) :=
  siteMap_over (block e θ hn) i x

/-- Every vertex receives the same one-block substitution. -/
theorem change_factor (hn : n₁ ≤ n) (i : Idx) (l : Fin (i.1.len+1))
    (x : MvPolynomial M.fibre.V Dn) :
    change e θ hn i (vertex(i) l x) =
      nerveFactor (base M₁ a₁ n₁) (present M₁ a₁ n₁) (present_surjective M₁ a₁ n₁) i l
        (AmbientForms.substitute e θ hn x) :=
  siteMap_factor (block e θ hn) i l x

/-- Comparison at a fixed joint index, without an extra identity site arrow. -/
theorem change_levelEquiv_apply (hn : n₁ ≤ n) (i : Idx) (x : joint(i)) :
    change e θ hn i (levelEquiv M a n i x) =
      levelEquiv M₁ a₁ n₁ i ((chartChange e θ (𝟙 i.1)).twoOrderMap hn (le_refl prec(i)) x) := by
  refine levelEquiv_change e θ hn (i := i) (j := i) (𝟙 i.1) le_rfl _
    (change_pd e θ hn i) (change_base e θ hn i) ?_ x
  intro l w
  exact (change_factor e θ hn i l (MvPolynomial.X w)).trans
    (congrArg (nerveFactor (base M₁ a₁ n₁) (present M₁ a₁ n₁)
      (present_surjective M₁ a₁ n₁) i l) (substitute_X e θ hn w))

/-- Semilinear maps on the rings in the small module category. -/
@[expose] def ringChange (hn : n₁ ≤ n) :
    thickenings (polynomial M a n) ⋙ VerticalForms.rings (base M a n) ⟶
      thickenings (polynomial M₁ a₁ n₁) ⋙ VerticalForms.rings (base M₁ a₁ n₁) ⋙
        ModuleCat.restrictScalars (baseMap e θ hn).σ :=
  siteRings (block e θ hn)

/-- Pullback on the complexes of crystalline forms, natural in both indices. -/
@[expose] def formsChange (hn : n₁ ≤ n) :
    thickenings (polynomial M a n) ⋙ VerticalForms.D (base M a n) ⟶
      thickenings (polynomial M₁ a₁ n₁) ⋙ VerticalForms.D (base M₁ a₁ n₁) ⋙
        JointForms.restrict (baseMap e θ hn).σ :=
  siteForms (c := baseMap e θ hn) (block e θ hn)

theorem change_natural (hn : n₁ ≤ n) {i j : Idx} (t : i ⟶ j) (x : (target(i)).B) :
    change e θ hn j (((site M a n).map t).unop.ring x) =
      ((site M₁ a₁ n₁).map t).unop.ring (change e θ hn i x) :=
  RingHom.congr_fun (siteMap_natural (block e θ hn) t) x

/-- Paper: Complete II.3.5.2.2, p. 189. Applying the actual change followed
by the target simplex and precision arrow realizes the two-order substitution. -/
theorem change_levelEquiv (hn : n₁ ≤ n) {i j : Idx} (t : i ⟶ j) (x : joint(i)) :
    ((site M₁ a₁ n₁).map t).unop.ring (change e θ hn i (levelEquiv M a n i x)) =
      levelEquiv M₁ a₁ n₁ j ((chartChange e θ t.1).twoOrderMap hn
        (show prec(j) ≤ prec(i) from Nat.succPNat_le_succPNat.mpr (leOfHom t.2.unop)) x) := by
  let u := (thickenings (polynomial M₁ a₁ n₁)).map t
  refine levelEquiv_change e θ hn t.1 (Nat.succPNat_le_succPNat.mpr (leOfHom t.2.unop))
    (u.hom.toRingHom.comp (change e θ hn i)) (u.pd.comp _ (change_pd e θ hn i)) ?_ ?_ x
  · intro y
    exact (congrArg u.hom (change_base e θ hn i y)).trans (u.hom.commutes _)
  · intro l w
    let v := nerveFactor (base M₁ a₁ n₁) (present M₁ a₁ n₁) (present_surjective M₁ a₁ n₁) i l
    exact (congrArg u.hom (change_factor e θ hn i l (MvPolynomial.X w))).trans
      ((congrArg (u.hom.toRingHom.comp v) (substitute_X e θ hn w)).trans
        (RingHom.congr_fun (nerveFactor_map (base M₁ a₁ n₁) (present M₁ a₁ n₁)
          (present_surjective M₁ a₁ n₁) t l) _))

theorem ringChange_apply (hn : n₁ ≤ n) (i : Idx) (x : (target(i)).B) :
    (ringChange e θ hn).app i x = change e θ hn i x := by rfl

/-- The degreewise formula identifies the change on forms with the PD map on words. -/
theorem formsChange_word (hn : n₁ ≤ n) (i : Idx) {k : ℕ}
    (m : (target(i)).B) (w : Fin k → (target(i)).B) :
    ((formsChange e θ hn).app i).f k (VerticalForms.word (S := base M a n) (target(i)) m w) =
      VerticalForms.word (S := base M₁ a₁ n₁) ((site M₁ a₁ n₁).obj i).unop.thickening
        (change e θ hn i m) (change e θ hn i ∘ w) :=
  siteForms_word (block e θ hn) i m w

theorem change_id (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) (i : Idx) :
    change (𝟙 M) (𝟙 a) (le_refl n) i = RingHom.id _ :=
  siteMap_id (block (𝟙 M) (𝟙 a) (le_refl n)) (RingHom.congr_fun (block_id M a n)) i

theorem change_comp (hn : n₁ ≤ n) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (hn₁ : n₂ ≤ n₁)
    (i : Idx) :
    (change e₁ θ₁ hn₁ i).comp (change e θ hn i) = change (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn) i :=
  siteMap_comp (block e θ hn) (block e₁ θ₁ hn₁) (block (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn))
    (RingHom.congr_fun (block_comp e θ hn e₁ θ₁ hn₁)) i

theorem ringChange_id (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) (i : Idx)
    (x : ((site M a n).obj i).unop.thickening.B) :
    (ringChange (𝟙 M) (𝟙 a) (le_refl n)).app i x = x :=
  RingHom.congr_fun (change_id M a n i) x

theorem ringChange_comp (hn : n₁ ≤ n) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (hn₁ : n₂ ≤ n₁)
    (i : Idx) (x : (target(i)).B) :
    (ringChange e₁ θ₁ hn₁).app i ((ringChange e θ hn).app i x) =
      (ringChange (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn)).app i x :=
  RingHom.congr_fun (change_comp e θ hn e₁ θ₁ hn₁ i) x

theorem formsChange_id (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+) (i : Idx) (k : ℕ)
    (x : ((VerticalForms.D (base M a n)).obj ((site M a n).obj i).unop.thickening).X k) :
    ((formsChange (𝟙 M) (𝟙 a) (le_refl n)).app i).f k x = x :=
  siteForms_id (block (𝟙 M) (𝟙 a) (le_refl n)) (RingHom.congr_fun (block_id M a n)) i k x

theorem formsChange_comp (hn : n₁ ≤ n) (e₁ : M₁ ⟶ M₂) (θ₁ : a₁ ⟶ a₂) (hn₁ : n₂ ≤ n₁)
    (i : Idx) (k : ℕ) (x : ((VerticalForms.D (base M a n)).obj (target(i))).X k) :
    ((formsChange e₁ θ₁ hn₁).app i).f k (((formsChange e θ hn).app i).f k x) =
      ((formsChange (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn)).app i).f k x :=
  siteForms_comp (block e θ hn) (block e₁ θ₁ hn₁) (block (e ≫ e₁) (θ ≫ θ₁) (hn₁.trans hn))
    (RingHom.congr_fun (block_comp e θ hn e₁ θ₁ hn₁)) i k x

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialChange
