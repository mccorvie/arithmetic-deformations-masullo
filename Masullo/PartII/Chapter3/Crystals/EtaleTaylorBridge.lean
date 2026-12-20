module

public import Masullo.PartII.Chapter3.Crystals.UncompletedTaylorBridge
public import Masullo.PartII.Chapter2.UncompletedSite.Charts
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Restrict
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Masullo.PartII.Chapter3.Crystals.EtaleTaylorBridge_Imports

/-! Complete, Theorem II.3.4.1.3, pp. 182–184 (2:thm:crystal-fibre).
The presentations of Definition II.2.1.1.1 are Chapter2.Chart. Both chart
and simplex arrows point in the ring direction. -/

public section
noncomputable section
namespace Masullo.ADIV.CompletionBridge

open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry MonoidalCategory
open PartII.Chapter2 (chartScalars chartScalars_comp chartScalars_map)
universe u

section Polynomial
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {ι κ ν : Type u}

open MvPolynomial

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The ordinary PD envelope
of a polynomial presentation with kernel K over the zero PD base. -/
@[expose] def diagonalPD (K : Ideal (MvPolynomial ι R)) :=
  ordinaryEnvelope (botDPRing R) MvPolynomial.C K
    ((Ideal.map_bot (f := _)).le.trans bot_le)

variable {K : Ideal (MvPolynomial ι R)} {L : Ideal (MvPolynomial κ S)}
  {P : Ideal (MvPolynomial ν T)}

local notation:max "D" k:arg => DividedPowerEnvelope.object (diagonalPD k)
local notation:max "j" k:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (diagonalPD k))

private theorem etb321_ext (e : R →+* S) (s : ι → κ)
    {k k' : D K →+* D L}
    (hd : (D K).dividedPowers.IsDPMorphism (D L).dividedPowers k)
    (hd' : (D K).dividedPowers.IsDPMorphism (D L).dividedPowers k')
    (hc : ∀ r, k (j K (C r)) = j L (C (e r)))
    (hc' : ∀ r, k' (j K (C r)) = j L (C (e r)))
    (hx : ∀ i, k (j K (X i)) = j L (X (s i)))
    (hx' : ∀ i, k' (j K (X i)) = j L (X (s i))) : k' = k := by
  have he : k'.comp (j K) = k.comp (j K) :=
    MvPolynomial.ringHom_ext (fun r => (hc' r).trans (hc r).symm)
      (fun i => (hx' i).trans (hx i).symm)
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext (diagonalPD K) (D L) (.mk' hd') (.mk' hd) ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext r
  change k' ((diagonalPD K).structureMap.toRingHom r) =
    k ((diagonalPD K).structureMap.toRingHom r)
  rw [← (diagonalPD K).algebraMap_comp]
  exact RingHom.congr_fun he (C r)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The induced map of ordinary
PD envelopes is specified by its effect on constants and variables. -/
theorem diagonalPD_substitution (e : R →+* S) (s : ι → κ)
    (h : K ≤ L.comap (eval₂Hom (C.comp e) (fun i => X (s i)))) :
    ∃! k : D K →+* D L, (D K).dividedPowers.IsDPMorphism (D L).dividedPowers k ∧
      (∀ r, k (j K (C r)) = j L (C (e r))) ∧
      (∀ i, k (j K (X i)) = j L (X (s i))) := by
  let p := eval₂Hom (C.comp e) (fun i => X (s i))
  have hp : K.map (j L |>.comp p) ≤ (D L).ideal := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun x hx => (diagonalPD L).algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (show p x ∈ L from h hx))
  obtain ⟨k, hk, hd⟩ := AffineCharts.envelope_exists (diagonalPD K) (D L) _ hp
    (AffineCharts.isDPMorphism_bot _ _)
  have hc (r : R) : k (j K (C r)) = j L (C (e r)) :=
    (RingHom.congr_fun hk (C r)).trans (congrArg (j L) (eval₂Hom_C _ _ _))
  have hx (i : ι) : k (j K (X i)) = j L (X (s i)) :=
    (RingHom.congr_fun hk (X i)).trans (congrArg (j L) (eval₂Hom_X' _ _ _))
  refine ⟨k, ⟨hd, hc, hx⟩, ?_⟩
  rintro k' ⟨hd', hc', hx'⟩
  exact etb321_ext e s hd hd' hc hc' hx hx'

local notation:max "CompPD" l:arg =>
  System.limit (pdSystem (DividedPowerRing.dividedPowers (D l)))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. A substitution on completed
diagonals must come from the specified PD substitution at every order. -/
@[expose] def IsPDSubstitution (e : R →+* S) (s : ι → κ) (m : CompPD K →+* CompPD L) : Prop :=
  ∃ (k : D K →+* D L) (hd : (D K).dividedPowers.IsDPMorphism (D L).dividedPowers k),
    (∀ r, k (j K (C r)) = j L (C (e r))) ∧
    (∀ i, k (j K (X i)) = j L (X (s i))) ∧ m = pdMap hd

variable {e : R →+* S} {s : ι → κ} {m m' : CompPD K →+* CompPD L}

/-- Equality can be tested on the ordinary polynomial presentations. -/
theorem IsPDSubstitution.unique (h : IsPDSubstitution e s m)
    (h' : IsPDSubstitution e s m') : m = m' := by
  obtain ⟨k, hd, hc, hx, rfl⟩ := h
  obtain ⟨l, hd', hc', hx', rfl⟩ := h'
  cases etb321_ext e s hd hd' hc hc' hx hx'
  rfl

/-- The identity acts on the compatible family at each factorial order. -/
theorem IsPDSubstitution.identity (K : Ideal (MvPolynomial ι R)) :
    IsPDSubstitution (RingHom.id R) id (RingHom.id (CompPD K)) := by
  have hd : (D K).dividedPowers.IsDPMorphism (D K).dividedPowers (RingHom.id _) :=
    (DividedPowers.DPMorphism.id _).isDPMorphism
  refine ⟨_, hd, fun _ => rfl, fun _ => rfl, RingHom.ext fun x => Subtype.ext (funext fun n => ?_)⟩
  change x.val n = Ideal.quotientMap _ _ (pd_le hd n) (x.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz, Ideal.quotientMap_mk]
  rfl

/-- Both the coefficient change and the variable substitution compose. -/
theorem IsPDSubstitution.comp {d : S →+* T} {t : κ → ν} {l : CompPD L →+* CompPD P}
    (hl : IsPDSubstitution d t l) (hm : IsPDSubstitution e s m) :
    IsPDSubstitution (d.comp e) (t ∘ s) (l.comp m) := by
  obtain ⟨k, hk, hc, hx, rfl⟩ := hm
  obtain ⟨q, hq, hc', hx', rfl⟩ := hl
  have h := hq.comp _ hk
  refine ⟨q.comp k, h, fun r => (congrArg q (hc r)).trans (hc' _),
    fun i => (congrArg q (hx i)).trans (hx' _), RingHom.ext fun x => Subtype.ext (funext fun n => ?_)⟩
  change Ideal.quotientMap _ _ (pd_le hq n) (Ideal.quotientMap _ _ (pd_le hk n) (x.val n)) =
    Ideal.quotientMap _ _ (pd_le h n) (x.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

/-- A commuting square of evaluations gives the required substitution. -/
theorem exists_pdSubstitution {B E : Type u} [CommRing B] [CommRing E]
    {a : R →+* B} {b : S →+* E} {v : ι → B} {w : κ → E}
    (e : R →+* S) (s : ι → κ) (p : B →+* E)
    (ha : b.comp e = p.comp a) (hv : ∀ i, w (s i) = p (v i)) :
    ∃ m : CompPD (RingHom.ker (eval₂Hom a v)) →+* CompPD (RingHom.ker (eval₂Hom b w)),
      IsPDSubstitution e s m := by
  let σ := eval₂Hom (C.comp e) (fun i => X (s i))
  have he : (eval₂Hom b w).comp σ = p.comp (eval₂Hom a v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [σ, RingHom.comp_apply, eval₂Hom_C]
      exact RingHom.congr_fun ha r
    · intro i
      simp only [σ, RingHom.comp_apply, eval₂Hom_X', hv]
  have h : RingHom.ker (eval₂Hom a v) ≤ (RingHom.ker (eval₂Hom b w)).comap σ := by
    intro x hx
    exact (RingHom.congr_fun he x).trans
      ((congrArg p (RingHom.mem_ker.mp hx)).trans (map_zero p))
  obtain ⟨k, ⟨hd, hc, hx⟩, _⟩ := diagonalPD_substitution e s h
  exact ⟨pdMap hd, k, hd, hc, hx, rfl⟩

/-- Transporting the coefficient ring leaves the labels unchanged. The
inverse substitution works on the same factorial quotients. -/
theorem pdSubstitution_equiv {B : Type u} [CommRing B]
    {a : R →+* B} {b : S →+* B} (e : R ≃+* S) (ha : b.comp e.toRingHom = a)
    (v : ι → B) :
    ∃ m : CompPD (RingHom.ker (eval₂Hom a v)) ≃+* CompPD (RingHom.ker (eval₂Hom b v)),
      IsPDSubstitution e.toRingHom id m.toRingHom := by
  have hb : a.comp e.symm.toRingHom = b := by
    rw [← ha, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id]
  obtain ⟨m, hm⟩ := exists_pdSubstitution (a := a) (b := b) (v := v) (w := v)
    e.toRingHom id (RingHom.id B) ha (fun _ => rfl)
  obtain ⟨l, hl⟩ := exists_pdSubstitution (a := b) (b := a) (v := v) (w := v)
    e.symm.toRingHom id (RingHom.id B) hb (fun _ => rfl)
  have h := hl.comp hm
  have k := hm.comp hl
  rw [RingEquiv.symm_toRingHom_comp_toRingHom] at h
  rw [RingEquiv.toRingHom_comp_symm_toRingHom] at k
  exact ⟨RingEquiv.ofRingHom m l (k.unique (.identity _)) (h.unique (.identity _)), hm⟩

end Polynomial

section Tensor
open ModuleCat ChartDescent AdicComparison
open scoped TensorProduct
attribute [local instance] finiteCartesian_isMonoidal

variable {C K : Type*} [Category* C] [Category* K]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {W : Kᵒᵖ ⥤ CommRingCat.{u}}
  (V : Kᵒᵖ ⥤ Cᵒᵖ) (p : V ⋙ R ⟶ W)
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "Tgt" => ObjectProperty.FullSubcategory (FiniteCartesian W)
local notation "F" => changeSystem V p

/-- Pointwise comparison on the tensor unit, with the given scalar maps. -/
@[expose] def changeSystemUnit : 𝟙_ Tgt ≅ (F).obj (𝟙_ Src) := by
  refine Iso.symm (ObjectProperty.isoMk _ (PresheafOfModules.isoMk
    (M₁ := ((F).obj (𝟙_ Src)).obj) (M₂ := (𝟙_ Tgt).obj)
    (fun i => (Functor.Monoidal.εIso (extendScalars (p.app i).hom)).symm) ?_))
  intro i j g
  apply ext_gen (p.app i).hom (M := ModuleCat.of (R.obj (V.obj i)) (R.obj (V.obj i)))
  intro x
  let a := (Functor.Monoidal.εIso (extendScalars (p.app j).hom)).inv
  exact (congrArg a (changeSystem_gen V p (𝟙_ Src) g x)).trans
    ((mul_one _).trans ((DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (p.naturality g)) x).trans (congrArg (W.map g) (mul_one _).symm)))

/-- Base change of the pointwise tensor, natural for all substitutions. -/
@[expose] def changeSystemTensor (M N : Src) :
    (F).obj M ⊗ (F).obj N ≅ (F).obj (M ⊗ N) := by
  refine Iso.symm (ObjectProperty.isoMk _ (PresheafOfModules.isoMk
    (M₁ := ((F).obj (M ⊗ N)).obj) (M₂ := ((F).obj M ⊗ (F).obj N).obj)
    (fun i => (Functor.Monoidal.μIso (extendScalars (p.app i).hom)
      (M.obj.obj (V.obj i)) (N.obj.obj (V.obj i))).symm) ?_))
  intro i j g
  apply ((extendRestrictScalarsAdj (p.app i).hom).homEquiv
    (M.obj.obj (V.obj i) ⊗ N.obj.obj (V.obj i)) _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  let a := (Functor.Monoidal.μIso (extendScalars (p.app j).hom)
    (M.obj.obj (V.obj j)) (N.obj.obj (V.obj j))).inv
  exact (congrArg a (changeSystem_gen V p (M ⊗ N) g
    (x ⊗ₜ[R.obj (V.obj i)] y))).trans
      (congrArg₂ (fun (m : ((F).obj M).obj.obj j) (n : ((F).obj N).obj.obj j) =>
        m ⊗ₜ[W.obj j] n) (changeSystem_gen V p M g x) (changeSystem_gen V p N g y)).symm

open Functor.LaxMonoidal

/-- Tensor coherence for simultaneous restriction and extension of scalars
follows chart by chart from coherence for scalar extension. -/
@[expose, instance_reducible] def changeSystemMonoidal : (F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := changeSystemUnit V p
      μIso := changeSystemTensor V p
      μIso_hom_natural_left := fun f X => ObjectProperty.hom_ext _
        (PresheafOfModules.hom_ext fun i =>
          μ_natural_left (extendScalars (p.app i).hom) (f.hom.app (V.obj i)) (X.obj.obj (V.obj i)))
      μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _
        (PresheafOfModules.hom_ext fun i =>
          μ_natural_right (extendScalars (p.app i).hom) (X.obj.obj (V.obj i)) (f.hom.app (V.obj i)))
      associativity := fun X Y Z => ObjectProperty.hom_ext _
        (PresheafOfModules.hom_ext fun i =>
          Functor.LaxMonoidal.associativity (extendScalars (p.app i).hom)
            (X.obj.obj (V.obj i)) (Y.obj.obj (V.obj i)) (Z.obj.obj (V.obj i)))
      left_unitality := fun X => ObjectProperty.hom_ext _
        (PresheafOfModules.hom_ext fun i =>
          left_unitality (extendScalars (p.app i).hom) (X.obj.obj (V.obj i)))
      right_unitality := fun X => ObjectProperty.hom_ext _
        (PresheafOfModules.hom_ext fun i =>
          right_unitality (extendScalars (p.app i).hom) (X.obj.obj (V.obj i))) }

/-- The transposition commutes with extension of scalars on modules. -/
theorem extension_symmetry {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (M N : ModuleCat.{u} A) :
    μ (extendScalars q) M N ≫ (extendScalars q).map (β_ M N).hom =
      (β_ ((extendScalars q).obj M) ((extendScalars q).obj N)).hom ≫ μ (extendScalars q) N M := by
  apply (cancel_epi (Functor.Monoidal.μIso (extendScalars q) M N).inv).mp
  apply (cancel_mono (Functor.Monoidal.μIso (extendScalars q) N M).inv).mp
  rw [← Category.assoc, Functor.Monoidal.μIso_inv, Functor.Monoidal.δ_μ, Category.id_comp,
    Category.assoc, Category.assoc, Functor.Monoidal.μIso_inv, Functor.Monoidal.μ_δ,
    Category.comp_id]
  apply ((extendRestrictScalarsAdj q).homEquiv (M ⊗ N) _).injective
  exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

/-- Scalar extension preserves the transposition of the two factors. -/
@[expose, instance_reducible] def changeSystemBraided : (F).Braided :=
  letI := changeSystemMonoidal V p
  { braided := fun M N => ObjectProperty.hom_ext _
      (PresheafOfModules.hom_ext fun i =>
        extension_symmetry (p.app i).hom (M.obj.obj (V.obj i)) (N.obj.obj (V.obj i))) }

end Tensor

section Etale

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Et" => PartII.Chapter2.Chart f
local notation "Iₑ" => PartII.Chapter2.Chart f × SimplexCategory

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Kernel of evaluation of the
reduced presentation on the given affine étale scheme. -/
@[expose] def etaleKernel (i : Iₑ) : Ideal (MvPolynomial (i.1.Variables i.2.len) (A ⧸ G.I)) :=
  RingHom.ker (MvPolynomial.eval₂Hom (chartScalars f i.1.U) (fun v => v.2.val))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Inverse limit for the
ideals n! J^[n] of the ordinary envelope. -/
@[expose] def etalePDRing (i : Iₑ) : CommRingCat.{u} :=
  CommRingCat.of (pdSystem (diagonalPD (etaleKernel f i)).object.dividedPowers).limit

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Simultaneous pullback of
sections and substitution of simplex positions over the original residue ring. -/
theorem etalePDMap_exists {i j : Iₑ} (g : i ⟶ j) :
    ∃ m : etalePDRing f i →+* etalePDRing f j,
      IsPDSubstitution (RingHom.id (A ⧸ G.I)) (PartII.Chapter2.Chart.substitute g.1 g.2) m :=
  exists_pdSubstitution (a := chartScalars f i.1.U) (b := chartScalars f j.1.U)
    (v := fun x : i.1.Variables i.2.len => x.2.val)
    (w := fun x : j.1.Variables j.2.len => x.2.val)
    (RingHom.id _) (PartII.Chapter2.Chart.substitute g.1 g.2)
    g.1.base.left.unop.hom (chartScalars_comp f g.1.base).symm (fun _ => rfl)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The completed PD diagram on
all affine étale presentations. Double opposites match the presheaf convention
of AdicCharts, since the given index arrows already point in the ring direction. -/
@[expose] def etaleCompletedPD : (Iₑ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} where
  obj i := etalePDRing f i.unop.unop
  map g := CommRingCat.ofHom (etalePDMap_exists f g.unop.unop).choose
  map_id i := CommRingCat.hom_ext ((etalePDMap_exists f (𝟙 i.unop.unop)).choose_spec.unique
    (.identity (etaleKernel f i.unop.unop)))
  map_comp g h := CommRingCat.hom_ext
    ((etalePDMap_exists f (g.unop.unop ≫ h.unop.unop)).choose_spec.unique
      ((etalePDMap_exists f h.unop.unop).choose_spec.comp
        (etalePDMap_exists f g.unop.unop).choose_spec))

variable (N : AllOrders.Normalized G) [Smooth f]
local notation "B" => completedCrystalSpace N f
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "Iₒ" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f)) × SimplexCategory

/-- The affine spectrum used by the small étale site for an affine open. -/
@[expose] def affineOpenChart (c : OpC) : X.AffineEtale :=
  haveI := c.affine.isOpenImmersion_fromSpec
  Scheme.AffineEtale.mk (R := Γ(X, c.U)) c.affine.fromSpec

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The two actions on functions
agree through the residue isomorphism. -/
theorem affineOpenChart_scalars (c : OpC) :
    (chartScalars f (affineOpenChart f N c)).comp (completedSpecialFibreEquiv N).toRingHom =
      openScalars (B).toBase c.U := by
  let g := (B).toBase
  let R := CommRingCat.of ((B).ring ⧸ (B).prism.I)
  have he := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top (Spec R)) c.affine le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at he
  have hl := chartScalars_map f (affineOpenChart f N c)
  have hc : (completedSpecialFibreEquiv N).toCommRingCatIso.hom ≫
      CommRingCat.ofHom (chartScalars f (affineOpenChart f N c)) =
      (Scheme.ΓSpecIso R).inv ≫ g.appLE ⊤ c.U le_top := by
    apply Spec.map_injective
    rw [Spec.map_comp, hl, Category.assoc]
    exact he.symm
  exact congrArg CommRingCat.Hom.hom hc

/-- Generation is invariant under transport of the coefficient ring. -/
theorem generators_of_residueEquiv {R S T ι : Type u} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S) (a : R →+* T) (b : S →+* T) (v : ι → T) (h : b.comp e.toRingHom = a)
    (hv : Function.Surjective (MvPolynomial.eval₂Hom a v)) :
    Function.Surjective (MvPolynomial.eval₂Hom b v) := by
  have he : (MvPolynomial.eval₂Hom b v).comp (MvPolynomial.map e.toRingHom) =
      MvPolynomial.eval₂Hom a v := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun h r
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  intro x
  obtain ⟨p, rfl⟩ := hv x
  exact ⟨_, RingHom.congr_fun he p⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. An open immersion with its
original list of generators, now regarded over A/I. -/
@[expose] def openToEtale : OpC ⥤ Et where
  obj c :=
    { U := affineOpenChart f N c
      V := c.V
      generates := generators_of_residueEquiv (completedSpecialFibreEquiv N) _ _ _
        (affineOpenChart_scalars f N c) c.generates }
  map {c d} g :=
    haveI := c.affine.isOpenImmersion_fromSpec
    haveI := d.affine.isOpenImmersion_fromSpec
    let h : c.Refines d := leOfHom g
    let b : affineOpenChart f N d ⟶ affineOpenChart f N c :=
      MorphismProperty.CostructuredArrow.homMk
        (op (X.presheaf.map (homOfLE h.subset).op)) trivial
        (c.affine.map_fromSpec d.affine (homOfLE h.subset).op)
    ⟨b, h.members⟩
  map_id _ := by
    apply PartII.Chapter2.Chart.Hom.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Opposite.op (X.presheaf.map_id _)
  map_comp _ _ := by
    apply PartII.Chapter2.Chart.Hom.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Opposite.op (X.presheaf.map_comp _ _)

/-- On open charts the only possible map of schemes is restriction.
In particular retaining labels is the same test in both categories. -/
theorem openToEtale_full {c d : OpC}
    (g : (openToEtale f N).obj c ⟶ (openToEtale f N).obj d) :
    ∃ h : c ⟶ d, (openToEtale f N).map h = g := by
  let b : Γ(X, c.U) ⟶ Γ(X, d.U) := g.base.left.unop
  have hw : Spec.map b ≫ c.affine.fromSpec = d.affine.fromSpec := by
    exact g.base.w.trans (Category.comp_id _)
  have h : d.U ≤ c.U := by
    intro x hx
    obtain ⟨y, hy⟩ := (d.affine.range_fromSpec.symm ▸ hx :
      x ∈ Set.range d.affine.fromSpec)
    rw [← hy, ← hw]
    exact (Set.ext_iff.mp c.affine.range_fromSpec _).mp ⟨Spec.map b y, rfl⟩
  have he : X.presheaf.map (homOfLE h).op = b := by
    apply Spec.map_injective
    exact (cancel_mono c.affine.fromSpec).mp
      ((c.affine.map_fromSpec d.affine _).trans hw.symm)
  have r : c.Refines d := ⟨h, fun v hv => by
    rw [he]
    exact g.labels v hv⟩
  refine ⟨homOfLE r, PartII.Chapter2.Chart.Hom.ext ?_⟩
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact congrArg Opposite.op he

/-- The inclusion of open presentations is fully faithful. -/
@[expose] def openToEtaleFullyFaithful : (openToEtale f N).FullyFaithful where
  preimage g := (openToEtale_full f N g).choose
  map_preimage g := (openToEtale_full f N g).choose_spec
  preimage_map _ := Subsingleton.elim _ _

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Over a prescribed affine
open, every point of its inverse image has an affine open neighbourhood
with a presentation refining both lists. This works for arbitrary étale
charts, including those whose image lies in no single affine open. -/
theorem etale_local_refinement (Y : Et) (c : OpC) (x : Spec Y.U.left.unop)
    (hx : Y.U.hom x ∈ c.U) :
    ∃ (Z : Et) (g : Y ⟶ Z) (_ : (openToEtale f N).obj c ⟶ Z),
      IsOpenImmersion (Spec.map g.base.left.unop) ∧
        x ∈ Set.range (Spec.map g.base.left.unop) := by
  classical
  obtain ⟨S, j, hj, hmem, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := Y.U.hom ⁻¹ᵁ c.U) (x := x) hx
  have hY : Etale Y.U.hom := Y.U.prop
  have h : Set.range (j ≫ Y.U.hom) ⊆ Set.range c.affine.fromSpec := by
    rw [c.affine.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hsub (Set.mem_range_self y)
  let k := IsOpenImmersion.lift c.affine.fromSpec (j ≫ Y.U.hom) h
  let U := Scheme.AffineEtale.mk (R := S) (j ≫ Y.U.hom)
  let a : U ⟶ Y.U := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage j))
    trivial (by change Spec.map (Spec.preimage j) ≫ Y.U.hom = j ≫ Y.U.hom
                rw [Spec.map_preimage])
  let W := (openToEtale f N).obj c
  let b : U ⟶ W.U := MorphismProperty.CostructuredArrow.homMk (op (Spec.preimage k))
    trivial (by
      change Spec.map (Spec.preimage k) ≫ c.affine.fromSpec = j ≫ Y.U.hom
      rw [Spec.map_preimage]
      exact IsOpenImmersion.lift_fac _ _ h)
  obtain ⟨V, hv⟩ : ∃ V : Finset U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop)) := by
    obtain ⟨L, hl⟩ := PartII.Chapter2.exists_chart (f := f) U
    exact hl ▸ (show ∃ V : Finset L.U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f L.U) (Subtype.val : V → L.U.left.unop)) from
        ⟨L.V, L.generates⟩)
  let V' := V ∪ (Y.V.image a.left.unop ∪ W.V.image b.left.unop)
  have hV : V ⊆ V' := Finset.subset_union_left
  have hv' : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V' → U.left.unop)) := by
    intro y
    obtain ⟨z, rfl⟩ := hv y
    exact ⟨MvPolynomial.rename (fun v : V => (⟨v.1, hV v.2⟩ : V')) z,
      MvPolynomial.eval₂Hom_rename _ _ _ _⟩
  refine ⟨⟨U, V', hv'⟩, ⟨a, fun v hv => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))⟩,
    ⟨b, fun v hv => Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩, ?_⟩
  change IsOpenImmersion (Spec.map (Spec.preimage j)) ∧ x ∈ Set.range (Spec.map (Spec.preimage j))
  rw [Spec.map_preimage]
  exact ⟨hj, hmem⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Retain every simplex
operator when including the affine open presentations. -/
@[expose] def openSimplex : Iₒ ⥤ Iₑ :=
  (openToEtale f N).prod (𝟭 SimplexCategory)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Transport of an ordinary
PD diagonal through the special fibre isomorphism at all orders. -/
theorem openPDEquiv_exists (i : Iₒ) :
    ∃ m : i.1.completedPD i.2.len ≃+* etalePDRing f ((openSimplex f N).obj i),
      IsPDSubstitution (completedSpecialFibreEquiv N).toRingHom id m.toRingHom :=
  pdSubstitution_equiv (completedSpecialFibreEquiv N) (affineOpenChart_scalars f N i.1)
    (fun v : Fin (i.2.len + 1) × i.1.V => v.2.val)

private theorem etb321_open_map {i j : Iₒ} (g : i ⟶ j) :
    IsPDSubstitution (RingHom.id ((B).ring ⧸ (B).prism.I))
      (PartII.Chapter2.Chart.substitute ((openToEtale f N).map g.1) g.2)
      (DiagonalChart.completedPDMap (leOfHom g.1) g.2) := by
  have h := (DiagonalChart.pdMap_exists (leOfHom g.1) g.2).exists.choose_spec
  refine ⟨_, h.1, fun r => ?_, fun x => ?_, rfl⟩
  · exact (RingHom.congr_fun h.2 (MvPolynomial.C r)).trans
      (congrArg (j.1.pdEnvelope j.2.len).algebraMap.toRingHom (MvPolynomial.rename_C _ r))
  · exact (RingHom.congr_fun h.2 (MvPolynomial.X x)).trans
      (congrArg (j.1.pdEnvelope j.2.len).algebraMap.toRingHom (MvPolynomial.rename_X _ x))

/-- Change of constants commutes with every chart and simplex substitution. -/
theorem openPDEquiv_natural {i j : Iₒ} (g : i ⟶ j) :
    (openPDEquiv_exists f N j).choose.toRingHom.comp
      (DiagonalChart.completedPDMap (leOfHom g.1) g.2) =
    (etalePDMap_exists f ((openSimplex f N).map g)).choose.comp
      (openPDEquiv_exists f N i).choose.toRingHom :=
  ((openPDEquiv_exists f N j).choose_spec.comp (etb321_open_map f N g)).unique
    ((etalePDMap_exists f ((openSimplex f N).map g)).choose_spec.comp
      (openPDEquiv_exists f N i).choose_spec)

variable (D : AdicCharts (completedCrystalSpace N f))
local notation "FstPD" => (Functor.op (Functor.op (adicFirst (completedCrystalSpace N f))) ⋙ AdicCharts.rings D)
local notation "Rest" => (Functor.op (Functor.op (openSimplex f N)) ⋙ etaleCompletedPD f)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The entire first adic
diagram identifies with the restriction of the original PD diagram. -/
@[expose] def openPDComparison : ((adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings) ≅
    ((openSimplex f N).op.op ⋙ etaleCompletedPD f) := by
  refine NatIso.ofComponents (fun i =>
    ((D.fibre i.unop.unop).trans (openPDEquiv_exists f N i.unop.unop).choose).toCommRingCatIso) ?_
  intro i j g
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (congrArg (openPDEquiv_exists f N j.unop.unop).choose
    (RingHom.congr_fun (D.fibre_naturality g.unop.unop) x)).trans
      (RingHom.congr_fun (openPDEquiv_natural f N g.unop.unop) (D.fibre i.unop.unop x))

attribute [local instance] finiteCartesian_isMonoidal

local notation "Cart" => ObjectProperty.FullSubcategory (FiniteCartesian (etaleCompletedPD f))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. All finite projective
cartesian systems, without a requirement to lift to the adic tower. -/
@[expose] def EtaleStratified (_N : AllOrders.Normalized G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :=
  ObjectProperty.FullSubcategory (FiniteCartesian (etaleCompletedPD f))

instance instEtaleStratifiedCategory : Category (EtaleStratified N f) :=
  inferInstanceAs (Category Cart)

instance instEtaleStratifiedMonoidal : MonoidalCategory (EtaleStratified N f) :=
  inferInstanceAs (MonoidalCategory Cart)

instance instEtaleStratifiedSymmetric : SymmetricCategory (EtaleStratified N f) :=
  inferInstanceAs (SymmetricCategory Cart)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Restrict to affine opens,
then extend scalars along the inverse comparison of the first fibre. -/
@[expose] def etaleToOpen (N : AllOrders.Normalized G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (D : AdicCharts (completedCrystalSpace N f)) :
    EtaleStratified N f ⥤ ObjectProperty.FullSubcategory
      (FiniteCartesian ((adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings)) :=
  AdicComparison.changeSystem (R := etaleCompletedPD f)
    (W := (adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings)
    (openSimplex f N).op.op (openPDComparison f N D).inv

/-- The change of residue ring is an equivalence on all cartesian modules.
This leaves exactly restriction of the indexing category to check. -/
theorem etaleToOpen_isEquivalence_iff :
    (etaleToOpen N f D).IsEquivalence ↔
      (AdicComparison.res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence := by
  let E := (openPDComparison f N D).symm
  let U := (openSimplex f N).op.op
  let V := AdicComparison.res (openSimplex f N).op (etaleCompletedPD f)
  let H := AdicComparison.changeSystem (𝟭 _) (R := Rest) (W := FstPD) E.hom
  have hH : H.IsEquivalence := AdicComparison.change_iso E
  obtain ⟨a⟩ := AdicComparison.change_comp U (R := etaleCompletedPD f) (W := Rest)
    (𝟙 (Rest)) (𝟭 _) (T := FstPD) E.hom E.hom (fun _ => rfl)
  obtain ⟨b⟩ := AdicComparison.change_res (openSimplex f N).op (etaleCompletedPD f)
    (𝟭 _) (S := etaleCompletedPD f) (𝟙 _)
  let c := Functor.isoWhiskerRight (AdicComparison.change_id (etaleCompletedPD f)).some V
  let e : etaleToOpen N f D ≅ V ⋙ H := a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  rw [Functor.isEquivalence_iff_of_iso e]
  change (V ⋙ H).IsEquivalence ↔ V.IsEquivalence
  constructor
  · intro h; exact Functor.isEquivalence_of_comp_right V H
  · intro h; exact (V.asEquivalence.trans H.asEquivalence).isEquivalence_functor

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The restriction functor
preserves pointwise tensor products, the unit, and symmetry. -/
@[expose, instance_reducible] def etaleToOpenBraided : (etaleToOpen N f D).Braided :=
  changeSystemBraided (R := etaleCompletedPD f) (W := FstPD)
    (openSimplex f N).op.op (openPDComparison f N D).inv

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Evaluate on X by
restricting all simplex degrees to opens, applying the inverse Taylor
equivalence, and restoring the original scalars on the connection. -/
@[expose] def etaleEvaluation (hc : G.IsICrystalline) :
    EtaleStratified N f ⥤ UncompletedTaylorBundle N f :=
  etaleToOpen N f D ⋙ (uncompletedTaylorModel N f hc D).equivalence.inverse ⋙ fromCompleted N f

/-- Evaluation on X preserves and reflects the identity test after
restriction. This tests maps between any two identified lifts, without
assuming effective descent of the lifts. -/
theorem etaleEvaluation_identity_iff (hc : G.IsICrystalline) {T T' : EtaleStratified N f}
    {M : UncompletedTaylorBundle N f} (g : T ⟶ T')
    (a : (etaleEvaluation f N D hc).obj T ≅ M)
    (b : (etaleEvaluation f N D hc).obj T' ≅ M) :
    (etaleEvaluation f N D hc).map g ≫ b.hom = a.hom ↔
      (etaleToOpen N f D).map g =
        ((uncompletedBundleEquivalence N f).trans
          (uncompletedTaylorModel N f hc D).equivalence).inverse.preimage (a.hom ≫ b.inv) := by
  let E := (uncompletedBundleEquivalence N f).trans
    (uncompletedTaylorModel N f hc D).equivalence
  change E.inverse.map ((etaleToOpen N f D).map g) ≫ b.hom = a.hom ↔
    (etaleToOpen N f D).map g = E.inverse.preimage (a.hom ≫ b.inv)
  rw [← E.inverse.map_injective.eq_iff, E.inverse.map_preimage]
  exact (Iso.eq_comp_inv b).symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Given effective descent
for restriction of the index category, the composite Taylor equivalence
has inverse evaluation on X. The descent hypothesis is explicit. -/
@[expose] def etaleTaylorModelOfDescent (hc : G.IsICrystalline)
    (h : (AdicComparison.res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence) :
    UncompletedTaylorBundle N f ≌ EtaleStratified N f :=
  letI := (etaleToOpen_isEquivalence_iff f N D).mpr h
  ((uncompletedBundleEquivalence N f).trans
    (uncompletedTaylorModel N f hc D).equivalence).trans (etaleToOpen N f D).asEquivalence.symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Reduction of existence and
uniqueness over the identity to effective descent of cartesian systems. -/
theorem etale_taylorFibre_exists_unique_of_descent (hc : G.IsICrystalline)
    (h : (AdicComparison.res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence)
    (M : UncompletedTaylorBundle N f) :
    ∃ T : EtaleStratified N f, ∃ a : (etaleEvaluation f N D hc).obj T ≅ M,
      ∀ (T' : EtaleStratified N f) (b : (etaleEvaluation f N D hc).obj T' ≅ M),
        ∃! e : T ≅ T', (etaleEvaluation f N D hc).map e.hom ≫ b.hom = a.hom := by
  let E := etaleTaylorModelOfDescent f N D hc h
  let V := etaleEvaluation f N D hc
  have : V.IsEquivalence := E.isEquivalence_inverse
  let T := E.functor.obj M
  let a : V.obj T ≅ M := (E.unitIso.app M).symm
  refine ⟨T, a, fun T' b => ?_⟩
  let u := a ≪≫ b.symm
  refine ⟨V.preimageIso u, ?_, fun z hz => ?_⟩
  · exact (Iso.eq_comp_inv b).mp (V.map_preimage u.hom)
  · apply Iso.ext
    apply V.map_injective
    exact ((Iso.eq_comp_inv b).mpr hz).trans (V.map_preimage u.hom).symm

open Monoidal Functor.LaxMonoidal

private theorem etb321_compose {C K L : Type*} [Category* C] [Category* K] [Category* L]
    [MonoidalCategory C] [MonoidalCategory K] [MonoidalCategory L]
    [SymmetricCategory C] [SymmetricCategory K] [SymmetricCategory L]
    (a : C ≌ K) (e : L ≌ K) [a.functor.Braided] [a.inverse.Braided] [a.IsMonoidal]
    [e.functor.Braided] :
    let t := a.trans e.symm
    ∃ (b : t.functor.Braided) (c : t.inverse.Braided),
      @Equivalence.IsMonoidal _ _ _ _ _ _ t b.toMonoidal c.toMonoidal := by
  let := e.inverseMonoidal
  have he : e.IsMonoidal := inferInstance
  let _ : e.inverse.Braided := by
    refine { braided := ?_ }
    intro X Y
    apply e.functor.map_injective
    apply (cancel_mono (e.counitIso.hom.app (Y ⊗ X))).mp
    have h : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
        e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
      e.counitIso.hom.naturality (β_ X Y).hom
    erw [Functor.map_comp, e.functor.map_comp (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom
      (μ e.inverse Y X), Category.assoc, h, ← Category.assoc,
      e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Category.assoc,
      BraidedCategory.braiding_naturality (e.counitIso.hom.app X) (e.counitIso.hom.app Y),
      Category.assoc, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
      Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rfl
  exact ⟨inferInstanceAs (a.functor ⋙ e.inverse).Braided,
    inferInstanceAs (e.functor ⋙ a.inverse).Braided, Equivalence.isMonoidal_trans a e.symm⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Reduction of the symmetric
monoidal equivalence to descent of the underlying category. The source
uses the tensor and unit of uncompletedTensor_nabla and uncompletedUnit_nabla.
No tensor hypothesis on the extension from opens is needed. -/
theorem etale_taylorModel_symmetricMonoidalEquivalence_of_descent (hc : G.IsICrystalline)
    (h : (AdicComparison.res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence) :
    let F := uncompletedTaylorModel N f hc D
    let E := uncompletedBundleEquivalence N f
    letI := F.monoidal
    letI := F.symmetric
    letI := transport E.symm
    letI : SymmetricCategory (UncompletedTaylorBundle N f) :=
      Transported.instSymmetricCategory E.symm
    let t := etaleTaylorModelOfDescent f N D hc h
    ∃ (b : t.functor.Braided) (c : t.inverse.Braided),
      @Equivalence.IsMonoidal _ _ _ _ _ _ t b.toMonoidal c.toMonoidal := by
  let F := uncompletedTaylorModel N f hc D
  let E := uncompletedBundleEquivalence N f
  let := F.monoidal
  let := F.symmetric
  let _ : F.equivalence.functor.Braided := F.braided
  let := F.inverseSymmetry
  let := transport E.symm
  let _ : SymmetricCategory (UncompletedTaylorBundle N f) :=
    Transported.instSymmetricCategory E.symm
  let _ : E.functor.Braided :=
    show (equivalenceTransported E.symm).inverse.Braided from inferInstance
  let _ : E.inverse.Braided :=
    show (equivalenceTransported E.symm).functor.Braided from inferInstance
  let _ : (E.trans F.equivalence).functor.Braided :=
    inferInstanceAs (E.functor ⋙ F.equivalence.functor).Braided
  let _ : (E.trans F.equivalence).inverse.Braided :=
    inferInstanceAs (F.equivalence.inverse ⋙ E.inverse).Braided
  have : (E.trans F.equivalence).IsMonoidal :=
    (uncompleted_taylorModel_symmetricMonoidalEquivalence N f hc D).2
  have := (etaleToOpen_isEquivalence_iff f N D).mpr h
  let e := (etaleToOpen N f D).asEquivalence
  let _ : e.functor.Braided := etaleToOpenBraided f N D
  obtain ⟨b, c, hb⟩ := etb321_compose (E.trans F.equivalence) e
  exact ⟨b, c, hb⟩

end Etale

section Witness
open Polynomial

private theorem etb321_cover :
    let U := PrimeSpectrum.basicOpen (X : Polynomial ℤ)
    let V := PrimeSpectrum.basicOpen (1 - X : Polynomial ℤ)
    U ≠ ⊤ ∧ V ≠ ⊤ ∧ U ⊔ V = ⊤ := by
  intro U V
  let p (n : ℤ) : PrimeSpectrum (Polynomial ℤ) :=
    ⟨RingHom.ker (evalRingHom n), RingHom.ker_isPrime _⟩
  refine ⟨fun h => ?_, fun h => ?_, top_unique fun x _ => ?_⟩
  · have hm : p 0 ∈ U := h.symm ▸ (show p 0 ∈ (⊤ : TopologicalSpace.Opens _) from trivial)
    exact hm (show X ∈ RingHom.ker (evalRingHom (0 : ℤ)) by simp [RingHom.mem_ker])
  · have hm : p 1 ∈ V := h.symm ▸ (show p 1 ∈ (⊤ : TopologicalSpace.Opens _) from trivial)
    exact hm (show 1 - X ∈ RingHom.ker (evalRingHom (1 : ℤ)) by simp [RingHom.mem_ker])
  · by_cases hx : X ∈ x.asIdeal
    · right
      intro hy
      have h1 : (1 : Polynomial ℤ) ∈ x.asIdeal := by
        simpa only [sub_add_cancel] using x.asIdeal.add_mem hy hx
      exact x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.mpr h1)
    · exact Or.inl hx

/-- Paper: Complete Example II.1.2.2.1, p. 141 and Theorem II.3.4.1.3,
p. 183. On the line over the incomplete cyclotomic prism the two proper
affine étale charts D(t), D(1-t) cover. The unit is cartesian over the full
diagram and the original structure sheaf has nonzero differential. -/
theorem etale_taylorBridge_witness :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      (∀ n, G.J n = Ideal.span {cyclotomic n ℤ}) ∧
      G.I = Ideal.span {X - 1} ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (_ : G.IsICrystalline)
        (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
      let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
        Spec.map e.toCommRingCatIso.hom
      ∃ hg : Smooth g,
        letI := hg
        ∃ (D : AdicCharts (completedCrystalSpace N g))
          (c d : DiagonalChart (completedCrystalSpace N g).toBase),
          c.U = PrimeSpectrum.basicOpen (X : Polynomial ℤ) ∧
          d.U = PrimeSpectrum.basicOpen (1 - X : Polynomial ℤ) ∧
          c.U ≠ ⊤ ∧ d.U ≠ ⊤ ∧ c.U ⊔ d.U = ⊤ ∧
          Set.range ((openToEtale g N).obj c).U.hom ∪
            Set.range ((openToEtale g N).obj d).U.hom = Set.univ ∧
          Nonempty (EtaleStratified N g) ∧
          ∃ a : GlobalCris.Chart (uncompletedSituation g), a.U.1 = ⊤ ∧ a.V.1 = ⊤ ∧
            ∃ r : a.base.R,
              ((fromCompleted N g).obj (TaylorModel.unit D)).conn.nabla a r ≠ 0 := by
  obtain ⟨G, hJ, _, hI, hi, N, hc, e, hf, hg, _, D, _, _, _, h⟩ :=
    uncompleted_taylorBridge_witness
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫
    Spec.map e.toCommRingCatIso.hom
  let Y := completedCrystalSpace N g
  have : Smooth Y.toBase := Y.smooth
  obtain ⟨c, h₁⟩ := diagonalChart_exists Y.normalization (f := Y.toBase) _
    (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (Polynomial ℤ)) X)
  obtain ⟨d, h₂⟩ := diagonalChart_exists Y.normalization (f := Y.toBase) _
    (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (Polynomial ℤ)) (1 - X))
  refine ⟨G, hJ, hI, hi, N, hc, e, hg, D, c, d, h₁, h₂, ?_, ?_, ?_, ?_, ?_, h⟩
  · rw [h₁]
    exact etb321_cover.1
  · rw [h₂]
    exact etb321_cover.2.1
  · rw [h₁, h₂]
    exact etb321_cover.2.2
  · change Set.range c.affine.fromSpec ∪ Set.range d.affine.fromSpec = Set.univ
    rw [c.affine.range_fromSpec, d.affine.range_fromSpec]
    have ht : c.U ⊔ d.U = ⊤ := by
      rw [h₁, h₂]
      exact etb321_cover.2.2
    exact congrArg (fun U : Y.scheme.Opens => (U : Set Y.scheme)) ht
  · exact ⟨show ObjectProperty.FullSubcategory (FiniteCartesian (etaleCompletedPD g)) from
      ⟨_, finiteCartesian_unit _⟩⟩

end Witness

section Effectivity
open CategoryTheory.Limits ChartDescent ModuleCat AdicComparison AdicComparison.Tower
attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

-- Apply the finite projective lifting argument of TaylorLifts.Taylor to
-- the vertical maps in an arbitrary diagram, with nil transition kernels.
private theorem etb321_effective {D : ℕᵒᵖ ⥤ CommRingCat.{u}} (c : Cone D) (hc : IsLimit c)
    (hn : ∀ k : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ k)).op).hom ∧
      RingHom.ker (D.map (homOfLE (Nat.le_succ k)).op).hom ≤ nilradical (D.obj (op (k+1)))) :
    let S := fun k : ℕ => D.obj (op k)
    let q := fun k : ℕ => (show c.pt →+* S k from (c.π.app (op k)).hom)
    let s := fun k : ℕ => (D.map (homOfLE (Nat.le_succ k)).op).hom
    ∀ (M : ∀ k, ModuleCat.{u} (S k)) (t : ∀ k, M (k+1) ⟶ (restrictScalars (s k)).obj (M k)),
      (∀ k, Module.Finite (S k) (M k) ∧ Module.Projective (S k) (M k)) →
      (∀ k, IsIso (((extendRestrictScalarsAdj (s k)).homEquiv _ _).symm (t k))) →
      ∃ P : ModuleCat.{u} c.pt, (Module.Finite c.pt P ∧ Module.Projective c.pt P) ∧
        ∃ e : ∀ k, (extendScalars (q k)).obj P ≅ M k, ∀ k (x : P),
          t k ((e (k+1)).hom (gen (q (k+1)) x)) = (e k).hom (gen (q k) x) := by
  intro S q s M t hf ht
  let N (k : ℕ) : ModuleCat.{u} c.pt := (restrictScalars (q k)).obj (M k)
  let r (k : ℕ) : N (k+1) ⟶ N k :=
    ModuleCat.ofHom (X := N (k+1)) (Y := N k)
      { toFun := t k
        map_add' := map_add (t k).hom
        map_smul' z x := by
          show t k (q (k+1) z • x) = q k z • t k x
          exact ((t k).hom.map_smul (q (k+1) z) (show M (k+1) from x)).trans
            (congrArg (fun a : S k => a • t k x)
              (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ k)).op) z)) }
  let K := Functor.ofOpSequence (X := N) r
  let act (k : ℕ) : Module (S k) (K.obj (op k)) := (M k).isModule
  have scalar (k : ℕ) :
      letI := act k
      letI := (q k).toAlgebra
      IsScalarTower c.pt (S k) (K.obj (op k)) := by
    let _ := act k
    let _ := (q k).toAlgebra
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have step (k : ℕ) (x : K.obj (op (k+1))) :
      t k x = K.map (homOfLE (Nat.le_succ k)).op x := by
    rw [show K.map (homOfLE (Nat.le_succ k)).op = r k from
      Functor.ofOpSequence_map_homOfLE_succ (X := N) r k]
    rfl
  have flat (k : ℕ) : Module.Finite (S k) (M k) ∧ Module.Flat (S k) (M k) :=
    let _ := (hf k).2
    ⟨(hf k).1, Module.Flat.of_projective⟩
  obtain ⟨hfin, hproj, hlim⟩ :=
    finiteProjective_limit_of_finiteFlat_of_isBaseChange D c hc K act scalar t step hn
      (hf 0) flat (fun k => DiagonalChart.scalar_extension_tmul (s k) (t k) (ht k))
  choose e he using hlim
  let a (k : ℕ) : (extendScalars (q k)).obj (limit K) ≅ M k := (e k).toModuleIso
  have ha (k : ℕ) (x : (limit K : ModuleCat.{u} c.pt)) :
      (a k).hom (gen (q k) x) = limit.π K (op k) x :=
    (he k (1 : S k) x).trans (one_smul (S k) (show M k from limit.π K (op k) x))
  refine ⟨limit K, ⟨hfin, hproj⟩, a, fun k x => ?_⟩
  exact (congrArg (t k) (ha (k+1) x)).trans ((step k _).trans
    ((DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (limit.w K (homOfLE (Nat.le_succ k)).op)) x).trans (ha k x).symm))

variable {C : Type*} [Category* C]
  {R : Cᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {W : (C × ℕᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
  (p : (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op ⋙ R ⟶ W)

local notation "Proj" => π (R := R) (W := W) p
local notation "Base" i:arg => R.obj (op (op i))
local notation "Lvl" i:arg k:arg => W.obj (idx i k)

private theorem etb321_tower
    (lim : ∀ i, ScalarLimit (A := Base i) (B := fun k => Lvl i k) (Proj i))
    (hnil : ∀ i k, RingHom.ker (W.map (vert i k)).hom ≤ nilradical (Lvl i (k+1))) :
    (changeSystem (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op p).IsEquivalence := by
  apply Tower.effective p lim
  intro F i
  let v {m n : ℕ} (h : n ≤ m) : idx i m ⟶ idx i n :=
    (show (i, OrderDual.toDual m) ⟶ (i, OrderDual.toDual n)
      from (𝟙 i, homOfLE h)).op.op
  let D : ℕᵒᵖ ⥤ CommRingCat.{u} :=
    { obj := fun n => Lvl i n.unop
      map := fun f => W.map (v (leOfHom f.unop))
      map_id := fun _ => W.map_id _
      map_comp := fun f g => by
        rw [← W.map_comp]
        apply congrArg W.map
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _) }
  have comm {n m : ℕ} (h : n ≤ m) (x : Base i) :
      W.map (v h) (Proj i m x) = Proj i n x :=
    (ConcreteCategory.congr_hom (p.naturality (v h)).symm x).trans
      (congrArg (Proj i n) (ConcreteCategory.congr_hom (R.map_id _) x))
  let c : Cone D := ⟨Base i, fun n => p.app (idx i n.unop), fun _ _ f =>
    (Category.id_comp _).trans (CommRingCat.hom_ext (RingHom.ext (comm (leOfHom f.unop))).symm)⟩
  have hc : Nonempty (IsLimit c) := by
    refine Nonempty.map (fun t => isLimitOfReflects (forget CommRingCat) (c := c) t) ?_
    apply (Types.isLimit_iff _).mpr
    intro s hs
    choose z hz using fun k => (lim i).onto k (s (op k))
    obtain ⟨x,hx,hu⟩ := (lim i).glue z (fun k => (comm (Nat.le_succ k) _).symm.trans
      ((congrArg (W.map (vert i k)) (hz (k+1))).trans
        ((hs (homOfLE (Nat.le_succ k)).op).trans (hz k).symm)))
    exact ⟨x, fun n => (hx n.unop).trans (hz _), fun y hy =>
      hu y (fun k => (hy (op k)).trans (hz k).symm)⟩
  have hs (k : ℕ) : Function.Surjective (W.map (vert i k)).hom := by
    intro y
    obtain ⟨x,rfl⟩ := (lim i).onto k y
    exact ⟨_, comm (Nat.le_succ k) x⟩
  obtain ⟨M,hM,e,he⟩ := etb321_effective c hc.some (fun k => ⟨hs k, hnil i k⟩)
    (fun k => F.obj.obj (idx i k)) (fun k => F.obj.map (vert i k))
    (fun k => F.property.1 (idx i k)) (fun k => by
      have h := F.property.2 (vert i k)
      rw [chartPullback_eq] at h
      exact h)
  exact ⟨⟨M,hM,e,he⟩⟩

end Effectivity

section FiniteOrders
open AdicComparison AdicComparison.Tower
open scoped Pointwise

private theorem etb321_limit {R : Type u} [CommRing R] (F : System R) :
    ScalarLimit (A := CommRingCat.of F.limit)
      (B := fun n => CommRingCat.of (R ⧸ F.level (n+1)))
      (fun n => (Pi.evalRingHom (fun j => R ⧸ F.level j) (n+1)).comp F.limit.subtype) := by
  constructor
  · intro n y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := F.level (n+1)) y
    exact ⟨F.of z,rfl⟩
  intro z hz
  let y : ∀ k, R ⧸ F.level k
    | 0 => (z 0).val 0
    | k+1 => (z k).val (k+1)
  have h : y ∈ F.limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    rintro (_ | k)
    · exact F.compat (z 0) (Nat.le_succ 0)
    exact (F.compat (z (k+1)) (Nat.le_succ (k+1))).trans (hz k)
  refine ⟨⟨y,h⟩, fun _ => rfl, fun x hx => Subtype.ext (funext ?_)⟩
  rintro (_ | k)
  · exact (F.compat x (Nat.le_succ 0)).symm.trans
      ((congrArg (F.step 0) (hx 0)).trans (F.compat (z 0) (Nat.le_succ 0)))
  · exact hx k

private theorem etb321_nil (D : DividedPowerRing.{u}) (n : ℕ) :
    let F := pdSystem D.dividedPowers
    RingHom.ker (F.step (n+1)) ≤ nilradical (D ⧸ F.level (n+2)) := by
  intro F x hx
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hz : z ∈ F.level (n+1) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)
  have hi : z ∈ D.ideal :=
    (truncationIdeal_isSubDPIdeal D ⟨(n+1).factorial, Nat.factorial_pos _⟩
      (n.succPNat)).isSubideal hz
  refine mem_nilradical.mpr ⟨n+2, ?_⟩
  rw [← map_pow, ← D.dividedPowers.factorial_mul_dpow_eq_pow hi]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.smul_mem_pointwise_smul _ _ _
    (D.dividedPowers.dpow_mem_pdFiltration hi))

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Iₑ" => PartII.Chapter2.Chart f × SimplexCategory
local notation "Jₑ" => (PartII.Chapter2.Chart f × SimplexCategory) × ℕᵒᵈ
local notation:max "PD[" i "]" => DividedPowerEnvelope.object (diagonalPD (etaleKernel f i))
local notation:max "Fil[" i "]" => pdSystem (DividedPowerRing.dividedPowers PD[i])

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The positive factorial
quotients of an étale presentation, with index zero denoting order one. -/
@[expose] def etaleFactorialRing (i : Jₑ) : CommRingCat.{u} :=
  CommRingCat.of (PD[i.1] ⧸ (Fil[i.1]).level (OrderDual.ofDual i.2 + 1))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Projection to one quotient
of the completed PD envelope. -/
@[expose] def etaleFactorialProj (i : Jₑ) : etalePDRing f i.1 →+* etaleFactorialRing f i :=
  (Pi.evalRingHom (fun j => PD[i.1] ⧸ (Fil[i.1]).level j)
    (OrderDual.ofDual i.2 + 1)).comp (Fil[i.1]).limit.subtype

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Substitutions commute with
reduction, allowing a simultaneous drop of order. -/
theorem etaleFactorialMap_exists {i j : Jₑ} (g : i ⟶ j) :
    ∃! m : etaleFactorialRing f i →+* etaleFactorialRing f j,
      ∀ x, m (etaleFactorialProj f i x) =
        etaleFactorialProj f j ((etalePDMap_exists f g.1).choose x) := by
  obtain ⟨k,hk,_,_,h⟩ := (etalePDMap_exists f g.1).choose_spec
  let n := OrderDual.ofDual j.2 + 1
  have hl : n ≤ OrderDual.ofDual i.2 + 1 := Nat.succ_le_succ (leOfHom g.2)
  let m := (Ideal.quotientMap _ k (pd_le hk n)).comp (Ideal.Quotient.factor ((Fil[i.1]).anti hl))
  have hm (x) : m (etaleFactorialProj f i x) =
      etaleFactorialProj f j ((etalePDMap_exists f g.1).choose x) := by
    rw [h]
    exact congrArg (Ideal.quotientMap _ k (pd_le hk n)) ((Fil[i.1]).compat x hl)
  refine ⟨m, hm, fun l hl' => RingHom.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (etb321_limit (Fil[i.1])).onto (OrderDual.ofDual i.2) y
  exact (hl' x).trans (hm x).symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Simultaneous finite PD
diagram with all chart arrows, simplex maps and transitions in order. -/
@[expose] def etaleFactorialPD : (Jₑ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} where
  obj i := etaleFactorialRing f i.unop.unop
  map t := CommRingCat.ofHom (etaleFactorialMap_exists f t.unop.unop).choose
  map_id i := by
    apply CommRingCat.hom_ext
    symm
    refine (etaleFactorialMap_exists f (𝟙 i.unop.unop)).unique ?_
      (etaleFactorialMap_exists f (𝟙 i.unop.unop)).choose_spec.1
    intro x
    exact congrArg (etaleFactorialProj f i.unop.unop)
      (ConcreteCategory.congr_hom ((etaleCompletedPD f).map_id (op (op i.unop.unop.1))).symm x)
  map_comp {i j l} g h := by
    apply CommRingCat.hom_ext
    symm
    refine (etaleFactorialMap_exists f (g ≫ h).unop.unop).unique ?_
      (etaleFactorialMap_exists f (g ≫ h).unop.unop).choose_spec.1
    intro x
    exact (congrArg (etaleFactorialMap_exists f h.unop.unop).choose
      ((etaleFactorialMap_exists f g.unop.unop).choose_spec.1 x)).trans
        (((etaleFactorialMap_exists f h.unop.unop).choose_spec.1 _).trans
          (congrArg (etaleFactorialProj f l.unop.unop) (ConcreteCategory.congr_hom
            ((etaleCompletedPD f).map_comp g.unop.unop.1.op.op h.unop.unop.1.op.op).symm x)))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The compatible quotient maps. -/
@[expose] def etaleProjection :
    (CategoryTheory.Prod.fst (Iₑ) ℕᵒᵈ).op.op ⋙ etaleCompletedPD f ⟶ etaleFactorialPD f where
  app i := CommRingCat.ofHom (etaleFactorialProj f i.unop.unop)
  naturality _ _ t := CommRingCat.hom_ext (RingHom.ext fun x =>
    ((etaleFactorialMap_exists f t.unop.unop).choose_spec.1 x).symm)

private theorem etb321_step (i : Iₑ) (n : ℕ) :
    ((etaleFactorialPD f).map (vert i n)).hom = (Fil[i]).step (n+1) := by
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := (etb321_limit (Fil[i])).onto (n+1) x
  exact ((etaleFactorialMap_exists f (vert i n).unop.unop).choose_spec.1 z).trans
    ((congrArg (etaleFactorialProj f (i, OrderDual.toDual n)) (ConcreteCategory.congr_hom
      ((etaleCompletedPD f).map_id (op (op i))) z)).trans ((Fil[i]).compat z (Nat.le_succ _)).symm)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Finite projective effectivity
on the entire diagram, including after any reindexing of the presentations. -/
theorem etaleProjection_isEquivalence {C : Type*} [Category* C] (V : C ⥤ Iₑ) :
    let U := V.prod (𝟭 ℕᵒᵈ)
    (changeSystem (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op
      (R := V.op.op ⋙ etaleCompletedPD f) (W := U.op.op ⋙ etaleFactorialPD f)
      (Functor.whiskerLeft U.op.op (etaleProjection f))).IsEquivalence := by
  intro U
  apply etb321_tower
  · exact fun i => etb321_limit (Fil[V.obj i])
  · intro i n
    have h : U.map (vert i n).unop.unop = (vert (V.obj i) n).unop.unop :=
      Prod.ext (V.map_id i) (Subsingleton.elim _ _)
    change RingHom.ker ((etaleFactorialPD f).map (U.map (vert i n).unop.unop).op.op).hom ≤ _
    rw [h]
    change RingHom.ker ((etaleFactorialPD f).map (vert (V.obj i) n)).hom ≤ _
    rw [etb321_step]
    exact etb321_nil (PD[V.obj i]) n

variable (N : AllOrders.Normalized G) [Smooth f]

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Restriction on completed
diagonals is an equivalence exactly when it is one on compatible systems
at positive factorial orders. -/
theorem etaleRes_isEquivalence_iff_factorial :
    (res (openSimplex f N).op (etaleCompletedPD f)).IsEquivalence ↔
    (res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op (etaleFactorialPD f)).IsEquivalence := by
  let V := (openSimplex f N).op.op
  let W := ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op.op
  let p := etaleProjection f
  let q := Functor.whiskerLeft W p
  let S := etaleCompletedPD f
  let T := etaleFactorialPD f
  let L := (CategoryTheory.Prod.fst (Iₑ) ℕᵒᵈ).op.op
  let K := (CategoryTheory.Prod.fst
    (DiagonalChart (completedCrystalSpace N f).toBase × SimplexCategory) ℕᵒᵈ).op.op
  let G := changeSystem L (R := S) (W := T) p
  let H := changeSystem K (R := V ⋙ S) (W := W ⋙ T) q
  let U := res (openSimplex f N).op S
  let Z := res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op T
  have hG : G.IsEquivalence := etaleProjection_isEquivalence f (𝟭 _)
  have hH : H.IsEquivalence := etaleProjection_isEquivalence f (openSimplex f N)
  obtain ⟨a⟩ := change_comp V (R := S) (W := V ⋙ S) (𝟙 _) K (T := W ⋙ T) q q (fun _ => rfl)
  obtain ⟨b⟩ := change_res (openSimplex f N).op S (𝟭 _) (S := S) (𝟙 _)
  let c := Functor.isoWhiskerRight (change_id S).some U
  let e : G ⋙ Z ≅ U ⋙ H :=
    (change_res ((openSimplex f N).prod (𝟭 ℕᵒᵈ)).op T L p).some ≪≫
      a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  change U.IsEquivalence ↔ Z.IsEquivalence
  constructor
  · intro h
    have : (G ⋙ Z).IsEquivalence := (Functor.isEquivalence_iff_of_iso e).mpr inferInstance
    exact Functor.isEquivalence_of_comp_left G Z
  · intro h
    have : (U ⋙ H).IsEquivalence := (Functor.isEquivalence_iff_of_iso e).mp inferInstance
    exact Functor.isEquivalence_of_comp_right U H

end FiniteOrders

section LocalTests
open scoped Pointwise
open AdicComparison ChartDescent ModuleCat

private theorem etb321_factor {D T : DividedPowerRing.{u}} {k : D →+* T}
    (hk : D.dividedPowers.IsDPMorphism T.dividedPowers k) (n : ℕ)
    (ht : (pdSystem T.dividedPowers).level (n+1) = ⊥) :
    ∃ q : (D ⧸ (pdSystem D.dividedPowers).level (n+1)) →+* T,
      q.comp (Ideal.Quotient.mk _) = k :=
  ⟨Ideal.Quotient.lift _ k (fun _ hx => Ideal.mem_bot.mp (ht ▸ pd_le hk (n+1) hx)), rfl⟩

private theorem etb321_local {D : DividedPowerRing.{u}} (n : ℕ)
    (P : Ideal (D ⧸ (pdSystem D.dividedPowers).level (n+1))) [P.IsPrime] :
    let R := D ⧸ (pdSystem D.dividedPowers).level (n+1)
    let S := Localization.AtPrime P
    ∃ (J : Ideal S) (δ : DividedPowers J),
      D.dividedPowers.IsDPMorphism δ ((algebraMap R S).comp (Ideal.Quotient.mk _)) ∧
      (pdSystem δ).level (n+1) = ⊥ := by
  intro R S
  have h := truncationIdeal_isSubDPIdeal D ⟨(n+1).factorial, Nat.factorial_pos _⟩ n.succPNat
  let q : D →+* R := Ideal.Quotient.mk _
  let γ : DividedPowers (D.ideal.map q) := (Cris.pdQuotient D (.mk' h)).dividedPowers
  have hq : D.dividedPowers.IsDPMorphism γ q :=
    DividedPowers.Quotient.isDPMorphism D.dividedPowers
      ((inf_eq_left.mpr h.isSubideal).symm ▸ h)
  let δ := γ.mapOfIsLocalization P.primeCompl S
  have hu := γ.isDPMorphism_mapOfIsLocalization P.primeCompl S
  refine ⟨_, δ, hu.comp _ hq, ?_⟩
  have hz : ((n+1).factorial : R) • γ.pdFiltration (n+1) = ⊥ := by
    rw [← hq.map_pdFiltration_eq rfl, ← map_natCast q, ← Ideal.map_pointwise_smul]
    exact Ideal.map_quotient_self _
  change ((n+1).factorial : S) • δ.pdFiltration (n+1) = ⊥
  rw [← hu.map_pdFiltration_eq rfl, ← map_natCast (algebraMap R S),
    ← Ideal.map_pointwise_smul, hz, Ideal.map_bot]

private theorem etb321_reslocal {S : Type u} [CommRing S] (J : Ideal S) [J.IsPrime]
    (K : Ideal (Localization.AtPrime J)) (hK : K ≠ ⊤) :
    IsLocalRing (Localization.AtPrime J ⧸ K) := by
  have : Nontrivial (Localization.AtPrime J ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective

private theorem etb321_proper (T : DividedPowerRing.{u}) [Nontrivial T] (n : ℕ)
    (ht : (pdSystem T.dividedPowers).level (n+1) = ⊥) : T.ideal ≠ ⊤ := by
  intro h
  have h1 : (1 : T) ∈ T.ideal := h.symm ▸ Submodule.mem_top
  apply one_ne_zero (α := T)
  rw [← one_pow (n+1), ← T.dividedPowers.factorial_mul_dpow_eq_pow h1, ← Ideal.mem_bot, ← ht]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (T.dividedPowers.dpow_mem_pdFiltration h1)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
local notation "Et" => PartII.Chapter2.Chart f
local notation "Iₑ" => PartII.Chapter2.Chart f × SimplexCategory
local notation:max "Env[" i "]" => diagonalPD (etaleKernel f i)
local notation:max "PD[" i "]" => DividedPowerEnvelope.object (Env[i])
local notation:max "j[" i "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (Env[i]))
local notation:max "Fil[" i "]" => pdSystem (DividedPowerRing.dividedPowers PD[i])
local notation:max "π[" i "," n "]" => Ideal.Quotient.mk (System.level (Fil[i]) (n+1))
local notation:max "atOrd[" i "," n "]" => etaleFactorialProj f (i, OrderDual.toDual n)
local notation "R₀" => A ⧸ G.I
open MvPolynomial

variable {T : DividedPowerRing.{u}} {n : ℕ}
private theorem etb321_eval_ext {i : Iₑ} {k l : PD[i] →+* T}
    (hk : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k)
    (hl : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers l)
    (hc : ∀ a, k (j[i] (C a)) = l (j[i] (C a)))
    (hx : ∀ x, k (j[i] (MvPolynomial.X x)) = l (j[i] (MvPolynomial.X x))) :
    k = l := by
  have he : k.comp (j[i]) = l.comp (j[i]) := MvPolynomial.ringHom_ext hc hx
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext (Env[i]) T (.mk' hk) (.mk' hl) ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext r
  change k ((Env[i]).structureMap.toRingHom r) = l ((Env[i]).structureMap.toRingHom r)
  rw [← (Env[i]).algebraMap_comp]
  exact RingHom.congr_fun he (C r)

private theorem etb321_eval (i : Iₑ) (a : R₀ →+* T) (b : i.1.U.left.unop →+* T ⧸ T.ideal)
    (ha : (Ideal.Quotient.mk T.ideal).comp a = b.comp (chartScalars f i.1.U))
    (x : i.1.Variables i.2.len → T)
    (hx : ∀ v, Ideal.Quotient.mk T.ideal (x v) = b v.2.val) :
    ∃ k : PD[i] →+* T, (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k ∧
      (∀ r, k (j[i] (C r)) = a r) ∧ (∀ v, k (j[i] (MvPolynomial.X v)) = x v) := by
  let p := eval₂Hom a x
  let e := eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)
  have he : (Ideal.Quotient.mk T.ideal).comp p = b.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [p,e,RingHom.comp_apply,eval₂Hom_C]
      exact RingHom.congr_fun ha r
    · intro v
      simp only [p,e,RingHom.comp_apply,eval₂Hom_X']
      exact hx v
  have hp : (etaleKernel f i).map p ≤ T.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change p z ∈ T.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun he z).trans
      ((congrArg b (RingHom.mem_ker.mp hz)).trans (map_zero _)))
  obtain ⟨k,hk,hd⟩ := AffineCharts.envelope_exists (Env[i]) T p hp
    (AffineCharts.isDPMorphism_bot _ _)
  exact ⟨k,hd,fun r => (RingHom.congr_fun hk (C r)).trans (eval₂Hom_C _ _ _),
    fun v => (RingHom.congr_fun hk (MvPolynomial.X v)).trans (eval₂Hom_X' _ _ _)⟩

private theorem etb321_residue {i : Iₑ} {k : PD[i] →+* T}
    (hk : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k) :
    ∃ b : i.1.U.left.unop →+* T ⧸ T.ideal,
      (Ideal.Quotient.mk T.ideal).comp (k.comp (j[i])) =
        b.comp (eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)) := by
  let e := eval₂Hom (chartScalars f i.1.U) (fun v : i.1.Variables i.2.len => v.2.val)
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨p,hp⟩ := i.1.generates y
    refine ⟨MvPolynomial.rename (fun v : i.1.V => ((0 : Fin (i.2.len+1)),v)) p, ?_⟩
    unfold e
    erw [eval₂Hom_rename]
    exact hp
  let l := (Ideal.Quotient.mk T.ideal).comp (k.comp (j[i]))
  have hl : RingHom.ker e ≤ RingHom.ker l := by
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hk.ideal_comp (Ideal.mem_map_of_mem _
      ((Env[i]).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz))))
  let m := Ideal.Quotient.lift (RingHom.ker e) l (fun z hz => RingHom.mem_ker.mp (hl hz))
  exact ⟨m.comp (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom,
    RingHom.ext fun z => congrArg m (RingHom.quotientKerEquivOfSurjective_symm_apply hs z).symm⟩

variable (f) (N : AllOrders.Normalized G) [Smooth f]
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))

private theorem etb321_refine {S : Type u} [CommRing S] [IsLocalRing S]
    (Y : Et) (b : Y.U.left.unop →+* S) :
    ∃ (c : OpC) (Z : Et) (g : Y ⟶ Z) (_ : (openToEtale f N).obj c ⟶ Z)
      (b' : Z.U.left.unop →+* S), b'.comp g.base.left.unop.hom = b := by
  let φ := Spec.map (CommRingCat.ofHom b)
  let y := φ (IsLocalRing.closedPoint S)
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (x := Y.U.hom y) (U := ⊤) trivial
  let B := completedCrystalSpace N f
  have : Smooth B.toBase := B.smooth
  obtain ⟨c,hc⟩ := diagonalChart_exists B.normalization (f := B.toBase) U ha
  obtain ⟨Z,g,v,hg,hy⟩ := etale_local_refinement f N Y c y (hc.symm ▸ hx)
  let j := Spec.map g.base.left.unop
  have hs : Set.range φ ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map φ.continuous).mem_open
      j.isOpenEmbedding.isOpen_range hy
  let q := Spec.preimage (IsOpenImmersion.lift j φ hs)
  have he : g.base.left.unop ≫ q = CommRingCat.ofHom b := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map q = _ from Spec.map_preimage _]
    exact IsOpenImmersion.lift_fac j φ hs
  exact ⟨c,Z,g,v,q.hom,congrArg CommRingCat.Hom.hom he⟩

variable {f}
local notation:max "Test[" i "]" => (PD[i] →+* T)

-- Test an invariant of evaluations at a fixed local PD ring. The two
-- vertices are needed even when two generators coincide after restriction.
private theorem etb321_detect [IsLocalRing (T ⧸ T.ideal)]
    (P : ∀ i : Iₑ, Test[i] → Prop)
    (hP : ∀ {i j : Iₑ} (g : i ⟶ j) (k : Test[i]) (l : Test[j]),
      (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers k →
      (PD[j]).dividedPowers.IsDPMorphism T.dividedPowers l →
      (∀ r, k (j[i] (C r)) = l (j[j] (C r))) →
      (∀ v, k (j[i] (MvPolynomial.X v)) =
        l (j[j] (MvPolynomial.X (PartII.Chapter2.Chart.substitute g.1 g.2 v)))) →
      (P i k ↔ P j l))
    (ho : ∀ (c : OpC) (k : Test[((openToEtale f N).obj c, SimplexCategory.mk 0)]),
      P ((openToEtale f N).obj c, SimplexCategory.mk 0) k)
    (Y : Et) (k : Test[(Y, SimplexCategory.mk 0)])
    (hk : (PD[(Y, SimplexCategory.mk 0)]).dividedPowers.IsDPMorphism T.dividedPowers k) :
    P (Y, SimplexCategory.mk 0) k := by
  let i : Iₑ := (Y,.mk 0)
  let a : R₀ →+* T := k.comp ((j[i]).comp C)
  obtain ⟨b,hb⟩ := etb321_residue (i := i) hk
  have ha : (Ideal.Quotient.mk T.ideal).comp a = b.comp (chartScalars f Y.U) :=
    RingHom.ext fun r => (RingHom.congr_fun hb (C r)).trans (congrArg b (eval₂Hom_C _ _ _))
  obtain ⟨c,Z,g,e,b',he⟩ := etb321_refine f N Y b
  let z : Iₑ := (Z,.mk 0)
  have ha' : (Ideal.Quotient.mk T.ideal).comp a = b'.comp (chartScalars f Z.U) := by
    rw [ha, ← chartScalars_comp f g.base, ← RingHom.comp_assoc, he]
  choose x hx using fun v : Z.V => Ideal.Quotient.mk_surjective (b' v.val)
  obtain ⟨l,hl,lc,lx⟩ := etb321_eval z a b' ha' (fun v => x v.2) (fun v => hx v.2)
  let d : Iₑ := (Y,.mk 1)
  let r (v : Y.V) : Z.V := ⟨g.base.left.unop v.val,g.labels _ v.property⟩
  let y (v : Y.Variables 1) := if v.1 = 0 then k (j[i] (MvPolynomial.X (0,v.2))) else x (r v.2)
  have hy (v : Y.Variables 1) : Ideal.Quotient.mk T.ideal (y v) = b v.2.val := by
    unfold y
    split
    · exact (RingHom.congr_fun hb (MvPolynomial.X (0,v.2))).trans (congrArg b (eval₂Hom_X' _ _ _))
    · exact (hx _).trans (RingHom.congr_fun he _)
  obtain ⟨m,hm,mc,mx⟩ := etb321_eval d a b ha y hy
  let t (j : Fin 2) : i ⟶ d := (𝟙 Y, SimplexCategory.const _ _ j)
  have h₀ := hP (t 0) k m hk hm (fun r => (mc r).symm) (fun v => by
    obtain ⟨u,v⟩ := v
    have hu : u = 0 := Fin.eq_zero (show Fin 1 from u)
    subst u
    exact (mx (0,v)).symm)
  let u : i ⟶ z := (g,𝟙 _)
  obtain ⟨q,hq,qc,qx⟩ := etb321_eval i a b ha (fun v => x (r v.2))
    (fun v => (hx _).trans (RingHom.congr_fun he _))
  have h₁ := hP (t 1) q m hq hm (fun r => (qc r).trans (mc r).symm)
    (fun v => (qx v).trans (mx (1,v.2)).symm)
  have h₂ := hP u q l hq hl (fun r => (qc r).trans (lc r).symm)
    (fun v => (qx v).trans (lx (PartII.Chapter2.Chart.substitute u.1 u.2 v)).symm)
  let w : Iₑ := ((openToEtale f N).obj c,.mk 0)
  let s : w ⟶ z := (e,𝟙 _)
  have ha'' : (Ideal.Quotient.mk T.ideal).comp a =
      (b'.comp e.base.left.unop.hom).comp (chartScalars f w.1.U) := by
    rw [RingHom.comp_assoc, chartScalars_comp f e.base]
    exact ha'
  obtain ⟨p,hp,pc,px⟩ := etb321_eval w a _ ha''
    (fun v => x (PartII.Chapter2.Chart.substitute e s.2 v).2) (fun _ => hx _)
  have h₃ := hP s p l hp hl (fun r => (pc r).trans (lc r).symm)
    (fun v => (px v).trans (lx (PartII.Chapter2.Chart.substitute s.1 s.2 v)).symm)
  exact h₀.mpr (h₁.mp (h₂.mpr (h₃.mp (ho c p))))

section Transport
variable {K : Type*} [Category* K] {R : Kᵒᵖ ⥤ CommRingCat.{u}}
  {M L : ObjectProperty.FullSubcategory (FiniteCartesian R)}
  (a b : M ⟶ L) {S : Type u} [CommRing S]

private theorem etb321_move {i j : Kᵒᵖ} (g : i ⟶ j)
    (p : R.obj i →+* S) (q : R.obj j →+* S) (h : q.comp (R.map g).hom = p) :
    (extendScalars p).map (a.hom.app i) = (extendScalars p).map (b.hom.app i) ↔
    (extendScalars q).map (a.hom.app j) = (extendScalars q).map (b.hom.app j) := by
  have hm := M.property.2 g
  have hl := L.property.2 g
  obtain ⟨m,em⟩ := comp_iso _ q p h (asIso (chartPullback R M.obj g))
  obtain ⟨l,el⟩ := comp_iso _ q p h (asIso (chartPullback R L.obj g))
  have sq (t : M ⟶ L) :
      (extendScalars p).map (t.hom.app i) ≫ l.hom =
        m.hom ≫ (extendScalars q).map (t.hom.app j) := by
    apply ext_gen p (M := M.obj.obj i)
    intro x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_gen, el, em, map_gen]
    exact congrArg (fun y => gen q y) ((chartPullback_one_tmul R L.obj g _).trans
      ((PresheafOfModules.naturality_apply t.hom g x).symm.trans
        (congrArg (t.hom.app j) (chartPullback_one_tmul R M.obj g x).symm)))
  rw [← cancel_mono l.hom, sq, sq, cancel_epi]

private theorem etb321_separate {B : Type u} [CommRing B] {U V : ModuleCat.{u} B}
    (a b : U ⟶ V) (hv : Module.Finite B V ∧ Module.Projective B V)
    (h : ∀ d : V ⟶ ModuleCat.of B B, ∀ x : U, (d (a x) : B) = d (b x)) : a = b := by
  obtain ⟨_,_⟩ := hv
  obtain ⟨n,w,d,hd⟩ := dual_frame V
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (hd _).symm.trans
    ((Finset.sum_congr rfl (fun i _ => congrArg (fun z : B => z • w i) (h (d i) x))).trans (hd _)))

private theorem etb321_scalar {B : Type u} [CommRing B] {U V : ModuleCat.{u} B}
    {a b : U ⟶ V} (q : B →+* S)
    (h : (extendScalars q).map a = (extendScalars q).map b)
    (d : V ⟶ ModuleCat.of B B) (x : U) : q (d (a x)) = q (d (b x)) := by
  let u : V ⟶ (restrictScalars q).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (X := V) (Y := (restrictScalars q).obj (ModuleCat.of S S))
      { toFun := fun y => q (d y)
        map_add' := fun y z => (congrArg q (d.hom.map_add _ _)).trans (map_add q _ _)
        map_smul' := fun c y => (congrArg q (d.hom.map_smul c y)).trans (map_mul q c _) }
  let l := ((extendRestrictScalarsAdj q).homEquiv _ _).symm u
  have hl (y : V) : l (gen q y) = q (d y) :=
    congrArg (fun k => k y) (((extendRestrictScalarsAdj q).homEquiv _ _).apply_symm_apply u)
  exact (hl _).symm.trans ((congrArg l ((map_gen q a x).symm.trans
    ((congrArg (fun k => k (gen q x)) h).trans (map_gen q b x)))).trans (hl _))

end Transport

local notation "EtPD" => etaleCompletedPD f
local notation:max "ev[" i "]" => op (op i)
local notation:max "Q[" i "," n "]" => etaleFactorialRing f (i, OrderDual.toDual n)

private theorem etb321_square {i j : Iₑ} (g : i ⟶ j)
    (q : Q[i,n] →+* T) (s : Q[j,n] →+* T)
    (hk : (PD[i]).dividedPowers.IsDPMorphism T.dividedPowers (q.comp (π[i,n])))
    (hl : (PD[j]).dividedPowers.IsDPMorphism T.dividedPowers (s.comp (π[j,n])))
    (hc : ∀ r, q (π[i,n] (j[i] (C r))) = s (π[j,n] (j[j] (C r))))
    (hx : ∀ v, q (π[i,n] (j[i] (MvPolynomial.X v))) =
      s (π[j,n] (j[j] (MvPolynomial.X (PartII.Chapter2.Chart.substitute g.1 g.2 v))))) :
    (s.comp (atOrd[j,n])).comp ((EtPD).map g.op.op).hom = q.comp (atOrd[i,n]) := by
  obtain ⟨m,hm,mc,mx,he⟩ := (etalePDMap_exists f g).choose_spec
  have heq : (s.comp (π[j,n])).comp m = q.comp (π[i,n]) :=
    etb321_eval_ext (i := i) (hl.comp _ hm) hk
      (fun r => (congrArg (s.comp (π[j,n])) (mc r)).trans (hc r).symm)
      (fun v => (congrArg (s.comp (π[j,n])) (mx v)).trans (hx v).symm)
  apply RingHom.ext
  intro z
  change s (atOrd[j,n] ((etalePDMap_exists f g).choose z)) = q (atOrd[i,n] z)
  rw [he]
  change s (Ideal.quotientMap _ m (pd_le hm (n+1)) (atOrd[i,n] z)) = _
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (atOrd[i,n] z)
  rw [← hy]
  exact RingHom.congr_fun heq y

variable (f)
variable {M L : ObjectProperty.FullSubcategory (FiniteCartesian (etaleCompletedPD f))} (a b : M ⟶ L)
private theorem etb321_atTest (Y : Et) (n : ℕ) [IsLocalRing (T ⧸ T.ideal)]
    (ht : (pdSystem T.dividedPowers).level (n+1) = ⊥)
    (h : (res (openSimplex f N).op (EtPD)).map a = (res (openSimplex f N).op (EtPD)).map b)
    (q : Q[(Y,SimplexCategory.mk 0),n] →+* T)
    (hq : (PD[(Y,SimplexCategory.mk 0)]).dividedPowers.IsDPMorphism T.dividedPowers
      (q.comp (π[(Y,SimplexCategory.mk 0),n]))) :
    (extendScalars (q.comp (atOrd[(Y,SimplexCategory.mk 0),n]))).map (a.hom.app (ev[(Y,SimplexCategory.mk 0)])) =
      (extendScalars (q.comp (atOrd[(Y,SimplexCategory.mk 0),n]))).map (b.hom.app (ev[(Y,SimplexCategory.mk 0)])) := by
  let P (i : Iₑ) (k : Test[i]) := ∀ s : Q[i,n] →+* T,
    s.comp (π[i,n]) = k → (extendScalars (s.comp (atOrd[i,n]))).map (a.hom.app (ev[i])) =
      (extendScalars (s.comp (atOrd[i,n]))).map (b.hom.app (ev[i]))
  refine etb321_detect (T := T) N P ?_ ?_ Y _ hq q rfl
  · intro i j g k l hk hl hc hx
    obtain ⟨u,rfl⟩ := etb321_factor hk n ht
    obtain ⟨v,rfl⟩ := etb321_factor hl n ht
    have e := etb321_move a b g.op.op _ _ (etb321_square (n := n) g u v hk hl hc hx)
    constructor
    · intro hu s hs
      have : s = v := Ideal.Quotient.ringHom_ext hs
      subst s
      exact e.mp (hu _ rfl)
    · intro hv s hs
      have : s = u := Ideal.Quotient.ringHom_ext hs
      subst s
      exact e.mpr (hv _ rfl)
  · intro c k s _
    exact congrArg (extendScalars (s.comp (atOrd[((openToEtale f N).obj c,SimplexCategory.mk 0),n]))).map
      (congrArg (fun t => t.hom.app (op (op (c,SimplexCategory.mk 0)))) h)

private theorem etb321_atZero (Y : Et)
    (h : (res (openSimplex f N).op (EtPD)).map a = (res (openSimplex f N).op (EtPD)).map b) :
    a.hom.app (ev[(Y,SimplexCategory.mk 0)]) = b.hom.app (ev[(Y,SimplexCategory.mk 0)]) := by
  let i : Iₑ := (Y,.mk 0)
  apply etb321_separate _ _ (L.property.1 (ev[i]))
  intro d x
  apply Subtype.ext
  funext m
  suffices hp : ∀ n : ℕ, atOrd[i,n] (d (a.hom.app (ev[i]) x)) =
      atOrd[i,n] (d (b.hom.app (ev[i]) x)) by
    cases m with
    | zero =>
      exact ((Fil[i]).compat _ (Nat.le_succ 0)).symm.trans
        ((congrArg ((Fil[i]).step 0) (hp 0)).trans ((Fil[i]).compat _ (Nat.le_succ 0)))
    | succ n => exact hp n
  intro n
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro J hJ
  have : Ideal.IsPrime (show Ideal (PD[i] ⧸ (Fil[i]).level (n+1)) from J) := hJ.isPrime
  rw [map_sub, sub_eq_zero]
  obtain ⟨K,δ,hk,ht⟩ := etb321_local (D := PD[i]) n J
  let T := DividedPowerRing.of (Localization.AtPrime J) K δ
  have hK : K ≠ ⊤ := etb321_proper T n ht
  have : IsLocalRing (T ⧸ T.ideal) := etb321_reslocal J K hK
  let q := algebraMap (Q[i,n]) (Localization.AtPrime J)
  exact etb321_scalar (q.comp (atOrd[i,n])) (etb321_atTest (T := T) f N a b Y n ht h q hk) d x

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. A morphism on all affine
étale presentations is determined by its restriction to the affine opens.
This includes presentations whose images meet several base opens. -/
theorem etaleRes_faithful : (res (openSimplex f N).op (EtPD)).Faithful := by
  constructor
  intro M L a b h
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro j
  let Y := j.unop.unop.1
  let i : Iₑ := (Y,.mk 0)
  let g : i ⟶ j.unop.unop := (𝟙 Y, SimplexCategory.const _ _ 0)
  have hg := M.property.2 g.op.op
  apply gen_ext_iso (asIso (chartPullback (EtPD) M.obj g.op.op))
  intro x
  have e := etb321_atZero f N a b Y h
  exact (congrArg (a.hom.app j) (chartPullback_one_tmul (EtPD) M.obj g.op.op x)).trans
    ((PresheafOfModules.naturality_apply a.hom g.op.op x).trans
      ((congrArg (L.obj.map g.op.op) (congrArg (fun k => k x) e)).trans
        ((PresheafOfModules.naturality_apply b.hom g.op.op x).symm.trans
          (congrArg (b.hom.app j) (chartPullback_one_tmul (EtPD) M.obj g.op.op x).symm))))

variable (D : AdicCharts (completedCrystalSpace N f))
local notation "FstPD" => (Functor.op (Functor.op (adicFirst (completedCrystalSpace N f))) ⋙ AdicCharts.rings D)
local notation "Rest" => (Functor.op (Functor.op (openSimplex f N)) ⋙ etaleCompletedPD f)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Evaluation on the special
fibre detects equality of morphisms over all affine étale charts. -/
theorem etaleEvaluation_faithful (hc : G.IsICrystalline) :
    (etaleEvaluation f N D hc).Faithful := by
  let E := (openPDComparison f N D).symm
  let V := res (openSimplex f N).op (etaleCompletedPD f)
  let H := changeSystem (𝟭 _) (R := Rest) (W := FstPD) E.hom
  have hH : H.IsEquivalence := change_iso E
  have hV : V.Faithful := etaleRes_faithful f N
  obtain ⟨a⟩ := change_comp (openSimplex f N).op.op (R := etaleCompletedPD f) (W := Rest)
    (𝟙 (Rest)) (𝟭 _) (T := FstPD) E.hom E.hom (fun _ => rfl)
  obtain ⟨b⟩ := change_res (openSimplex f N).op (etaleCompletedPD f)
    (𝟭 _) (S := etaleCompletedPD f) (𝟙 _)
  let c := Functor.isoWhiskerRight (change_id (etaleCompletedPD f)).some V
  let e : etaleToOpen N f D ≅ V ⋙ H := a ≪≫ Functor.isoWhiskerRight (b.symm ≪≫ c) H
  have : (etaleToOpen N f D).Faithful := by
    constructor
    intro M L a b h
    apply V.map_injective
    apply H.map_injective
    apply (cancel_mono (e.inv.app L)).mp
    exact (e.inv.naturality a).trans ((congrArg (e.inv.app M ≫ ·) h).trans
      (e.inv.naturality b).symm)
  let L := (uncompletedBundleEquivalence N f).trans
    (uncompletedTaylorModel N f hc D).equivalence
  exact inferInstanceAs (etaleToOpen N f D ⋙ L.inverse).Faithful

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Between two identified
lifts, any two morphisms inducing the identity on the bundle with connection
agree. Neither lift is required to come from an adic crystal. -/
theorem etale_taylorFibre_hom_unique (hc : G.IsICrystalline)
    {T T' : EtaleStratified N f} {M : UncompletedTaylorBundle N f}
    (a : (etaleEvaluation f N D hc).obj T ≅ M)
    (b : (etaleEvaluation f N D hc).obj T' ≅ M) (g h : T ⟶ T')
    (hg : (etaleEvaluation f N D hc).map g ≫ b.hom = a.hom)
    (hh : (etaleEvaluation f N D hc).map h ≫ b.hom = a.hom) : g = h := by
  have := etaleEvaluation_faithful f N D hc
  exact (etaleEvaluation f N D hc).map_injective ((cancel_mono b.hom).mp (hg.trans hh.symm))

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The unit gives a compatible
system at all positive orders and an identified fibre with a unique
automorphism over its evaluation. -/
theorem etale_taylorFibre_unit_witness (hc : G.IsICrystalline) :
    let p := changeSystem (CategoryTheory.Prod.fst
      (PartII.Chapter2.Chart f × SimplexCategory) ℕᵒᵈ).op.op (etaleProjection f)
    ∃ T : EtaleStratified N f,
      Nonempty (p.obj T ≅ (⟨_, finiteCartesian_unit (etaleFactorialPD f)⟩)) ∧
      ∃! e : T ≅ T, (etaleEvaluation f N D hc).map e.hom = 𝟙 _ := by
  intro p
  have : p.IsEquivalence := etaleProjection_isEquivalence f (𝟭 _)
  obtain ⟨T,hT⟩ := Functor.EssSurj.mem_essImage (F := p)
    ⟨_, finiteCartesian_unit (etaleFactorialPD f)⟩
  have := etaleEvaluation_faithful f N D hc
  exact ⟨T,hT,Iso.refl _,(etaleEvaluation f N D hc).map_id T,fun e he => Iso.ext
    ((etaleEvaluation f N D hc).map_injective (he.trans ((etaleEvaluation f N D hc).map_id T).symm))⟩

end LocalTests
end Masullo.ADIV.CompletionBridge
