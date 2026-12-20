module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage
import Masullo.AppendixA.Globalisation.AffineBasisSections_Ordinary_Imports

/-! Affine comparison of the first ordinary level with integral de Rham forms. -/

noncomputable section
namespace Masullo.ADI.Globalization.SpecialFibre
open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex Mod ℤ

open Masullo.ADII (completedBaseAug)
open HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

section FormsMaps

-- Adapted from the private form-map construction in OrdinaryDeRham.

/-- Pullback of forms along a commutative square of rings `R → R'`, `A → B`: additive maps
`Ω^p_{A/R} → Ω^p_{B/R'}`, semilinear over `R → R'`, given on generators by
`b · da₁ ∧ ⋯ ∧ da_p ↦ f(b) · df(a₁) ∧ ⋯ ∧ df(a_p)`, commuting with the de Rham differentials. -/
private theorem exists_formMap {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R' B] (φ : R →+* R') (f : A →+* B)
    (hf : ∀ c : R, f (algebraMap R A c) = algebraMap R' B (φ c)) :
    ∃ F : ∀ p : ℕ, ⋀[A]^p (Ω[A⁄R]) →+ ⋀[B]^p (Ω[B⁄R']),
      (∀ (p : ℕ) (c : R) (x : ⋀[A]^p (Ω[A⁄R])), F p (c • x) = φ c • F p x) ∧
      (∀ (p : ℕ) (b : A) (a : Fin p → A),
        F p (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
          f b • exteriorPower.ιMulti B p fun j ↦ KaehlerDifferential.D R' B (f (a j))) ∧
      (∀ (p : ℕ) (x : ⋀[A]^p (Ω[A⁄R])),
        F (p + 1) (KaehlerDifferential.deRhamDifferential (A := R) p x) =
          KaehlerDifferential.deRhamDifferential (A := R') p (F p x)) := by
  let : Algebra R R' := φ.toAlgebra
  let : Algebra A B := f.toAlgebra
  let : Algebra R B := ((algebraMap R' B).comp φ).toAlgebra
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun c ↦ (hf c).symm
  have : SMulCommClass R' A B := ⟨fun c a b ↦ by
    simp only [Algebra.smul_def]; exact mul_left_comm _ _ _⟩
  have hgen : ∀ (p : ℕ) (b : A) (a : Fin p → A),
      exteriorPower.mapTower p (KaehlerDifferential.map R R' A B)
          (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
        f b • exteriorPower.ιMulti B p fun j ↦ KaehlerDifferential.D R' B (f (a j)) := by
    intro p b a
    rw [map_smul, exteriorPower.mapTower_ιMulti]
    simp only [KaehlerDifferential.map_D]
    exact (algebraMap_smul B b _).symm
  refine ⟨fun p ↦ (exteriorPower.mapTower p (KaehlerDifferential.map R R' A B)).toAddMonoidHom,
    fun p c x ↦ ?_, hgen, fun p x ↦ ?_⟩
  · change exteriorPower.mapTower p (KaehlerDifferential.map R R' A B) (c • x) = _
    rw [← algebraMap_smul A c x, map_smul, ← algebraMap_smul B (algebraMap R A c),
      ← algebraMap_smul B (φ c)]
    exact congrArg (· • _) (hf c)
  · change exteriorPower.mapTower (p + 1) (KaehlerDifferential.map R R' A B) _ =
      KaehlerDifferential.deRhamDifferential (A := R') p
        (exteriorPower.mapTower p (KaehlerDifferential.map R R' A B) x)
    have hx : x ∈ Submodule.span R (Set.range fun b : Fin (p + 1) → A ↦
        b 0 • exteriorPower.ιMulti A p fun i ↦ KaehlerDifferential.D R A (b i.succ)) := by
      rw [Crystalline.span_range_smul_ιMulti_eq_top (R := R) (KaehlerDifferential.D R A)
        (KaehlerDifferential.span_range_derivation R A) p]
      exact Submodule.mem_top
    induction hx using Submodule.closure_induction with
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul_mem c x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← smul_assoc]
      have h1 := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := R) (B := A) p
        (Fin.cons (c • b 0) fun i ↦ b i.succ)
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      rw [h1, exteriorPower.mapTower_ιMulti, hgen]
      have h2 := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := R') (B := B) p
        (fun i ↦ f ((Fin.cons (c • b 0) fun i ↦ b i.succ : Fin (p + 1) → A) i))
      simp only [Fin.cons_zero, Fin.cons_succ] at h2
      rw [h2]
      simp only [KaehlerDifferential.map_D]
      rfl

variable {R T A B : Type} [CommRing R] [CommRing T] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra T B]

private def forms (u : Sh →+* R) (A : Type) [CommRing A] [Algebra R A] :
    CochainComplex Mod ℕ :=
  ((ModuleCat.restrictScalars u).mapHomologicalComplex upN).obj
    (KaehlerDifferential.deRhamComplex R A)

private def gen (u : Sh →+* R) (p : ℕ) (b : A) (a : Fin p → A) : (forms u A).X p :=
  (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j) : ⋀[A]^p (Ω[A⁄R]))

private theorem form_ext_aux {M : Type} [AddCommGroup M] (p : ℕ)
    (f g : ⋀[A]^p (Ω[A⁄R]) →+ M)
    (hfg : ∀ (b : A) (a : Fin p → A),
      f (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j)) =
        g (b • exteriorPower.ιMulti A p fun j ↦ KaehlerDifferential.D R A (a j))) :
    ∀ x, f x = g x := by
  intro x
  have hx : x ∈ Submodule.span R (Set.range fun b : Fin (p + 1) → A ↦
      b 0 • exteriorPower.ιMulti A p fun i ↦ KaehlerDifferential.D R A (b i.succ)) := by
    rw [Crystalline.span_range_smul_ιMulti_eq_top (R := R) (KaehlerDifferential.D R A)
      (KaehlerDifferential.span_range_derivation R A) p]
    exact Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul_mem c x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [← smul_assoc]
    exact hfg (c • b 0) fun i ↦ b i.succ

private theorem forms_ext {u : Sh →+* R} {K : CochainComplex Mod ℕ}
    {f g : forms u A ⟶ K}
    (hfg : ∀ p b a, f.f p (gen u p b a) = g.f p (gen u p b a)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact form_ext_aux (R := R) (A := A) p (f.f p).hom.toAddMonoidHom
    (g.f p).hom.toAddMonoidHom (hfg p)

private theorem forms_map {u : Sh →+* R} {v : Sh →+* T} (σ : R →+* T) (τ : A →+* B)
    (hs : ∀ x, σ (u x) = v x)
    (ht : ∀ x, τ (algebraMap R A x) = algebraMap T B (σ x)) :
    ∃ f : forms u A ⟶ forms v B, ∀ p b a,
      f.f p (gen u p b a) = gen v p (τ b) (fun i ↦ τ (a i)) := by
  obtain ⟨F, hsmul, hgen, hd⟩ := exists_formMap σ τ ht
  let L (p : ℕ) : (forms u A).X p →ₗ[Sh] (forms v B).X p :=
    { toFun := fun x ↦ F p x
      map_add' := fun x y ↦ map_add (F p) x y
      map_smul' := fun c x ↦ (hsmul p (u c) x).trans (by rw [hs]; rfl) }
  refine ⟨{ f := fun p ↦ ModuleCat.homEquiv.symm (L p)
            comm' := ?_ }, fun r b a ↦ hgen r b a⟩
  · intro i j hij
    obtain rfl : i + 1 = j := hij
    ext x
    change ((KaehlerDifferential.deRhamComplex T B).d i (i + 1)).hom (F i x) =
      F (i + 1) (((KaehlerDifferential.deRhamComplex R A).d i (i + 1)).hom x)
    rw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.deRhamComplex_d]
    exact (hd i x).symm

private theorem forms_iso {u : Sh →+* R} {v : Sh →+* T} (σ : R ≃+* T) (τ : A ≃+* B)
    (hs : ∀ x, σ (u x) = v x)
    (ht : ∀ x, τ (algebraMap R A x) = algebraMap T B (σ x)) :
    ∃ e : forms u A ≅ forms v B, ∀ p b a,
      e.hom.f p (gen u p b a) = gen v p (τ b) (fun i ↦ τ (a i)) := by
  obtain ⟨f, hf⟩ := forms_map σ.toRingHom τ.toRingHom hs ht
  obtain ⟨g, hg⟩ := forms_map (u := v) (v := u) σ.symm.toRingHom τ.symm.toRingHom
    (fun x ↦ by rw [← hs]; exact σ.symm_apply_apply _)
    (fun x ↦ by
      apply τ.injective
      change τ (τ.symm _) = τ (algebraMap R A (σ.symm _))
      rw [τ.apply_symm_apply, ht, σ.apply_symm_apply])
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply forms_ext
    intro p b a
    change g.f p (f.f p _) = _
    rw [hf, hg]
    change gen u p (τ.symm (τ b)) (fun i ↦ τ.symm (τ (a i))) = _
    simp only [RingEquiv.symm_apply_apply]
    rfl
  · apply forms_ext
    intro p b a
    change f.f p (g.f p _) = _
    rw [hg, hf]
    change gen v p (τ (τ.symm b)) (fun i ↦ τ (τ.symm (a i))) = _
    simp only [RingEquiv.apply_symm_apply]
    rfl

end FormsMaps

private theorem ker_eq : RingHom.ker (shToSm 1) = RingHom.ker completedBaseAug := by
  rw [(shToSm_witness 1).2, pow_one, ADII.Descent.specialFibre_quotient.2]

private def baseIso : Sm 1 ≃+* ℤ :=
  (RingHom.quotientKerEquivOfSurjective (shToSm_witness 1).1).symm.trans
    ((Ideal.quotEquivOfEq ker_eq).trans
      (RingHom.quotientKerEquivOfSurjective ADII.Descent.specialFibre_quotient.1))

private theorem baseIso_apply (x : Sh) : baseIso (shToSm 1 x) = completedBaseAug x := by
  rw [baseIso, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk]
  rfl

private def residueIso (A : Type) [CommRing A] [Algebra S A] : Rm A 1 ≃+* A ⧸ hIdeal A :=
  Ideal.quotEquivOfEq (pow_one _)

private theorem drIso_exists (A : Type) [CommRing A] [Algebra S A] :
    ∃ e : forms (shToSm 1) (Rm A 1) ≅ forms completedBaseAug (A ⧸ hIdeal A), ∀ p b a,
      e.hom.f p (gen (shToSm 1) p b a) =
        gen completedBaseAug p (residueIso A b) (fun i ↦ residueIso A (a i)) := by
  apply forms_iso baseIso (residueIso A) baseIso_apply
  intro x
  obtain ⟨z, rfl⟩ := baseIso.symm.surjective x
  rw [RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (Subsingleton.elim
    (((residueIso A).toRingHom.comp (algebraMap (Sm 1) (Rm A 1))).comp baseIso.symm.toRingHom)
    (algebraMap ℤ (A ⧸ hIdeal A))) z

section Affine
variable {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]

local notation "U" => ModuleCat.restrictScalars (shToSm 1)
local notation "V" => ModuleCat.restrictScalars completedBaseAug

private theorem dr_natural (φ : A →ₐ[S] B) :
    ((U).mapHomologicalComplex upN).map (dMap 1 φ) ≫ (drIso_exists B).choose.hom =
    (drIso_exists A).choose.hom ≫
      ((V).mapHomologicalComplex upN).map (EtaleSite.ordinaryMap (fibreHom φ)) := by
  have hφ (x : Rm A 1) : residueIso B (rmMap φ 1 x) = fibreHom φ (residueIso A x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hd (p : ℕ) (b : Rm A 1) (a : Fin p → Rm A 1) :
      (U).map ((dMap 1 φ).f p) (gen (shToSm 1) p b a) =
        gen (shToSm 1) p (rmMap φ 1 b) (fun i ↦ rmMap φ 1 (a i)) := dMap_spec 1 φ p b a
  have ho (p : ℕ) (b : A ⧸ hIdeal A) (a : Fin p → A ⧸ hIdeal A) :
      (V).map ((EtaleSite.ordinaryMap (fibreHom φ)).f p) (gen completedBaseAug p b a) =
        gen completedBaseAug p (fibreHom φ b) (fun i ↦ fibreHom φ (a i)) :=
    EtaleSite.ordinaryMap_apply (fibreHom φ) p b a
  apply forms_ext (u := shToSm 1) (A := Rm A 1)
  intro p b a
  change (drIso_exists B).choose.hom.f p ((U).map ((dMap 1 φ).f p) _) =
    (V).map ((EtaleSite.ordinaryMap (fibreHom φ)).f p) ((drIso_exists A).choose.hom.f p _)
  rw [hd, (drIso_exists B).choose_spec, (drIso_exists A).choose_spec]
  simp only [hφ]
  exact (ho p (residueIso A b) (fun i ↦ residueIso A (a i))).symm

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
  (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
  (c d : EtaleChartOver f)

/-- The affine étale object given by the special fibre of the chart. -/
@[expose] public def chart : (EtaleSite.thickening f 0).AffineEtale :=
  @Scheme.AffineEtale.mk _ (CommRingCat.of (c.R ⧸ hIdeal c.R)) c.fibreTo c.etale_fibreTo

local notation "E " g:max => sheafSections (Scheme.smallEtaleTopology (EtaleSite.thickening g 0)) Mod

private def chartIso :
    ((U).mapHomologicalComplex upN).obj (dComplex 1 c.R) ≅
      (((E f).obj (op c.fibreObj)).mapHomologicalComplex upN).obj Ω.complex :=
  (drIso_exists c.R).choose ≪≫ (Ω.atAffine (chart c)).symm

variable (φ : c.R →ₐ[S] d.R)

private theorem chart_square {K L M N P Q : CochainComplex Mod ℕ}
    {u : K ⟶ L} {v : M ⟶ N} {w : P ⟶ Q}
    {e : K ≅ M} {g : L ≅ N} {a : P ≅ M} {b : Q ≅ N}
    (h₁ : u ≫ g.hom = e.hom ≫ v) (h₂ : a.hom ≫ v = w ≫ b.hom) :
    u ≫ (g ≪≫ b.symm).hom = (e ≪≫ a.symm).hom ≫ w := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% h₁]
  rw [← cancel_mono b.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h₂, Iso.inv_hom_id_assoc]

private theorem chart_natural
    (w : Spec.map (CommRingCat.ofHom (fibreHom φ)) ≫ c.fibreObj.hom = d.fibreObj.hom) :
    let u : d.fibreObj ⟶ c.fibreObj :=
      MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (fibreHom φ))) w trivial
    ((U).mapHomologicalComplex upN).map (dMap 1 φ) ≫ (chartIso Ω d).hom =
      (chartIso Ω c).hom ≫ (NatTrans.mapHomologicalComplex ((E f).map u.op) upN).app Ω.complex := by
  intro u
  let v : chart d ⟶ chart c :=
    MorphismProperty.CostructuredArrow.homMk (CommRingCat.ofHom (fibreHom φ)).op trivial w
  have hΩ : (Ω.atAffine (chart c)).hom ≫
      ((V).mapHomologicalComplex upN).map (EtaleSite.ordinaryMap (fibreHom φ)) =
        (NatTrans.mapHomologicalComplex ((E f).map u.op) upN).app Ω.complex ≫
          (Ω.atAffine (chart d)).hom :=
    HomologicalComplex.hom_ext _ _ fun r ↦ Ω.natural (chart d) (chart c) v r
  exact chart_square (e := (drIso_exists c.R).choose) (g := (drIso_exists d.R).choose)
    (a := Ω.atAffine (chart c)) (b := Ω.atAffine (chart d)) (dr_natural φ) hΩ

/-- On an affine chart, the first ordinary level is the complex of integral forms. -/
public def affineIso :
    (resShZ 1).obj ((extZ 1).obj (dComplex 1 c.R)) ≅
      (secFunctor Sh (Ω.complex.extend emb)).obj (op c.fibreObj) :=
  (mapHomologicalComplexExtendIso (U) (dComplex 1 c.R) emb).symm ≪≫
    ((emb).extendFunctor Mod).mapIso (chartIso Ω c) ≪≫
      mapHomologicalComplexExtendIso ((E f).obj (op c.fibreObj)) Ω.complex emb

private theorem transport_square {I J K L I' J' K' L' : Cx}
    (e : I ≅ I') (a : J ≅ J') (b : K ≅ K') (g : L ≅ L')
    (u : I ⟶ J) (v : K ⟶ L) (u' : I' ⟶ J') (v' : K' ⟶ L')
    (i : I' ⟶ K') (j : J' ⟶ L') (hu : u ≫ a.hom = e.hom ≫ u')
    (hv : v ≫ g.hom = b.hom ≫ v') (h : u' ≫ j = i ≫ v') :
    u ≫ a.hom ≫ j ≫ g.inv = (e.hom ≫ i ≫ b.inv) ≫ v := by
  rw [← cancel_mono g.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hv, Iso.inv_hom_id_assoc,
    reassoc_of% hu, h]

/-- The affine identification commutes with all maps over the special fibre. -/
public theorem affineIso_natural
    (w : Spec.map (CommRingCat.ofHom (fibreHom φ)) ≫ c.fibreObj.hom = d.fibreObj.hom) :
    let u : d.fibreObj ⟶ c.fibreObj :=
      MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (fibreHom φ))) w trivial
    (resShZ 1).map ((extZ 1).map (dMap 1 φ)) ≫ (affineIso Ω d).hom =
      (affineIso Ω c).hom ≫ (secFunctor Sh (Ω.complex.extend emb)).map u.op := by
  intro u
  let T := (emb).extendFunctor Mod
  have hh := congrArg (fun x ↦ T.map x) (chart_natural Ω c d φ w)
  simp only [Functor.map_comp] at hh
  exact transport_square
    (mapHomologicalComplexExtendIso (U) (dComplex 1 c.R) emb).symm
    (mapHomologicalComplexExtendIso (U) (dComplex 1 d.R) emb).symm
    (mapHomologicalComplexExtendIso ((E f).obj (op c.fibreObj)) Ω.complex emb).symm
    (mapHomologicalComplexExtendIso ((E f).obj (op d.fibreObj)) Ω.complex emb).symm
    _ _ _ _ _ _
    (mapHomologicalComplexExtendIso_inv_naturality (U) (dComplex 1 c.R) (dMap 1 φ) emb)
    (mapHomologicalComplexExtendIso_inv_naturality_functor ((E f).obj (op c.fibreObj))
      Ω.complex ((E f).map u.op) emb) hh

end Affine
end Masullo.ADI.Globalization.SpecialFibre
