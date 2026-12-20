module

public import Masullo.PartII.Chapter2.Globalisation.Restriction
public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
import Masullo.PartII.Chapter2.Globalisation.Basis
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamWedge
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! # Restricting differential forms to affine opens

The generator formula for ordered wedges compares the differentials and
restrictions through the isomorphism of the base with its global functions.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open ADIV.PrimeComparison.CrystallineTower.Finite
open KaehlerDifferential
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {S T R : Type u} [CommRing S] [CommRing T] [CommRing R] [Algebra S R] [Algebra T R]

private theorem diffMap (h : ∀ x, ∃ y, algebraMap S R x = algebraMap T R y) :
    ∃ e : Ω[R⁄S] →ₗ[R] Ω[R⁄T], ∀ x, e (D S R x) = D T R x := by
  let d : Derivation S R (Ω[R⁄T]) :=
    Derivation.mk'
      { toFun := D T R
        map_add' := map_add _
        map_smul' := by
          intro a x
          obtain ⟨b,hb⟩ := h a
          rw [RingHom.id_apply, ← algebraMap_smul R a (D T R x), Algebra.smul_def, hb,
            ← Algebra.smul_def, algebraMap_smul]
          exact (D T R).toLinearMap.map_smul b x }
      (fun a b => (D T R).leibniz a b)
  exact ⟨d.liftKaehlerDifferential, d.liftKaehlerDifferential_comp_D⟩

private theorem changeBase (h : ∀ x, ∃ y, algebraMap S R x = algebraMap T R y)
    (h' : ∀ y, ∃ x, algebraMap T R y = algebraMap S R x) (n : ℕ) :
    ∃ e : (⋀[R]^n Ω[R⁄S]) ≃ₗ[R] (⋀[R]^n Ω[R⁄T]),
      ∀ x : Fin n → R, e (exteriorPower.ιMulti R n (D S R ∘ x)) =
        exteriorPower.ιMulti R n (D T R ∘ x) := by
  obtain ⟨a, ha⟩ := diffMap h
  obtain ⟨b, hb⟩ := diffMap h'
  have hba : b.comp a = LinearMap.id := LinearMap.ext_on (span_range_derivation S R) (by
    rintro _ ⟨x, rfl⟩
    exact (congrArg b (ha x)).trans (hb x))
  have hab : a.comp b = LinearMap.id := LinearMap.ext_on (span_range_derivation T R) (by
    rintro _ ⟨x, rfl⟩
    exact (congrArg a (hb x)).trans (ha x))
  refine ⟨LinearEquiv.ofLinearMap (exteriorPower.map n a) (exteriorPower.map n b)
    (by rw [← exteriorPower.map_comp, hab, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, hba, exteriorPower.map_id]), fun x => ?_⟩
  exact (exteriorPower.map_apply_ιMulti a _).trans
    (congrArg (exteriorPower.ιMulti R n) (funext fun j => ha (x j)))
end

section
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Algebraic de Rham forms as a complex of presheaves on the affine étale site. -/
@[expose] public def chartFormsNat : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} (A ⧸ G.I)) ℕ :=
  let F := toSmoothAlgebra f ⋙ SmoothAlgebra.toAlgebra (A ⧸ G.I) ⋙
    ADIV.PrimeComparison.CrystallineTower.Finite.formsFunctor (A ⧸ G.I)
  { X := fun i => F ⋙ HomologicalComplex.eval _ _ i
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun c => (F.obj c).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun c => (F.obj c).d_comp_d i j k) }

/-- The affine étale complex of algebraic forms extended by zero in negative degrees. -/
@[expose] public def chartForms : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} (A ⧸ G.I)) :=
  ⟨(chartFormsNat f).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

local notation "B₀" => (A ⧸ G.I)
local notation "S₀" => Spec (CommRingCat.of B₀)
local notation "U₀" C:arg => Scheme.AffineZariskiSite.toOpens C
local notation "Et" C:arg => Functor.obj (zariskiToEtale X) C

variable (C : X.AffineZariskiSite)

private theorem above : U₀ C ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial

private theorem scalars :
    chartScalars f (Et C) = ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫
      f.appLE ⊤ (U₀ C) (above f C)).hom := by
  have he := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top S₀) C.property (above f C)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at he
  have h := (chartScalars_map f (Et C)).trans he.symm
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private def sections : CochainComplex (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} B₀) ℕ :=
  letI := relativeFormsSections_preservesZero f
  let V := relativeFormsSections f ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Scheme.AffineZariskiSite.toOpensFunctor X).op
  (V.mapHomologicalComplex _).obj (relativeDeRham f)

private theorem chart_scalar (p : ℕ)
    (r : B₀) (x : ((sections f).X p).obj (op C)) :
    r • x = (show Γ(X,U₀ C) from chartScalars f (Et C) r) •
      (show Γ(Scheme.Hom.relativeDifferentialForms f (p : ℤ), (U₀ C)) from x) := by
  let S := S₀
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let i := (homOfLE (le_top : (U₀ C) ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap f).hom
  have h : t ≫ a.app (op ⊤) = f.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf X.sheaf (inverseImageStructureMap f)).symm.trans
        ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply ⟨f.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op (U₀ C)) =
      q ≫ f.appTop ≫ X.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  have hs : (show Γ(X,U₀ C) from chartScalars f (Et C) r) = ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ f.appLE ⊤ (U₀ C) (above f C)) r := RingHom.congr_fun (scalars f C) r
  rw [hs]
  exact congrArg (fun b : Γ(X,(U₀ C)) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms f (p : ℤ), (U₀ C)) from x))
    (ConcreteCategory.congr_hom h' r)


local notation "φ" => Scheme.Hom.appLE f ⊤ (U₀ C) (above f C)

private def algebraForms (p : ℕ) : ModuleCat.{u} B₀ :=
  ((chartFormsNat f).X p).obj (op (Et C))

private def gen (p : ℕ) (x : Fin (p + 1) → Γ(X,U₀ C)) : algebraForms f C p :=
  letI := (show B₀ →+* Γ(X,U₀ C) from chartScalars f (Et C)).toAlgebra
  wedge B₀ x

private def geoRaw (p : ℕ) (x : Fin (p + 1) → Γ(X,U₀ C)) : Γ(f.relativeDifferentialForms (p : ℤ),U₀ C) :=
  (formsSectionsIso f C.property (isAffineOpen_top _) (above f C) p).inv
    (x 0 • exteriorPower.ιMulti Γ(X,U₀ C) p (fun i => CommRingCat.KaehlerDifferential.d (f := φ) (x i.succ)))

private def includeForms (p : ℕ) (z : Γ(f.relativeDifferentialForms (p : ℤ),U₀ C)) :
    ((sections f).X p).obj (op C) := z

private def geo (p : ℕ) (x : Fin (p + 1) → Γ(X,U₀ C)) : ((sections f).X p).obj (op C) :=
  includeForms f C p (geoRaw f C p x)

private theorem include_d (p : ℕ) (z : Γ(f.relativeDifferentialForms (p : ℤ),U₀ C)) :
    ((sections f).d p (p+1)).app (op C) (includeForms f C p z) =
      includeForms f C (p+1) ((f.deRhamComplex.d p (p+1)).val.app (op (U₀ C)) z) := by
  rfl

private theorem include_map {V : X.AffineZariskiSite} (h : V ⟶ C) (p : ℕ)
    (z : Γ(f.relativeDifferentialForms (p : ℤ),U₀ C)) :
    ((sections f).X p).map h.op (includeForms f C p z) =
      includeForms f V p ((f.relativeDifferentialForms (p : ℤ)).presheaf.map
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono (leOfHom h))).op z) := by
  rfl

private theorem comparison (p : ℕ) :
    ∃ e : algebraForms f C p ≅ ((sections f).X p).obj (op C),
      ∀ x, e.hom (gen f C p x) = geo f C p x := by
  let ψ : B₀ →+* Γ(X,U₀ C) := chartScalars f (Et C)
  let := ψ.toAlgebra
  let := (φ).hom.toAlgebra
  have hh (b : B₀) : ψ b = (φ) ((Scheme.ΓSpecIso _).inv b) := RingHom.congr_fun (scalars f C) b
  obtain ⟨e, he⟩ := changeBase (S := B₀) (T := Γ(S₀,⊤)) (R := Γ(X,U₀ C))
    (fun b => ⟨_, hh b⟩) (fun y => ⟨(Scheme.ΓSpecIso _).hom y, by
      change (φ) y = ψ ((Scheme.ΓSpecIso _).hom y)
      rw [hh]
      exact congrArg (φ) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id y).symm⟩) p
  let a := formsSectionsIso f C.property (isAffineOpen_top _) (above f C) p
  let w := e.trans a.symm.toLinearEquiv
  let l : algebraForms f C p ⟶ ((sections f).X p).obj (op C) :=
    ModuleCat.ofHom (X := algebraForms f C p) (Y := ((sections f).X p).obj (op C))
      { toFun := fun x => w x
        map_add' := w.map_add
        map_smul' := fun r x => by
          change w (ψ r • (show (⋀[Γ(X,U₀ C)]^p Ω[Γ(X,U₀ C)⁄B₀]) from x)) = r • (show ((sections f).X p).obj (op C) from w x)
          rw [chart_scalar, map_smul]
          rfl }
  have : IsIso l := (ConcreteCategory.isIso_iff_bijective _).mpr w.bijective
  refine ⟨asIso l, fun x => ?_⟩
  have h : e (x 0 • exteriorPower.ιMulti Γ(X,U₀ C) p (D B₀ Γ(X,U₀ C) ∘ (fun i : Fin p => x i.succ))) =
      x 0 • exteriorPower.ιMulti Γ(X,U₀ C) p (D Γ(S₀,⊤) Γ(X,U₀ C) ∘ (fun i : Fin p => x i.succ)) := by
    rw [map_smul, he]
  have hw (z : algebraForms f C p) : (asIso l).hom z =
      includeForms f C p (a.inv (e z)) := by rfl
  rw [hw]
  unfold geo geoRaw
  apply congrArg (includeForms f C p)
  apply congrArg (fun y => a.inv y)
  exact h

private theorem gen_ext (p : ℕ) {M : ModuleCat.{u} B₀} (g h : algebraForms f C p ⟶ M)
    (he : ∀ x, g (gen f C p x) = h (gen f C p x)) : g = h := by
  let R := Γ(X,U₀ C)
  let := (show B₀ →+* R from chartScalars f (Et C)).toAlgebra
  apply ModuleCat.hom_ext
  exact LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := B₀) (D B₀ R)
    (span_range_derivation B₀ R) p) (by rintro _ ⟨x,rfl⟩; exact he x)

private theorem gen_d (p : ℕ) (x : Fin (p+1) → Γ(X,U₀ C)) :
    ((chartFormsNat f).d p (p+1)).app (op (Et C)) (gen f C p x) =
      gen f C (p+1) (Fin.cons 1 x) := by
  let R := Γ(X,U₀ C)
  let := (show B₀ →+* R from chartScalars f (Et C)).toAlgebra
  change ((deRhamComplex B₀ R).d p (p+1)) (wedge B₀ (T := R) x) =
    wedge B₀ (T := R) (Fin.cons 1 x)
  rw [deRhamComplex_d]
  exact (deRhamDifferential_smul_ιMulti_D (A := B₀) (B := R) p x).trans
    (one_smul (Γ(X,U₀ C)) _).symm

private theorem geo_d (p : ℕ) (x : Fin (p+1) → Γ(X,U₀ C)) :
    ((sections f).d p (p+1)).app (op C) (geo f C p x) =
      geo f C (p+1) (Fin.cons 1 x) := by
  have he := deRhamComplex_d_formsSectionsIso f C.property (isAffineOpen_top _) (above f C) p x
  unfold geo
  rw [include_d]
  unfold geoRaw
  rw [he, Fin.cons_zero, one_smul]
  simp only [Fin.cons_succ]

private theorem geo_map {V : X.AffineZariskiSite} (h : V ⟶ C) (p : ℕ)
    (x : Fin (p+1) → Γ(X,U₀ C)) :
    ((sections f).X p).map h.op (geo f C p x) =
      geo f V p (fun i => X.presheaf.map
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono (leOfHom h))).op (x i)) := by
  let i := Scheme.AffineZariskiSite.toOpens_mono (leOfHom h)
  have ht := formsSectionsIso_inv_restrict C.property V.property (isAffineOpen_top _)
    (above f C) (above f V) i p
    (x 0 • exteriorPower.ιMulti Γ(X,U₀ C) p
      (fun j => CommRingCat.KaehlerDifferential.d (f := φ) (x j.succ)))
  rw [formsRestriction, formsMap_smul, formsMap_ιMulti_d] at ht
  unfold geo
  rw [include_map]
  apply congrArg (includeForms f V p)
  unfold geoRaw
  rw [ht]

private theorem gen_map {V : X.AffineZariskiSite} (h : V ⟶ C) (p : ℕ)
    (x : Fin (p+1) → Γ(X,U₀ C)) :
    ((chartFormsNat f).X p).map ((zariskiToEtale X).map h).op (gen f C p x) =
      gen f V p (fun i => X.presheaf.map
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono (leOfHom h))).op (x i)) :=
  formsMap_wedge (etaleAlgebraMap f ((zariskiToEtale X).map h)).hom x

local notation "Z" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat B₀))
  (Functor.op (zariskiToEtale X))

private def isoTerms (p : ℕ) :
    (Z).obj ((chartFormsNat f).X p) ≅ (sections f).X p :=
  NatIso.ofComponents (fun C => (comparison f C.unop p).choose) (by
    intro C V h
    apply gen_ext f C.unop p
    intro x
    have h₁ := (comparison f C.unop p).choose_spec x
    have h₂ := gen_map f C.unop h.unop p x
    exact ((congrArg ((comparison f V.unop p).choose.hom) h₂).trans
      ((comparison f V.unop p).choose_spec _)).trans
        ((congrArg (((sections f).X p).map h) h₁).trans
          (geo_map f C.unop h.unop p x)).symm)

private def isoComplex : ((Z).mapHomologicalComplex _).obj (chartFormsNat f) ≅ sections f :=
  HomologicalComplex.Hom.isoOfComponents (isoTerms f) (by
    rintro p _ rfl
    refine NatTrans.ext (funext fun C => ?_)
    apply gen_ext f C.unop p
    intro x
    exact ((congrArg (((sections f).d p (p + 1)).app C)
      ((comparison f C.unop p).choose_spec x)).trans (geo_d f C.unop p x)).trans
        ((congrArg (comparison f C.unop (p+1)).choose.hom (gen_d f C.unop p x)).trans
          ((comparison f C.unop (p+1)).choose_spec _)).symm)

/-- The derived limit of the algebraic de Rham complexes on affine opens computes
the Zariski de Rham complex of the scheme. -/
public theorem chartForms_limit :
    Nonempty (Plus.ι.obj (lim.rightDerivedFunctorPlus.obj (Plus.Q.obj
      ((Z).mapCochainComplexPlus.obj (chartForms f)))) ≅ zariskiDeRhamCohomology f) := by
  let i := ComplexShape.embeddingUpNat
  let P : CochainComplex.Plus (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} B₀) :=
    ⟨(sections f).extend i, 0, inferInstance⟩
  let d := (HomologicalComplex.mapHomologicalComplexExtendIso (Z) (chartFormsNat f) i).symm ≪≫
    (i.extendFunctor _).mapIso (isoComplex f)
  let e := Plus.ι.preimageIso (X := Plus.Q.obj ((Z).mapCochainComplexPlus.obj (chartForms f)))
    (Y := Plus.Q.obj P) (Q.mapIso d)
  obtain ⟨b⟩ := hypercohomology f
  exact ⟨Plus.ι.mapIso (lim.rightDerivedFunctorPlus.mapIso e) ≪≫ b⟩
end
end Masullo.PartII.Chapter2.Basis
