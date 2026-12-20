module

public import Masullo.PartII.Chapter2.Globalisation.Classical
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Affine
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamWedge
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction

/-! # The ordinary de Rham complex with the unit connection

On an affine chart over an affine base open, the tensor with the regular
module is identified by multiplication. Writing the inverse on monomials
makes it independent of the base open and identifies the differential.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open scoped TensorProduct
universe u

section
variable {H : Situation.{u}}
local notation "Oₓ" => _root_.SheafOfModules.unit H.X.ringCatSheaf

private def abForms (H : Situation.{u}) : CochainComplex (TopCat.Sheaf Ab.{u} H.X.carrier) ℕ :=
  (_root_.SheafOfModules.toSheaf _ |>.mapHomologicalComplex _).obj H.f.deRhamComplex

variable (c : GlobalCris.Chart H) (k : ℕ)

private def geomEquiv {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) :
    Γ(p.relativeDifferentialForms (n : ℤ), U) ≃+
      Γ(X,U) ⊗[Γ(X,U)] (⋀[Γ(X,U)]^n (CommRingCat.KaehlerDifferential (p.appLE V U a))) :=
  (formsSectionsIso p hu hv a n).toLinearEquiv.toAddEquiv.trans
    (TensorProduct.lid Γ(X,U) _).symm.toAddEquiv


private def geom {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    Γ(p.relativeDifferentialForms (n : ℤ), U) :=
  (formsSectionsIso p hu hv a n).inv (m • exteriorPower.ιMulti Γ(X,U) n
    (fun i => CommRingCat.KaehlerDifferential.d (f := p.appLE V U a) (t i)))

private def monoForm (m : c.base.R) (t : Fin k → c.base.R) :
    Γ(H.f.relativeDifferentialForms (k : ℤ), c.U.1) :=
  geom H.f c.U.property c.V.property c.over k m t

private def geomMono {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    Γ(X,U) ⊗[Γ(X,U)] (⋀[Γ(X,U)]^n (CommRingCat.KaehlerDifferential (p.appLE V U a))) :=
  m ⊗ₜ[Γ(X,U)] exteriorPower.ιMulti Γ(X,U) n
    (fun i => CommRingCat.KaehlerDifferential.d (f := p.appLE V U a) (t i))

private theorem geom_lid {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    (geomEquiv p hu hv a n).symm (geomMono p a n m t) = geom p hu hv a n m t := by
  let w := exteriorPower.ιMulti Γ(X,U) n
      (fun i => CommRingCat.KaehlerDifferential.d (f := p.appLE V U a) (t i))
  let D := CommRingCat.KaehlerDifferential (p.appLE V U a)
  change (formsSectionsIso p hu hv a n).inv
    ((TensorProduct.lid Γ(X,U) (⋀[Γ(X,U)]^n D)) (m ⊗ₜ[Γ(X,U)] w)) = _
  rw [TensorProduct.lid_tmul]
  rfl

private theorem geom_exists {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) :
    ∃ e : Γ(p.relativeDifferentialForms (n : ℤ), U) ≃+
      Γ(X,U) ⊗[Γ(X,U)] (⋀[Γ(X,U)]^n (CommRingCat.KaehlerDifferential (p.appLE V U a))),
    ∀ (m : Γ(X,U)) (t : Fin n → Γ(X,U)), e.symm (geomMono p a n m t) = geom p hu hv a n m t :=
  ⟨geomEquiv p hu hv a n, geom_lid p hu hv a n⟩

private theorem chart_exists :
    ∃ e : ((abForms H).X k).obj.obj (op c.U.1) ≃+ c.forms Oₓ k,
    ∀ (m : c.base.R) (t : Fin k → c.base.R),
      e.symm (c.monomial Oₓ m t) = monoForm c k m t := by
  obtain ⟨e,he⟩ := geom_exists H.f c.U.property c.V.property c.over k
  exact ⟨e, fun m t => he m t⟩

private def regularSections := (chart_exists c k).choose

private theorem regularSections_monomial (m : c.base.R) (t : Fin k → c.base.R) :
    (regularSections c k).symm (c.monomial Oₓ m t) = monoForm c k m t :=
  (chart_exists c k).choose_spec m t

private theorem changeOpen {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V W : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (hw : IsAffineOpen W) (a : U ≤ p ⁻¹ᵁ V) (b : U ≤ p ⁻¹ᵁ W)
    (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    (formsSectionsIso p hu hv a n).inv (m • exteriorPower.ιMulti Γ(X,U) n
      (fun i => CommRingCat.KaehlerDifferential.d (f := p.appLE V U a) (t i))) =
    (formsSectionsIso p hu hw b n).inv (m • exteriorPower.ιMulti Γ(X,U) n
      (fun i => CommRingCat.KaehlerDifferential.d (f := p.appLE W U b) (t i))) := by
  rw [map_smul, map_smul, formsSectionsIso_inv_ιMulti_d, formsSectionsIso_inv_ιMulti_d]

private theorem geom_restrict {X S : Scheme.{u}} (p : X ⟶ S)
    {U U' : X.Opens} {V V' : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (hu' : IsAffineOpen U') (hv' : IsAffineOpen V')
    (a : U ≤ p ⁻¹ᵁ V) (a' : U' ≤ p ⁻¹ᵁ V') (h : U' ≤ U)
    (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    (p.relativeDifferentialForms (n : ℤ)).presheaf.map (homOfLE h).op (geom p hu hv a n m t) =
      geom p hu' hv' a' n (X.presheaf.map (homOfLE h).op m)
        (fun i => X.presheaf.map (homOfLE h).op (t i)) := by
  let h' : U' ≤ p ⁻¹ᵁ V := h.trans a
  have ht := formsSectionsIso_inv_restrict hu hu' hv a h' h n
    (m • exteriorPower.ιMulti Γ(X,U) n
      (fun j => CommRingCat.KaehlerDifferential.d (f := p.appLE V U a) (t j)))
  rw [formsRestriction, formsMap_smul, formsMap_ιMulti_d] at ht
  unfold geom
  rw [ht]
  exact changeOpen p hu' hv hv' h' a' n _ (fun i => X.presheaf.map (homOfLE h).op (t i))

private theorem monoForm_restrict {a b : GlobalCris.Chart H} (h : a.U.1 ≤ b.U.1)
    (_hv : a.V.1 ≤ b.V.1) (m : Γ(H.X,b.U.1)) (t : Fin k → Γ(H.X,b.U.1)) :
    (H.f.relativeDifferentialForms (k : ℤ)).presheaf.map (homOfLE h).op (monoForm b k m t) =
      monoForm a k (H.X.presheaf.map (homOfLE h).op m)
        (fun i => H.X.presheaf.map (homOfLE h).op (t i)) :=
  geom_restrict H.f b.U.property b.V.property a.U.property a.V.property b.over a.over h k m t

private theorem geom_d {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) (m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    (p.deRhamComplex.d n (n+1)).val.app (op U) (geom p hu hv a n m t) =
      geom p hu hv a (n+1) 1 (Fin.cons m t) := by
  have h := deRhamComplex_d_formsSectionsIso p hu hv a n (Fin.cons m t)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  unfold geom
  rw [one_smul]
  exact h

private theorem leftWedge_D {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (n : ℕ) (t : Fin n → R) (b : R) :
    (Crystalline.leftWedge n).flip
      (exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A R (t i)))
      (KaehlerDifferential.D A R b) =
      exteriorPower.ιMulti R (n + 1)
        (fun i => KaehlerDifferential.D A R (Fin.cons (α := fun _ => R) b t i)) := by
  rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
  exact congrArg (exteriorPower.ιMulti R (n+1)) (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ])

private def regularTwist (conn : ZariskiConnection (H := H) Oₓ)
    (hd : ∀ (c : GlobalCris.Chart H) (m : c.base.R),
      conn.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m) :
    TwistedDeRham conn where
  complex := abForms H
  sections := regularSections
  laws := by
    constructor
    · intro a b h hv n m t
      apply (regularSections a n).symm.injective
      refine ((regularSections a n).symm_apply_apply _).trans ?_
      let r := (H.f.relativeDifferentialForms (n : ℤ)).presheaf.map (homOfLE h).op
      exact (congrArg r (regularSections_monomial b n m t)).trans
        ((monoForm_restrict n h hv m t).trans (regularSections_monomial a n
          (H.X.presheaf.map (homOfLE h).op m) _).symm)
    · intro a n t
      let w := (Crystalline.leftWedge n).flip
        (exteriorPower.ιMulti a.base.R n (fun i => KaehlerDifferential.D a.A a.base.R (t i)))
      let u := TensorProduct.map (LinearMap.id (R := a.base.R) (M := a.sections Oₓ)) w
      have hu (m : a.sections Oₓ) (b : a.base.R) :
          u (m ⊗ₜ[a.base.R] KaehlerDifferential.D a.A a.base.R b) =
            a.monomial Oₓ m (Fin.cons b t) := by
        exact (TensorProduct.map_tmul _ _ _ _).trans
          (congrArg (fun z => m ⊗ₜ[a.base.R] z) (leftWedge_D n t b))
      refine ⟨u.toAddMonoidHom, hu, fun m => ?_⟩
      apply (regularSections a (n+1)).symm.injective
      refine ((regularSections a (n+1)).symm_apply_apply _).trans ?_
      let d := (H.f.deRhamComplex.d n (n+1)).val.app (op a.U.1)
      exact (congrArg d (regularSections_monomial a n m t)).trans
        ((geom_d H.f a.U.property a.V.property a.over n m t).trans
          ((congrArg (regularSections a (n+1)).symm
            ((congrArg u (hd a m)).trans (hu (1 : a.base.R) m))).trans
              (regularSections_monomial a (n+1) 1 (Fin.cons m t))).symm)

private theorem twistedMono (conn : ZariskiConnection (H := H) Oₓ)
    (hd : ∀ (c : GlobalCris.Chart H) (m : c.base.R),
      conn.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m)
    (m : c.base.R) (t : Fin k → c.base.R) :
    ((regularTwist conn hd).sections c k).symm (c.monomial Oₓ m t) = monoForm c k m t := by
  exact regularSections_monomial c k m t

end
variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))
local notation "S₀" => Spec (CommRingCat.of B)
local notation "J" => Opens.grothendieckTopology Y.carrier

/-- Base module sheaf in the universe and scalar convention of GB Remark 6.2.2. -/
@[expose] public def linearSections :
    _root_.SheafOfModules.{u} (relativeFormsScalars g) ⥤
      Sheaf (J) (ModuleCat.{u+1} Γ(S₀, ⊤)) := by
  let u := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
  let W := relativeFormsSections g ⋙ (Functor.whiskeringRight Y.Opensᵒᵖ _ _).obj u
  have h (P : _root_.SheafOfModules.{u} (relativeFormsScalars g)) :
      Presheaf.IsSheaf (J) (W.obj P) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Γ(S₀, ⊤))
      AddCommGrpCat.{u}) P.isSheaf
  let T : _root_.SheafOfModules.{u} (relativeFormsScalars g) ⥤
      Sheaf (J) (ModuleCat.{u} Γ(S₀, ⊤)) :=
    { obj := fun P => ⟨W.obj P, h P⟩
      map := fun a => ⟨W.map a⟩
      map_id := fun P => Sheaf.hom_ext (W.map_id P)
      map_comp := fun a b => Sheaf.hom_ext (W.map_comp a b) }
  exact T ⋙ sheafCompose (J) (ModuleCat.uliftFunctor.{u+1,u} Γ(S₀, ⊤))

/-- The lifted restriction of scalars preserves zero. -/
public theorem linearSections_zero : (linearSections g).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

attribute [local instance] linearSections_zero

private theorem linearAction (U : Y.Opens) (V : (S₀).Opens)
    (e : U ≤ g ⁻¹ᵁ V) (k : ℕ) (a : Γ(S₀,⊤))
    (x : Γ(g.relativeDifferentialForms (k : ℤ),U)) :
    let b := g.appLE V U e ((S₀).presheaf.map (homOfLE le_top).op a)
    (ULift.up (b • x) :
      ((linearSections g).obj ((relativeDeRham g).X k)).obj.obj (op U)) =
      a • (show ((linearSections g).obj ((relativeDeRham g).X k)).obj.obj (op U)
        from ULift.up x) := by
  let S := S₀
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
  let W := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := Scheme.ΓSpecIso (CommRingCat.of B)
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let j := (inverseImageStructureMap g).hom
  have h : t ≫ j.app (op ⊤) = g.appTop :=
    congrArg (fun z => z.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf Y.sheaf (inverseImageStructureMap g)).symm.trans
        ((adj.homEquiv S.sheaf Y.sheaf).apply_symm_apply ⟨g.c⟩))
  have h' : q.hom ≫ q.inv ≫ t ≫ W.presheaf.map (𝟙 (op ⊤)) ≫ W.presheaf.map i ≫ j.app (op U) =
      S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ g.appLE V U e := by
    erw [Iso.hom_inv_id_assoc, W.presheaf.map_id, Category.id_comp, j.naturality i,
      ← Category.assoc, h, g.map_appLE e]
    rfl
  exact congrArg (fun r : Γ(Y,U) => ULift.up (r • x)) (ConcreteCategory.congr_hom h' a).symm


local notation "H₀" => trivialSituation g
local notation "p₀" => Situation.f (trivialSituation g)
local notation "O₀" => _root_.SheafOfModules.unit Y.ringCatSheaf

private theorem geom_smul {X S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : U ≤ p ⁻¹ᵁ V) (n : ℕ) (b m : Γ(X,U)) (t : Fin n → Γ(X,U)) :
    geom p hu hv a n (b * m) t = b • geom p hu hv a n m t := by
  unfold geom
  rw [mul_smul, map_smul]

private theorem monoForm_smul {H : Situation.{u}} (c : GlobalCris.Chart H)
    (k : ℕ) (b m : c.base.R) (t : Fin k → c.base.R) :
    monoForm c k (b * m) t = (show Γ(H.X,c.U.1) from b) • monoForm c k m t :=
  geom_smul H.f c.U.property c.V.property c.over k b m t

/-- The complex of base-linear forms with the coefficient universe of GB. -/
@[expose] public def linearForms :
    CochainComplex (Sheaf (J) (ModuleCat.{u+1} Γ(S₀, ⊤))) ℕ :=
  ((linearSections g).mapHomologicalComplex _).obj (relativeDeRham g)

private theorem linearTwist (conn : ZariskiConnection (H := H₀) O₀)
    (hd : ∀ (c : GlobalCris.Chart H₀) (m : c.base.R),
      conn.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m) :
    IsLinearDeRham (regularTwist conn hd)
      (linearForms (B := B) p₀) := by
  refine ⟨Iso.refl _, ?_⟩
  intro c k a m t readForm b
  let r := (regularTwist conn hd).sections c k |>.symm
  have hh : r (c.monomial O₀ (b • m) t) =
      (show Γ((H₀).X,c.U.1) from b) • monoForm c k m t :=
    (twistedMono c k conn hd (b * (show c.base.R from m)) t).trans (monoForm_smul c k b m t)
  let T : ModuleCat.{u+1} Γ(S₀,⊤) := ((linearSections (B := B) p₀).obj ((relativeDeRham (B := B) p₀).X k)).obj.obj (op c.U.1)
  let L : Γ((p₀).relativeDifferentialForms (k : ℤ),c.U.1) → T := fun x => ULift.up x
  have hr : r (c.monomial O₀ m t) = monoForm c k m t := twistedMono c k conn hd m t
  refine (congrArg L hh).trans ?_
  refine (linearAction (B := B) p₀ c.U.1 c.V.1 c.over k a (monoForm c k m t)).trans ?_
  exact (congrArg (fun z => (show Γ(S₀,⊤) from a) • L z) hr).symm

/-- Paper: Complete II.2.3.2.1, p. 167. The structure crystal gives the ordinary
relative forms complex in GB's linear description of the self embedding. -/
public theorem regularForms [Smooth (p₀)] :
    ∃ (conn : ZariskiConnection (H := H₀) O₀)
      (_ : Association (GlobalCris.structureCrystal H₀) O₀ conn)
      (K : TwistedDeRham conn),
      IsLinearDeRham K (linearForms (B := B) p₀) := by
  let ψ : PresheafOfModulesOfCommRing.unit (ADIV.crystallineRings H₀) ≅
      ADIV.TaylorIdentification.coeff (GlobalCris.structureCrystal H₀) :=
    eqToIso (GlobalCris.coefficients_structureCrystal H₀).symm
  obtain ⟨conn,s,_,_,hd,_⟩ := ADIV.TaylorIdentification.unitAssociation ψ
  exact ⟨conn, s, regularTwist conn hd, linearTwist g conn hd⟩

end Masullo.PartII.Chapter2.Basis
