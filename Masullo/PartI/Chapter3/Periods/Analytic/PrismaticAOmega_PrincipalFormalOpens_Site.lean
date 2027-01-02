module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Site
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Open
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# Principal formal opens on the étale and pro-étale sites

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. The opens `|f| = 1` of
`affineGeneric c E` are identified with the values of the site functors `sp` and `ν_formal` of the
smooth affine model on the principal formal opens `D(f)`. The element `f` of `𝒪_C ⊗ E` is arbitrary.

* `openRestrict`, `openCongr`: inclusions, and independence of the element `f`.
* `affineOpens`, `openObjectIso`: all formal opens on `affineGeneric c E`.
* `modelOpenIso`, `modelSquare`: the opens of the two generic fibres, with their structure maps.
* `modelEtaleIso`, `modelProIso`: the identifications on `AnalyticEtale` and on `ProEtale`.
* `equationDiagram`, `basisEtaleIso`, `basisProIso`: the identification of the basis diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits TauCeti Huber TopologicalSpace
open Analytification AnalyticSite AnalyticEtale ProEtale AOmega.Specialization
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower affineGeneric
open scoped TensorProduct NormedField Valued

section Immersions

variable {X : AdicSpace.{0}} {V W : AnalyticEtale X}

/-- An étale space maps to an open subspace exactly if its image lies in the open subspace. -/
theorem intoImmersion (hW : PreAdicSpace.IsOpenImmersion W.π.hom) :
    Nonempty (V ⟶ W) ↔ Set.range V.π.hom.base ⊆ Set.range W.π.hom.base := by
  constructor
  · rintro ⟨a⟩ _ ⟨x, rfl⟩
    rw [← AnalyticEtale.w a]
    exact ⟨((toAdic X).map a).hom.base x, (AdicSpace.comp_hom_base_apply _ _ x).symm⟩
  · intro h
    exact ⟨AnalyticEtale.homMk (AdicSpace.liftOfIsOpenImmersion W.π V.π h)
      (AdicSpace.liftOfIsOpenImmersion_fac _ _ _)⟩

/-- Maps to an open subspace are unique. -/
theorem immersionUnique (hW : PreAdicSpace.IsOpenImmersion W.π.hom) (a b : V ⟶ W) : a = b := by
  apply (toAdic X).map_injective
  rw [← cancel_mono W.π, AnalyticEtale.w, AnalyticEtale.w]

/-- Open subspaces with the same image are isomorphic as étale spaces. -/
@[expose] def immersionIso (hV : PreAdicSpace.IsOpenImmersion V.π.hom)
    (hW : PreAdicSpace.IsOpenImmersion W.π.hom)
    (h : Set.range V.π.hom.base = Set.range W.π.hom.base) : V ≅ W where
  hom := ((intoImmersion hW).mpr h.subset).some
  inv := ((intoImmersion hV).mpr h.superset).some
  hom_inv_id := immersionUnique hV _ _
  inv_hom_id := immersionUnique hW _ _

end Immersions

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hD" => rigid_analytic (smoothModel c E)
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "FS" => FormalOpens (formalSpace (Analytification.sp ψ))
local notation "𝓑" => principalOpens ψ

section Affine

variable {E}

/-- The principal formal open `D(f)` as an object of the formal Zariski site. -/
@[expose] def principalFormal (f : O ⊗[ℤ] E.obj) : FS := ⟨principalOpen ψ f⟩

theorem openObject_immersion (f : O ⊗[ℤ] E.obj) :
    PreAdicSpace.IsOpenImmersion (openObject c f).π.hom := openInclusion_open c f

theorem openObject_range (f : O ⊗[ℤ] E.obj) : Set.range (openObject c f).π.hom.base =
    affineSpecialization c E ⁻¹' (principalOpen ψ f : Set _) := openInclusion_range c f

/-- Restriction of the open `|f| = 1` to `|g| = 1` for an inclusion `D(g) ⊆ D(f)`. -/
@[expose] def openRestrict {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f) :
    openObject c g ⟶ openObject c f :=
  ((intoImmersion (V := openObject c g) (openObject_immersion c f)).mpr
    (openInclusion_mono c h)).some

/-- The restriction is the inclusion over the affine generic fibre. -/
theorem openRestrict_inclusion {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f) :
    (toAdic _).map (openRestrict c h) ≫ openInclusion c f = openInclusion c g :=
  AnalyticEtale.w (openRestrict c h)

/-- Maps to the open `|f| = 1` over the affine generic fibre are unique. -/
theorem openObject_unique {f : O ⊗[ℤ] E.obj} {V : AnalyticEtale (affineGeneric c E)}
    (a b : V ⟶ openObject c f) : a = b := immersionUnique (openObject_immersion c f) a b

theorem openRestrict_id {f : O ⊗[ℤ] E.obj} (h : principalOpen ψ f ≤ principalOpen ψ f) :
    openRestrict c h = 𝟙 _ := openObject_unique c _ _

theorem openRestrict_comp {f g k : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f)
    (h' : principalOpen ψ k ≤ principalOpen ψ g) :
    openRestrict c h' ≫ openRestrict c h = openRestrict c (h'.trans h) := openObject_unique c _ _

/-- The open `|f| = 1` depends only on the principal formal open `D(f)`. -/
@[expose] def openCongr {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ f = principalOpen ψ g) :
    openObject c f ≅ openObject c g where
  hom := openRestrict c h.le
  inv := openRestrict c h.ge
  hom_inv_id := openObject_unique c _ _
  inv_hom_id := openObject_unique c _ _

variable (E)

/-- The étale spaces over `affineGeneric c E` defined by the opens of the special fibre. -/
@[expose] def affineOpens : FS ⥤ AnalyticEtale (affineGeneric c E) :=
  (formalEquiv _).inverse ⋙ openCharts hX (affineSpecialization c E)

/-- The pro-étale spaces over `affineGeneric c E` defined by the opens of the special fibre. -/
@[expose] def affineProOpens : FS ⥤ AnalyticProEtale (affineGeneric c E) hX :=
  affineOpens c E ⋙ ν_X _ hX

variable {E}

theorem affineOpens_unique {U : FS} {V : AnalyticEtale (affineGeneric c E)}
    (a b : V ⟶ (affineOpens c E).obj U) : a = b :=
  openUnique hX (affineSpecialization c E) a b

theorem openChart_immersion {X : AdicSpace.{0}} (h : X.IsLocallyNoetherianAnalytic) {T : Type}
    [TopologicalSpace T] (s : C(X.obj, T)) (U : Opens T) :
    PreAdicSpace.IsOpenImmersion (openChart h s U).π.hom :=
  inferInstanceAs (PreAdicSpace.IsOpenImmersion
    (X.ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩).hom)

theorem openChart_range {X : AdicSpace.{0}} (h : X.IsLocallyNoetherianAnalytic) {T : Type}
    [TopologicalSpace T] (s : C(X.obj, T)) (U : Opens T) :
    Set.range (openChart h s U).π.hom.base = s ⁻¹' U :=
  X.range_ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The open `|f| = 1` is the étale
space defined by the principal formal open `D(f)`. -/
@[expose] def openObjectIso (f : O ⊗[ℤ] E.obj) :
    openObject c f ≅ (affineOpens c E).obj (principalFormal c f) :=
  immersionIso (openObject_immersion c f) (openChart_immersion hX _ _)
    ((openObject_range c f).trans (openChart_range hX _ _).symm)

theorem openObjectIso_natural {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f)
    (i : principalFormal c g ⟶ principalFormal c f) :
    openRestrict c h ≫ (openObjectIso c f).hom =
      (openObjectIso c g).hom ≫ (affineOpens c E).map i := affineOpens_unique c _ _

end Affine

section Model

variable {E}

private theorem sp_range (f : O ⊗[ℤ] E.obj) :
    Set.range ((sp (smoothModel c E)).obj (principalFormal c f)).π.hom.base =
      specialization (smoothModel c E) ⁻¹' (principalOpen ψ f : Set _) :=
  openChart_range hD _ _

private theorem sp_immersion (f : O ⊗[ℤ] E.obj) : PreAdicSpace.IsOpenImmersion
    ((sp (smoothModel c E)).obj (principalFormal c f)).π.hom := openChart_immersion hD _ _

private theorem model_range (f : O ⊗[ℤ] E.obj) :
    Set.range (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m).hom.base =
      Set.range (openInclusion c f).hom.base := by
  rw [← specialization_image, ← sp_range, ← Set.range_comp]
  exact congrArg Set.range (funext fun x => AdicSpace.comp_hom_base_apply _ _ x)

private theorem model_immersion (f : O ⊗[ℤ] E.obj) : PreAdicSpace.IsOpenImmersion
    (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m).hom := by
  have := sp_immersion c f
  have : PreAdicSpace.IsOpenImmersion (smoothModelRigidIso c E).hom.hom := inferInstance
  exact inferInstanceAs (PreAdicSpace.IsOpenImmersion (_ ≫ _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The open of the generic fibre of
the smooth affine model above `D(f)` is isomorphic to `openFibre c f`. The isomorphism is determined by
`modelOpenIso_inclusion`. -/
def modelOpenIso (f : O ⊗[ℤ] E.obj) :
    (toAdic _).obj ((sp (smoothModel c E)).obj (principalFormal c f)) ≅ openFibre c f :=
  have : PreAdicSpace.IsOpenImmersion (openInclusion c f).hom := openInclusion_open c f
  have : PreAdicSpace.IsOpenImmersion
    (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m).hom := model_immersion c f
  { hom := AdicSpace.liftOfIsOpenImmersion (openInclusion c f)
      (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m) (model_range c f).subset
    inv := AdicSpace.liftOfIsOpenImmersion
      (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m) (openInclusion c f)
        (model_range c f).superset
    hom_inv_id := by
      rw [← cancel_mono (((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m), Category.assoc,
        AdicSpace.liftOfIsOpenImmersion_fac, AdicSpace.liftOfIsOpenImmersion_fac, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (openInclusion c f), Category.assoc,
        AdicSpace.liftOfIsOpenImmersion_fac, AdicSpace.liftOfIsOpenImmersion_fac, Category.id_comp] }

/-- The isomorphism `modelOpenIso` is compatible with the structure maps to the generic fibres. -/
theorem modelOpenIso_inclusion (f : O ⊗[ℤ] E.obj) :
    (modelOpenIso c f).hom ≫ openInclusion c f =
      ((sp (smoothModel c E)).obj (principalFormal c f)).π ≫ m :=
  have := openInclusion_open c f
  AdicSpace.liftOfIsOpenImmersion_fac _ _ _

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The open above `D(f)` in the
generic fibre of the model is the fibre product with the open `|f| = 1`. -/
theorem modelSquare (f : O ⊗[ℤ] E.obj) :
    IsPullback ((sp (smoothModel c E)).obj (principalFormal c f)).π (modelOpenIso c f).hom m
      (openObject c f).π :=
  IsPullback.of_vert_isIso ⟨(modelOpenIso_inclusion c f).symm⟩

/-- The isomorphisms `modelOpenIso` commute with inclusions of principal formal opens. -/
theorem modelOpenIso_natural {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f)
    (i : principalFormal c g ⟶ principalFormal c f) :
    (toAdic _).map ((sp (smoothModel c E)).map i) ≫ (modelOpenIso c f).hom =
      (modelOpenIso c g).hom ≫ (toAdic _).map (openRestrict c h) := by
  have := openInclusion_open c f
  refine (cancel_mono (openInclusion c f)).mp ?_
  have h₁ := (Category.assoc ((toAdic _).map ((sp (smoothModel c E)).map i)) (modelOpenIso c f).hom
    (openInclusion c f)).trans (congrArg (_ ≫ ·) (modelOpenIso_inclusion c f))
  have h₂ := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ m) (AnalyticEtale.w ((sp (smoothModel c E)).map i)))
  have h₃ := (Category.assoc (modelOpenIso c g).hom ((toAdic _).map (openRestrict c h))
    (openInclusion c f)).trans (congrArg (_ ≫ ·) (openRestrict_inclusion c h))
  exact h₁.trans (h₂.trans ((modelOpenIso_inclusion c g).symm.trans h₃.symm))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. On the étale site of the generic
fibre of the smooth affine model the base change of the open `|f| = 1` is the open above `D(f)`. -/
@[expose] def modelEtaleIso (f : O ⊗[ℤ] E.obj) : (baseChange m hD).obj (openObject c f) ≅
    (sp (smoothModel c E)).obj (principalFormal c f) := changeIso m hD (modelSquare c f)

/-- The identification on the étale site is compatible with the projections to `openFibre c f`. -/
theorem modelEtaleIso_proj (f : O ⊗[ℤ] E.obj) :
    (toAdic _).map (modelEtaleIso c f).hom ≫ (modelOpenIso c f).hom =
      proj m hD (openObject c f) := changeIso_proj m hD (modelSquare c f)

theorem sp_unique {U : FS} {V : AnalyticEtale (smoothModel c E).rigid}
    (a b : V ⟶ (sp (smoothModel c E)).obj U) : a = b :=
  openUnique hD (specialization (smoothModel c E)) a b

/-- The identification on the étale site commutes with inclusions of principal formal opens. -/
theorem modelEtaleIso_natural {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f)
    (i : principalFormal c g ⟶ principalFormal c f) :
    (baseChange m hD).map (openRestrict c h) ≫ (modelEtaleIso c f).hom =
      (modelEtaleIso c g).hom ≫ (sp (smoothModel c E)).map i := sp_unique c _ _

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. On the pro-étale site of the
generic fibre of the smooth affine model the base change of the open `|f| = 1` is the value of
`ν_formal` on `D(f)`. -/
@[expose] def modelProIso (f : O ⊗[ℤ] E.obj) :
    (proChange m hX hD).obj ((ν_X _ hX).obj (openObject c f)) ≅
      (ν_formal (smoothModel c E)).obj (principalFormal c f) :=
  (νChange m hX hD).app (openObject c f) ≪≫ (ν_X _ hD).mapIso (modelEtaleIso c f)

/-- The identification on the pro-étale site commutes with inclusions of principal formal opens. -/
theorem modelProIso_natural {f g : O ⊗[ℤ] E.obj} (h : principalOpen ψ g ≤ principalOpen ψ f)
    (i : principalFormal c g ⟶ principalFormal c f) :
    (proChange m hX hD).map ((ν_X _ hX).map (openRestrict c h)) ≫ (modelProIso c f).hom =
      (modelProIso c g).hom ≫ (ν_formal (smoothModel c E)).map i := by
  have h₁ := (νChange m hX hD).hom.naturality (openRestrict c h)
  have h₂ := congrArg (ν_X _ hD).map (modelEtaleIso_natural c h i)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Model

section AllOpens

/-- The identification of the étale spaces above all opens of the special fibre. -/
@[expose] def affineEtaleIso : affineOpens c E ⋙ baseChange m hD ≅ sp (smoothModel c E) :=
  NatIso.ofComponents (fun U => openChangeIso m hX hD (affineSpecialization c E)
    (specialization (smoothModel c E)) (ContinuousMap.id _)
      (fun x => (affineSpecialization_apply c E x).symm) U.down)
    (fun _ => sp_unique c _ _)

/-- The identification of the pro-étale spaces above all opens of the special fibre. -/
@[expose] def affineProIso :
    affineProOpens c E ⋙ proChange m hX hD ≅ ν_formal (smoothModel c E) :=
  Functor.isoWhiskerLeft (affineOpens c E) (νChange m hX hD) ≪≫
    Functor.isoWhiskerRight (affineEtaleIso c E) (ν_X _ hD)

/-- The identifications of a single principal open and of all opens agree. -/
theorem affineEtaleIso_openObject (f : O ⊗[ℤ] E.obj) :
    (baseChange m hD).map (openObjectIso c f).hom ≫
      (affineEtaleIso c E).hom.app (principalFormal c f) = (modelEtaleIso c f).hom := sp_unique c _ _

theorem affineProIso_openObject (f : O ⊗[ℤ] E.obj) :
    (proChange m hX hD).map ((ν_X _ hX).map (openObjectIso c f).hom) ≫
      (affineProIso c E).hom.app (principalFormal c f) = (modelProIso c f).hom := by
  have h₁ := (νChange m hX hD).hom.naturality (openObjectIso c f).hom
  have h₂ := congrArg (ν_X _ hD).map (affineEtaleIso_openObject c E f)
  rw [Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₂)))

end AllOpens

section Basis

variable {E}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The opens `|e b| = 1` for a
choice `e` of elements presenting the principal formal opens, as a functor on the basis. The choice is
arbitrary, for example `LocalizedTower.equation c`. -/
@[expose] def equationDiagram (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) :
    BasisOpens 𝓑 ⥤ AnalyticEtale (affineGeneric c E) where
  obj b := openObject c (e b)
  map {b b'} i := openRestrict c (((he b).trans_le (basis_le i)).trans (he b').ge)
  map_id _ := openRestrict_id c _
  map_comp _ _ := (openRestrict_comp c _ _).symm

variable (E)

/-- The étale spaces over `affineGeneric c E` defined by the principal formal opens. -/
@[expose] def basisDiagram : BasisOpens 𝓑 ⥤ AnalyticEtale (affineGeneric c E) :=
  basisInclusion 𝓑 ⋙ affineOpens c E

/-- The diagram of the opens `|f| = 1`, with the elements `f` chosen by `LocalizedTower.equation`. -/
@[expose] def chosenDiagram : BasisOpens 𝓑 ⥤ AnalyticEtale (affineGeneric c E) :=
  equationDiagram c (equation c) (equation_open c)

variable {E}

/-- The diagram of the opens `|e b| = 1` does not depend on the choice `e`. -/
@[expose] def equationDiagramIso (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) : equationDiagram c e he ≅ basisDiagram c E :=
  NatIso.ofComponents (fun b => immersionIso (V := openObject c (e b)) (openObject_immersion c (e b))
      (openChart_immersion hX _ _) ((openObject_range c (e b)).trans
        ((congrArg (fun U : Opens _ => affineSpecialization c E ⁻¹' (U : Set _)) (he b)).trans
          (openChart_range hX _ _).symm)))
    (fun _ => affineOpens_unique c _ _)

/-- Independence of the elements presenting the principal formal opens. -/
@[expose] def equationChange (e e' : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (he' : ∀ b, principalOpen ψ (e' b) = b.open) :
    equationDiagram c e he ≅ equationDiagram c e' he' :=
  NatIso.ofComponents (fun b => openCongr c ((he b).trans (he' b).symm))
    (fun _ => openObject_unique c _ _)

theorem equationChange_comp (e e' : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (he' : ∀ b, principalOpen ψ (e' b) = b.open) :
    equationChange c e e' he he' ≪≫ equationDiagramIso c e' he' = equationDiagramIso c e he := by
  ext b
  exact affineOpens_unique c _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The identification of the
opens `|e b| = 1` with the opens above the principal formal opens, over the whole basis diagram on
the étale site of the generic fibre of the model. -/
@[expose] def basisEtaleIso (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) :
    equationDiagram c e he ⋙ baseChange m hD ≅ basisInclusion 𝓑 ⋙ sp (smoothModel c E) :=
  Functor.isoWhiskerRight (equationDiagramIso c e he) (baseChange m hD) ≪≫
    Functor.isoWhiskerLeft (basisInclusion 𝓑) (affineEtaleIso c E)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The identification of the
opens `|e b| = 1` with the diagram `basisInclusion 𝓑 ⋙ ν_formal (smoothModel c E)` on the pro-étale
site. The complex `principalSections` is computed on this diagram. -/
@[expose] def basisProIso (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) :
    (equationDiagram c e he ⋙ ν_X _ hX) ⋙ proChange m hX hD ≅
      basisInclusion 𝓑 ⋙ ν_formal (smoothModel c E) :=
  Functor.isoWhiskerLeft (equationDiagram c e he) (νChange m hX hD) ≪≫
    Functor.isoWhiskerRight (basisEtaleIso c e he) (ν_X _ hD)

/-- On a principal open the identification on the étale site is `modelEtaleIso`. -/
theorem basisEtaleIso_app (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (b : BasisOpens 𝓑)
    (i : principalFormal c (e b) ⟶ b.obj) : (basisEtaleIso c e he).hom.app b =
      (modelEtaleIso c (e b)).hom ≫ (sp (smoothModel c E)).map i := sp_unique c _ _

/-- On a principal open the identification on the pro-étale site is `modelProIso`. -/
theorem basisProIso_app (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (b : BasisOpens 𝓑)
    (i : principalFormal c (e b) ⟶ b.obj) : (basisProIso c e he).hom.app b =
      (modelProIso c (e b)).hom ≫ (ν_formal (smoothModel c E)).map i := by
  have h := (congrArg (ν_X _ hD).map (basisEtaleIso_app c e he b i)).trans
    ((ν_X _ hD).map_comp (modelEtaleIso c (e b)).hom ((sp (smoothModel c E)).map i))
  exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- The identification of the basis diagrams does not depend on the presenting elements. -/
theorem basisProIso_change (e e' : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (he' : ∀ b, principalOpen ψ (e' b) = b.open) :
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (equationChange c e e' he he') (ν_X _ hX))
      (proChange m hX hD) ≪≫ basisProIso c e' he' = basisProIso c e he := by
  ext b
  have h₁ := (νChange m hX hD).hom.naturality ((equationChange c e e' he he').hom.app b)
  have h₂ : (baseChange m hD).map ((equationChange c e e' he he').hom.app b) ≫
      (basisEtaleIso c e' he').hom.app b = (basisEtaleIso c e he).hom.app b := sp_unique c _ _
  have h₃ := congrArg (ν_X _ hD).map h₂
  rw [Functor.map_comp] at h₃
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₃)))

end Basis

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
