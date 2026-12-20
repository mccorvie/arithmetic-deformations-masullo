module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Frobenius_Scalars_Imports

/-! # Changing scalars on alternating cochains

A ring acting by endomorphisms of a complex gives module structures on its terms
and its cohomology. For a semilinear substitution, the induced map on cohomology
after flat scalar extension is the usual tensor map. The comparisons here keep
track of that map.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u

namespace Masullo.PartII.Chapter3.EtaleRestriction.Fractions.ScalarBridge

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : C)

/-- The ring homomorphism on endomorphisms induced by an additive functor. -/
@[expose] public def applyEnd : CategoryTheory.End X →+* CategoryTheory.End (F.obj X) where
  toFun t := .of (F.map t.asHom)
  map_one' := CategoryTheory.End.ext (F.map_id _)
  map_mul' a b := CategoryTheory.End.ext (F.map_comp b.asHom a.asHom)
  map_zero' := CategoryTheory.End.ext (F.map_zero _ _)
  map_add' _ _ := CategoryTheory.End.ext F.map_add
end

private theorem paste {C : Type*} [Category* C] {X Y Z U V W : C}
    {a : X ⟶ Y} {b : Y ⟶ V} {c : V ⟶ W} {d : X ⟶ U} {e : U ⟶ V}
    {f : U ⟶ Z} {g : Z ⟶ W} (h : a ≫ b = d ≫ e) (h' : e ≫ c = f ≫ g) :
    a ≫ b ≫ c = (d ≫ f) ≫ g := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

private theorem mapHomologyIso_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    [ (F ⋙ G).PreservesHomology] (K : ShortComplex C) :
    ((K.map F).mapHomologyIso G).hom ≫ G.map (K.mapHomologyIso F).hom =
      (K.mapHomologyIso (F ⋙ G)).hom := by
  let h := K.homologyData.left
  let h₁ := (h.map F).map G
  let h₂ := h.map (F ⋙ G)
  have e : h₁.homologyIso.hom = h₂.homologyIso.hom := by
    apply (cancel_epi (K.map (F ⋙ G)).homologyπ).mp
    have ec : h₁.cyclesIso.hom = h₂.cyclesIso.hom := by
      apply (cancel_mono h₁.i).mp
      exact h₁.cyclesIso_hom_comp_i.trans h₂.cyclesIso_hom_comp_i.symm
    exact h₁.homologyπ_comp_homologyIso_hom.trans
      ((congrArg (· ≫ h₁.π) ec).trans h₂.homologyπ_comp_homologyIso_hom.symm)
  rw [(h.map F).mapHomologyIso_eq G]
  change (h₁.homologyIso ≪≫ G.mapIso (h.map F).homologyIso.symm).hom ≫
    G.map (h.map F).homologyIso.hom = h₂.homologyIso.hom
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, ← G.map_comp,
    Iso.inv_hom_id, G.map_id]
  exact (Category.comp_id _).trans e

private theorem mapHomologyIso_id (K : ShortComplex C) :
    (K.mapHomologyIso (𝟭 C)).hom = 𝟙 _ := by
  have h : (K.mapHomologyIso (𝟭 C)).hom ≫ (K.mapHomologyIso (𝟭 C)).hom =
    (K.mapHomologyIso (𝟭 C)).hom := mapHomologyIso_comp (𝟭 C) (𝟭 C) K
  exact (cancel_epi (K.mapHomologyIso (𝟭 C)).hom).mp (h.trans (Category.comp_id _).symm)

private theorem homology_adjoint (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G)
    [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    [(G ⋙ F).PreservesHomology] {K : ShortComplex C} {L : ShortComplex D}
    (m : K ⟶ L.map G) :
    (K.mapHomologyIso F).inv ≫ ShortComplex.homologyMap
      (F.mapShortComplex.map m ≫ L.mapNatTrans adj.counit) =
    (adj.homEquiv _ _).symm (ShortComplex.homologyMap m ≫ (L.mapHomologyIso G).hom) := by
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality m F
  have hc := mapHomologyIso_comp G F L
  have hid : (L.mapHomologyIso (𝟭 D)).inv = 𝟙 _ := by
    apply (cancel_epi (L.mapHomologyIso (𝟭 D)).hom).mp
    exact (Iso.hom_inv_id _).trans ((Category.comp_id _).trans (mapHomologyIso_id L)).symm
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_mapNatTrans, hid, Category.comp_id,
    ← Category.assoc, ← h₁, Category.assoc, ← hc, Category.assoc, Iso.inv_hom_id_assoc,
    Adjunction.homEquiv_counit, F.map_comp, Category.assoc]

end

section
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]

/-- The module structure induced by a ring action on an existing module. -/
@[instance_reducible, expose] public def moduleOfAction {R : Type u} [CommRing R] {M : ModuleCat.{u} A}
    (ρ : R →+* CategoryTheory.End M) : Module R M :=
  Module.compHom M (R := Module.End A M) ((ModuleCat.endRingEquiv M).toRingHom.comp ρ)

/-- Regard the additive group of an existing module as a module for a second ring action. -/
@[expose] public def actionObj (M : ModuleCat.{u} A) (ρ : R →+* CategoryTheory.End M) : ModuleCat.{u} R :=
  letI := moduleOfAction ρ
  ModuleCat.of R M

/-- A semilinear map of modules with ring actions, written using restriction of scalars. -/
@[expose] public def actionHom {M L : ModuleCat.{u} A} (ρ : R →+* CategoryTheory.End M)
    (τ : S →+* CategoryTheory.End L) (f : R →+* S) (m : M ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    actionObj M ρ ⟶ (ModuleCat.restrictScalars f).obj (actionObj L τ) :=
  letI := moduleOfAction ρ
  letI := moduleOfAction τ
  (ModuleCat.semilinearMapAddEquiv f (actionObj M ρ) (actionObj L τ))
    { toFun := m
      map_add' := m.hom.map_add
      map_smul' := fun r x => ConcreteCategory.congr_hom (h r) x }

/-- A map commuting with both actions is linear for the new scalar structures. -/
@[expose] public def actionLinear {M L : ModuleCat.{u} A} (ρ : R →+* CategoryTheory.End M)
    (τ : R →+* CategoryTheory.End L) (m : M ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ r).asHom) :
    actionObj M ρ ⟶ actionObj L τ :=
  letI := moduleOfAction ρ
  letI := moduleOfAction τ
  ModuleCat.ofHom
    { toFun := m
      map_add' := m.hom.map_add
      map_smul' := fun r x => ConcreteCategory.congr_hom (h r) x }

variable {K L : ShortComplex (ModuleCat.{u} A)}
    (ρ : R →+* CategoryTheory.End K) (τ : S →+* CategoryTheory.End L)

/-- The action on the first term of a short complex. -/
@[expose] public def firstAction : R →+* CategoryTheory.End K.X₁ :=
  letI : (ShortComplex.π₁ : ShortComplex (ModuleCat.{u} A) ⥤ _).Additive := {}
  (applyEnd ShortComplex.π₁ K).comp ρ

/-- The action on the middle term of a short complex. -/
@[expose] public def middleAction : R →+* CategoryTheory.End K.X₂ :=
  letI : (ShortComplex.π₂ : ShortComplex (ModuleCat.{u} A) ⥤ _).Additive := {}
  (applyEnd ShortComplex.π₂ K).comp ρ

/-- The action on the last term of a short complex. -/
@[expose] public def lastAction : R →+* CategoryTheory.End K.X₃ :=
  letI : (ShortComplex.π₃ : ShortComplex (ModuleCat.{u} A) ⥤ _).Additive := {}
  (applyEnd ShortComplex.π₃ K).comp ρ

local notation "ρ₁" => firstAction ρ
local notation "ρ₂" => middleAction ρ
local notation "ρ₃" => lastAction ρ
local notation "τ₁" => firstAction τ
local notation "τ₂" => middleAction τ
local notation "τ₃" => lastAction τ

/-- A short complex with its termwise module structures determined by the ring action. -/
@[expose] public def liftComplex : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (actionLinear (ρ₁) (ρ₂) K.f (fun r => (ρ r).asHom.comm₁₂))
    (actionLinear (ρ₂) (ρ₃) K.g (fun r => (ρ r).asHom.comm₂₃))
    (ModuleCat.hom_ext (LinearMap.ext (fun x => ConcreteCategory.congr_hom K.zero x)))

/-- Lift a semilinear morphism to a morphism of short complexes using restriction of scalars. -/
@[expose] public def liftMor (f : R →+* S) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    liftComplex ρ ⟶ (liftComplex τ).map (ModuleCat.restrictScalars f) :=
  ShortComplex.homMk
    (actionHom (ρ₁) (τ₁) f m.τ₁ (fun r => congrArg ShortComplex.Hom.τ₁ (h r)))
    (actionHom (ρ₂) (τ₂) f m.τ₂ (fun r => congrArg ShortComplex.Hom.τ₂ (h r)))
    (actionHom (ρ₃) (τ₃) f m.τ₃ (fun r => congrArg ShortComplex.Hom.τ₃ (h r)))
    (ModuleCat.hom_ext (LinearMap.ext (fun x => ConcreteCategory.congr_hom m.comm₁₂ x)))
    (ModuleCat.hom_ext (LinearMap.ext (fun x => ConcreteCategory.congr_hom m.comm₂₃ x)))

local notation "U" R:arg => forget₂ (ModuleCat R) Ab

private def homologyIso : (U R).obj (liftComplex ρ).homology ≅ (U A).obj K.homology :=
  ((liftComplex ρ).mapHomologyIso (U R)).symm ≪≫
    K.mapHomologyIso (U A)

private theorem homologyIso_natural_linear {τ : R →+* CategoryTheory.End L}
    (m : K ⟶ L) (n : liftComplex ρ ⟶ liftComplex τ)
    (h : (U R).mapShortComplex.map n = (U A).mapShortComplex.map m) :
    (U R).map (ShortComplex.homologyMap n) ≫ (homologyIso τ).hom =
      (homologyIso ρ).hom ≫ (U A).map (ShortComplex.homologyMap m) := by
  change (U R).map (ShortComplex.homologyMap n) ≫
      ((liftComplex τ).mapHomologyIso (U R)).inv ≫ (L.mapHomologyIso (U A)).hom =
    (((liftComplex ρ).mapHomologyIso (U R)).inv ≫ (K.mapHomologyIso (U A)).hom) ≫
      (U A).map (ShortComplex.homologyMap m)
  have hh : ShortComplex.homologyMap ((U R).mapShortComplex.map n) =
      ShortComplex.homologyMap ((U A).mapShortComplex.map m) := by
    exact congrArg (fun t => ShortComplex.homologyMap (S₁ := K.map (U A)) (S₂ := L.map (U A)) t) h
  exact paste (ShortComplex.mapHomologyIso_inv_naturality n (U R))
    ((congrArg (· ≫ (L.mapHomologyIso (U A)).hom) hh).trans (ShortComplex.mapHomologyIso_hom_naturality m (U A)))

private def homologyLinearEquiv :
    (liftComplex ρ).homology ≃ₗ[R] actionObj K.homology ((applyEnd (ShortComplex.homologyFunctor _) K).comp ρ) where
  __ := (homologyIso ρ).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    let n : liftComplex ρ ⟶ liftComplex ρ := r • 𝟙 _
    have hn : (U R).mapShortComplex.map n = (U A).mapShortComplex.map (ρ r).asHom := by
      apply ShortComplex.hom_ext <;> apply AddCommGrpCat.hom_ext <;> rfl
    have he := homologyIso_natural_linear ρ (ρ r).asHom n hn
    have hs : ShortComplex.homologyMap n = r • 𝟙 _ := by
      rw [show n = r • 𝟙 _ from rfl, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rw [hs] at he
    exact ConcreteCategory.congr_hom he x

private def homologyMor (f : R →+* S) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    (liftComplex ρ).homology ⟶ (ModuleCat.restrictScalars f).obj (liftComplex τ).homology :=
  ShortComplex.homologyMap (liftMor ρ τ f m h) ≫
    ((liftComplex τ).mapHomologyIso (ModuleCat.restrictScalars f)).hom

private theorem homologyIso_natural (f : R →+* S) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    (U R).map (homologyMor ρ τ f m h) ≫ (homologyIso τ).hom =
      (homologyIso ρ).hom ≫ (U A).map (ShortComplex.homologyMap m) := by
  let T := ModuleCat.restrictScalars f
  let n := liftMor ρ τ f m h
  have he : (U R).mapShortComplex.map n = (U A).mapShortComplex.map m := by
    apply ShortComplex.hom_ext <;> apply AddCommGrpCat.hom_ext <;> rfl
  have hc : (U R).map ((liftComplex τ).mapHomologyIso T).hom ≫
      ((liftComplex τ).mapHomologyIso (U S)).inv =
    (((liftComplex τ).map T).mapHomologyIso (U R)).inv := by
    apply (cancel_epi (((liftComplex τ).map T).mapHomologyIso (U R)).hom).mp
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((liftComplex τ).mapHomologyIso (U S)).inv)
        (mapHomologyIso_comp T (U R) (liftComplex τ))).trans
        ((Iso.hom_inv_id _).trans (Iso.hom_inv_id _).symm))
  change (U R).map (ShortComplex.homologyMap n ≫ ((liftComplex τ).mapHomologyIso T).hom) ≫
      (((liftComplex τ).mapHomologyIso (U S)).inv ≫ (L.mapHomologyIso (U A)).hom) =
    (((liftComplex ρ).mapHomologyIso (U R)).inv ≫ (K.mapHomologyIso (U A)).hom) ≫
      (U A).map (ShortComplex.homologyMap m)
  refine (congrArg (· ≫ (((liftComplex τ).mapHomologyIso (U S)).inv ≫
    (L.mapHomologyIso (U A)).hom)) ((U R).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((U R).map (ShortComplex.homologyMap n) ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (L.mapHomologyIso (U A)).hom) hc))).trans ?_
  have hh : ShortComplex.homologyMap ((U R).mapShortComplex.map n) =
      ShortComplex.homologyMap ((U A).mapShortComplex.map m) := by
    exact congrArg (fun t => ShortComplex.homologyMap (S₁ := K.map (U A)) (S₂ := L.map (U A)) t) he
  exact paste (ShortComplex.mapHomologyIso_inv_naturality n (U R))
    ((congrArg (· ≫ (L.mapHomologyIso (U A)).hom) hh).trans (ShortComplex.mapHomologyIso_hom_naturality m (U A)))


local instance bridgeExtendAdditive (f : R →+* S) : (ModuleCat.extendScalars.{u,u,u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive

/-- The canonical scalar extension of a semilinear morphism of short complexes. -/
@[expose] public def extendMor (f : R →+* S) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    (liftComplex ρ).map (ModuleCat.extendScalars f) ⟶ liftComplex τ :=
  (ModuleCat.extendScalars f).mapShortComplex.map (liftMor ρ τ f m h) ≫
    (liftComplex τ).mapNatTrans (ModuleCat.extendRestrictScalarsAdj f).counit

private theorem extendHomology_iso (f : R →+* S) (hf : f.Flat) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom)
    (he : IsIso (ShortComplex.homologyMap (extendMor ρ τ f m h))) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _ |>.symm (homologyMor ρ τ f m h)) := by
  let F := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.restrictScalars.{u,u,u} f
  let : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  have : (G ⋙ F).PreservesHomology := Functor.preservesHomologyOfExact (G ⋙ F)
  have e := homology_adjoint F G (ModuleCat.extendRestrictScalarsAdj f) (liftMor ρ τ f m h)
  exact e ▸ (IsIso.comp_isIso' (Iso.isIso_inv ((liftComplex ρ).mapHomologyIso F)) he)

private theorem homologyEquiv_apply (z : (liftComplex ρ).homology) :
    homologyLinearEquiv ρ z = (homologyIso ρ).hom z := rfl

private theorem homologyEquiv_natural_apply (f : R →+* S) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) (z : (liftComplex ρ).homology) :
    homologyLinearEquiv τ (homologyMor ρ τ f m h z) =
      ShortComplex.homologyMap m (homologyLinearEquiv ρ z) := by
  have he := homologyIso_natural ρ τ f m h
  have h' : (homologyIso τ).hom (homologyMor ρ τ f m h z) =
      ShortComplex.homologyMap m ((homologyIso ρ).hom z) :=
    ConcreteCategory.congr_hom (C := Ab) he (show (U R).obj (liftComplex ρ).homology from z)
  exact (homologyEquiv_apply τ _).trans (h'.trans
    (congrArg (ShortComplex.homologyMap m) (homologyEquiv_apply ρ z).symm))

private theorem bijective_of_compare (f : R →+* S) {M M' : ModuleCat.{u} R} {P P' : ModuleCat.{u} S}
    (e : M ≅ M') (e' : P ≅ P') (ψ : M ⟶ (ModuleCat.restrictScalars f).obj P)
    (b : (ModuleCat.extendScalars f).obj M' ⟶ P')
    (hb : ∀ z : M, b ((ModuleCat.extendRestrictScalarsAdj f).unit.app M' (e.hom z)) = e'.hom (ψ z))
    (he : IsIso ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _ |>.symm ψ)) :
    Function.Bijective b := by
  let F := ModuleCat.extendScalars.{u,u,u} f
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let c := (adj.homEquiv _ _).symm ψ
  have hEq : F.map e.hom ≫ b = c ≫ e'.hom := by
    apply (adj.homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h₁ : (adj.homEquiv _ _ (F.map e.hom ≫ b)) z =
      b (adj.unit.app M' (e.hom z)) := by
      exact (ConcreteCategory.congr_hom (adj.homEquiv_unit _ _ _).symm z).trans
        (ConcreteCategory.congr_hom (congrArg (· ≫ (ModuleCat.restrictScalars f).map b)
          (adj.unit.naturality e.hom).symm) z)
    have h₂ : (adj.homEquiv _ _ (c ≫ e'.hom)) z = e'.hom (ψ z) := by
      exact ConcreteCategory.congr_hom ((adj.homEquiv_naturality_right _ _).trans
        (congrArg (· ≫ (ModuleCat.restrictScalars f).map e'.hom) ((adj.homEquiv _ _).apply_symm_apply ψ))) z
    exact h₁.trans ((hb z).trans h₂.symm)
  have : IsIso c := he
  have h : IsIso (F.map e.hom ≫ b) := hEq ▸ (by infer_instance : IsIso (c ≫ e'.hom))
  have : IsIso b := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h
  exact ConcreteCategory.bijective_of_isIso b

/-- For flat scalar extension, bijectivity on short-complex homology gives bijectivity
of the induced tensor map for the original homology actions. -/
public theorem bijective (f : R →+* S) (hf : f.Flat) (m : K ⟶ L)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom)
    (he : IsIso (ShortComplex.homologyMap (extendMor ρ τ f m h)))
    (b : (ModuleCat.extendScalars f).obj
      (actionObj K.homology ((applyEnd (ShortComplex.homologyFunctor _) K).comp ρ)) ⟶
      actionObj L.homology ((applyEnd (ShortComplex.homologyFunctor _) L).comp τ))
    (hb : ∀ z : K.homology, b ((ModuleCat.extendRestrictScalarsAdj f).unit.app _ z) =
      ShortComplex.homologyMap m z) : Function.Bijective b := by
  let e := (homologyLinearEquiv ρ).toModuleIso
  let e' := (homologyLinearEquiv τ).toModuleIso
  exact bijective_of_compare f e e' (homologyMor ρ τ f m h) b
    (fun z => (hb (e.hom z)).trans (homologyEquiv_natural_apply ρ τ f m h z).symm)
    (extendHomology_iso ρ τ f hf m h he)

end

section
open AlgebraicTopology
open scoped Simplicial
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  {X Y : CosimplicialObject (ModuleCat.{u} A)}
  (ρ : R →+* CategoryTheory.End X) (τ : S →+* CategoryTheory.End Y)

local instance cosimpExtendAdditive (f : R →+* S) : (ModuleCat.extendScalars.{u,u,u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive

/-- The action evaluated at one term of a cosimplicial module. -/
@[expose] public def termAction (n : SimplexCategory) : R →+* CategoryTheory.End (X.obj n) :=
  (applyEnd ((evaluation _ _).obj n) X).comp ρ

/-- Equip a cosimplicial module with its new termwise scalar structures. -/
@[expose] public def liftCosimp : CosimplicialObject (ModuleCat.{u} R) where
  obj n := actionObj (X.obj n) (termAction ρ n)
  map {m n} θ := actionLinear (termAction ρ m) (termAction ρ n) (X.map θ)
    (fun r => ((ρ r).asHom.naturality θ).symm)
  map_id n := by exact ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom (X.map_id n) x)
  map_comp g h := by exact ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom (X.map_comp g h) x)

/-- View a semilinear map of cosimplicial modules as a map into restricted scalars. -/
@[expose] public def liftCosimpMor (f : R →+* S) (m : X ⟶ Y)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    liftCosimp ρ ⟶ liftCosimp τ ⋙ ModuleCat.restrictScalars f where
  app n := actionHom (termAction ρ n) (termAction τ n) f (m.app n)
    (fun r => congrArg (fun a => a.app n) (h r))
  naturality {_ _} g := ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom (m.naturality g) x)

/-- Extend the semilinear map termwise along the ring homomorphism. -/
@[expose] public def extendCosimpMor (f : R →+* S) (m : X ⟶ Y)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    liftCosimp ρ ⋙ ModuleCat.extendScalars f ⟶ liftCosimp τ :=
  Functor.whiskerRight (liftCosimpMor ρ τ f m h) (ModuleCat.extendScalars f) ≫
    Functor.whiskerLeft (liftCosimp τ) (ModuleCat.extendRestrictScalarsAdj f).counit

local notation "Alt" A:arg => alternatingCofaceMapComplex (ModuleCat A)
local notation "U" A:arg => forget₂ (ModuleCat A) Ab
local notation "Sc" A:arg i:arg => HomologicalComplex.shortComplexFunctor (ModuleCat A) (ComplexShape.up ℕ) i

/-- The ring action on the short complex in a given alternating cochain degree. -/
@[expose] public def scAction (i : ℕ) : R →+* CategoryTheory.End (((Alt A).obj X).sc i) :=
  letI : (alternatingCofaceMapComplex (ModuleCat.{u} A)).Additive := {}
  letI : (Sc A i).Additive := {}
  (applyEnd ((Alt A) ⋙ (Sc A i)) X).comp ρ

/-- The short-complex map intertwines the scalar actions. -/
public theorem sc_natural (i : ℕ) (f : R →+* S) (m : X ⟶ Y)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) (r : R) :
    (scAction ρ i r).asHom ≫ (Sc A i).map ((Alt A).map m) =
      (Sc A i).map ((Alt A).map m) ≫ (scAction τ i (f r)).asHom := by
  let F := (Alt A) ⋙ (Sc A i)
  exact (F.map_comp _ _).symm.trans ((congrArg F.map (h r)).trans (F.map_comp _ _))

private theorem alt_forget_d (i j : ℕ) :
    (U R).map (((Alt R).obj (liftCosimp ρ)).d i j) =
      (U A).map (((Alt A).obj X).d i j) := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i+1 = j := h
    have h₁ : (U R).map (((Alt R).obj (liftCosimp ρ)).d i (i+1)) =
        ∑ x : Fin (i+2), (-1 : ℤ) ^ x.val • (U R).map ((liftCosimp ρ).δ x) := by
      rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d]
      exact Stacks.CechPushforward.map_objD (U R) (liftCosimp ρ) i
    have h₂ : (U A).map (((Alt A).obj X).d i (i+1)) =
        ∑ x : Fin (i+2), (-1 : ℤ) ^ x.val • (U A).map (X.δ x) := by
      rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d]
      exact Stacks.CechPushforward.map_objD (U A) X i
    exact h₁.trans h₂.symm
  · have h₁ := ((Alt R).obj (liftCosimp ρ)).shape i j h
    have h₂ := ((Alt A).obj X).shape i j h
    exact ((congrArg (U R).map h₁).trans ((U R).map_zero _ _)).trans
      (((congrArg (U A).map h₂).trans ((U A).map_zero _ _)).symm)

private def liftShortIso (i : ℕ) :
    liftComplex (scAction ρ i) ≅ ((Alt R).obj (liftCosimp ρ)).sc i := by
  let P := liftComplex (scAction ρ i)
  let Q := ((Alt R).obj (liftCosimp ρ)).sc i
  have hf : P.f = Q.f := (U R).map_injective (alt_forget_d ρ _ _).symm
  have hg : P.g = Q.g := (U R).map_injective (alt_forget_d ρ _ _).symm
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (hf.symm.trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans (hg.symm.trans (Category.comp_id _).symm))

private def extendShortIso (i : ℕ) (f : R →+* S) :
    (liftComplex (scAction ρ i)).map (ModuleCat.extendScalars f) ≅
      ((Alt S).obj (liftCosimp ρ ⋙ ModuleCat.extendScalars f)).sc i := by
  let F := ModuleCat.extendScalars.{u,u,u} f
  let e := (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app (liftCosimp ρ)
  exact F.mapShortComplex.mapIso (liftShortIso ρ i) ≪≫ (Sc S i).mapIso e

private theorem extend_paste (f : R →+* S) {M : ModuleCat.{u} R} {L : ModuleCat.{u} S}
    (a : M ⟶ (ModuleCat.restrictScalars f).obj L) :
    (((ModuleCat.extendScalars f).map a ≫ (ModuleCat.extendRestrictScalarsAdj f).counit.app L) ≫ 𝟙 _) =
      ((ModuleCat.extendScalars f).map (𝟙 M) ≫ 𝟙 _) ≫
        ((ModuleCat.extendScalars f).map a ≫ (ModuleCat.extendRestrictScalarsAdj f).counit.app L) := by
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

private theorem extendShort_comm (i : ℕ) (f : R →+* S) (m : X ⟶ Y)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom) :
    extendMor (scAction ρ i) (scAction τ i) f ((Sc A i).map ((Alt A).map m))
      (sc_natural ρ τ i f m h) ≫ (liftShortIso τ i).hom =
    (extendShortIso ρ i f).hom ≫ (Sc S i).map ((Alt S).map (extendCosimpMor ρ τ f m h)) := by
  apply ShortComplex.hom_ext
  · exact extend_paste f ((liftCosimpMor ρ τ f m h).app ⦋(ComplexShape.up ℕ).prev i⦌)
  · exact extend_paste f ((liftCosimpMor ρ τ f m h).app ⦋i⦌)
  · exact extend_paste f ((liftCosimpMor ρ τ f m h).app ⦋(ComplexShape.up ℕ).next i⦌)

/-- A quasi-isomorphism after termwise scalar extension induces the required
isomorphism on each short-complex homology. -/
public theorem shortIso_of_quasiIso (i : ℕ) (f : R →+* S) (m : X ⟶ Y)
    (h : ∀ r, (ρ r).asHom ≫ m = m ≫ (τ (f r)).asHom)
    (hq : QuasiIso ((Alt S).map (extendCosimpMor ρ τ f m h))) :
    IsIso (ShortComplex.homologyMap (extendMor (scAction ρ i) (scAction τ i) f
      ((Sc A i).map ((Alt A).map m)) (sc_natural ρ τ i f m h))) := by
  let F := ShortComplex.homologyFunctor (ModuleCat.{u} S)
  let g := extendMor (scAction ρ i) (scAction τ i) f ((Sc A i).map ((Alt A).map m)) (sc_natural ρ τ i f m h)
  let k := (Sc S i).map ((Alt S).map (extendCosimpMor ρ τ f m h))
  have hk : IsIso (F.map k) := (quasiIsoAt_iff_isIso_homologyMap _ i).mp (hq.quasiIsoAt i)
  have he := F.congr_map (extendShort_comm ρ τ i f m h)
  rw [F.map_comp, F.map_comp] at he
  have : IsIso (F.map g ≫ F.map (liftShortIso τ i).hom) := he ▸ inferInstanceAs
    (IsIso (F.map (extendShortIso ρ i f).hom ≫ F.map k))
  exact IsIso.of_isIso_comp_right (F.map g) (F.map (liftShortIso τ i).hom)

end

end Masullo.PartII.Chapter3.EtaleRestriction.Fractions.ScalarBridge
