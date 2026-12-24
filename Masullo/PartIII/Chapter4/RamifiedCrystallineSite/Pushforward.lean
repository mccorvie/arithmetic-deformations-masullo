module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward_Imports
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Preadditive.Injective.GrothendieckFunctorial

/-! Complete §III.4.2.3.4, pp. 318–319. The crystalline projection to the small étale site and the identity thickening. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

/-- A functorial injective resolution of objects, with its natural augmentation. -/
structure Resolutions (C : Type*) [Category* C] [Abelian C] where
  I : C ⥤ CochainComplex C ℕ
  ι : CochainComplex.single₀ C ⟶ I
  qi (A : C) : QuasiIso (ι.app A)
  inj (A : C) (n : ℕ) : Injective ((I.obj A).X n)

section PushforwardAndBerthelot

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

attribute [local instance] HasDerivedCategory.standard

/-- Functor `Cris_A(U/B) ⥤ Cris_A(X/B)` induced by an étale scheme `U → X`. -/
def ramifiedCrisRestrictFunctor {X : Over (specB H)} (U : X.left.Etale) :
    RamifiedCrisObj M (Over.mk (U.hom ≫ X.hom)) ⥤ RamifiedCrisObj M X where
  obj T :=
    { U := MorphismProperty.Over.mk ⊤ (T.U.hom ≫ U.hom) inferInstance
      T := T.T
      i := T.i
      isClosed := T.isClosed
      overBase := by
        change T.i ≫ T.T.hom = (T.U.hom ≫ U.hom) ≫ X.hom
        rw [Category.assoc]
        exact T.overBase
      dpow := T.dpow
      dpow_restrict := T.dpow_restrict
      local_bound := T.local_bound }
  map f :=
    { u := MorphismProperty.Over.homMk f.u.left (by
        change f.u.left ≫ _ ≫ U.hom = _ ≫ U.hom
        rw [← Category.assoc]
        exact congrArg (· ≫ U.hom) f.u.w)
      t := f.t
      comm := f.comm
      dp_compat := f.dp_compat }
  map_id _ := RamifiedCrisHom.ext rfl rfl
  map_comp _ _ := RamifiedCrisHom.ext rfl rfl

section PushforwardHelpers

private def ramifiedCrisPullbackObj {X : Over (specB H)} {U V : X.left.Etale} (g : V ⟶ U)
    (T : RamifiedCrisObj M (Over.mk (V.hom ≫ X.hom))) :
    RamifiedCrisObj M (Over.mk (U.hom ≫ X.hom)) where
  U := MorphismProperty.Over.mk ⊤ (T.U.hom ≫ g.left) inferInstance
  T := T.T
  i := T.i
  isClosed := T.isClosed
  overBase := by
    change T.i ≫ T.T.hom = (T.U.hom ≫ g.left) ≫ U.hom ≫ X.hom
    have hgw : g.left ≫ U.hom = V.hom := g.w
    rw [Category.assoc, ← Category.assoc g.left, hgw]
    exact T.overBase
  dpow := T.dpow
  dpow_restrict := T.dpow_restrict
  local_bound := T.local_bound

private def ramifiedCrisReindexObj {X Y : Over (specB H)} (T : RamifiedCrisObj M Y)
    (k : T.U.left ⟶ X.left) (hk : AlgebraicGeometry.Etale k)
    (w : T.i ≫ T.T.hom = k ≫ X.hom) : RamifiedCrisObj M X :=
  ⟨MorphismProperty.Over.mk ⊤ k hk, T.T, T.i, T.isClosed, w, T.dpow, T.dpow_restrict,
    T.local_bound⟩

private theorem ramifiedCrisReindexObj_congr {X Y : Over (specB H)} (T : RamifiedCrisObj M Y)
    {k l : T.U.left ⟶ X.left} {hk : AlgebraicGeometry.Etale k} {hl : AlgebraicGeometry.Etale l}
    {wk : T.i ≫ T.T.hom = k ≫ X.hom} {wl : T.i ≫ T.T.hom = l ≫ X.hom} (h : k = l) :
    ramifiedCrisReindexObj M T k hk wk = ramifiedCrisReindexObj M T l hl wl := by
  subst l
  rfl

private theorem ramifiedCrisPullback_restrict_eq {X : Over (specB H)} {U V : X.left.Etale}
    (g : V ⟶ U) (T : RamifiedCrisObj M (Over.mk (V.hom ≫ X.hom))) :
    (ramifiedCrisRestrictFunctor M U).obj (ramifiedCrisPullbackObj M g T) =
      (ramifiedCrisRestrictFunctor M V).obj T := by
  have h : (T.U.hom ≫ g.left) ≫ U.hom = T.U.hom ≫ V.hom := by
    have w : g.left ≫ U.hom = V.hom := g.w
    exact (Category.assoc _ _ _).trans (congrArg (T.U.hom ≫ ·) w)
  exact ramifiedCrisReindexObj_congr M T h

section ConeNaturality

private def ramifiedCrisPullbackHom {X : Over (specB H)} {U V : X.left.Etale} (g : V ⟶ U)
    {T₁ T₂ : RamifiedCrisObj M (Over.mk (V.hom ≫ X.hom))} (f : T₁ ⟶ T₂) :
    ramifiedCrisPullbackObj M g T₁ ⟶ ramifiedCrisPullbackObj M g T₂ where
  u := MorphismProperty.Over.homMk f.u.left (by
    have w : f.u.left ≫ T₂.U.hom = T₁.U.hom := f.u.w
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) w))
  t := f.t
  comm := f.comm
  dp_compat := f.dp_compat

private theorem ramifiedCrisEqToHom_left {X : Over (specB H)} {T₁ T₂ : RamifiedCrisObj M X}
    (h : T₁ = T₂) :
    (eqToHom h).u.left = eqToHom (congrArg (fun T ↦ T.U.left) h) := by
  subst T₂
  rfl

private theorem ramifiedCrisEqToHom_t {X : Over (specB H)} {T₁ T₂ : RamifiedCrisObj M X}
    (h : T₁ = T₂) :
    (eqToHom h).t = eqToHom (congrArg (fun T ↦ T.T) h) := by
  subst T₂
  rfl

private theorem limit_π_of_comm_sq {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (A : J ⥤ C) (P : C ⥤ D) [HasLimit (A ⋙ P)] {i j : J} {x y : C}
    (k : i ⟶ j) (a : A.obj i ⟶ x) (b : A.obj j ⟶ y) (f : x ⟶ y)
    (w : A.map k ≫ b = a ≫ f) :
    𝟙 _ ≫ (limit.π (A ⋙ P) j ≫ P.map b) =
      (limit.π (A ⋙ P) i ≫ P.map a) ≫ P.map f := by
  rw [Category.id_comp, ← limit.w (A ⋙ P) k, Category.assoc, Functor.comp_map,
    ← P.map_comp, w, P.map_comp, Category.assoc]

end ConeNaturality

private theorem ramifiedCrisPushforward_cone_nat {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    {U V : X.left.Etaleᵒᵖ} (g : U ⟶ V)
    {T₁ T₂ : (RamifiedCrisObj M (Over.mk (V.unop.hom ≫ X.hom)))ᵒᵖ} (f : T₁ ⟶ T₂) :
    𝟙 (lim.obj ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)) ≫
      (limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
          (op (ramifiedCrisPullbackObj M g.unop T₂.unop)) ≫
        ℱ.obj.map (eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T₂.unop)))) =
      (limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
          (op (ramifiedCrisPullbackObj M g.unop T₁.unop)) ≫
        ℱ.obj.map (eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T₁.unop)))) ≫
      ((ramifiedCrisRestrictFunctor M V.unop).op ⋙ ℱ.obj).map f := by
  let A := (ramifiedCrisRestrictFunctor M U.unop).op
  let B := (ramifiedCrisRestrictFunctor M V.unop).op
  let k := (ramifiedCrisPullbackHom M g.unop f.unop).op
  let e (T : (RamifiedCrisObj M (Over.mk (V.unop.hom ≫ X.hom)))ᵒᵖ) :=
    eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop))
  refine limit_π_of_comm_sq A ℱ.obj k (e T₁) (e T₂) (B.map f) ?_
  apply Quiver.Hom.unop_inj
  rw [unop_comp, unop_comp]
  apply RamifiedCrisHom.ext
  · apply MorphismProperty.Over.Hom.ext
    change (e T₂).unop.u.left ≫ f.unop.u.left =
      f.unop.u.left ≫ (e T₁).unop.u.left
    simp only [e, eqToHom_unop, ramifiedCrisEqToHom_left]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · change (e T₂).unop.t ≫ f.unop.t = f.unop.t ≫ (e T₁).unop.t
    simp only [e, eqToHom_unop, ramifiedCrisEqToHom_t]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

private def ramifiedCrisPushforwardPresheafMap {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    {U V : X.left.Etaleᵒᵖ} (g : U ⟶ V) :
    lim.obj ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj) ⟶
      lim.obj ((ramifiedCrisRestrictFunctor M V.unop).op ⋙ ℱ.obj) :=
  limit.lift ((ramifiedCrisRestrictFunctor M V.unop).op ⋙ ℱ.obj)
    { pt := lim.obj ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
      π := {
        app := fun T ↦
          limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
            (op (ramifiedCrisPullbackObj M g.unop T.unop)) ≫
          ℱ.obj.map (eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop)))
        naturality := fun _ _ f ↦ ramifiedCrisPushforward_cone_nat M ℱ g f } }

@[reassoc]
private theorem ramifiedCrisPushforwardPresheafMap_π {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    {U V : X.left.Etaleᵒᵖ} (g : U ⟶ V)
    (T : (RamifiedCrisObj M (Over.mk (V.unop.hom ≫ X.hom)))ᵒᵖ) :
    ramifiedCrisPushforwardPresheafMap M ℱ g ≫
        limit.π ((ramifiedCrisRestrictFunctor M V.unop).op ⋙ ℱ.obj) T =
      limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
          (op (ramifiedCrisPullbackObj M g.unop T.unop)) ≫
        ℱ.obj.map (eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop))) :=
  limit.lift_π _ _

private theorem ramifiedCrisPullback_id {X : Over (specB H)} (U : X.left.Etale)
    (T : RamifiedCrisObj M (Over.mk (U.hom ≫ X.hom))) :
    ramifiedCrisPullbackObj M (𝟙 U) T = T :=
  ramifiedCrisReindexObj_congr M T (Category.comp_id T.U.hom)

private theorem ramifiedCrisPushforwardPresheaf_id {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (U : X.left.Etaleᵒᵖ) :
    ramifiedCrisPushforwardPresheafMap M ℱ (𝟙 U) = 𝟙 _ := by
  let D := (ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj
  apply limit.hom_ext
  intro T
  let e := congrArg op (ramifiedCrisPullback_id M U.unop T.unop)
  refine (ramifiedCrisPushforwardPresheafMap_π M ℱ (𝟙 U) T).trans ?_
  exact (congrArg (limit.π D _ ≫ ·) (eqToHom_map ℱ.obj _)).trans
    ((limit.π_comp_eqToHom D e).trans (Category.id_comp _).symm)

private theorem ramifiedCrisPullback_comp {X : Over (specB H)} {U V W : X.left.Etale}
    (a : W ⟶ V) (b : V ⟶ U) (T : RamifiedCrisObj M (Over.mk (W.hom ≫ X.hom))) :
    ramifiedCrisPullbackObj M (a ≫ b) T =
      ramifiedCrisPullbackObj M b (ramifiedCrisPullbackObj M a T) :=
  ramifiedCrisReindexObj_congr M T (Category.assoc T.U.hom a.left b.left).symm

section LimitTransport

private theorem limit_π_transport {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (A : J ⥤ C) (P : C ⥤ D) [HasLimit (A ⋙ P)] {i j : J} {z : C}
    (h : i = j) (e : A.obj j = z) :
    limit.π (A ⋙ P) i ≫ P.map (eqToHom ((congrArg A.obj h).trans e)) =
      limit.π (A ⋙ P) j ≫ P.map (eqToHom e) := by
  subst j
  rfl

end LimitTransport

private theorem ramifiedCrisPushforwardPresheaf_comp {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    {U V W : X.left.Etaleᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    ramifiedCrisPushforwardPresheafMap M ℱ (f ≫ g) =
      ramifiedCrisPushforwardPresheafMap M ℱ f ≫ ramifiedCrisPushforwardPresheafMap M ℱ g := by
  let A := (ramifiedCrisRestrictFunctor M U.unop).op
  let B := (ramifiedCrisRestrictFunctor M V.unop).op
  apply limit.hom_ext
  intro T
  let S := ramifiedCrisPullbackObj M g.unop T.unop
  let h := congrArg op (ramifiedCrisPullback_comp M g.unop f.unop T.unop)
  let e₁ := congrArg op (ramifiedCrisPullback_restrict_eq M f.unop S)
  let e₂ := congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop)
  refine (ramifiedCrisPushforwardPresheafMap_π M ℱ (f ≫ g) T).trans ?_
  calc
    _ = limit.π (A ⋙ ℱ.obj) _ ≫ ℱ.obj.map (eqToHom (e₁.trans e₂)) :=
      limit_π_transport A ℱ.obj h (e₁.trans e₂)
    _ = (limit.π (A ⋙ ℱ.obj) _ ≫ ℱ.obj.map (eqToHom e₁)) ≫ ℱ.obj.map (eqToHom e₂) :=
      (congrArg (limit.π (A ⋙ ℱ.obj) _ ≫ ·) (eqToHom_map_comp ℱ.obj e₁ e₂).symm).trans
        (Category.assoc _ _ _).symm
    _ = (ramifiedCrisPushforwardPresheafMap M ℱ f ≫ limit.π (B ⋙ ℱ.obj) (op S)) ≫
        ℱ.obj.map (eqToHom e₂) :=
      congrArg (· ≫ ℱ.obj.map (eqToHom e₂))
        (ramifiedCrisPushforwardPresheafMap_π M ℱ f (op S)).symm
    _ = _ :=
      (Category.assoc _ _ _).trans
        ((congrArg (ramifiedCrisPushforwardPresheafMap M ℱ f ≫ ·)
          (ramifiedCrisPushforwardPresheafMap_π M ℱ g T).symm).trans (Category.assoc _ _ _).symm)

private def ramifiedCrisPushforwardPresheaf {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    X.left.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (𝓞 H)) where
  obj U := lim.obj ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)
  map g := ramifiedCrisPushforwardPresheafMap M ℱ g
  map_id := ramifiedCrisPushforwardPresheaf_id M ℱ
  map_comp := ramifiedCrisPushforwardPresheaf_comp M ℱ

section SheafReduction

variable {X : Over (specB H)}

private def crisProj (X : Over (specB H)) : RamifiedCrisObj M X ⥤ X.left.Etale where
  obj T := T.U
  map f := f.u
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem crisSurj (T : RamifiedCrisObj M X) : Function.Surjective T.i.base := by
  have : IsClosedImmersion T.i := T.isClosed
  intro x
  obtain ⟨V, hx, hV, r, hr⟩ := T.local_bound x
  let : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
  have hn := RamifiedDividedPowers.isNil_of_factorialFiltration_eq_bot (T.dpow V) r.val hr
  have hs : x ∈ T.i.ker.support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx).mpr
    rw [Scheme.Hom.ker_apply,
      (Scheme.zeroLocus_eq_univ_iff_subset_nilradical_of_isCompact hV.isCompact _).mpr
        (fun z hz ↦ mem_nilradical.mpr (hn z hz).2)]
    exact Set.mem_univ _
  exact (T.i.support_ker.trans T.i.isClosedEmbedding.isClosed_range.closure_eq).le hs

private theorem crisLiftAt (T : RamifiedCrisObj M X)
    {V : Scheme.{0}} (q : V ⟶ T.T.left) [AlgebraicGeometry.Etale q] (v : V) :
    ∃ (T' : RamifiedCrisObj M X) (f : T' ⟶ T) (a : T'.T.left ⟶ V),
      IsRamifiedCrisEtaleArrow M f ∧ a ≫ q = f.t.left ∧ v ∈ Set.range a := by
  obtain ⟨T', f, b, hf, hb⟩ := T.exists_etale_lift q
  exact ⟨T', f, b.hom, hf, hb.symm, b.hom.surjective v⟩

private theorem crisCoverPt {W : X.left.Etale} (R : Sieve W)
    (hR : R ∈ X.left.smallEtaleTopology W) (u : W.left) :
    ∃ (Z : X.left.Etale) (g : Z ⟶ W) (z : Z.left),
      R g ∧ AlgebraicGeometry.Etale g.left ∧ g.left z = u := by
  have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have h : X.left.smallEtaleTopology = X.left.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X.left le_rfl
  rw [h] at hR
  exact (Scheme.mem_toGrothendieck_smallPretopology W R).mp hR u

/-- Lift a cover across the nil immersion, then equip the lifted schemes with the
induced divided powers. The resulting arrows cover the ambient scheme pointwise. -/
private theorem crisCocontinuous (X : Over (specB H)) :
    (crisProj M X).IsCocontinuous (ramifiedCrisTopology M X) X.left.smallEtaleTopology := by
  constructor
  intro T R hR
  refine (GrothendieckTopology.mem_sInf _ _).mpr fun J hJ ↦ hJ T _ ?_
  intro x
  obtain ⟨u, rfl⟩ := crisSurj M T x
  obtain ⟨Z, g, z, hg, het, hz⟩ := crisCoverPt (X := X) R hR u
  have : IsClosedImmersion T.i := T.isClosed
  obtain ⟨V, q, hq, e, he⟩ :=
    Stacks.Etale.exists_etale_pullback_iso_of_isClosedImmersion_of_surjective T.i
      (crisSurj M T) Z.left g.left het
  obtain ⟨w, rfl⟩ := e.hom.surjective z
  obtain ⟨T', f, b, hf, hb, y, hy⟩ := crisLiftAt M T q (pullback.fst q T.i w)
  have hw' : (T'.i ≫ b) ≫ q = f.u.left ≫ T.i :=
    (Category.assoc _ _ _).trans ((congrArg (T'.i ≫ ·) hb).trans f.comm)
  let a := pullback.lift (T'.i ≫ b) f.u.left hw' ≫ e.hom
  have ha : a ≫ g.left = f.u.left :=
    (Category.assoc _ _ _).trans
      ((congrArg (pullback.lift (T'.i ≫ b) f.u.left hw' ≫ ·) he).trans (pullback.lift_snd _ _ _))
  have gw : g.left ≫ T.U.hom = Z.hom := g.w
  have hw : a ≫ Z.hom = T'.U.hom :=
    (congrArg (a ≫ ·) gw.symm).trans ((Category.assoc a g.left T.U.hom).symm.trans
      ((congrArg (· ≫ T.U.hom) ha).trans f.u.w))
  let k : T'.U ⟶ Z := MorphismProperty.Over.homMk a hw
  have hk : k ≫ g = f.u := MorphismProperty.Over.Hom.ext ha
  refine ⟨T', f, ?_, hf, y, ?_⟩
  · exact (congrArg (fun v : T'.U ⟶ T.U ↦ R.arrows v) hk).mp (R.downward_closed hg k)
  · have hs : pullback.snd q T.i w = u := by
      exact (congrArg (fun k : pullback q T.i ⟶ T.U.left ↦ k w) he.symm).trans hz
    have hc := congrArg (fun k : pullback q T.i ⟶ T.T.left ↦ k w)
      (pullback.condition (f := q) (g := T.i))
    exact (congrArg (fun k : T'.T.left ⟶ T.T.left ↦ k y) hb.symm).trans
      ((congrArg q hy).trans (hc.trans (congrArg T.i hs)))

/-- A thickening over an étale scheme gives a thickening over the base together
with the arrow indexing the pointwise right Kan extension. -/
private def crisIndex (U : X.left.Etaleᵒᵖ) :
    (RamifiedCrisObj M (Over.mk (U.unop.hom ≫ X.hom)))ᵒᵖ ⥤
      StructuredArrow U (crisProj M X).op where
  obj T :=
    let a : ((ramifiedCrisRestrictFunctor M U.unop).obj T.unop).U ⟶ U.unop :=
      MorphismProperty.Over.homMk T.unop.U.hom rfl
    StructuredArrow.mk (T := (crisProj M X).op)
      (Y := (ramifiedCrisRestrictFunctor M U.unop).op.obj T)
      (Quiver.Hom.op (V := X.left.Etale) a)
  map f := StructuredArrow.homMk ((ramifiedCrisRestrictFunctor M U.unop).op.map f) (by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact f.unop.u.w)
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

private theorem crisIndex_essSurj (U : X.left.Etaleᵒᵖ) : (crisIndex M U).EssSurj := by
  constructor
  intro j
  let T := j.right.unop
  let g : T.U ⟶ U.unop := j.hom.unop
  have gw : g.left ≫ U.unop.hom = T.U.hom := g.w
  let S : RamifiedCrisObj M (Over.mk (U.unop.hom ≫ X.hom)) :=
    ramifiedCrisReindexObj M T g.left inferInstance
      (T.overBase.trans ((congrArg (· ≫ X.hom) gw.symm).trans (Category.assoc _ _ _)))
  have h : (ramifiedCrisRestrictFunctor M U.unop).obj S = T :=
    ramifiedCrisReindexObj_congr M T gw
  refine ⟨op S, ⟨StructuredArrow.isoMk (eqToIso (congrArg op h)) ?_⟩⟩
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  change (eqToHom (congrArg op h)).unop.u.left ≫ g.left = g.left
  rw [eqToHom_unop, ramifiedCrisEqToHom_left]
  exact Category.id_comp _

private instance crisIndex_equivalence (U : X.left.Etaleᵒᵖ) :
    (crisIndex M U).IsEquivalence where
  faithful := by
    constructor
    intro T S f g h
    have he := congrArg (fun a : (crisIndex M U).obj T ⟶ (crisIndex M U).obj S ↦ a.right.unop) h
    apply Quiver.Hom.unop_inj
    apply RamifiedCrisHom.ext
    · exact MorphismProperty.Over.Hom.ext (congrArg (fun a ↦ a.u.left) he)
    · exact congrArg (fun a ↦ a.t) he
  full := by
    constructor
    intro T S f
    let k : S.unop ⟶ T.unop :=
      { u := MorphismProperty.Over.homMk f.right.unop.u.left
          (congrArg (fun a ↦ a.unop.left) (StructuredArrow.w f))
        t := f.right.unop.t
        comm := f.right.unop.comm
        dp_compat := f.right.unop.dp_compat }
    exact ⟨k.op, StructuredArrow.hom_ext _ _ rfl⟩
  essSurj := crisIndex_essSurj M U

section

variable {C D A K : Type*} [Category* C] [Category* D] [Category* A] [Category* K]
  (L : C ⥤ D) (P : C ⥤ A) [∀ P : C ⥤ A, L.HasPointwiseRightKanExtension P]
  {U : D} (E : K ⥤ StructuredArrow U L) [E.IsEquivalence]
  [HasLimit (E ⋙ StructuredArrow.proj U L ⋙ P)]

/-- Compute a pointwise right Kan extension over an equivalent index category. -/
private def ranRestrictIso :
    (L.ran.obj P).obj U ≅ limit (E ⋙ StructuredArrow.proj U L ⋙ P) :=
  L.ranObjObjIsoLimit P U ≪≫ asIso (limit.pre (StructuredArrow.proj U L ⋙ P) E)

private theorem ranRestrictIso_π (i : K) :
    (ranRestrictIso L P E).hom ≫ limit.π (E ⋙ StructuredArrow.proj U L ⋙ P) i =
    (L.ran.obj P).map (E.obj i).hom ≫ (L.ranCounit.app P).app (E.obj i).right :=
  (Category.assoc _ _ _).trans
    ((congrArg ((L.ranObjObjIsoLimit P U).hom ≫ ·) (limit.pre_π _ E i)).trans
      (L.ranObjObjIsoLimit_hom_π P U (E.obj i)))

private theorem ranMapCone {V : D} (g : U ⟶ V)
    (i : StructuredArrow U L) (j : StructuredArrow V L) (e : i.right ⟶ j.right)
    (w : g ≫ j.hom = i.hom ≫ L.map e) :
    (L.ran.obj P).map g ≫ (L.ran.obj P).map j.hom ≫ (L.ranCounit.app P).app j.right =
      ((L.ran.obj P).map i.hom ≫ (L.ranCounit.app P).app i.right) ≫ P.map e := by
  let R := L.ran.obj P
  let a : L ⋙ R ⟶ P := L.ranCounit.app P
  rw [← Functor.map_comp_assoc, w, Functor.map_comp, Category.assoc]
  exact (congrArg (R.map i.hom ≫ ·) (a.naturality e)).trans (Category.assoc _ _ _).symm

end

variable (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))

private def crisRanIso (U : X.left.Etaleᵒᵖ) :
    ((crisProj M X).op.ran.obj ℱ.obj).obj U ≅ (ramifiedCrisPushforwardPresheaf M ℱ).obj U :=
  ranRestrictIso (crisProj M X).op ℱ.obj (crisIndex M U)

private theorem crisRanIso_π (U : X.left.Etaleᵒᵖ)
    (T : (RamifiedCrisObj M (Over.mk (U.unop.hom ≫ X.hom)))ᵒᵖ) :
    (crisRanIso M ℱ U).hom ≫ limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj) T =
      ((crisProj M X).op.ran.obj ℱ.obj).map ((crisIndex M U).obj T).hom ≫
        ((crisProj M X).op.ranCounit.app ℱ.obj).app ((crisIndex M U).obj T).right :=
  ranRestrictIso_π (crisProj M X).op ℱ.obj (crisIndex M U) T

private theorem crisRanIso_nat {U V : X.left.Etaleᵒᵖ} (g : U ⟶ V) :
    ((crisProj M X).op.ran.obj ℱ.obj).map g ≫ (crisRanIso M ℱ V).hom =
      (crisRanIso M ℱ U).hom ≫ (ramifiedCrisPushforwardPresheaf M ℱ).map g := by
  let L := (crisProj M X).op
  let R := L.ran.obj ℱ.obj
  apply limit.hom_ext
  intro T
  let S := op (ramifiedCrisPullbackObj M g.unop T.unop)
  let i := (crisIndex M U).obj S
  let j := (crisIndex M V).obj T
  let e := eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop))
  have w : g ≫ j.hom = i.hom ≫ L.map e := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    change T.unop.U.hom ≫ g.unop.left = e.unop.u.left ≫ T.unop.U.hom ≫ g.unop.left
    simp only [e, eqToHom_unop, ramifiedCrisEqToHom_left]
    exact (Category.id_comp _).symm
  refine (Category.assoc (R.map g) (crisRanIso M ℱ V).hom
    (limit.π ((ramifiedCrisRestrictFunctor M V.unop).op ⋙ ℱ.obj) T)).trans ?_
  refine (congrArg (R.map g ≫ ·) (crisRanIso_π M ℱ V T)).trans ?_
  refine (ranMapCone L ℱ.obj g i j e w).trans ?_
  refine (congrArg (· ≫ ℱ.obj.map e) (crisRanIso_π M ℱ U S).symm).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg ((crisRanIso M ℱ U).hom ≫ ·)
      (ramifiedCrisPushforwardPresheafMap_π M ℱ g T).symm).trans (Category.assoc _ _ _).symm)

end SheafReduction

private theorem ramifiedCrisPushforward_isSheaf {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    Presheaf.IsSheaf X.left.smallEtaleTopology (ramifiedCrisPushforwardPresheaf M ℱ) := by
  have := crisCocontinuous M X
  let e : (crisProj M X).op.ran.obj ℱ.obj ≅ ramifiedCrisPushforwardPresheaf M ℱ :=
    NatIso.ofComponents (crisRanIso M ℱ) (fun _ ↦ crisRanIso_nat M ℱ _)
  exact (Presheaf.isSheaf_of_iso_iff e).mp
    (ran_isSheaf_of_isCocontinuous (crisProj M X) X.left.smallEtaleTopology ℱ)

private def ramifiedCrisPushforwardObj {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) :=
  ⟨ramifiedCrisPushforwardPresheaf M ℱ, ramifiedCrisPushforward_isSheaf M ℱ⟩

private theorem ramifiedCrisPushforwardMap_nat {X : Over (specB H)}
    {ℱ 𝒢 : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))} (α : ℱ ⟶ 𝒢)
    {U V : X.left.Etaleᵒᵖ} (g : U ⟶ V) :
    (ramifiedCrisPushforwardObj M ℱ).obj.map g ≫
      lim.map (Functor.whiskerLeft (ramifiedCrisRestrictFunctor M V.unop).op α.hom) =
      lim.map (Functor.whiskerLeft (ramifiedCrisRestrictFunctor M U.unop).op α.hom) ≫
        (ramifiedCrisPushforwardObj M 𝒢).obj.map g := by
  let A := (ramifiedCrisRestrictFunctor M U.unop).op
  let B := (ramifiedCrisRestrictFunctor M V.unop).op
  change ramifiedCrisPushforwardPresheafMap M ℱ g ≫ lim.map (Functor.whiskerLeft B α.hom) =
    lim.map (Functor.whiskerLeft A α.hom) ≫ ramifiedCrisPushforwardPresheafMap M 𝒢 g
  apply limit.hom_ext
  intro T
  let S := op (ramifiedCrisPullbackObj M g.unop T.unop)
  let e := eqToHom (congrArg op (ramifiedCrisPullback_restrict_eq M g.unop T.unop))
  calc
    _ = limit.π (A ⋙ ℱ.obj) S ≫ ℱ.obj.map e ≫ α.hom.app (B.obj T) := by
      simp only [Category.assoc, limit.map_π, ramifiedCrisPushforwardPresheafMap_π_assoc,
        Functor.whiskerLeft_app]
      rfl
    _ = limit.π (A ⋙ ℱ.obj) S ≫ α.hom.app (A.obj S) ≫ 𝒢.obj.map e :=
      congrArg (limit.π (A ⋙ ℱ.obj) S ≫ ·) (α.hom.naturality e)
    _ = (lim.map (Functor.whiskerLeft A α.hom) ≫ limit.π (A ⋙ 𝒢.obj) S) ≫ 𝒢.obj.map e :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ 𝒢.obj.map e) (limit.map_π (Functor.whiskerLeft A α.hom) S).symm)
    _ = _ := (Category.assoc _ _ _).trans
      ((congrArg (lim.map (Functor.whiskerLeft A α.hom) ≫ ·)
        (ramifiedCrisPushforwardPresheafMap_π M 𝒢 g T).symm).trans (Category.assoc _ _ _).symm)

private def ramifiedCrisPushforwardMap {X : Over (specB H)}
    {ℱ 𝒢 : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))} (α : ℱ ⟶ 𝒢) :
    ramifiedCrisPushforwardObj M ℱ ⟶ ramifiedCrisPushforwardObj M 𝒢 :=
  ⟨{ app := fun U ↦ lim.map (Functor.whiskerLeft (ramifiedCrisRestrictFunctor M U.unop).op α.hom)
     naturality := fun _ _ g ↦ ramifiedCrisPushforwardMap_nat M α g }⟩

private theorem ramifiedCrisPushforwardFunctor_id (X : Over (specB H))
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    ramifiedCrisPushforwardMap M (𝟙 ℱ) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact lim.map_id ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ ℱ.obj)

private theorem ramifiedCrisPushforwardFunctor_comp (X : Over (specB H))
    {ℱ 𝒢 ℋ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))}
    (α : ℱ ⟶ 𝒢) (β : 𝒢 ⟶ ℋ) :
    ramifiedCrisPushforwardMap M (α ≫ β) =
      ramifiedCrisPushforwardMap M α ≫ ramifiedCrisPushforwardMap M β := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let A := (ramifiedCrisRestrictFunctor M U.unop).op
  exact lim.map_comp (Functor.whiskerLeft A α.hom) (Functor.whiskerLeft A β.hom)

private def ramifiedCrisPushforwardFunctor (X : Over (specB H)) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) where
  obj := ramifiedCrisPushforwardObj M
  map := ramifiedCrisPushforwardMap M
  map_id := ramifiedCrisPushforwardFunctor_id M X
  map_comp := ramifiedCrisPushforwardFunctor_comp M X

private theorem ramifiedCrisPushforwardFunctor_map_zero (X : Over (specB H))
    (ℱ 𝒢 : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    (ramifiedCrisPushforwardFunctor M X).map (0 : ℱ ⟶ 𝒢) = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let A := (ramifiedCrisRestrictFunctor M U.unop).op
  change lim.map (0 : A ⋙ ℱ.obj ⟶ A ⋙ 𝒢.obj) = 0
  apply limit.hom_ext
  intro T
  exact (limit.map_π (0 : A ⋙ ℱ.obj ⟶ A ⋙ 𝒢.obj) T).trans
    (comp_zero.trans zero_comp.symm)

private instance instRamifiedCrisPushforwardZero (X : Over (specB H)) :
    (ramifiedCrisPushforwardFunctor M X).PreservesZeroMorphisms where
  map_zero := ramifiedCrisPushforwardFunctor_map_zero M X

/-- The kernel sheaf of the identity immersion is zero on every open. -/
theorem scheme_id_ker_eq_bot (X : Scheme.{0}) (V : X.Opens) :
    RingHom.ker (Scheme.Hom.app (𝟙 X) V).hom = ⊥ := by
  have h : (Scheme.Hom.app (𝟙 X) V).hom = RingHom.id Γ(X, V) :=
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.id_app V)).trans CommRingCat.hom_id
  exact (congrArg RingHom.ker h).trans
    ((RingHom.injective_iff_ker_eq_bot _).mp fun _ _ h ↦ h)

/-- The identity morphism on a scheme is a closed immersion. -/
theorem isClosedImmersion_id (X : Scheme.{0}) : IsClosedImmersion (𝟙 X) := by
  infer_instance

section ZeroDividedPowers

private theorem ramifiedCrisBot_isDPMorphism {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (𝓞 H) R] [Algebra (𝓞 H) S] (f : R →ₐ[𝓞 H] S) {I : Ideal R} {J : Ideal S}
    (hI : I = ⊥) (hJ : J = ⊥) :
    (hI ▸ RamifiedDividedPowers.bot M R).IsDPMorphism
      (hJ ▸ RamifiedDividedPowers.bot M S) f := by
  subst I
  subst J
  refine ⟨Ideal.map_bot.le, ?_⟩
  intro n x hx
  obtain rfl := Ideal.mem_bot.mp hx
  by_cases hn : n = 0
  · simp only [RamifiedDividedPowers.bot_dpow, hn, and_self, ↓reduceIte, map_zero, map_one]
  · simp only [RamifiedDividedPowers.bot_dpow, hn, and_false, ↓reduceIte, map_zero]

end ZeroDividedPowers

/-- The zero divided powers of the identity thickening commute with restriction. -/
theorem trivialRamifiedCrisObj_restrict (X : Over (specB H))
    {V' V : X.left.Opens} (h : V' ≤ V) :
    letI : Algebra (𝓞 H) Γ(X.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(X.left, V') := (overSpecBAlgMap V').toAlgebra
    (scheme_id_ker_eq_bot X.left V ▸ RamifiedDividedPowers.bot M Γ(X.left, V)).IsDPMorphism
      (scheme_id_ker_eq_bot X.left V' ▸ RamifiedDividedPowers.bot M Γ(X.left, V'))
      (overSpecBRestrictAlgHom X h) := by
  let : Algebra (𝓞 H) Γ(X.left, V) := (overSpecBAlgMap V).toAlgebra
  let : Algebra (𝓞 H) Γ(X.left, V') := (overSpecBAlgMap V').toAlgebra
  exact ramifiedCrisBot_isDPMorphism M (overSpecBRestrictAlgHom X h)
    (scheme_id_ker_eq_bot X.left V) (scheme_id_ker_eq_bot X.left V')

section ZeroFactorialFiltration

private theorem ramifiedCrisFactorialFiltration_one_of_eq_bot {R : Type*} [CommRing R]
    [Algebra (𝓞 H) R] {I : Ideal R} (γ : RamifiedDividedPowers M I) (hI : I = ⊥) :
    γ.factorialFiltration 1 = ⊥ := by
  have hfil : γ.dpFiltration 1 = ⊥ := by
    rw [RamifiedDividedPowers.dpFiltration, Ideal.span_eq_bot]
    rintro z ⟨k, x, n, hx, hn, rfl⟩
    have hpos : ∃ i : Fin k, n i ≠ 0 := by
      by_contra! hzero
      have hsum : ∑ i, n i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
      rw [hsum] at hn
      exact Nat.not_succ_le_zero 0 hn
    obtain ⟨i, hi⟩ := hpos
    have hmem := Eq.mp (congrArg (fun J : Ideal R ↦ γ.dpow (n i) (x i) ∈ J) hI)
      (γ.dpow_mem hi (hx i))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Ideal.mem_bot.mp hmem)
  rw [RamifiedDividedPowers.factorialFiltration, hfil, Ideal.mul_bot]

end ZeroFactorialFiltration

/-- The identity thickening satisfies the factorial bound on affine neighbourhoods. -/
theorem trivialRamifiedCrisObj_bound (X : Over (specB H)) (x : X.left) :
    ∃ V : X.left.Opens, x ∈ V ∧ IsAffineOpen V ∧ ∃ r : ℕ+,
      letI : Algebra (𝓞 H) Γ(X.left, V) := (overSpecBAlgMap V).toAlgebra
      (scheme_id_ker_eq_bot X.left V ▸
        RamifiedDividedPowers.bot M Γ(X.left, V)).factorialFiltration r.val = ⊥ := by
  obtain ⟨V, hAff, hV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (TopologicalSpace.Opens.mem_top x)
  refine ⟨V, hV, hAff, 1, ?_⟩
  let : Algebra (𝓞 H) Γ(X.left, V) := (overSpecBAlgMap V).toAlgebra
  exact ramifiedCrisFactorialFiltration_one_of_eq_bot M _ (scheme_id_ker_eq_bot X.left V)

end PushforwardHelpers

/-- Paper: Complete III.4.2.3.4, p. 319. The identity (trivial) thickening `(X ↪ X, bot)` in
`Cris_A(X/B)`. -/
@[expose] def trivialRamifiedCrisObj (X : Over (specB H)) : RamifiedCrisObj M X where
  U := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
  T := X
  i := 𝟙 X.left
  isClosed := isClosedImmersion_id X.left
  overBase := Category.id_comp _
  dpow V :=
    letI : Algebra (𝓞 H) Γ(X.left, V) := (overSpecBAlgMap V).toAlgebra
    scheme_id_ker_eq_bot X.left V ▸ RamifiedDividedPowers.bot M Γ(X.left, V)
  dpow_restrict h := trivialRamifiedCrisObj_restrict M X h
  local_bound x := trivialRamifiedCrisObj_bound M X x

section FunctorialResolutions

variable {C : Type*} [Category* C] [Abelian C]

-- In an evaluated resolution the two arrows agree with the constructed maps
-- by the differential and augmentation formulas.
private theorem resolutionExact_of_eq {S : ShortComplex C} (h : S.Exact)
    {f : S.X₁ ⟶ S.X₂} {g : S.X₂ ⟶ S.X₃} (hf : f = S.f) (hg : g = S.g) :
    (ShortComplex.mk f g (by rw [hf, hg, S.zero])).Exact := by
  subst f g
  exact h

-- Composing the cokernel sequence on the left by an epi and on the right
-- by a mono preserves exactness at its middle term.
private theorem resolutionExact {A B D E : C} (p : E ⟶ A) [Epi p]
    (i : A ⟶ B) (j : cokernel i ⟶ D) (hj : Mono j) :
    (ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
      (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])).Exact := by
  let S := ShortComplex.mk (p ≫ i) (cokernel.π i) (by simp only [Category.assoc,
    cokernel.condition, comp_zero])
  let T := ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
    (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])
  let a : S ⟶ ShortComplex.cokernelSequence i :=
    ⟨p, 𝟙 _, 𝟙 _, (Category.comp_id _).symm, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  let b : S ⟶ T := ⟨𝟙 _, 𝟙 _, j,
    (Category.id_comp _).trans (Category.comp_id _).symm, Category.id_comp _⟩
  have : Epi a.τ₁ := ‹Epi p›
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel i)))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 E))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono b.τ₃ := hj
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr (ShortComplex.cokernelSequence_exact i))

variable {J : C ⥤ C} (η : 𝟭 C ⟶ J)

-- Form successive cokernels in the functor category to retain naturality.
private def resolutionQuotient : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => cokernel (Functor.whiskerLeft (resolutionQuotient n) η)

private def resolutionDifferential (n : ℕ) :
    resolutionQuotient η n ⋙ J ⟶ resolutionQuotient η (n + 1) ⋙ J :=
  cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η) ≫
    Functor.whiskerLeft (resolutionQuotient η (n + 1)) η

private theorem resolutionDifferential_sq (n : ℕ) :
    resolutionDifferential η n ≫ resolutionDifferential η (n + 1) = 0 := by
  let u := Functor.whiskerLeft (resolutionQuotient η n) η
  let v := Functor.whiskerLeft (resolutionQuotient η (n + 1)) η
  let w := Functor.whiskerLeft (resolutionQuotient η (n + 2)) η
  calc
    _ = cokernel.π u ≫ (v ≫ cokernel.π v ≫ w) := Category.assoc _ _ _
    _ = cokernel.π u ≫ (0 ≫ w) :=
      congrArg (cokernel.π u ≫ ·) (cokernel.condition_assoc v w)
    _ = 0 := (congrArg (cokernel.π u ≫ ·) zero_comp).trans comp_zero

private def resolutionOfEmbedding : CochainComplex (C ⥤ C) ℕ :=
  CochainComplex.of (fun n ↦ resolutionQuotient η n ⋙ J) (resolutionDifferential η)
    (resolutionDifferential_sq η)

private theorem resolutionOfEmbedding_d (n : ℕ) :
    (resolutionOfEmbedding η).d n (n + 1) = resolutionDifferential η n :=
  CochainComplex.of_d (fun k ↦ resolutionQuotient η k ⋙ J) (resolutionDifferential η) n

private theorem exists_resolutionAugmentation :
    ∃ ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor,
      ∀ A : C, (ι.app A).f 0 = η.app A := by
  let ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor :=
    { app A := (CochainComplex.fromSingle₀Equiv _ A).symm ⟨η.app A, by
        change η.app A ≫ ((resolutionOfEmbedding η).d 0 1).app A = 0
        rw [resolutionOfEmbedding_d]
        exact congr_app ((cokernel.condition_assoc
          (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η)).trans zero_comp) A⟩
      naturality A B f := by
        apply (CochainComplex.fromSingle₀Equiv _ A).injective
        apply Subtype.ext
        simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero]
        exact (congrArg (f ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (resolutionOfEmbedding η).asFunctor.obj B) (η.app B) _)).trans
          ((η.naturality f).trans (congrArg (· ≫ J.map f)
            (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := (resolutionOfEmbedding η).asFunctor.obj A) (η.app A) _).symm)) }
  exact ⟨ι, fun _ ↦ CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩

private theorem resolutionAugmentation_quasiIso (hmono : ∀ A : C, Mono (η.app A))
    (ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor)
    (hι : ∀ A : C, (ι.app A).f 0 = η.app A) (A : C) : QuasiIso (ι.app A) := by
  have hmonos (n : ℕ) : Mono (Functor.whiskerLeft (resolutionQuotient η n) η) := by
    have (B : C) : Mono ((Functor.whiskerLeft (resolutionQuotient η n) η).app B) :=
      hmono ((resolutionQuotient η n).obj B)
    exact NatTrans.mono_of_mono_app _
  let K := (resolutionOfEmbedding η).asFunctor.obj A
  have hd (n : ℕ) : K.d n (n + 1) = (resolutionDifferential η n).app A :=
    congr_app (resolutionOfEmbedding_d η n) A
  have hzero := hι A
  let E := (CategoryTheory.evaluation C C).obj A
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · have hex := (resolutionExact (𝟙 (𝟭 C)) (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η) (hmonos 1)).map E
        have hfirst := congr_app (Category.id_comp (Functor.whiskerLeft
          (resolutionQuotient η 0) η)) A
        exact resolutionExact_of_eq hex (hzero.trans hfirst.symm) (hd 0)
      · exact (congrArg (fun f ↦ Mono f) hzero).mpr (hmono A)
    all_goals rfl
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj A n)).mpr
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    have hex := (resolutionExact
      (cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η))
      (Functor.whiskerLeft (resolutionQuotient η (n + 1)) η)
      (Functor.whiskerLeft (resolutionQuotient η (n + 2)) η) (hmonos (n + 2))).map E
    exact resolutionExact_of_eq hex (hd n) (hd (n + 1))

end FunctorialResolutions

/-- Paper: Complete Theorem III.4.2.3.2, p. 318. Coefficient sheaves on the ramified
crystalline site admit a functorial injective resolution. -/
theorem exists_ramifiedCrisResolutions (X : Over (specB H)) :
    Nonempty (Resolutions
      (Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))) := by
  let J := ramifiedCrisTopology M X
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let e := equivSmallModel.{1} (RamifiedCrisObj M X)
  let K := e.inverse.inducedTopology J
  have : HasSheafify J A := inferInstanceAs
    (HasSheafify (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
  have : (e.functor.sheafPushforwardContinuous A J K).IsEquivalence :=
    inferInstanceAs ((e.sheafCongr J K A).inverse.IsEquivalence)
  have : HasSheafify K A :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K e.functor
  have : IsGrothendieckAbelian.{1, 1, 2} (Sheaf J A) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J A
  let η := Stacks.Injectives.FunctorialEmbedding.unit.{1} (Sheaf J A)
  obtain ⟨ι, hι⟩ := exists_resolutionAugmentation η
  refine ⟨⟨(resolutionOfEmbedding η).asFunctor, ι,
    resolutionAugmentation_quasiIso η (Stacks.Injectives.FunctorialEmbedding.mono_unit_app _) ι hι,
    fun B n ↦ ?_⟩⟩
  exact Stacks.Injectives.FunctorialEmbedding.injective_embedding_obj.{1}
    (Sheaf J A) ((resolutionQuotient η n).obj B)

/-- Paper: Complete Theorem III.4.2.3.2, (III.4.2.3.9), p. 318. The cochain functor
computing crystalline direct image by applying `u_*` to a functorial injective resolution. -/
def ramifiedCrisPushforwardComplexFunctor (X : Over (specB H)) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ :=
  (exists_ramifiedCrisResolutions M X).some.I ⋙
    (ramifiedCrisPushforwardFunctor M X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete Theorem III.4.2.3.2, (III.4.2.3.9), p. 318. The cochain model
for the derived pushforward of a crystalline coefficient sheaf. -/
def ramifiedCrisPushforwardComplex {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ :=
  (ramifiedCrisPushforwardComplexFunctor M X).obj ℱ

/-- Paper: Complete Theorem III.4.2.3.2, (III.4.2.3.9), p. 318. The derived
crystalline direct image is functorial in the coefficient sheaf. -/
def ramifiedCrisPushforwardDerivedFunctor (X : Over (specB H)) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :=
  ramifiedCrisPushforwardComplexFunctor M X ⋙ DerivedCategory.Q

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. Derived pushforward `R u_* ℱ` from
`Cris_A(X/B)` to `X_ét`, computed via an injective resolution on `Cris_A(X/B)`. -/
@[expose] def ramifiedCrisPushforward {X : Over (specB H)}
    (ℱ : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :=
  (ramifiedCrisPushforwardDerivedFunctor M X).obj ℱ


section HypercohomologyInterfaces

variable (X : Over (specB H))
local notation "J" => ramifiedCrisTopology M X
local notation "K" => X.left.smallEtaleTopology

attribute [local instance] crisCocontinuous

private def cris_pushforwardRanIso :
    (crisProj M X).sheafPushforwardCocontinuous (ModuleCat.{1} (ULift.{1} (𝓞 H))) J K ≅
      ramifiedCrisPushforwardFunctor M X := by
  let L := (crisProj M X).op
  refine NatIso.ofComponents (fun ℱ ↦ (fullyFaithfulSheafToPresheaf K _).preimageIso
    (NatIso.ofComponents (crisRanIso M ℱ) (fun _ ↦ crisRanIso_nat M ℱ _))) ?_
  intro ℱ 𝒢 η
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (L.ran.map η.hom).app U ≫ (crisRanIso M 𝒢 U).hom =
    (crisRanIso M ℱ U).hom ≫ lim.map (Functor.whiskerLeft _ η.hom)
  apply limit.hom_ext
  intro T
  let i := (crisIndex M U).obj T
  have hn := (L.ran.map η.hom).naturality i.hom
  have hc := NatTrans.congr_app (L.ranCounit.naturality η.hom) i.right
  have hp := crisRanIso_π M 𝒢 U T
  have hq := crisRanIso_π M ℱ U T
  have hl := limit.map_π (Functor.whiskerLeft (ramifiedCrisRestrictFunctor M U.unop).op η.hom) T
  have hleft := (Category.assoc ((L.ran.map η.hom).app U) (crisRanIso M 𝒢 U).hom
    (limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ 𝒢.obj) T)).trans
      (congrArg ((L.ran.map η.hom).app U ≫ ·) hp)
  have hmiddle :=
    (Category.assoc ((L.ran.map η.hom).app U) ((L.ran.obj 𝒢.obj).map i.hom)
      ((L.ranCounit.app 𝒢.obj).app i.right)).symm.trans
    ((congrArg (· ≫ (L.ranCounit.app 𝒢.obj).app i.right) hn.symm).trans
      ((Category.assoc _ _ _).trans (congrArg ((L.ran.obj ℱ.obj).map i.hom ≫ ·) hc)))
  have hright := (Category.assoc (crisRanIso M ℱ U).hom
    (lim.map (Functor.whiskerLeft (ramifiedCrisRestrictFunctor M U.unop).op η.hom))
    (limit.π ((ramifiedCrisRestrictFunctor M U.unop).op ⋙ 𝒢.obj) T)).trans
    ((congrArg ((crisRanIso M ℱ U).hom ≫ ·) hl).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.hom.app i.right) hq).trans
        (Category.assoc _ _ _))))
  exact hleft.trans (hmiddle.trans hright.symm)

/-- Paper: Complete III.4.2.3.4, p. 318. The cochain model for direct image
applies right Kan extension along the crystalline projection to the chosen
functorial resolution. -/
theorem exists_ramifiedCris_projection_model :
    let u : RamifiedCrisObj M X ⥤ X.left.Etale :=
      { obj := fun T ↦ T.U
        map := fun f ↦ f.u
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    ∃ (_ : u.IsCocontinuous J K)
      (P : Sheaf J (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
        Sheaf K (ModuleCat.{1} (ULift.{1} (𝓞 H)))) (_ : P.PreservesZeroMorphisms),
      Nonempty (u.sheafPushforwardCocontinuous (ModuleCat.{1} (ULift.{1} (𝓞 H))) J K ≅ P) ∧
      ramifiedCrisPushforwardDerivedFunctor M X =
        ((exists_ramifiedCrisResolutions M X).some.I ⋙
          P.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            ComplexShape.embeddingUpNat.extendFunctor _) ⋙ DerivedCategory.Q := by
  exact ⟨crisCocontinuous M X, ramifiedCrisPushforwardFunctor M X, inferInstance,
    ⟨cris_pushforwardRanIso M X⟩, rfl⟩

end HypercohomologyInterfaces

end PushforwardAndBerthelot

end Masullo.ADIII
