module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Masullo.AppendixA.Globalisation.AffineBasisSections_Imports

/-! Complete, Appendix A.

ADI v1, §5.8.1, pp. 74–75 (TeX lines 5098–5222): the augmentation on an arbitrary smooth
scheme. Definition 5.8.14 (`def:i46-affine-basis`, TeX 5115–5147), Lemma 5.8.15
(`lem:i46-basis-sections`), Definition 5.8.16 (`def:i46-derived-reduction`) and Lemma 5.8.17
(`lem:i46-augmented-special`). Definition 5.8.18, Proposition 5.8.19, Lemma 5.8.20 and Example
5.8.1 are in `Sec5t2`.

Conventions (whole file).
* `X` (or `V`) is a scheme over `Spec S` with structure map `f`; smoothness `Smooth f` is bound
  explicitly on every paper claim. `V₀ = V ×_S ℤ` is `EtaleSite.thickening f 0`.
* The affine basis `𝓑(V)` is the category `Basis f` of étale charts `U = Spec R → V` over `S` with
  étale coordinates (`EtaleChartOver f`); an arrow `U → U'` over `V` is recorded by the
  `S`-algebra map `R' → R` inducing it.
* `𝒬(U) = R lim_m 𝒬_m(R)` is the strict completed affine diagram `completedCh K` of a coherent Kan
  model (`Sec4n`, `Sec5i`). `𝒬(V) = R lim_{U ∈ 𝓑(V)^op} 𝒬(U)` is a homotopy limit: an object `Q`
  with a cone `π` in the localization of the diagram category at the objectwise quasi-isomorphisms
  (ADII `IsHomotopyLimit`) which represents coherent cones from every test object
  (`IsUniversalCone`). The cone is *not* required to be strict on the unreplaced diagram (a
  strict cone need not exist: even `A → A² ← A` with both inclusions into the first factor has a
  homotopy pullback with `H¹ = A`, while strict cones factor through the ordinary pullback).
* The pullback `𝒬(V) → 𝒬(W)` along an étale `W → V` is the unique map identifying the two cones in
  the localization of the diagram category of `𝓑(W)^op` (`BasisPullback`), not a map
  characterized by its composites with the projections in `D(Ŝ)` one affine at a time.
* Derived sections on `(V₀)_ét` are the sections of a K-injective representative, as in `Sec5i`;
  their strict functoriality is `secFunctor` (`Sec5s2`).
* Derived reduction `L/hᵐ = L ⊗^L_A A_m` is represented by the cofibre of `hᵐ` on `L` (Deviation:
  this is the identification made in the proof of Lemma 5.8.17 through the free resolution
  `[A → A]` of `A_m`; it keeps the reduction in `D(A)`, by restriction of scalars along
  `A → A_m`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences derivedConst)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.8.14: the affine basis and its augmentation -/

section AffineBasis

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.8.14, p. 554. The affine basis `𝓑(V)`: étale maps `U → V` over `S` with
`U = Spec R` affine admitting étale coordinates over `S` (in a fixed universe). -/
@[expose] def Basis := EtaleChartOver f

variable {f}

/-- Paper: Complete Definition A.5.8.14, p. 554. The identity ring map induces the identity of `U` over `V`. -/
theorem basisHom_id_over (c : Basis f) :
    Spec.map (CommRingCat.ofHom (AlgHom.id S c.R).toRingHom) ≫ c.map = c.map := by
  exact (Spec.map_id (CommRingCat.of c.R) ▸ Category.id_comp c.map)

/-- Paper: Complete Definition A.5.8.14, p. 554. Arrows over `V` compose. -/
theorem basisHom_comp_over {c c' c'' : Basis f} (φ : c'.R →ₐ[S] c.R) (ψ : c''.R →ₐ[S] c'.R)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c'.map = c.map)
    (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c''.map = c'.map) :
    Spec.map (CommRingCat.ofHom (φ.comp ψ).toRingHom) ≫ c''.map = c.map := by
  rw [specMap_algHom_comp ψ φ, Category.assoc, hψ, hφ]

/-- Paper: Complete Definition A.5.8.14, p. 554 ("An arrow in `𝓑(V)` is a morphism over `V`"). An arrow
`U → U'` of `𝓑(V)` is an `S`-algebra map `R' → R` whose spectrum lies over `V`. -/
instance instCategoryBasisSec5t : Category (Basis f) where
  Hom c c' := {φ : c'.R →ₐ[S] c.R // Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c'.map = c.map}
  id c := ⟨AlgHom.id S c.R, basisHom_id_over c⟩
  comp φ ψ := ⟨φ.1.comp ψ.1, basisHom_comp_over φ.1 ψ.1 φ.2 ψ.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (f)

/-- Paper: Complete Definition A.5.8.14, p. 554. The coordinate rings of the basis, as objects of the affine
category `𝒞` (Definition 4.2.1), contravariantly in `U`. -/
@[expose] def basisAff : (Basis f)ᵒᵖ ⥤ AffObj where
  obj c := ⟨c.unop.R, ⟨c.unop.dim, ⟨c.unop.chart⟩⟩⟩
  map u := u.unop.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), first line. The values
`𝒬(U) = R lim_m 𝒬_m(R)` on the basis, through the strict completed affine diagram of a Kan
model. -/
@[expose] def basisDiagram {Ch : Choices} (K : KanModel Ch) :
    (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  basisAff f ⋙ completedCh K

section

variable {J : Type*} [Category* J]

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), second line (`R lim` over a diagram). A cone
`π` from `Q` to a diagram `D` of complexes of `Ŝ`-modules *in the localization of the diagram
category* at the objectwise quasi-isomorphisms is universal: composing with `π` is a bijection from
`Hom(B, Q)` (in the localization of complexes at the quasi-isomorphisms) to the coherent cones from
`B`, for every test complex `B`. Then `Q = R lim D`. -/
@[expose] def IsUniversalCone {D : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Q : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) J).Q.obj D) : Prop :=
  ∀ B : CochainComplex (ModuleCat.{0} Sh) ℤ,
    Function.Bijective (fun g : (qis Sh).Q.obj B ⟶ (qis Sh).Q.obj Q ↦
      (derivedConst (qis Sh) J).map g ≫ π)

/-- Paper: Complete Definition A.5.8.14, p. 554. Evaluation at an object `j` inverts the objectwise
quasi-isomorphisms of diagrams. -/
theorem evalLoc_inverts (j : J) :
    (diagramEquivalences (qis Sh) J).IsInvertedBy
      ((evaluation J (CochainComplex (ModuleCat.{0} Sh) ℤ)).obj j ⋙ (qis Sh).Q) :=
  fun _ _ g hg ↦ Localization.inverts (qis Sh).Q (qis Sh) (g.app j) (hg j)

/-- Paper: Complete Definition A.5.8.14, p. 554. Evaluation at `j` on the localized diagram category. -/
@[expose] def evalLoc (j : J) :
    (diagramEquivalences (qis Sh) J).Localization ⥤ (qis Sh).Localization :=
  Localization.Construction.lift _ (evalLoc_inverts j)

end

section BasisLimitExistence

/-- Forgetting the coordinates embeds the chart category fully faithfully into affine étale schemes. -/
private def abs346_forgetCoordinates : Basis f ⥤ X.AffineEtale where
  obj c := @Scheme.AffineEtale.mk _ _ c.map c.etale
  map u := MorphismProperty.CostructuredArrow.homMk
    (CommRingCat.ofHom u.1.toRingHom).op trivial u.2
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext rfl

private theorem abs346_basisEssentiallySmall : EssentiallySmall.{0} (Basis f) := by
  let F := abs346_forgetCoordinates f
  let : F.Faithful := ⟨fun {c d} {u v} huv ↦ by
    apply Subtype.ext
    exact AlgHom.ext fun x ↦ congrArg (fun g : F.obj c ⟶ F.obj d ↦ g.left.unop.hom x) huv⟩
  let : F.Full := ⟨fun {c d} u ↦ by
    let k : CommRingCat.of d.R ⟶ CommRingCat.of c.R := u.left.unop
    have hw : Spec.map k ≫ d.map = c.map :=
      MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map u)
    have hb : CommRingCat.ofHom (algebraMap S d.R) ≫ k =
        CommRingCat.ofHom (algebraMap S c.R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← d.over, ← c.over, ← Category.assoc, hw]
    let φ : d.R →ₐ[S] c.R :=
      { k.hom with
        commutes' := fun s ↦ congrArg (fun a : CommRingCat.of S ⟶ CommRingCat.of c.R ↦ a.hom s) hb }
    exact ⟨⟨φ, hw⟩, MorphismProperty.CostructuredArrow.Hom.ext rfl⟩⟩
  exact essentiallySmall_of_fully_faithful F

variable {B : Type*} [Category* B] {A : Type} [CommRing A]

local notation "Mod" => (ModuleCat A : Type 1)
local notation "Cx" => CochainComplex Mod ℤ
local notation "Dg" => Bᵒᵖ ⥤ Cx
local notation "Cd" => CochainComplex (Bᵒᵖ ⥤ Mod) ℤ
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

/-- Interpret a diagram of complexes as a complex of diagrams. -/
private def abs346_complexOfDiagrams : Dg ⥤ Cd where
  obj K :=
    { X := fun n ↦ K ⋙ HomologicalComplex.eval _ _ n
      d := fun n m ↦ { app := fun c ↦ (K.obj c).d n m
                       naturality := fun _ _ g ↦ (K.map g).comm n m }
      shape := fun n m h ↦ NatTrans.ext (funext fun c ↦ (K.obj c).shape n m h)
      d_comp_d' := fun i j k _ _ ↦ NatTrans.ext (funext fun c ↦ (K.obj c).d_comp_d i j k) }
  map g :=
    { f := fun n ↦ Functor.whiskerRight g (HomologicalComplex.eval _ _ n)
      comm' := fun i j _ ↦ NatTrans.ext (funext fun c ↦ (g.app c).comm i j) }
  map_id _ := by ext n c; rfl
  map_comp _ _ := by ext n c; rfl

/-- The diagram category inherits its Grothendieck structure from a small model of the index. -/
private theorem abs346_grothendieckDiagrams [EssentiallySmall.{0} B] :
    IsGrothendieckAbelian.{0} (Bᵒᵖ ⥤ Mod) := by
  let e := equivSmallModel.{0} B
  let : IsGrothendieckAbelian.{0} ((SmallModel.{0} B)ᵒᵖ ⥤ Mod) :=
    IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{0} B) Mod)
  exact IsGrothendieckAbelian.of_equivalence (e.op.congrLeft (E := Mod)).symm

/-- The ordinary limit cone of a K-injective complex of diagrams represents coherent cones. -/
private theorem abs346_resolvedLimit [EssentiallySmall.{0} B] (I : Cd) (hI : I.IsKInjective) :
    ∃ (Q : Cx) (c : (Functor.const Bᵒᵖ).obj Q ⟶ I.asFunctor),
      IsHomotopyLimitCone (qis A) c := by
  let := abs346_grothendieckDiagrams (B := B) (A := A)
  let : HasLimitsOfShape Bᵒᵖ Mod := hasLimitsOfShape_of_essentiallySmall Bᵒᵖ Mod
  let L : (Bᵒᵖ ⥤ Mod) ⥤ Mod := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let R := Stacks.Injectives.kInjectiveResolutionFunctor (Bᵒᵖ ⥤ Mod)
  let i := Stacks.Injectives.kInjectiveResolutionInclusion (Bᵒᵖ ⥤ Mod)
  let U := abs346_complexOfDiagrams (B := B) (A := A)
  let W := diagramEquivalences (qis A) Bᵒᵖ
  let T := U ⋙ R ⋙ L.mapHomologicalComplex (.up ℤ)
  let P := U ⋙ R ⋙ asD
  let r : 𝟭 Dg ⟶ P := Functor.whiskerRight (Functor.whiskerLeft U i) asD
  let Cst := (Functor.const Bᵒᵖ : Mod ⥤ Bᵒᵖ ⥤ Mod).mapHomologicalComplex (.up ℤ)
  let Lc := L.mapHomologicalComplex (.up ℤ)
  let a : Cst ⊣ Lc := Adjunction.mapHomologicalComplexAdjunction constLimAdj (.up ℤ)
  let l : T ⋙ Functor.const Bᵒᵖ ⟶ P :=
    Functor.whiskerRight (Functor.whiskerLeft (U ⋙ R) a.counit) asD
  let u : 𝟭 Cx ⟶ Functor.const Bᵒᵖ ⋙ T :=
    a.unit ≫ Functor.whiskerRight (Functor.whiskerLeft Cst i) Lc
  have hR {F G : Dg} (g : F ⟶ G) (hg : W g) : QuasiIso (R.map (U.map g)) := by
    have hs : QuasiIso (U.map g) := (HomologicalComplex.quasiIso_iff_evaluation _).2 hg
    apply (quasiIso_iff_comp_left (i.app (U.obj F)) _).mp
    have hn := i.naturality (U.map g)
    rw [← hn, Functor.id_map]
    infer_instance
  have hP : W ≤ W.inverseImage P := fun _ _ g hg ↦
    (HomologicalComplex.quasiIso_iff_evaluation _).1 (hR g hg)
  have hT : W ≤ (qis A).inverseImage T := by
    intro F G g hg
    exact Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L (R.map (U.map g)) inferInstance inferInstance (hR g hg)
  have hu : ∀ C, (Functor.const Bᵒᵖ).map (u.app C) ≫ l.app ((Functor.const Bᵒᵖ).obj C) =
      r.app ((Functor.const Bᵒᵖ).obj C) := by
    intro C
    have hn := a.counit.naturality (i.app (Cst.obj C))
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hn
    have he : Cst.map (a.unit.app C ≫ Lc.map (i.app (Cst.obj C))) ≫
        a.counit.app (R.obj (Cst.obj C)) = i.app (Cst.obj C) := by
      rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
      exact (congrArg (· ≫ i.app (Cst.obj C)) (a.left_triangle_components C)).trans (Category.id_comp _)
    have he' := congrArg (fun k ↦ (asD).map k) he
    rw [Functor.map_comp] at he'
    exact he'
  let Q := (L.mapHomologicalComplex (.up ℤ)).obj I
  let c : (Functor.const Bᵒᵖ).obj Q ⟶ I.asFunctor := (asD).map (a.counit.app I)
  have hr (F : Dg) : W (r.app F) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).1 (inferInstance : QuasiIso (i.app (U.obj F)))
  have hc : (qis A) (u.app Q ≫ T.map c) := by
    have he : u.app Q ≫ T.map c = (L.mapHomologicalComplex (.up ℤ)).map (i.app I) := by
      have hn := i.naturality (a.counit.app I)
      have ht := a.right_triangle_components I
      simp only [Functor.id_map, Functor.comp_obj] at hn
      show (a.unit.app Q ≫ Lc.map (i.app (Cst.obj Q))) ≫ Lc.map (R.map (a.counit.app I)) = _
      rw [Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp,
        ← Category.assoc, ht]
      exact Category.id_comp _
    rw [he]
    exact Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L (i.app I) hI inferInstance inferInstance
  have h := Masullo.ADII.Higher.IAlgebra.Precision.criterion (qis A)
    T P u l r c hT hP hu (hr I.asFunctor) hc
  exact ⟨Q, c, h⟩

/-- The diagram resolution and its ordinary limit give an apex for the homotopy limit. -/
private theorem abs346_diagramLimit [EssentiallySmall.{0} B] (D : Dg) :
    ∃ Q : Cx, Masullo.ADII.Higher.IAlgebra.IsHomotopyLimit (qis A) D Q := by
  let := abs346_grothendieckDiagrams (B := B) (A := A)
  let D' := (abs346_complexOfDiagrams (B := B) (A := A)).obj D
  obtain ⟨I, i, hi, hq⟩ := Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ D'
  obtain ⟨Q, c, hc⟩ := abs346_resolvedLimit I hi
  let W := diagramEquivalences (qis A) Bᵒᵖ
  let r := (asD).map i
  let a := Localization.isoOfHom W.Q W r ((HomologicalComplex.quasiIso_iff_evaluation _).1 hq)
  let fac := Localization.Construction.fac _ (Masullo.ADII.Higher.IAlgebra.const_inverts (qis A) Bᵒᵖ)
  let d := eqToHom (Functor.congr_obj fac Q) ≫ W.Q.map c
  refine ⟨Q, d ≫ a.inv, fun L ↦ ?_⟩
  let t (g : (qis A).Q.obj L ⟶ (qis A).Q.obj Q) := (derivedConst (qis A) Bᵒᵖ).map g ≫ d
  have ht : Function.Bijective t := hc L
  have he (g : (qis A).Q.obj L ⟶ (qis A).Q.obj Q) :
      (derivedConst (qis A) Bᵒᵖ).map g ≫ (d ≫ a.inv) = a.symm.homToEquiv (t g) :=
    (Category.assoc _ _ _).symm
  exact (congrArg Function.Bijective (funext he)).mpr (a.symm.homToEquiv.bijective.comp ht)
end BasisLimitExistence

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), TeX 5115–5147. For `V` smooth over `S` and a
coherent Kan model, the homotopy limit `𝒬(V) = R lim_{U ∈ 𝓑(V)^op} 𝒬(U)` exists (ADII
`IsHomotopyLimit`: a cone in the localized diagram category representing coherent cones). -/
theorem exists_basisLimit (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ Q : CochainComplex (ModuleCat.{0} Sh) ℤ,
      Masullo.ADII.Higher.IAlgebra.IsHomotopyLimit (qis Sh) (basisDiagram f K) Q := by
  let := abs346_basisEssentiallySmall f
  exact abs346_diagramLimit (basisDiagram f K)

section AffineLimitHelpers

/-- A chart which is isomorphic to the base is terminal in the basis. -/
private def sec5t_basisTerminal (c : Basis f) [IsIso c.map] : IsTerminal c := by
  let lift (d : Basis f) : d ⟶ c := by
    let v := d.map ≫ inv c.map
    let k := Spec.preimage v
    have hk : Spec.map k = v := Spec.map_preimage v
    have hv : v ≫ c.map = d.map := by
      dsimp only [v]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hbase : CommRingCat.ofHom (algebraMap S c.R) ≫ k =
        CommRingCat.ofHom (algebraMap S d.R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk, ← c.over, ← d.over, ← Category.assoc, hv]
    let φ : c.R →ₐ[S] d.R :=
      { k.hom with
        commutes' := fun s ↦ congrArg (fun a : CommRingCat.of S ⟶ CommRingCat.of d.R ↦ a.hom s) hbase }
    exact ⟨φ, (congrArg (· ≫ c.map) hk).trans hv⟩
  refine IsTerminal.ofUniqueHom lift fun d u ↦ ?_
  apply Subtype.ext
  have hspec : Spec.map (CommRingCat.ofHom u.1.toRingHom) =
      Spec.map (CommRingCat.ofHom (lift d).1.toRingHom) :=
    (cancel_mono c.map).1 (u.2.trans (lift d).2.symm)
  have hring := Spec.map_injective hspec
  exact AlgHom.ext fun x ↦
    congrArg (fun a : CommRingCat.of c.R ⟶ CommRingCat.of d.R ↦ a.hom x) hring

/-- The constant-diagram functor is left adjoint to evaluation at an initial object. -/
private def sec5t_constEvalAdj {C J : Type*} [Category* C] [Category* J] {j : J}
    (hj : IsInitial j) : (Functor.const J : C ⥤ J ⥤ C) ⊣ (evaluation J C).obj j :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ 𝟙 X
          naturality := fun X Y g ↦ (Category.comp_id g).trans (Category.id_comp g).symm }
      counit :=
        { app := fun D ↦
            { app := fun i ↦ D.map (hj.to i)
              naturality := fun i k g ↦ by
                dsimp
                rw [Category.id_comp, ← D.map_comp]
                exact congrArg D.map (hj.hom_ext _ _) }
          naturality := fun D E g ↦ by
            ext i
            exact (g.naturality (hj.to i)).symm }
      left_triangle := by
        ext X i
        dsimp
        simp only [Category.id_comp]
      right_triangle := by
        ext D
        dsimp
        rw [hj.hom_ext (hj.to j) (𝟙 j), D.map_id, Category.id_comp, Category.id_comp] }

/-- A universal cone evaluates to an isomorphism at an initial index, even after localization
at the objectwise weak equivalences. -/
private theorem sec5t_isIso_eval_of_universal {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) (V : MorphismProperty (J ⥤ C)) {j : J} (hj : IsInitial j)
    (F : W.Localization ⥤ V.Localization) (G : V.Localization ⥤ W.Localization)
    (facF : W.Q ⋙ F = Functor.const J ⋙ V.Q)
    (facG : V.Q ⋙ G = (evaluation J C).obj j ⋙ W.Q)
    {Q : C} {D : J ⥤ C} (π : F.obj (W.Q.obj Q) ⟶ V.Q.obj D)
    (hπ : ∀ B : C, Function.Bijective (fun g : W.Q.obj B ⟶ W.Q.obj Q ↦ F.map g ≫ π)) :
    IsIso (G.map π) := by
  let : CatCommSq (Functor.const J) W.Q V.Q F := ⟨eqToIso facF.symm⟩
  let : CatCommSq ((evaluation J C).obj j) V.Q W.Q G := ⟨eqToIso facG.symm⟩
  let a := sec5t_constEvalAdj (C := C) hj
  let adj := a.localization W.Q W V.Q V F G
  have hη : IsIso (adj.unit.app (W.Q.obj Q)) := by
    have hu := Adjunction.localization_unit_app a W.Q W V.Q V F G Q
    have : IsIso (a.unit.app Q) := (inferInstance : IsIso (𝟙 Q : Q ⟶ Q))
    rw [hu]
    infer_instance
  have hcomp : IsIso (adj.unit.app (W.Q.obj Q) ≫ G.map π) := by
    apply isIso_of_yoneda_map_bijective
    intro T
    let B := (Localization.Construction.objEquiv W).symm T
    have hB : W.Q.obj B = T := Localization.Construction.objEquiv_apply_symm_apply W T
    rw [← hB]
    have key (g : W.Q.obj B ⟶ W.Q.obj Q) :
        adj.homEquiv (W.Q.obj B) (V.Q.obj D) (F.map g ≫ π) =
          g ≫ (adj.unit.app (W.Q.obj Q) ≫ G.map π) := by
      rw [adj.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    simpa only [Function.comp_def, key, Functor.id_obj] using
      (adj.homEquiv (W.Q.obj B) (V.Q.obj D)).bijective.comp (hπ B)
  exact IsIso.of_isIso_comp_left (adj.unit.app (W.Q.obj Q)) (G.map π)

end AffineLimitHelpers

/-- Paper: Complete Definition A.5.8.14, p. 554 ("If `V` itself belongs to the affine basis, its identity is
initial in `𝓑(V)^op`, so the second line recovers its affine value"). If a member `c` of the basis
maps isomorphically to `V`, then for every universal cone `π` (`IsUniversalCone`) its component at
`c`, the evaluation of `π` at `c`, is an isomorphism `𝒬(V) ≅ 𝒬(U_c)` in the localization. -/
theorem basisLimit_affine (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K))
    (_hπ : IsUniversalCone π) (c : Basis f) (_hc : IsIso c.map) :
    IsIso ((evalLoc (op c)).map π) := by
  exact sec5t_isIso_eval_of_universal (qis Sh) (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ)
    (sec5t_basisTerminal f c).op
    (derivedConst (qis Sh) (Basis f)ᵒᵖ) (evalLoc (op c))
    (Localization.Construction.fac _ _) (Localization.Construction.fac _ _) π _hπ

/-- Paper: Complete Definition A.5.8.14, p. 554. The smooth source of an étale map `a : W → V` over `S` is
again an `S`-scheme, with structure map `a ≫ f`; composition with `a` is a map of bases. -/
theorem basisCompose_over {W : Scheme.{0}} (a : W ⟶ X) (c : Basis (a ≫ f)) :
    (c.map ≫ a) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S c.R)) := by
  rw [Category.assoc, c.over]

/-- Paper: Complete Definition A.5.8.14, p. 554 ("An étale map `W → V` gives `𝓑(W) → 𝓑(V)` by
composition"). -/
@[expose] def basisCompose {W : Scheme.{0}} (a : W ⟶ X) [Etale a] : Basis (a ≫ f) ⥤ Basis f where
  obj c := ⟨c.R, c.dim, c.chart, c.map ≫ a, by have := c.etale; infer_instance,
    basisCompose_over f a c⟩
  map u := ⟨u.1, by rw [← Category.assoc, u.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15) ("An étale map `W → V` gives `𝓑(W) → 𝓑(V)`
by composition, and hence the pullback `𝒬(V) → 𝒬(W)`"). For an étale `a : W → V` and universal
cones `π` (for `𝒬(V) = Q`) and `π'` (for `𝒬(W) = Q'`), the restriction of diagrams along
`𝓑(W) → 𝓑(V)` inverts objectwise quasi-isomorphisms, and there is a unique map
`ρ : 𝒬(V) → 𝒬(W)` (in the localization of complexes at quasi-isomorphisms) carrying `π'` to the
restriction of the whole cone `π`: an equality of cones in the localization of the diagram category
of `𝓑(W)^op` (this retains the agreement on overlaps, not only at each affine separately). -/
@[expose] def BasisPullback {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {Ch : Choices} (K : KanModel Ch)
    (Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ) : Prop :=
  let J₁ := (Basis f)ᵒᵖ
  let J₂ := (Basis (a ≫ f))ᵒᵖ
  let L := (qis Sh).Q
  let D₁ := diagramEquivalences (qis Sh) J₁
  let D₂ := diagramEquivalences (qis Sh) J₂
  let R := (Functor.whiskeringLeft J₂ J₁ (CochainComplex (ModuleCat.{0} Sh) ℤ)).obj
    (basisCompose f a).op
  ∀ (π : (derivedConst (qis Sh) J₁).obj (L.obj Q) ⟶ D₁.Q.obj (basisDiagram f K))
    (π' : (derivedConst (qis Sh) J₂).obj (L.obj Q') ⟶ D₂.Q.obj (basisDiagram (a ≫ f) K)),
    IsUniversalCone (D := basisDiagram f K) (Q := Q) π →
    IsUniversalCone (D := basisDiagram (a ≫ f) K) (Q := Q') π' →
    ∃ (hr : D₁.IsInvertedBy (R ⋙ D₂.Q)),
      let R' := Localization.Construction.lift (R ⋙ D₂.Q) hr
      let fac : D₁.Q ⋙ R' = R ⋙ D₂.Q := Localization.Construction.fac _ _
      let c₁ : L ⋙ derivedConst (qis Sh) J₁ = Functor.const J₁ ⋙ D₁.Q :=
        Localization.Construction.fac _ _
      let c₂ : L ⋙ derivedConst (qis Sh) J₂ = Functor.const J₂ ⋙ D₂.Q :=
        Localization.Construction.fac _ _
      ∃! ρ : L.obj Q ⟶ L.obj Q',
        (derivedConst (qis Sh) J₂).map ρ ≫ π' =
          eqToHom (Functor.congr_obj c₂ Q) ≫
          eqToHom (Functor.congr_obj fac ((Functor.const J₁).obj Q)).symm ≫
          R'.map (eqToHom (Functor.congr_obj c₁ Q).symm ≫ π) ≫
          eqToHom (Functor.congr_obj fac (basisDiagram f K))

/-- Paper: Complete Definition A.5.8.14, p. 554 ("and hence the pullback `𝒬(V) → 𝒬(W)`. These maps supply the
whole augmented diagram for an étale hypercover"). For `V` smooth over `S`, an étale `a : W → V`
and a coherent Kan model, the pullback exists and is unique as a map of cones in the localized
diagram category (`BasisPullback`). -/
theorem basisRestrict (_hf : Smooth f) {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {Ch : Choices}
    (K : KanModel Ch) (_H : Coherent K) (Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    BasisPullback f a K Q Q' := by
  intro π π' _ hπ'
  refine ⟨fun _ _ g hg ↦ ?_, ?_⟩
  · exact (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q_inverts _
      (fun j ↦ hg ((basisCompose f a).op.obj j))
  · exact (hπ' Q).existsUnique _

/-- Paper: Complete Definition A.5.8.14, p. 554. Restriction of diagrams along `𝓑(W) → 𝓑(V)` inverts
objectwise quasi-isomorphisms. -/
theorem basisCompose_inverts {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).IsInvertedBy
      ((Functor.whiskeringLeft (Basis (a ≫ f))ᵒᵖ (Basis f)ᵒᵖ
          (CochainComplex (ModuleCat.{0} Sh) ℤ)).obj (basisCompose f a).op ⋙
        (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q) :=
  fun _ _ _ hg ↦ (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q_inverts _
    (fun j ↦ hg ((basisCompose f a).op.obj j))

/-- Paper: Complete Definition A.5.8.14, p. 554 ("An étale map `W → V` gives `𝓑(W) → 𝓑(V)` by
composition, and hence the pullback `𝒬(V) → 𝒬(W)`"). The map `ρ : 𝒬(V) → 𝒬(W)` is the pullback along
the étale map `a : W → V` for the cones `π` and `π'`: it carries `π'` to the restriction of the whole
cone `π` to `𝓑(W)^op` (the equation of `BasisPullback`, for a named map `ρ`). -/
@[expose] def IsBasisPullback {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {Ch : Choices} (K : KanModel Ch)
    {Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K))
    (π' : (derivedConst (qis Sh) (Basis (a ≫ f))ᵒᵖ).obj ((qis Sh).Q.obj Q') ⟶
      (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q.obj (basisDiagram (a ≫ f) K))
    (ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q') : Prop :=
  let R' := Localization.Construction.lift _ (basisCompose_inverts f a)
  let fac : (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q ⋙ R' = _ := Localization.Construction.fac _ _
  let c₁ : (qis Sh).Q ⋙ derivedConst (qis Sh) (Basis f)ᵒᵖ = Functor.const (Basis f)ᵒᵖ ⋙
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q := Localization.Construction.fac _ _
  let c₂ : (qis Sh).Q ⋙ derivedConst (qis Sh) (Basis (a ≫ f))ᵒᵖ =
      Functor.const (Basis (a ≫ f))ᵒᵖ ⋙ (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q :=
    Localization.Construction.fac _ _
  (derivedConst (qis Sh) (Basis (a ≫ f))ᵒᵖ).map ρ ≫ π' =
    eqToHom (Functor.congr_obj c₂ Q) ≫
    eqToHom (Functor.congr_obj fac ((Functor.const (Basis f)ᵒᵖ).obj Q)).symm ≫
    R'.map (eqToHom (Functor.congr_obj c₁ Q).symm ≫ π) ≫
    eqToHom (Functor.congr_obj fac (basisDiagram f K))

/-- Paper: Complete Definition A.5.8.14, p. 554. For universal cones the pullback `𝒬(V) → 𝒬(W)`
(`IsBasisPullback`) exists and is unique (`basisRestrict`). -/
theorem existsUnique_isBasisPullback (hf : Smooth f) {W : Scheme.{0}} (a : W ⟶ X) [Etale a]
    {Ch : Choices} (K : KanModel Ch) (H : Coherent K) {Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K))
    (π' : (derivedConst (qis Sh) (Basis (a ≫ f))ᵒᵖ).obj ((qis Sh).Q.obj Q') ⟶
      (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q.obj (basisDiagram (a ≫ f) K))
    (hπ : IsUniversalCone π) (hπ' : IsUniversalCone π') :
    ∃! ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q', IsBasisPullback f a K π π' ρ :=
  (basisRestrict f hf a K H Q Q' π π' hπ hπ').choose_spec

end AffineBasis

/-! ### Lemma 5.8.15: derived sections from the affine basis -/

section BasisSections

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

section FibreHelpers

/-- A morphism between the sources of two compatible triangles lies over their common base
when the outer projection is monic. -/
private theorem sec5t_comp_over_mono {C : Type*} [Category* C] {A A' B B' Y Z : C}
    (p : Y ⟶ Z) [Mono p] {u₀ : A ⟶ A'} {u : B ⟶ B'} {q : A ⟶ B} {q' : A' ⟶ B'}
    {t : A ⟶ Y} {t' : A' ⟶ Y} {v : B ⟶ Z} {v' : B' ⟶ Z}
    (hq : u₀ ≫ q' = q ≫ u) (hu : u ≫ v' = v)
    (ht : t ≫ p = q ≫ v) (ht' : t' ≫ p = q' ≫ v') :
    u₀ ≫ t' = t := by
  apply (cancel_mono p).1
  rw [Category.assoc, ht', ← Category.assoc, hq, Category.assoc, hu, ht]

end FibreHelpers

/-- Paper: Complete Lemma A.5.8.15, p. 555. An arrow `U → U'` of `𝓑(V)` with ring map `φ : R' → R` induces
the map `U₀ → U'₀` of special fibres over `V₀`. -/
theorem basisFibre_w {c c' : Basis f} (u : c ⟶ c') :
    Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ (EtaleChartOver.fibreObj c').hom =
      (EtaleChartOver.fibreObj c).hom := by
  let q (d : Basis f) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal d.R)))
  let p := pullback.fst f (EtaleSite.base 0)
  have : IsClosedImmersion (EtaleSite.base 0) := by
    rw [EtaleSite.base]
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : Mono (EtaleSite.base 0) := inferInstance
  have : Mono p := inferInstanceAs (Mono (pullback.fst f (EtaleSite.base 0)))
  have hquot : (fibreHom u.1).comp (Ideal.Quotient.mk (hIdeal c'.R)) =
      (Ideal.Quotient.mk (hIdeal c.R)).comp u.1.toRingHom :=
    Ideal.quotientMap_comp_mk _
  have hq : Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ q c' =
      q c ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) := by
    dsimp only [q]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hquot]
  have ht : (EtaleChartOver.fibreObj c).hom ≫ p = q c ≫ c.map :=
    pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm c)
  have ht' : (EtaleChartOver.fibreObj c').hom ≫ p = q c' ≫ c'.map :=
    pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm c')
  exact sec5t_comp_over_mono p hq u.2 ht ht'

/-- Paper: Complete Lemma A.5.8.15, p. 555. The special fibre of an arrow of `𝓑(V)`. -/
@[expose] def basisFibreMap {c c' : Basis f} (u : c ⟶ c') :
    EtaleChartOver.fibreObj c ⟶ EtaleChartOver.fibreObj c' :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (fibreHom u.1))) (basisFibre_w u) trivial

/-- Paper: Complete Lemma A.5.8.15, p. 555. Special fibres of arrows of `𝓑(V)` are functorial. -/
theorem basisFibreMap_id (c : Basis f) : basisFibreMap (𝟙 c) = 𝟙 _ := by
  exact MorphismProperty.Over.Hom.ext (specMap_fibreHom_id c.R)

/-- Paper: Complete Lemma A.5.8.15, p. 555. Special fibres of arrows of `𝓑(V)` are functorial. -/
theorem basisFibreMap_comp {c c' c'' : Basis f} (u : c ⟶ c') (v : c' ⟶ c'') :
    basisFibreMap (u ≫ v) = basisFibreMap u ≫ basisFibreMap v := by
  exact MorphismProperty.Over.Hom.ext (specMap_fibreHom_comp v.1 u.1)

variable (f)

/-- Paper: Complete Lemma A.5.8.15, p. 555. The functor `𝓑(V) → (V₀)_ét`, `U ↦ U₀ = U ×_V V₀`. -/
@[expose] def basisFibre : Basis f ⥤ (EtaleSite.thickening f 0).Etale where
  obj c := EtaleChartOver.fibreObj c
  map u := basisFibreMap u
  map_id c := basisFibreMap_id c
  map_comp u v := basisFibreMap_comp u v

/-- Paper: Complete Lemma A.5.8.15, p. 555. The augmentation of the basis: restriction from `V₀` to the special
fibres `U₀` of the members of `𝓑(V)`. -/
@[expose] def basisAug :
    (Functor.const (Basis f)ᵒᵖ).obj (op (topEtale (EtaleSite.thickening f 0))) ⟶
      (basisFibre f).op where
  app c := (toTop ((basisFibre f).obj c.unop)).op
  naturality c c' u := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.op_obj, Functor.op_map,
      Category.id_comp]
    exact congrArg Quiver.Hom.op (toTop_comp _).symm

section BasisSectionProof

open Stacks.EtaleCohomology

-- Recover the structure map of an affine open from the algebra structure on
-- its sections, allowing for the restriction to an open in the target.
private theorem bs_chartOver {U V : Scheme.{0}} [IsAffine U] (k : U ⟶ V)
    (j : V ⟶ Spec (CommRingCat.of S)) :
    U.isoSpec.inv ≫ k ≫ j =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ j.appTop ≫ k.appTop) := by
  have e : Spec.map k.appTop = U.isoSpec.inv ≫ k ≫ V.toSpecΓ := by
    rw [Scheme.toSpecΓ_naturality k, ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc]
  rw [Spec.map_comp, Spec.map_comp, e]
  simp only [Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

-- Smooth étale neighbourhoods have a covering by members of the chosen basis.
private theorem bs_localChart {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S))
    (hg : Smooth g) (y : Y) :
    ∃ (R : CommAlgCat.{0} S) (d : ℕ) (_ : Chart S R d)
      (m : Spec (CommRingCat.of R) ⟶ Y), IsOpenImmersion m ∧
        m ≫ g = Spec.map (CommRingCat.ofHom (algebraMap S R)) ∧ y ∈ Set.range m := by
  let V : (Spec (CommRingCat.of S)).Opens := ⊤
  have hV : IsAffineOpen V := isAffineOpen_top _
  have hy : y ∈ g ⁻¹ᵁ V := by simp only [V, Scheme.Hom.preimage_top, TopologicalSpace.Opens.mem_top]
  obtain ⟨U, hU, hyU, hUV, hstd⟩ :=
    (InfinitesimalLifting.smoothAt_iff_exists_affine_isStandardSmooth g y V hV hy).mp
      ((InfinitesimalLifting.smooth_iff_forall_smoothAt g).mp hg y)
  let : IsAffine U.toScheme := hU
  let k := g.resLE V U hUV
  let B := Γ(U.toScheme, ⊤)
  let a : CommRingCat.of S ⟶ Γ(V.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ V.ι.appTop
  have hv : IsIso V.ι := by
    dsimp only [V]
    rw [← Scheme.topIso_hom]
    infer_instance
  have hvt : IsIso V.ι.appTop := by
    rw [← Scheme.Γ_map_op]
    have : IsIso V.ι.op := inferInstance
    exact Functor.map_isIso Scheme.Γ V.ι.op
  have ha : IsIso a := by dsimp only [a]; infer_instance
  let e : S ≃+* Γ(V.toScheme, ⊤) := (asIso a).commRingCatIsoToRingEquiv
  let b : S →+* B := k.appTop.hom.comp e.toRingHom
  have hstd' : k.appTop.hom.IsStandardSmooth := hstd
  have hb : b.IsStandardSmooth := RingHom.isStandardSmooth_respectsIso.right _ _ hstd'
  obtain ⟨d, p, hp, hpe⟩ := hb.exists_etale_mvPolynomial
  let : Algebra S B := b.toAlgebra
  let R := CommAlgCat.of S B
  let q : MvPolynomial (Fin d) S →ₐ[S] B :=
    { p with commutes' := fun t ↦ congrArg (fun v : S →+* B ↦ v t) hp }
  have hsm : Algebra.Smooth S B := RingHom.smooth_algebraMap.mp hb.smooth
  let c : Chart S R d := ⟨inferInstance, inferInstance, hsm, q, hpe⟩
  let m : Spec (CommRingCat.of R) ⟶ Y := U.toScheme.isoSpec.inv ≫ U.ι
  refine ⟨R, d, c, m, inferInstance, ?_, ?_⟩
  · have hh : CommRingCat.ofHom b = a ≫ k.appTop := rfl
    rw [show (algebraMap S R) = b from rfl, hh]
    dsimp only [a, m]
    have hk : k ≫ V.ι = U.ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
    rw [Category.assoc _ U.ι g, ← hk, Category.assoc _ V.ι.appTop k.appTop, bs_chartOver]
  · let z : U.toScheme := ⟨y, hyU⟩
    refine ⟨U.toScheme.isoSpec.hom z, ?_⟩
    have eq : U.toScheme.isoSpec.hom ≫ m = U.ι := by
      dsimp only [m]
      rw [Iso.hom_inv_id_assoc]
    exact congrArg (fun k : U.toScheme ⟶ Y ↦ k z) eq

section

private def bs_forget (f : X ⟶ Spec (CommRingCat.of S)) : Basis f ⥤ X.Etale where
  obj c := @Scheme.Etale.mk _ _ c.map c.etale
  map u := MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom u.1.toRingHom)) u.2 trivial
  map_id c := MorphismProperty.Over.Hom.ext (Spec.map_id (CommRingCat.of c.R))
  map_comp u v := MorphismProperty.Over.Hom.ext (specMap_algHom_comp v.1 u.1)

/-- Paper: Complete Definition A.5.8.14, p. 554. Forgetting the presentation and coordinates
is fully faithful since a map over the scheme induces an algebra map over the base. -/
private def bs_forget_fullyFaithful (f : X ⟶ Spec (CommRingCat.of S)) :
    (bs_forget f).FullyFaithful := by
  let instFaithfulBasisForget : (bs_forget f).Faithful := {
    map_injective eq := by
      apply Subtype.ext
      have ringEq := Spec.map_injective (congrArg (fun u ↦ u.left) eq)
      exact AlgHom.ext fun x ↦ congrArg (fun u : _ ⟶ _ ↦ CommRingCat.Hom.hom u x) ringEq }
  let instFullBasisForget : (bs_forget f).Full := {
    map_surjective {c d} u := by
      let k := Spec.preimage u.left
      have hk : Spec.map k = u.left := Spec.map_preimage _
      have hw : u.left ≫ d.map = c.map := MorphismProperty.Over.w u
      have hbase : CommRingCat.ofHom (algebraMap S d.R) ≫ k =
          CommRingCat.ofHom (algebraMap S c.R) := by
        apply Spec.map_injective
        rw [Spec.map_comp, hk, ← d.over, ← c.over]
        exact (Category.assoc u.left d.map f).symm.trans (congrArg (· ≫ f) hw)
      let φ : d.R →ₐ[S] c.R :=
        { k.hom with
          commutes' := fun s ↦ congrArg (fun a : _ ⟶ _ ↦ CommRingCat.Hom.hom a s) hbase }
      exact ⟨⟨φ, (congrArg (· ≫ d.map) hk).trans hw⟩, MorphismProperty.Over.Hom.ext hk⟩ }
  exact Functor.FullyFaithful.ofFullyFaithful _

private theorem bs_dense (hf : Smooth f) : (bs_forget f).IsCoverDense X.smallEtaleTopology := by
  constructor
  intro U
  have : Etale U.hom := U.prop
  have hg : Smooth (U.hom ≫ f) := inferInstance
  have hloc (y : U.left) : ∃ (c : Basis f) (a : (bs_forget f).obj c ⟶ U),
      y ∈ Set.range a.left := by
    obtain ⟨R, d, c, m, hm, ho, hy⟩ := bs_localChart _ hg y
    let : IsOpenImmersion m := hm
    let t : Basis f := ⟨R, d, c, m ≫ U.hom, inferInstance, (Category.assoc _ _ _).trans ho⟩
    exact ⟨t, MorphismProperty.Over.homMk m rfl trivial, hy⟩
  choose c a ha using hloc
  have hcover : Sieve.ofArrows (fun y ↦ (bs_forget f).obj (c y)) a ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro y
    exact Set.mem_iUnion.mpr ⟨y, ha y⟩
  refine X.smallEtaleTopology.superset_covering ?_ hcover
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro y
  exact ⟨⟨c y, 𝟙 _, a y, Category.id_comp _⟩⟩

end

-- Close the affine subsite under pullbacks and terminal objects. This keeps the
-- pointwise Kan extensions used to construct inverse image essentially small.
private theorem bs_smallDense (X : Scheme.{0}) :
    ∃ P : ObjectProperty X.Etale, EssentiallySmall.{0} P.FullSubcategory ∧
      HasFiniteLimits P.FullSubcategory ∧ PreservesFiniteLimits P.ι ∧
      P.ι.IsCoverDense X.smallEtaleTopology := by
  let J : Bool → Cat.{0,0} := fun b ↦
    if b then Cat.of WalkingCospan else Cat.of (Discrete PEmpty.{1})
  let G := Scheme.AffineEtale.Spec X
  let P := G.essImage.limitsClosure (fun b ↦ (J b : Type))
  have : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    G.essImage.instIsClosedUnderLimitsOfShapeLimitsClosure (fun b ↦ (J b : Type)) true
  have : P.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    G.essImage.instIsClosedUnderLimitsOfShapeLimitsClosure (fun b ↦ (J b : Type)) false
  refine ⟨P, inferInstance, hasFiniteLimits_of_hasTerminal_and_pullbacks,
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks P.ι, ⟨fun U ↦ ?_⟩⟩
  refine X.smallEtaleTopology.superset_covering ?_
    (G.is_cover_of_isCoverDense X.smallEtaleTopology U)
  rintro W a ⟨⟨V, b, c, h⟩⟩
  exact ⟨⟨⟨G.obj V, .of_mem _ (G.obj_mem_essImage V)⟩, b, c, h⟩⟩

private theorem bs_lan (A : Type) [CommRing A] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] (G : C ⥤ D) [RepresentablyFlat G]
    [∀ Z, HasColimitsOfShape (CostructuredArrow G.op Z) (ModuleCat.{0} A)] :
    PreservesFiniteLimits (G.op.lan : (Cᵒᵖ ⥤ ModuleCat.{0} A) ⥤ _) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Z
  let e := equivSmallModel.{0} (CostructuredArrow G.op Z)
  have : IsFiltered (CostructuredArrow G.op Z) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence G Z.unop)
  have := IsFiltered.of_equivalence e
  have : HasExactColimitsOfShape (CostructuredArrow G.op Z) (ModuleCat.{0} A) :=
    HasExactColimitsOfShape.of_domain_equivalence _ e.symm
  exact preservesLimitsOfShape_of_natIso
    (lanEvaluationIsoColimit (ModuleCat.{0} A) G.op Z).symm

-- Restriction to the dense subsite is fully faithful. Restrict the adjunction
-- there to obtain an exact left adjoint to direct image on the full site.
private theorem bs_push (A : Type) [CommRing A] {X Y : Scheme.{0}} (a : Y ⟶ X)
    (I : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{0} A)) ℤ) [I.IsKInjective] :
    ∃ H : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} A)) ℤ,
      H.IsKInjective ∧ secFunctor A H = (smallEtaleBaseChange a).op ⋙ secFunctor A I := by
  obtain ⟨P, hsmall, hlim, hpres, hdense⟩ := bs_smallDense X
  let Mod := ModuleCat.{0} A
  let J := P.ι.inducedTopology X.smallEtaleTopology
  let G := P.ι ⋙ smallEtaleBaseChange a
  have : G.IsContinuous J Y.smallEtaleTopology :=
    Functor.isContinuous_comp P.ι (smallEtaleBaseChange a) J X.smallEtaleTopology
      Y.smallEtaleTopology
  have : RepresentablyFlat G := flat_of_preservesFiniteLimits G
  have : HasSheafify J Mod := hasSheafifyEssentiallySmallSite.{0} J Mod
  have : ∀ Z, HasColimitsOfShape (CostructuredArrow G.op Z) Mod :=
    fun Z ↦ hasColimitsOfShape_of_equivalence (equivSmallModel.{0} _).symm
  have := bs_lan A G
  let L := G.sheafPullback Mod J Y.smallEtaleTopology
  let R := (smallEtaleBaseChange a).sheafPushforwardContinuous Mod
    X.smallEtaleTopology Y.smallEtaleTopology
  let E := P.ι.sheafPushforwardContinuous Mod J X.smallEtaleTopology
  have hE : PreservesFiniteLimits E := by
    have : PreservesFiniteLimits (E ⋙ sheafToPresheaf J Mod) :=
      preservesFiniteLimits_of_natIso
        (P.ι.sheafPushforwardContinuousCompSheafToPresheafIso Mod J X.smallEtaleTopology).symm
    exact preservesFiniteLimits_of_reflects_of_preserves E (sheafToPresheaf J Mod)
  have hL : PreservesFiniteLimits L :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits G Mod J Y.smallEtaleTopology
  let adj : E ⋙ L ⊣ R :=
    (G.sheafAdjunctionContinuous Mod J Y.smallEtaleTopology).restrictFullyFaithful
      (.ofFullyFaithful E) (.ofFullyFaithful (𝟭 _)) (Functor.rightUnitor _).symm
      ((Functor.leftUnitor _) ≪≫
        (P.ι.sheafPushforwardContinuousComp (smallEtaleBaseChange a) Mod J
          X.smallEtaleTopology Y.smallEtaleTopology).symm)
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have : (E ⋙ L).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨_, CochainComplex.isKInjective_mapHomologicalComplex_of_exact R (E ⋙ L) adj I, rfl⟩

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [EssentiallySmall.{0} C] (G : C ⥤ D) (K : GrothendieckTopology D)
  [G.Full] [G.Faithful] [G.IsCoverDense K] (A : Type) [CommRing A]
local notation "Mod" => (ModuleCat A : Type 1)
local notation "Res" => (sheafToPresheaf K Mod ⋙ Functor.obj (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ Mod) G.op)

-- Restriction to presheaves on the basis has an exact left adjoint, given by
-- sheafification on the induced site followed by the inverse comparison equivalence.
private theorem bs_restrict_kinjective
    [HasSheafify K Mod] (I : CochainComplex (Sheaf K Mod) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective (((Res).mapHomologicalComplex (.up ℤ)).obj I) := by
  let R := Res
  let J := G.inducedTopology K
  have : HasSheafify J Mod := hasSheafifyEssentiallySmallSite.{0} J Mod
  have : ∀ X, HasLimitsOfShape (StructuredArrow X G.op) Mod :=
    fun _ ↦ hasLimitsOfShape_of_essentiallySmall _ _
  let E := G.sheafPushforwardContinuous Mod J K
  have : E.IsEquivalence := inferInstance
  let L := presheafToSheaf J Mod ⋙ E.asEquivalence.inverse
  let adj : L ⊣ R :=
    ((sheafificationAdjunction J Mod).comp E.asEquivalence.symm.toAdjunction).ofNatIsoRight
      (G.sheafPushforwardContinuousCompSheafToPresheafIso Mod J K)
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : R.IsRightAdjoint := adj.isRightAdjoint
  have : E.Additive := ⟨fun {_ _} _ _ ↦ rfl⟩
  have : E.asEquivalence.functor.Additive := inferInstanceAs E.Additive
  have : E.asEquivalence.inverse.Additive := inferInstance
  have : L.Additive := inferInstanceAs ((presheafToSheaf J Mod ⋙ E.asEquivalence.inverse).Additive)
  have : R.Additive := ⟨fun {_ _} _ _ ↦ rfl⟩
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact R L adj I

private def bs_denseCone {T : D} (hT : IsTerminal T) (F : Sheaf K Mod) :
    Cone (G.op ⋙ F.obj) where
  pt := F.obj.obj (op T)
  π := { app := fun c ↦ F.obj.map (hT.from (G.obj c.unop)).op
         naturality := fun c d u ↦ by
           simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
             Category.id_comp, Functor.comp_map, Functor.op_map, ← Functor.map_comp, ← op_comp]
           exact congrArg (fun v : G.obj d.unop ⟶ T ↦ F.obj.map v.op)
             (hT.hom_ext _ _) }

-- A cone is a map from a constant presheaf. Density extends this map uniquely
-- to the entire site, where it is determined by its value at the terminal object.
private theorem bs_denseCone_limit {T : D} (hT : IsTerminal T) (F : Sheaf K Mod) :
    Nonempty (IsLimit (bs_denseCone G K A hT F)) := by
  let c := bs_denseCone G K A hT F
  refine ⟨IsLimit.ofExistsUnique (t := c) fun s ↦ ?_⟩
  let a := constantPresheafAdj Mod hT
  let e : (s.pt ⟶ F.obj.obj (op T)) ≃ ((Functor.const Cᵒᵖ).obj s.pt ⟶ G.op ⋙ F.obj) :=
    ((a.homEquiv s.pt F.obj).symm).trans
      (Functor.IsCoverDense.restrictHomEquivHom (G := G) (ℱ' := F)).symm
  have he (g : s.pt ⟶ F.obj.obj (op T)) : e g = (Functor.const Cᵒᵖ).map g ≫ c.π := by
    change (Functor.IsCoverDense.restrictHomEquivHom (G := G) (ℱ' := F)).symm
      ((a.homEquiv s.pt F.obj).symm g) = _
    rw [Adjunction.homEquiv_counit, Functor.IsCoverDense.restrictHomEquivHom_naturality_left_symm]
    apply NatTrans.ext
    funext j
    simp only [Functor.IsCoverDense.restrictHomEquivHom, Equiv.coe_fn_symm_mk,
      NatTrans.comp_app, Functor.const_map_app, Functor.whiskerLeft_app]
    rfl
  obtain ⟨g, hg⟩ := e.surjective s.π
  refine ⟨g, fun j ↦ congrArg (fun v ↦ v.app j) ((he g).symm.trans hg), ?_⟩
  intro l hl
  apply e.injective
  let l' : s.pt ⟶ F.obj.obj (op T) := l
  exact (he l').trans ((NatTrans.ext (funext hl)).trans hg.symm)
end

section
local notation "i" => pullback.fst f (EtaleSite.base 0)

private theorem bs_fibreSquare {C : Type*} [Category* C] {U V P Q R T : C}
    {u : U ⟶ V} {p : P ⟶ R} {q : Q ⟶ T} {a : U ⟶ P} {b : V ⟶ Q}
    {x : U ⟶ R} {y : V ⟶ T} {v : P ⟶ Q} {w : R ⟶ T}
    (ha : a ≫ p = x) (hb : b ≫ q = y) (hv : v ≫ q = p ≫ w) (hu : u ≫ y = x ≫ w) :
    (u ≫ b) ≫ q = (a ≫ v) ≫ q := by
  rw [Category.assoc, hb, hu, Category.assoc, hv, ← Category.assoc, ha]

-- The quotient description of the special fibre agrees naturally with pullback.
private def bs_fibreIso : basisFibre f ≅ bs_forget f ⋙ smallEtaleBaseChange i := by
  refine NatIso.ofComponents (fun c ↦ MorphismProperty.Over.isoMk
    c.isPullback_fibreTo.isoPullback c.isPullback_fibreTo.isoPullback_hom_snd) ?_
  intro c d u
  apply MorphismProperty.Over.Hom.ext
  have hp : IsClosedImmersion (EtaleSite.base 0) := by
    rw [EtaleSite.base]
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : Mono i := inferInstanceAs (Mono (pullback.fst f (EtaleSite.base 0)))
  have : Mono (pullback.fst d.map i) := inferInstance
  apply (cancel_mono (pullback.fst d.map i)).1
  change ((basisFibreMap u).left ≫ d.isPullback_fibreTo.isoPullback.hom) ≫
      pullback.fst d.map i =
    (c.isPullback_fibreTo.isoPullback.hom ≫
      ((smallEtaleBaseChange i).map ((bs_forget f).map u)).left) ≫ pullback.fst d.map i
  let q (a : Basis f) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal a.R)))
  have hc : c.isPullback_fibreTo.isoPullback.hom ≫ pullback.fst c.map i = q c :=
    c.isPullback_fibreTo.isoPullback_hom_fst
  have hd : d.isPullback_fibreTo.isoPullback.hom ≫ pullback.fst d.map i = q d :=
    d.isPullback_fibreTo.isoPullback_hom_fst
  let v := ((smallEtaleBaseChange i).map ((bs_forget f).map u)).left
  have hu : v ≫ pullback.fst d.map i = pullback.fst c.map i ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) :=
    pullback.lift_fst _ _ _
  have hquot : (fibreHom u.1).comp (Ideal.Quotient.mk (hIdeal d.R)) =
      (Ideal.Quotient.mk (hIdeal c.R)).comp u.1.toRingHom := Ideal.quotientMap_comp_mk _
  have hq : (basisFibreMap u).left ≫ q d = q c ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ q d = _
    dsimp only [q]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hquot]
  exact bs_fibreSquare hc hd hu hq

private def bs_topTerminal (Z : Scheme.{0}) : IsTerminal (topEtale Z) :=
  IsTerminal.ofUniqueHom toTop (fun _ a ↦ MorphismProperty.Over.Hom.ext
    ((Category.comp_id a.left).symm.trans (MorphismProperty.Over.w a)))

private def bs_topIso : (smallEtaleBaseChange i).obj (topEtale X) ≅
    topEtale (EtaleSite.thickening f 0) := by
  let h' := IsTerminal.isTerminalObj (smallEtaleBaseChange i) _ (bs_topTerminal X)
  exact h'.uniqueUpToIso (bs_topTerminal _)

end

section
variable {B : Type*} [Category* B] {A : Type} [CommRing A]

local notation "Mod" => (ModuleCat A : Type 1)
local notation "Cx" => CochainComplex Mod ℤ
local notation "Dg" => Bᵒᵖ ⥤ Cx
local notation "Cd" => CochainComplex (Bᵒᵖ ⥤ Mod) ℤ
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

-- The comparison from the ordinary limit to the resolved limit is obtained
-- by applying the right adjoint to the resolution map.
private theorem bs_resolvedCounit {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} {R : D ⥤ D} (a : F ⊣ G) (i : 𝟭 D ⟶ R) (Y : D) :
    (a.unit.app (G.obj Y) ≫ G.map (i.app (F.obj (G.obj Y)))) ≫
      G.map (R.map (a.counit.app Y)) = G.map (i.app Y) := by
  have hn := i.naturality (a.counit.app Y)
  simp only [Functor.id_map, Functor.comp_obj] at hn
  rw [Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp,
    ← Category.assoc, a.right_triangle_components]
  exact Category.id_comp _

private theorem bs_resolveQuasiIso {R : Cd ⥤ Cd} (i : 𝟭 Cd ⟶ R)
    (hi : ∀ F, QuasiIso (i.app F)) {F G : Cd} (g : F ⟶ G) (hg : QuasiIso g) :
    QuasiIso (R.map g) := by
  have := hi F
  apply (quasiIso_iff_comp_left (i.app F) _).mp
  rw [← i.naturality, Functor.id_map]
  have := hi G
  infer_instance

-- Here we need both universal properties of the *same* counit cone. The
-- existence statement abs346_resolvedLimit alone does not specify its legs.
private theorem bs_resolvedLimit [EssentiallySmall.{0} B] (I : Cd) (hI : I.IsKInjective) :
    ∃ (Q : Cx) (c : (Functor.const Bᵒᵖ).obj Q ⟶ I.asFunctor),
      IsHomotopyLimitCone (qis A) c ∧ Nonempty (IsLimit (Cone.mk Q c)) := by
  let := abs346_grothendieckDiagrams (B := B) (A := A)
  let : HasLimitsOfShape Bᵒᵖ Mod := hasLimitsOfShape_of_essentiallySmall Bᵒᵖ Mod
  let L : (Bᵒᵖ ⥤ Mod) ⥤ Mod := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let R := Stacks.Injectives.kInjectiveResolutionFunctor (Bᵒᵖ ⥤ Mod)
  let i := Stacks.Injectives.kInjectiveResolutionInclusion (Bᵒᵖ ⥤ Mod)
  let U := abs346_complexOfDiagrams (B := B) (A := A)
  let W := diagramEquivalences (qis A) Bᵒᵖ
  let T := U ⋙ R ⋙ L.mapHomologicalComplex (.up ℤ)
  let P := U ⋙ R ⋙ asD
  let r : 𝟭 Dg ⟶ P := Functor.whiskerRight (Functor.whiskerLeft U i) asD
  let Cst := (Functor.const Bᵒᵖ : Mod ⥤ Bᵒᵖ ⥤ Mod).mapHomologicalComplex (.up ℤ)
  let Lc := L.mapHomologicalComplex (.up ℤ)
  let a : Cst ⊣ Lc := Adjunction.mapHomologicalComplexAdjunction constLimAdj (.up ℤ)
  let l : T ⋙ Functor.const Bᵒᵖ ⟶ P :=
    Functor.whiskerRight (Functor.whiskerLeft (U ⋙ R) a.counit) asD
  let u : 𝟭 Cx ⟶ Functor.const Bᵒᵖ ⋙ T :=
    a.unit ≫ Functor.whiskerRight (Functor.whiskerLeft Cst i) Lc
  have hR {F G : Dg} (g : F ⟶ G) (hg : W g) : QuasiIso (R.map (U.map g)) :=
    bs_resolveQuasiIso i (fun _ ↦ inferInstance) (U.map g)
      ((HomologicalComplex.quasiIso_iff_evaluation _).2 hg)
  have hP : W ≤ W.inverseImage P := fun _ _ g hg ↦
    (HomologicalComplex.quasiIso_iff_evaluation _).1 (hR g hg)
  have hT : W ≤ (qis A).inverseImage T := by
    intro F G g hg
    exact Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L (R.map (U.map g)) inferInstance inferInstance (hR g hg)
  have hu : ∀ C, (Functor.const Bᵒᵖ).map (u.app C) ≫ l.app ((Functor.const Bᵒᵖ).obj C) =
      r.app ((Functor.const Bᵒᵖ).obj C) := by
    intro C
    have he := (a.eq_unit_comp_map_iff (i.app (Cst.obj C))
      (a.unit.app C ≫ Lc.map (i.app (Cst.obj C)))).mp rfl
    have he' := congrArg (fun k ↦ (asD).map k) he
    rw [Functor.map_comp] at he'
    exact he'
  let Q := (L.mapHomologicalComplex (.up ℤ)).obj I
  let c : (Functor.const Bᵒᵖ).obj Q ⟶ I.asFunctor := (asD).map (a.counit.app I)
  have hr (F : Dg) : W (r.app F) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).1 (inferInstance : QuasiIso (i.app (U.obj F)))
  have hc : (qis A) (u.app Q ≫ T.map c) := by
    have he : u.app Q ≫ T.map c = Lc.map (i.app I) := bs_resolvedCounit a i I
    rw [he]
    exact Stacks.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
      L (i.app I) hI inferInstance inferInstance
  refine ⟨Q, c, Masullo.ADII.Higher.IAlgebra.Precision.criterion (qis A)
    T P u l r c hT hP hu (hr I.asFunctor) hc, ⟨?_⟩⟩
  apply HomologicalComplex.isLimitOfEval
  intro n
  exact limit.isLimit (I.X n)

end

section
variable {C : Type*} [Category* C] {J : Type*} [Category* J]
-- Transport the universal property along compatible isomorphisms of the
-- diagram and the cone point in the original category.
private theorem bs_transport (W : MorphismProperty C) {P Q : C} {D E : J ⥤ C}
    (c : (Functor.const J).obj P ⟶ D) (d : (Functor.const J).obj Q ⟶ E)
    (e : P ≅ Q) (α : D ≅ E)
    (he : c ≫ α.hom = (Functor.const J).map e.hom ≫ d)
    (hd : IsHomotopyLimitCone W d) : IsHomotopyLimitCone W c := by
  have hh := (Masullo.ADII.Higher.IAlgebra.IsHomotopyLimitCone.precompose_iff d e.hom
      (inferInstance : IsIso (W.Q.map e.hom))).mpr hd
  rw [← he] at hh
  intro B
  let V := diagramEquivalences W J
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ V.Q := Localization.Construction.fac _ _
  let k := V.Q.mapIso α
  have h := hh B
  change Function.Bijective (fun g : W.Q.obj B ⟶ W.Q.obj P ↦
    (derivedConst W J).map g ≫ eqToHom (Functor.congr_obj fac P) ≫ V.Q.map (c ≫ α.hom)) at h
  let r (g : W.Q.obj B ⟶ W.Q.obj P) :=
    (derivedConst W J).map g ≫ eqToHom (Functor.congr_obj fac P) ≫ V.Q.map c
  have hr : Function.Bijective (k.homToEquiv ∘ r) := by
    change Function.Bijective (fun g ↦ r g ≫ V.Q.map α.hom)
    simpa only [r, Functor.map_comp, Category.assoc] using h
  exact (Function.Bijective.of_comp_iff' k.homToEquiv.bijective r).mp hr
end

section

private def bs_sectionCone {C : Type*} [Category* C] (F : X.Etaleᵒᵖ ⥤ C) :
    (Functor.const (Basis f)ᵒᵖ).obj (F.obj (op (topEtale X))) ⟶ (bs_forget f).op ⋙ F where
  app j := F.map (toTop ((bs_forget f).obj j.unop)).op
  naturality j k u := by
    simp only [Functor.const_obj_map, Functor.comp_map,
      Functor.op_map, ← Functor.map_comp, ← op_comp, toTop_comp]
    exact Category.id_comp _

private theorem bs_siteSections (hf : Smooth f) (A : Type) [CommRing A]
    (H : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} A)) ℤ) [H.IsKInjective] :
    IsHomotopyLimitCone (qis A) (bs_sectionCone f (secFunctor A H)) := by
  let G := bs_forget f
  let := abs346_basisEssentiallySmall f
  let := (bs_forget_fullyFaithful f).full
  let := (bs_forget_fullyFaithful f).faithful
  let := bs_dense f hf
  let Mod := ModuleCat.{0} A
  let R := sheafToPresheaf X.smallEtaleTopology Mod ⋙
    (Functor.whiskeringLeft (Basis f)ᵒᵖ X.Etaleᵒᵖ Mod).obj G.op
  let F := (R.mapHomologicalComplex (.up ℤ)).obj H
  have hF : CochainComplex.IsKInjective F := bs_restrict_kinjective G X.smallEtaleTopology A H
  let P := (secFunctor A H).obj (op (topEtale X))
  let d := bs_sectionCone f (secFunctor A H)
  have hd : IsLimit (Cone.mk P d) := by
    apply HomologicalComplex.isLimitOfEval
    intro n
    exact (bs_denseCone_limit G X.smallEtaleTopology A (bs_topTerminal X) (H.X n)).some
  obtain ⟨Q, c, hc, ⟨hl⟩⟩ := bs_resolvedLimit F hF
  let e := hd.conePointUniqueUpToIso hl
  exact hc.of_weakEquivalence e.hom (inferInstance : QuasiIso e.hom)
    (fun j ↦ hd.conePointUniqueUpToIso_hom_comp hl j)

-- Keep the base change functor explicit so the comparison involves only
-- functoriality and uniqueness of the map to the terminal étale object.
private theorem bs_compare {C : Type*} [Category* C] (W : MorphismProperty C)
    (B : X.Etale ⥤ (EtaleSite.thickening f 0).Etale)
    (α : basisFibre f ≅ bs_forget f ⋙ B)
    (β : B.obj (topEtale X) ≅ topEtale (EtaleSite.thickening f 0))
    (K : (EtaleSite.thickening f 0).Etaleᵒᵖ ⥤ C)
    (hK : IsHomotopyLimitCone W (bs_sectionCone f (B.op ⋙ K))) :
    IsHomotopyLimitCone W
      ((Functor.constComp _ _ K).inv ≫ Functor.whiskerRight (basisAug f) K) := by
  let a := Functor.isoWhiskerRight (NatIso.op α).symm K
  let b := K.mapIso β.op
  refine bs_transport W _ _ b a ?_ hK
  apply NatTrans.ext
  funext j
  let w := toTop ((basisFibre f).obj j.unop)
  let v := (α.app j.unop).inv
  let u := B.map (toTop ((bs_forget f).obj j.unop))
  have hw : v ≫ w = u ≫ β.hom := (bs_topTerminal _).hom_ext _ _
  simp only [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
  change K.map w.op ≫ K.map v.op = K.map β.hom.op ≫ K.map u.op
  rw [← K.map_comp, ← K.map_comp, ← op_comp, ← op_comp, hw]

end
end BasisSectionProof

-- Only the K-injective complex is needed for the comparison, including after restriction.
private theorem bs_kinjective (_hf : Smooth f) (A : Type) [CommRing A]
    (I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} A)) ℤ)
    (_hI : I.IsKInjective) :
    IsHomotopyLimitCone (qis A)
      ((Functor.constComp _ _ (secFunctor A I)).inv ≫ Functor.whiskerRight (basisAug f)
        (secFunctor A I)) := by
  let i : EtaleSite.thickening f 0 ⟶ X := pullback.fst f (EtaleSite.base 0)
  obtain ⟨H, hH, he⟩ := @bs_push A _ X (EtaleSite.thickening f 0) i I _hI
  refine bs_compare f (qis A) (Stacks.EtaleCohomology.smallEtaleBaseChange i)
    (bs_fibreIso f) (bs_topIso f) (secFunctor A I) ?_
  exact (congrArg (fun F ↦ IsHomotopyLimitCone (qis A) (bs_sectionCone f F)) he).mp
    (bs_siteSections f _hf A H)

/-- Paper: Complete Lemma A.5.8.15, p. 555, `lem:i46-basis-sections`, display (ADI 5.8.16), TeX 5149–5193. For a
smooth `S`-scheme `V` and a bounded below complex `M` of sheaves of `A`-modules on `(V₀)_ét` (for
`A = ℤ`: abelian sheaves) with a K-injective resolution `M → I`, the restriction maps
`RΓ(V₀, M) → RΓ(U₀, M|_{U₀})`, `U ∈ 𝓑(V)`, form a homotopy limit cone:
`RΓ(V₀, M) ≃ R lim_{U ∈ 𝓑(V)^op} RΓ(U₀, M|_{U₀})`, the equivalence being the restriction map
itself. -/
theorem basis_sections (_hf : Smooth f) (A : Type) [CommRing A]
    (M I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} A)) ℤ)
    (_hM : ∃ n, M.IsStrictlyGE n) (ι : M ⟶ I) (_hι : QuasiIso ι) (_hI : I.IsKInjective) :
    IsHomotopyLimitCone (qis A)
      ((Functor.constComp _ _ (secFunctor A I)).inv ≫ Functor.whiskerRight (basisAug f)
        (secFunctor A I)) := by
  exact bs_kinjective f _hf A I _hI

section rf2B_SpecialFibre

/-- Cancellation of a cartesian square. -/
private theorem rf2B_isPullback_top {C : Type*} [Category* C] {W₀ V₀ B₀ W V B : C} {u : W₀ ⟶ V₀}
    {p' : W₀ ⟶ W} {s' : W₀ ⟶ B₀} {p : V₀ ⟶ V} {s : V₀ ⟶ B₀} {a : W ⟶ V} {k : V ⟶ B} {b : B₀ ⟶ B}
    (h₁ : IsPullback p' s' (a ≫ k) b) (h₂ : IsPullback p s k b) (e₁ : u ≫ p = p' ≫ a)
    (e₂ : u ≫ s = s') : IsPullback u p' p a := by
  subst e₂
  exact IsPullback.of_right h₁.flip e₁ h₂.flip

/-- Two maps to the source of a monomorphism agree if their composites with it agree. -/
private theorem rf2B_fac {C : Type*} [Category* C] {U₀ U W₀ V₀ W V : C} (p : V₀ ⟶ V) [Mono p]
    {x : U₀ ⟶ W₀} {u : W₀ ⟶ V₀} {y : U₀ ⟶ V₀} {p' : W₀ ⟶ W} {a : W ⟶ V} {q : U₀ ⟶ U} {m : U ⟶ W}
    (h₁ : u ≫ p = p' ≫ a) (h₂ : x ≫ p' = q ≫ m) (h₃ : y ≫ p = q ≫ m ≫ a) : x ≫ u = y := by
  rw [← cancel_mono p, Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, h₃]

end rf2B_SpecialFibre

/-- Paper: Complete Definition A.5.8.14, p. 554, and Lemma A.5.8.15, p. 555 ("compatibly with étale base
change in `V`"). The square `W₀ → V₀` over `W → V` is cartesian. -/
theorem isPullback_specialMap {W : Scheme.{0}} (a : W ⟶ X) :
    IsPullback (specialMap (g := f) a rfl) (pullback.fst (a ≫ f) (EtaleSite.base 0))
      (pullback.fst f (EtaleSite.base 0)) a := by
  exact rf2B_isPullback_top (IsPullback.of_hasPullback (a ≫ f) (EtaleSite.base 0))
    (IsPullback.of_hasPullback f (EtaleSite.base 0)) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

/-- Paper: Complete Definition A.5.8.14, p. 554. For an étale `a : W → V` the map `W₀ → V₀` of special
fibres is étale. -/
theorem etale_specialMap {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    Etale (specialMap (g := f) a rfl) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)
    (isPullback_specialMap f a).flip inferInstance

/-- Paper: Complete Definition A.5.8.14, p. 554. For an étale `a : W → V`, the special fibre `W₀` as an
object of `(V₀)_ét`. -/
@[expose] def fibreOver {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    (EtaleSite.thickening f 0).Etale :=
  @Scheme.Etale.mk _ _ (specialMap (g := f) a rfl) (etale_specialMap f a)

/-- Paper: Complete Lemma A.5.8.15, p. 555. For a member `U` of `𝓑(W)`, the structure map `U₀ → V₀` of its
image in `𝓑(V)` factors through `W₀`. -/
theorem fibreTo_specialMap {W : Scheme.{0}} (a : W ⟶ X) [Etale a] (c : Basis (a ≫ f)) :
    EtaleChartOver.fibreTo c ≫ specialMap (g := f) a rfl =
      EtaleChartOver.fibreTo ((basisCompose f a).obj c) := by
  have : IsClosedImmersion (EtaleSite.base 0) := by
    rw [EtaleSite.base]
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : Mono (pullback.fst f (EtaleSite.base 0)) := inferInstance
  exact rf2B_fac (pullback.fst f (EtaleSite.base 0)) (pullback.lift_fst _ _ _)
    (pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm c))
    (pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm ((basisCompose f a).obj c)))

/-- Paper: Complete Lemma A.5.8.15, p. 555 ("compatibly with étale base change in `V`"). The augmentation of
the basis of an étale `W → V`, on the site of `V₀`: restriction from `W₀` to the special fibres `U₀`
of the members of `𝓑(W)`. -/
@[expose] def basisAugOver {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    (Functor.const (Basis (a ≫ f))ᵒᵖ).obj (op (fibreOver f a)) ⟶
      (basisCompose f a).op ⋙ (basisFibre f).op where
  app c := (show (basisFibre f).obj ((basisCompose f a).obj c.unop) ⟶ fibreOver f a from
    MorphismProperty.Over.homMk (EtaleChartOver.fibreTo c.unop)
      (fibreTo_specialMap f a c.unop) trivial).op
  naturality c c' u := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    exact congrArg Quiver.Hom.op (MorphismProperty.Over.Hom.ext (basisFibre_w u.unop)).symm

/-- Paper: Complete Lemma A.5.8.15, p. 555, display (A.5.8.16). The restriction maps
`Γ(W₀, I) → Γ(U₀, I)`, `U ∈ 𝓑(W)`, as a strict cone, for an étale `a : W → V`. -/
@[expose] def basisSectionsOver (A : Type) [CommRing A]
    (I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} A)) ℤ)
    {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    (Functor.const (Basis (a ≫ f))ᵒᵖ).obj ((secFunctor A I).obj (op (fibreOver f a))) ⟶
      (basisCompose f a).op ⋙ (basisFibre f).op ⋙ secFunctor A I :=
  (Functor.constComp _ _ (secFunctor A I)).inv ≫
    Functor.whiskerRight (basisAugOver f a) (secFunctor A I)

end BasisSections

/-! ### Definition 5.8.16 and Lemma 5.8.17: derived reduction and the special fibre -/

section DerivedReduction

/-- Paper: Complete Definition A.5.8.16, p. 555, display (A.5.8.18). The derived reduction `L/hᵐ = L ⊗^L_A A_m`
of a complex of `A`-modules, represented by the cofibre of `hᵐ` on `L`.

Deviation: the cofibre is the representative used in the proof of Lemma 5.8.17 (free resolution
`[A → A]` of `A_m`), regarded in `D(A)` by restriction of scalars along `A → A_m`. -/
@[expose] def derivedRed (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  CochainComplex.mappingCone ((hSh ^ (m : ℕ)) • 𝟙 L)

/-- Paper: Complete Definition A.5.8.16, p. 555. Multiplication by `hᵐ` commutes with chain maps. -/
theorem derivedRed_comm (m : ℕ+) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L') :
    ((hSh ^ (m : ℕ)) • 𝟙 L) ≫ φ = φ ≫ ((hSh ^ (m : ℕ)) • 𝟙 L') := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Paper: Complete Definition A.5.8.16, p. 555. The functoriality `L/hᵐ → L'/hᵐ` of the derived reduction. -/
@[expose] def derivedRedMap (m : ℕ+) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L') :
    derivedRed m L ⟶ derivedRed m L' :=
  CochainComplex.mappingCone.map _ _ φ φ (derivedRed_comm m φ)

/-- Paper: Complete Definition A.5.8.16, p. 555. The derived reduction `L ↦ L/hᵐ` as an endofunctor of
complexes of `Ŝ`-modules. -/
@[expose] def derivedRedFunctor (m : ℕ+) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj := derivedRed m
  map := derivedRedMap m
  map_id _ := CochainComplex.mappingCone.map_id _
  map_comp _ _ := CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- Paper: Complete Definition A.5.8.16, p. 555. The derived reduction preserves quasi-isomorphisms. -/
theorem derivedRedMap_quasiIso (m : ℕ+) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L')
    (hφ : QuasiIso φ) : QuasiIso (derivedRedMap m φ) := by
  let T (M : CochainComplex (ModuleCat.{0} Sh) ℤ) :=
    DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCone.triangle ((hSh ^ (m : ℕ)) • 𝟙 M))
  have hT (M) : T M ∈ distTriang (DerivedCategory (ModuleCat.{0} Sh)) :=
    DerivedCategory.mappingCone_triangle_distinguished _
  let t : T L ⟶ T L' := DerivedCategory.Q.mapTriangle.map
    (CochainComplex.mappingCone.triangleMap _ _ φ φ (derivedRed_comm m φ))
  have h₁ : IsIso t.hom₁ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ φ).mpr hφ
  have h₂ : IsIso t.hom₂ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ φ).mpr hφ
  have h₃ : IsIso t.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ t (hT L) (hT L') h₁ h₂
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp h₃

section Cones

variable {J : Type*} [Category* J]

/-- Paper: Complete Definition A.5.8.14, p. 554. A strict cone `c` from `N` to a diagram `E`, as a cone in the
localization of the diagram category at the objectwise quasi-isomorphisms. -/
@[expose] def strictCone {N : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {E : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (c : (Functor.const J).obj N ⟶ E) :
    (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj N) ⟶ (diagramEquivalences (qis Sh) J).Q.obj E :=
  let fac : (qis Sh).Q ⋙ derivedConst (qis Sh) J =
      Functor.const J ⋙ (diagramEquivalences (qis Sh) J).Q := Localization.Construction.fac _ _
  eqToHom (Functor.congr_obj fac N) ≫ (diagramEquivalences (qis Sh) J).Q.map c

/-- Paper: Complete Definition A.5.8.16, p. 555. Derived reduction inverts quasi-isomorphisms. -/
theorem derivedRedFunctor_inverts (m : ℕ+) :
    (qis Sh).IsInvertedBy (derivedRedFunctor m ⋙ (qis Sh).Q) :=
  fun _ _ φ hφ ↦ (qis Sh).Q_inverts _ (derivedRedMap_quasiIso m φ hφ)

variable (J) in
/-- Paper: Complete Definition A.5.8.16, p. 555. Objectwise derived reduction of diagrams inverts objectwise
quasi-isomorphisms. -/
theorem derivedRedDiagram_inverts (m : ℕ+) :
    (diagramEquivalences (qis Sh) J).IsInvertedBy
      ((Functor.whiskeringRight J _ _).obj (derivedRedFunctor m) ⋙
        (diagramEquivalences (qis Sh) J).Q) :=
  fun _ _ g hg ↦ (diagramEquivalences (qis Sh) J).Q_inverts _
    (fun j ↦ derivedRedMap_quasiIso m (g.app j) (hg j))

/-- Paper: Complete Definition A.5.8.16, p. 555. The map `Q/hᵐ → Q'/hᵐ` induced by a map `Q → Q'` in the
localization of complexes at the quasi-isomorphisms. -/
@[expose] def redHom (m : ℕ+) {Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q') :
    (qis Sh).Q.obj (derivedRed m Q) ⟶ (qis Sh).Q.obj (derivedRed m Q') :=
  let fac : (qis Sh).Q ⋙ Localization.Construction.lift _ (derivedRedFunctor_inverts m) =
      derivedRedFunctor m ⋙ (qis Sh).Q := Localization.Construction.fac _ _
  eqToHom (Functor.congr_obj fac Q).symm ≫
    (Localization.Construction.lift _ (derivedRedFunctor_inverts m)).map ρ ≫
      eqToHom (Functor.congr_obj fac Q')

/-- Paper: Complete Definition A.5.8.16, p. 555. On chain maps `redHom` is `derivedRedMap`. -/
theorem redHom_Q_map (m : ℕ+) {Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : Q ⟶ Q') :
    redHom m ((qis Sh).Q.map φ) = (qis Sh).Q.map (derivedRedMap m φ) :=
  (Functor.congr_hom (Localization.Construction.fac (derivedRedFunctor m ⋙ (qis Sh).Q)
    (derivedRedFunctor_inverts m)).symm φ).symm

/-- Paper: Complete Lemma A.5.8.17, p. 555 ("reduction commutes with arbitrary derived limits"). The derived
reduction modulo `hᵐ` of a cone `π` from `Q` to a diagram `F` (in the localized diagram category): a
cone from `Q/hᵐ` to the diagram `j ↦ F(j)/hᵐ`. -/
@[expose] def redCone (m : ℕ+) {Q : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {F : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) J).Q.obj F) :
    (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj (derivedRed m Q)) ⟶
      (diagramEquivalences (qis Sh) J).Q.obj (F ⋙ derivedRedFunctor m) :=
  let R := Localization.Construction.lift _ (derivedRedDiagram_inverts J m)
  let fac : (diagramEquivalences (qis Sh) J).Q ⋙ R = _ := Localization.Construction.fac _ _
  let c : (qis Sh).Q ⋙ derivedConst (qis Sh) J =
      Functor.const J ⋙ (diagramEquivalences (qis Sh) J).Q := Localization.Construction.fac _ _
  strictCone (Functor.constComp J Q (derivedRedFunctor m)).inv ≫
    eqToHom (Functor.congr_obj fac ((Functor.const J).obj Q)).symm ≫
      R.map (eqToHom (Functor.congr_obj c Q).symm ≫ π) ≫ eqToHom (Functor.congr_obj fac F)

/-- Paper: Complete Lemma A.5.8.17, p. 555. On strict cones `redCone` is the termwise reduction
`derivedRedMap` of the projections. -/
theorem redCone_strictCone (m : ℕ+) {Q : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {F : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (c : (Functor.const J).obj Q ⟶ F) :
    redCone m (strictCone c) = strictCone ((Functor.constComp J Q (derivedRedFunctor m)).inv ≫
      Functor.whiskerRight c (derivedRedFunctor m)) := by
  have h := Functor.congr_hom (Localization.Construction.fac
    ((Functor.whiskeringRight J _ _).obj (derivedRedFunctor m) ⋙
      (diagramEquivalences (qis Sh) J).Q) (derivedRedDiagram_inverts J m)).symm c
  dsimp only [redCone, strictCone]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
  exact congrArg _ (congrArg _ h.symm)

/-- Paper: Complete Lemma A.5.8.17, p. 555, display (A.5.8.19). Let `π` be a cone from `Q` to a diagram `F`,
`η` a strict cone from `N` to a diagram `E`, and `F/hᵐ ←l− Z −r→ E` a strict roof of diagrams with `l`
an objectwise quasi-isomorphism. The map `ε : Q/hᵐ → N` is induced by `π` and the roof: in the
localized diagram category, `η ∘ ε` is the reduction of `π` (`redCone`) followed by the identification
`r ∘ l⁻¹` of `F/hᵐ` with `E`. -/
@[expose] def IsInducedReduction (m : ℕ+) {Q N : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {F E Z : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) J).Q.obj F)
    (η : (Functor.const J).obj N ⟶ E) (l : Z ⟶ F ⋙ derivedRedFunctor m)
    (hl : ∀ j, QuasiIso (l.app j)) (r : Z ⟶ E)
    (ε : (qis Sh).Q.obj (derivedRed m Q) ⟶ (qis Sh).Q.obj N) : Prop :=
  (derivedConst (qis Sh) J).map ε ≫ strictCone η =
    redCone m π ≫ (Localization.isoOfHom (diagramEquivalences (qis Sh) J).Q
      (diagramEquivalences (qis Sh) J) l hl).inv ≫ (diagramEquivalences (qis Sh) J).Q.map r

end Cones

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Lemma A.5.8.17, p. 555, and Definition 5.8.14, p. 74 ("reduction modulo `h` identifies
the augmentation on a cover as well as the complexes on its individual charts"). Two diagrams of
complexes of `Ŝ`-modules on the same index category: the derived reduction modulo `h` of `F`,
realized by a strict diagram `D` termwise identified with the cofibres of `h` on `F` (compatibly with
`derivedRedMap`), is equivalent *as a diagram* to `G` (a strict roof of objectwise
quasi-isomorphisms, `common`), so the identification includes the homotopies for compositions. -/
@[expose] def Reduces {J : Type*} [Category* J] (F G : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    Prop :=
  ∃ (D : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (e : ∀ i, D.obj i ≅ derivedRed 1 (F.obj i)),
    (∀ {i j} (u : i ⟶ j), D.map u ≫ (e j).hom = (e i).hom ≫ derivedRedMap 1 (F.map u)) ∧
      common D G

/-- Paper: Complete Lemma A.5.8.17, p. 555. A strict roof of objectwise quasi-isomorphisms between
`j ↦ F(j)/h` and `G` gives `Reduces F G`. -/
theorem Reduces.of_roof {J : Type*} [Category* J] {F G Z : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    (l : Z ⟶ F ⋙ derivedRedFunctor 1) (r : Z ⟶ G) (hl : ∀ j, QuasiIso (l.app j))
    (hr : ∀ j, QuasiIso (r.app j)) : Reduces F G :=
  ⟨F ⋙ derivedRedFunctor 1, fun _ ↦ Iso.refl _,
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm, Z, l, r, fun j ↦ ⟨hl j, hr j⟩⟩

section Specialization

-- Use a single resolution in the category of diagrams. The same cone proves
-- completeness and identifies the reduction with the limit of the reductions.

open SpecialFibre
local notation "Cx" => CochainComplex (ModuleCat Sh : Type 1) ℤ
local notation "D[" J "]" => diagramEquivalences (qis Sh) J
local notation "C[" J "]" => derivedConst (qis Sh) J

private theorem reduction_qis : qis Sh ≤ (qis Sh).inverseImage (derivedRedFunctor 1) :=
  fun _ _ g hg ↦ derivedRedMap_quasiIso 1 g hg

private theorem basis_reduction {Ch : Choices} (K : KanModel Ch) {Q : Cx}
    (π : (C[(Basis f)ᵒᵖ]).obj ((qis Sh).Q.obj Q) ⟶ (D[(Basis f)ᵒᵖ]).Q.obj (basisDiagram f K))
    (hp : IsUniversalCone π) : IsHComplete Q ∧ IsUniversalCone (redCone 1 π) := by
  let := abs346_basisEssentiallySmall f
  let := abs346_grothendieckDiagrams (B := Basis f) (A := Sh)
  let : HasLimitsOfShape (Basis f)ᵒᵖ (ModuleCat.{0} Sh) :=
    hasLimitsOfShape_of_essentiallySmall _ _
  let T := abs346_complexOfDiagrams (B := Basis f) (A := Sh)
  obtain ⟨I, i, hi, hq⟩ := Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
    _ (T.obj (basisDiagram f K))
  refine limit_reduction (F := basisDiagram f K) (hSh ^ (1 : ℕ)) reduction_qis ?_ I hi
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map i)
    ((HomologicalComplex.quasiIso_iff_evaluation _).1 hq)
    (fun j ↦ completedDiagram_complete K ((basisAff f).obj j)) π hp
  intro L hL d hd
  obtain ⟨P, c, hc, ⟨hl⟩⟩ := bs_resolvedLimit L hL
  let e := hd.conePointUniqueUpToIso hl
  exact hc.of_weakEquivalence e.hom (inferInstance : QuasiIso e.hom)
    (fun j ↦ hd.conePointUniqueUpToIso_hom_comp hl j)

-- Take a single right fraction in the derived category of diagrams. This keeps
-- both legs natural even when no pointwise inverse can be chosen naturally.
private theorem basis_roof {F G H Z : (Basis f)ᵒᵖ ⥤ Cx} (u : F ⟶ H) (l : Z ⟶ H) (r : Z ⟶ G)
    (hu : ∀ j, QuasiIso (u.app j)) (hl : ∀ j, QuasiIso (l.app j)) (hr : ∀ j, QuasiIso (r.app j)) :
    common F G := by
  let T := abs346_complexOfDiagrams (B := Basis f) (A := Sh)
  let e {A B : (Basis f)ᵒᵖ ⥤ Cx} (a : A ⟶ B) (ha : ∀ j, QuasiIso (a.app j)) :=
    @asIso _ _ _ _ (DerivedCategory.Q.map (T.map a))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        ((HomologicalComplex.quasiIso_iff_evaluation _).mpr ha))
  let k := e u hu ≪≫ (e l hl).symm ≪≫ e r hr
  obtain ⟨D, s, hs, g, hg⟩ := DerivedCategory.right_fac k.hom
  have hi : IsIso (DerivedCategory.Q.map g) := by
    rw [show DerivedCategory.Q.map g = DerivedCategory.Q.map s ≫ k.hom by
      rw [hg, IsIso.hom_inv_id_assoc]]
    infer_instance
  refine ⟨D.asFunctor, HomologicalComplex.complexOfFunctorsToFunctorToComplex.map s,
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map g, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (HomologicalComplex.quasiIso_iff_evaluation _).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs) j
  · exact (HomologicalComplex.quasiIso_iff_evaluation _).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hi) j

private def basis_forms (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0)) :
    basisAff f ⋙ dFunctor 1 ⋙ extZ 1 ⋙ resShZ 1 ≅
      (basisFibre f).op ⋙ secFunctor Sh (Ω.complex.extend ComplexShape.embeddingUpNat) :=
  NatIso.ofComponents (fun j ↦ affineIso Ω j.unop)
    (fun {i j} g ↦ affineIso_natural Ω i.unop j.unop g.unop.1
      (basisFibre_w (f := f) (c := j.unop) (c' := i.unop) g.unop))

private theorem basis_comp {F G H : (Basis f)ᵒᵖ ⥤ Cx} (a : F ⟶ G) (b : G ⟶ H)
    (ha : ∀ j, QuasiIso (a.app j)) (hb : ∀ j, QuasiIso (b.app j)) :
    ∀ j, QuasiIso ((a ≫ b).app j) := by
  intro j
  rw [NatTrans.comp_app]
  infer_instance

private theorem basis_affine_sections (hf : Smooth f)
    (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J) (hι : QuasiIso ι)
    (hJ : J.IsKInjective) :
    ∃ v : basisAff f ⋙ dFunctor 1 ⋙ extZ 1 ⋙ resShZ 1 ⟶ (basisFibre f).op ⋙ secFunctor Sh J,
      ∀ j, QuasiIso (v.app j) := by
  obtain ⟨u, hu⟩ := affine_sections f hf Ω J ι hι hJ
  refine ⟨_, basis_comp f (basis_forms f Ω).hom (Functor.whiskerLeft (basisFibre f).op u)
    (fun j ↦ inferInstance) (fun j ↦ hu (chart j.unop))⟩

private theorem basis_res_qis {F G : AffObj ⥤ CochainComplex (ModuleCat.{0} (Sm 1)) ℤ}
    (r : F ⟶ G) (hr : ∀ j, QuasiIso (r.app j)) (j : (Basis f)ᵒᵖ) :
    QuasiIso ((Functor.whiskerLeft (basisAff f) (Functor.whiskerRight r (resShZ 1))).app j) :=
  HomologicalComplex.quasiIso_map_of_preservesHomology (r.app ((basisAff f).obj j))
    (ModuleCat.restrictScalars (shToSm 1))

-- The Milnor projection and the roof of Lemma A.4.2.16 identify the reduction
-- with ordinary forms. The affine section comparison then reaches the given J.
private theorem basis_specialization (hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (H : Coherent K)
    (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J) (hι : QuasiIso ι)
    (hJ : J.IsKInjective) :
    common (basisDiagram f K ⋙ derivedRedFunctor 1) ((basisFibre f).op ⋙ secFunctor Sh J) := by
  obtain ⟨p, hp⟩ := projection K 1 reduction_qis
  obtain ⟨Z, l, r, h⟩ := (AffineDiagram.specialize K H 1 le_rfl).1
  obtain ⟨v, hv⟩ := basis_affine_sections f hf Ω J ι hι hJ
  let a := Functor.whiskerLeft (basisAff f) (Functor.whiskerRight l (resShZ 1))
  let b := Functor.whiskerLeft (basisAff f) (Functor.whiskerRight r (resShZ 1))
  exact basis_roof f (Functor.whiskerLeft (basisAff f) p) a (b ≫ v)
    (fun j ↦ hp _) (basis_res_qis f l fun j ↦ (h j).1)
    (basis_comp f b v (basis_res_qis f r fun j ↦ (h j).2) hv)

open AlgebraicGeometry.Scheme.Etale

private theorem basis_over (hf : Smooth f)
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ) (hJ : J.IsKInjective)
    {W : Scheme.{0}} (a : W ⟶ X) [Etale a] :
    IsHomotopyLimitCone (qis Sh) (basisSectionsOver f Sh J a) := by
  let j := specialMap (g := f) a rfl
  have : Etale j := etale_specialMap f a
  let B := smallEtaleCompose j
  let G := secFunctor Sh J
  obtain ⟨I, hi, he⟩ := restrict_injective j J hJ
  have hI := bs_kinjective (a ≫ f) (by infer_instance) Sh I hi
  rw [he] at hI
  let β : B.obj (topEtale _) ≅ fibreOver f a :=
    MorphismProperty.Over.isoMk (Iso.refl _) rfl
  let α : basisFibre (a ≫ f) ⋙ B ≅ basisCompose f a ⋙ basisFibre f :=
    NatIso.ofComponents (fun c ↦ MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (fibreTo_specialMap f a c).symm)) (by
        intro c d v
        apply MorphismProperty.Over.Hom.ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  refine bs_transport (qis Sh) _ _ (G.mapIso β.op)
    (Functor.isoWhiskerRight (NatIso.op α) G) ?_ hI
  apply NatTrans.ext
  funext c
  let w := ((basisAugOver f a).app c).unop
  let u := B.map (toTop ((basisFibre (a ≫ f)).obj c.unop))
  have hw : (α.app c.unop).hom ≫ w = u ≫ β.hom := by
    apply MorphismProperty.Over.Hom.ext
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  simp only [basisSectionsOver, NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
  change G.map w.op ≫ G.map (α.app c.unop).hom.op = G.map β.hom.op ≫ G.map u.op
  rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, hw]

private theorem basis_restrict
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ)
    {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {P : Cx}
    (u : (qis Sh).Q.obj P ⟶ (qis Sh).Q.obj ((secFunctor Sh J).obj (op (topEtale _)))) :
    restrictCone (basisCompose f a).op ((C[(Basis f)ᵒᵖ]).map u ≫ strictCone
      ((Functor.constComp _ _ (secFunctor Sh J)).inv ≫
        Functor.whiskerRight (basisAug f) (secFunctor Sh J))) =
      (C[(Basis (a ≫ f))ᵒᵖ]).map
        (u ≫ (qis Sh).Q.map ((secFunctor Sh J).map (toTop (fibreOver f a)).op)) ≫
        strictCone (basisSectionsOver f Sh J a) := by
  refine restrict_strict (basisCompose f a).op
    ((Functor.constComp _ _ (secFunctor Sh J)).inv ≫
      Functor.whiskerRight (basisAug f) (secFunctor Sh J)) (basisSectionsOver f Sh J a)
      ((secFunctor Sh J).map (toTop (fibreOver f a)).op) ?_ u
  apply NatTrans.ext
  funext c
  simp only [basisSectionsOver, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.constComp_inv_app, Category.id_comp, Functor.const_map_app, Functor.whiskerRight_app]
  let w := ((basisAugOver f a).app c).unop
  change (secFunctor Sh J).map (toTop _).op =
    (secFunctor Sh J).map (toTop _).op ≫ (secFunctor Sh J).map w.op
  rw [← Functor.map_comp, ← op_comp, toTop_comp]

section
variable {J : Type 1} [Category.{0} J] {F E Z : J ⥤ Cx} {Q N : Cx}

private theorem basis_inducedIso (m : ℕ+)
    (π : (C[J]).obj ((qis Sh).Q.obj Q) ⟶ (D[J]).Q.obj F)
    (η : (Functor.const J).obj N ⟶ E)
    (l : Z ⟶ F ⋙ derivedRedFunctor m) (hl : ∀ j, QuasiIso (l.app j))
    (r : Z ⟶ E) (hr : ∀ j, QuasiIso (r.app j))
    (hp : IsUniversalCone (redCone m π)) (hη : IsHomotopyLimitCone (qis Sh) η) :
    ∃ e : (qis Sh).Q.obj (derivedRed m Q) ≅ (qis Sh).Q.obj N,
      ∀ δ, IsInducedReduction m π η l hl r δ ↔ δ = e.hom := by
  let V := D[J]
  let a := (Localization.isoOfHom V.Q V l hl).symm ≪≫ Localization.isoOfHom V.Q V r hr
  have h : IsUniversalCone (redCone m π ≫ a.hom) := by
    intro B
    let k := a.homToEquiv (Z := (C[J]).obj ((qis Sh).Q.obj B))
    have hk := k.bijective.comp (hp B)
    simpa only [k, Function.comp_def, Iso.homToEquiv_apply, Category.assoc] using hk
  exact uniqueIso _ (strictCone η) h hη

end

private def basis_transport {I : Type*} [Category* I] {F E Z : I ⥤ Cx} {Q : Cx}
    (π : (C[I]).obj ((qis Sh).Q.obj Q) ⟶ (D[I]).Q.obj F)
    (l : Z ⟶ F ⋙ derivedRedFunctor 1) (hl : ∀ j, QuasiIso (l.app j)) (r : Z ⟶ E) :
    (C[I]).obj ((qis Sh).Q.obj (derivedRed 1 Q)) ⟶ (D[I]).Q.obj E :=
  redCone 1 π ≫ (Localization.isoOfHom (D[I]).Q (D[I]) l hl).inv ≫ (D[I]).Q.map r

/-- Paper: Complete Lemma A.5.8.17, p. 555, `lem:i46-augmented-special`, display (A.5.8.19), TeX 5201–5222. Let
`V` be a smooth `S`-scheme and `K` a coherent Kan model.
* For every homotopy limit `𝒬(V) = Q` (a universal cone `π`), `𝒬(V) ≃ R lim_m 𝒬(V)/hᵐ` (derived
  `h`-completeness, `IsHComplete`).
* For ordinary forms `Ω` on `(V₀)_ét` with the supplied K-injective resolution `J`, the whole
  special-fibre diagram `U ↦ 𝒬(U)/h` on the basis is equivalent as a diagram to `U ↦ RΓ(U₀, Ω)`, by one
  strict roof `(Z, l, r)` of objectwise quasi-isomorphisms (which gives `Reduces`, including the
  homotopies for compositions).
* For every universal cone `π` there is exactly one map `𝒬(V)/h → RΓ(V₀, Ω)` induced by `π` and this
  roof (`IsInducedReduction`, with the restriction maps `RΓ(V₀, Ω) → RΓ(U₀, Ω)` of Lemma A.5.8.15),
  and it is an isomorphism `ε : 𝒬(V)/h ≃ RΓ(V₀, Ω)`.
* These equivalences are natural for étale maps `a : W → V`. For every universal cone `π'` for `𝒬(W)`
  there is exactly one map `𝒬(W)/h → RΓ(W₀, Ω)` induced by `π'` and the restriction of the same roof to
  `𝓑(W)`; it is an isomorphism `ε'`, and for the pullback `ρ : 𝒬(V) → 𝒬(W)` (`IsBasisPullback`) the
  square formed by `ρ/h`, `ε`, `ε'` and the restriction `RΓ(V₀, Ω) → RΓ(W₀, Ω)` commutes.

The isomorphisms are in the localization of complexes at the quasi-isomorphisms, where the cones
live. Since `W₀ → V₀` is étale, `RΓ(W₀, Ω^•_{W₀/ℤ})` is the value at `W₀` of the same `J`
(`fibreOver`). -/
theorem augmented_special (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J) (_hι : QuasiIso ι)
    (_hJ : J.IsKInjective) :
    let G := secFunctor Sh J
    (∀ (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
      (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
        (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K)),
      IsUniversalCone π → IsHComplete Q) ∧
    ∃ (Z : (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (l : Z ⟶ basisDiagram f K ⋙ derivedRedFunctor 1) (r : Z ⟶ (basisFibre f).op ⋙ G)
      (hl : ∀ c, QuasiIso (l.app c)) (_hr : ∀ c, QuasiIso (r.app c)),
      ∀ (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
        (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
          (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K)),
        IsUniversalCone π →
        ∃ ε : (qis Sh).Q.obj (derivedRed 1 Q) ≅ (qis Sh).Q.obj (G.obj (op (topEtale _))),
          (∀ δ, IsInducedReduction 1 π
            ((Functor.constComp _ _ G).inv ≫ Functor.whiskerRight (basisAug f) G) l hl r δ ↔
              δ = ε.hom) ∧
          ∀ {W : Scheme.{0}} (a : W ⟶ X) [Etale a] (Q' : CochainComplex (ModuleCat.{0} Sh) ℤ)
            (π' : (derivedConst (qis Sh) (Basis (a ≫ f))ᵒᵖ).obj ((qis Sh).Q.obj Q') ⟶
              (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q.obj (basisDiagram (a ≫ f) K)),
            IsUniversalCone π' →
            ∃ ε' : (qis Sh).Q.obj (derivedRed 1 Q') ≅ (qis Sh).Q.obj (G.obj (op (fibreOver f a))),
              (∀ δ, IsInducedReduction 1 π' (basisSectionsOver f Sh J a)
                (Functor.whiskerLeft (basisCompose f a).op l)
                (fun c ↦ hl ((basisCompose f a).op.obj c))
                (Functor.whiskerLeft (basisCompose f a).op r) δ ↔ δ = ε'.hom) ∧
              ∀ ρ : (qis Sh).Q.obj Q ⟶ (qis Sh).Q.obj Q', IsBasisPullback f a K π π' ρ →
                redHom 1 ρ ≫ ε'.hom =
                  ε.hom ≫ (qis Sh).Q.map (G.map (toTop (fibreOver f a)).op) := by
  intro G
  refine ⟨fun _ π hp ↦ (basis_reduction f K π hp).1, ?_⟩
  obtain ⟨Z, l, r, h⟩ := basis_specialization f _hf K _H Ω J ι _hι _hJ
  have hl := fun j ↦ (h j).1
  have hr := fun j ↦ (h j).2
  refine ⟨Z, l, r, hl, hr, ?_⟩
  intro Q π hp
  have hη := bs_kinjective f _hf Sh J _hJ
  obtain ⟨e, he⟩ := basis_inducedIso 1 π _ l hl r hr (basis_reduction f K π hp).2 hη
  refine ⟨e, he, ?_⟩
  intro W a ha Q' π' hp'
  have hover := basis_over f _hf J _hJ a
  let b := (basisCompose f a).op
  let l' := Functor.whiskerLeft b l
  let r' := Functor.whiskerLeft b r
  have hl' : ∀ j, QuasiIso (l'.app j) := fun j ↦ hl (b.obj j)
  have hr' : ∀ j, QuasiIso (r'.app j) := fun j ↦ hr (b.obj j)
  obtain ⟨e', he'⟩ := basis_inducedIso 1 π' _ l' hl' r' hr'
    (basis_reduction (a ≫ f) K π' hp').2 hover
  refine ⟨e', he', ?_⟩
  intro ρ hρ
  let A := C[(Basis (a ≫ f))ᵒᵖ]
  let t := strictCone (basisSectionsOver f Sh J a)
  let p := (qis Sh).Q.map (G.map (toTop (fibreOver f a)).op)
  have hu : (C[(Basis f)ᵒᵖ]).map e.hom ≫ strictCone
      ((Functor.constComp _ _ G).inv ≫ Functor.whiskerRight (basisAug f) G) =
      basis_transport π l hl r := (he e.hom).mpr rfl
  have hu' : A.map e'.hom ≫ t = basis_transport π' l' hl' r' := (he' e'.hom).mpr rfl
  apply (hover (derivedRed 1 Q)).injective
  calc
    A.map (redHom 1 ρ ≫ e'.hom) ≫ t = A.map (redHom 1 ρ) ≫ basis_transport π' l' hl' r' := by
      rw [Functor.map_comp, Category.assoc, hu']
    _ = restrictCone b (basis_transport π l hl r) :=
      restrict_reduced b (derivedRedFunctor 1) reduction_qis (F := basisDiagram f K)
        l hl r (π := π) (π' := π') (ρ := ρ) hρ
    _ = A.map (e.hom ≫ p) ≫ t := by
      rw [← hu]
      exact basis_restrict f J a e.hom

end Specialization
end DerivedReduction

end Masullo.ADI.Globalization
