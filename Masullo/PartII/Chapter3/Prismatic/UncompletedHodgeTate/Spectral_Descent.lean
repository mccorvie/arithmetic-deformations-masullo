module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.SmallEtaleAssociatedSheafRestriction
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleOnSite
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-! # Recognition of the associated étale sheaf on affine charts

Use charts equipped with a factorization through an affine open. Refining
the open as well as the chart makes this a locally full, cover-dense family
even when intersections of affine opens need not be affine.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.AffineDescent

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

section Charts

variable (Y : Scheme.{0})

/-- The canonical affine étale chart for an affine open. -/
@[expose] public def openChart : Y.affineOpens ⥤ Y.AffineEtale where
  obj U := by
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    exact Scheme.AffineEtale.mk U.property.fromSpec
  map {U V} f := MorphismProperty.CostructuredArrow.homMk
    (Y.presheaf.map (homOfLE (show U.val ≤ V.val from leOfHom f)).op).op
    trivial (by
      exact V.property.map_fromSpec U.property (homOfLE (show U.val ≤ V.val from leOfHom f)).op)
  map_id U := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    change (Y.presheaf.map (𝟙 (op U.val))).op = _
    rw [Y.presheaf.map_id]
    rfl
  map_comp {U V W} f g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    change (Y.presheaf.map (homOfLE (show U.val ≤ W.val from leOfHom (f ≫ g))).op).op =
      (Y.presheaf.map (homOfLE (show U.val ≤ V.val from leOfHom f)).op).op ≫
      (Y.presheaf.map (homOfLE (show V.val ≤ W.val from leOfHom g)).op).op
    rw [show (homOfLE (show U.val ≤ W.val from leOfHom (f ≫ g))).op =
      (homOfLE (show V.val ≤ W.val from leOfHom g)).op ≫
      (homOfLE (show U.val ≤ V.val from leOfHom f)).op from Subsingleton.elim _ _,
      Y.presheaf.map_comp, op_comp]

local notation "Pairs" => Comma (𝟭 Y.AffineEtale) (openChart Y)
local notation "π" => Comma.fst (𝟭 Y.AffineEtale) (openChart Y)
local notation "J" => Scheme.AffineEtale.topology Y

private theorem affine_cover (T : Y.AffineEtale) (s : Sieve T)
    (h : ∀ x : Spec T.left.unop, ∃ (W : Y.AffineEtale) (a : W ⟶ T),
      s a ∧ x ∈ Set.range (Spec.map a.left.unop)) : s ∈ J T := by
  let F := Scheme.AffineEtale.Spec Y
  apply (Functor.mem_inducedTopology_iff_of_isCoverDense F Y.smallEtaleTopology s).mpr
  choose W a ha hcov using h
  apply Y.smallEtaleTopology.superset_covering
    (S := Sieve.ofArrows (fun x => F.obj (W x)) (fun x => F.map (a x)))
  · rintro _ _ ⟨_, i, _, ⟨x⟩, rfl⟩
    exact Sieve.downward_closed _ (Sieve.image_mem_functorPushforward F s (ha x)) i
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hcov x⟩

private theorem refine_chart (T : Y.AffineEtale) (x : Spec T.left.unop)
    (O : Y.Opens) (hx : T.hom x ∈ O) :
    ∃ (P : Pairs) (i : P.left ⟶ T),
      P.right.val ≤ O ∧ x ∈ Set.range (Spec.map i.left.unop) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUO⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    (Spec T.left.unop).isBasis_affineOpens.exists_subset_of_mem_open
      (a := x) (show x ∈ T.hom ⁻¹ᵁ U from hxU) (T.hom ⁻¹ᵁ U).isOpen
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : Etale T.hom := T.prop
  let W := Scheme.AffineEtale.mk (hV.fromSpec ≫ T.hom)
  let i : W ⟶ T := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage hV.fromSpec).op trivial (by
      change Spec.map (Spec.preimage hV.fromSpec) ≫ T.hom = hV.fromSpec ≫ T.hom
      rw [Spec.map_preimage])
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have h : Set.range W.hom ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hVU (hV.range_fromSpec.le (Set.mem_range_self y))
  let f := IsOpenImmersion.lift hU.fromSpec W.hom h
  let j : W ⟶ (openChart Y).obj ⟨U, hU⟩ := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage f).op trivial (by
      change Spec.map (Spec.preimage f) ≫ hU.fromSpec = W.hom
      rw [Spec.map_preimage]
      exact IsOpenImmersion.lift_fac _ _ _)
  refine ⟨⟨W, ⟨U, hU⟩, j⟩, i, hUO, ?_⟩
  change x ∈ Set.range (Spec.map (Spec.preimage hV.fromSpec))
  rw [Spec.map_preimage, hV.range_fromSpec]
  exact hxV

private instance pairs_dense : (π).IsCoverDense J where
  is_cover T := by
    apply affine_cover
    intro x
    obtain ⟨P, i, _, hi⟩ := refine_chart Y T x ⊤ trivial
    exact ⟨P.left, i, Presieve.in_coverByImage (π) (Y := P) i, hi⟩

private theorem chart_mem (P : Pairs) (x : Spec P.left.left.unop) :
    P.left.hom x ∈ P.right.val := by
  have hw : Spec.map P.hom.left.unop ≫ P.right.property.fromSpec = P.left.hom := P.hom.w
  exact P.right.property.range_fromSpec.le ⟨Spec.map P.hom.left.unop x,
    congrArg (fun f : Spec P.left.left.unop ⟶ Y => f x) hw⟩

private theorem chart_ext {T : Y.AffineEtale} {U : Y.affineOpens}
    (a b : T ⟶ (openChart Y).obj U) : a = b := by
  have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Scheme.Spec.map_injective
  apply (cancel_mono U.property.fromSpec).mp
  exact a.w.trans b.w.symm

private instance pairs_locallyFull : (π).IsLocallyFull J where
  functorPushforward_imageSieve_mem {P Q} f := by
    apply affine_cover
    intro x
    have hw : Spec.map f.left.unop ≫ Q.left.hom = P.left.hom := f.w
    have hx : P.left.hom x ∈ Q.right.val := by
      rw [← hw]
      exact chart_mem Y Q _
    obtain ⟨W, i, hW, hi⟩ := refine_chart Y P.left x (P.right.val ⊓ Q.right.val)
      ⟨chart_mem Y P x, hx⟩
    let a : W ⟶ P := ⟨i, homOfLE (hW.trans inf_le_left), chart_ext Y _ _⟩
    let b : W ⟶ Q := ⟨i ≫ f, homOfLE (hW.trans inf_le_right), chart_ext Y _ _⟩
    exact ⟨W.left, i, Sieve.image_mem_functorPushforward (π) ((π).imageSieve f)
      (f := a) ⟨b, rfl⟩, hi⟩

end Charts

section Extension

/-- An isomorphism on the family identifies either sheaf with the
sheafification of the other presheaf, compatibly with the unit. -/
private theorem extend_iso {B C : Type*} [Category* B] [Category* C]
    {J : GrothendieckTopology C} (d : B ⥤ C) [d.IsCoverDense J] [d.IsLocallyFull J]
    (P : Cᵒᵖ ⥤ Ab) (F G : Sheaf J Ab) (η : P ⟶ F.obj) (hη : J.W η)
    (a : d.op ⋙ P ≅ d.op ⋙ G.obj) :
    ∃ e : F ≅ G, Functor.whiskerLeft d.op (η ≫ e.hom.hom) = a.hom := by
  let r := Functor.IsCoverDense.restrictHomEquivHom (G := d) (ℱ := P) (ℱ' := G)
  let b := r a.hom
  have hb : Functor.whiskerLeft d.op b = a.hom := r.symm_apply_apply _
  have hw : J.W b := by
    intro Z hZ
    let T := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J d (A := Ab)
    apply (Function.Bijective.of_comp_iff' (T P Z hZ) _).mp
    have h := (Iso.homCongr a.symm (Iso.refl (d.op ⋙ Z))).bijective.comp (T G.obj Z hZ)
    have he (x : G.obj ⟶ Z) :
        Functor.whiskerLeft d.op (b ≫ x) =
          (Iso.homCongr a.symm (Iso.refl (d.op ⋙ Z))) (Functor.whiskerLeft d.op x) := by
      rw [Functor.whiskerLeft_comp, hb, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
        Category.comp_id]
    change Function.Bijective (fun x : G.obj ⟶ Z => Functor.whiskerLeft d.op (b ≫ x))
    rw [funext he]
    exact h
  obtain ⟨f, hf⟩ := (hη G.obj G.property).2 b
  change η ≫ f = b at hf
  have h : J.W f := by
    intro Z hZ
    apply (Function.Bijective.of_comp_iff' (hη Z hZ) _).mp
    change Function.Bijective (fun x : G.obj ⟶ Z => η ≫ f ≫ x)
    simp only [← Category.assoc, hf]
    exact hw Z hZ
  let m : F ⟶ G := ⟨f⟩
  have : IsIso m := (J.W_sheafToPresheaf_map_iff_isIso m).mp h
  refine ⟨asIso m, ?_⟩
  change Functor.whiskerLeft d.op (η ≫ f) = _
  rw [hf, hb]

variable (Y : Scheme.{0}) (R : Type) [CommRing R]
local notation "J" => Scheme.AffineEtale.topology Y
local notation "V" => (ModuleCat R : Type 1)

private theorem forget_unit (P : Y.AffineEtaleᵒᵖ ⥤ V) :
    (J).W (Functor.whiskerRight (toSheafify J P) (forget₂ V Ab)) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective,
    ← Presheaf.isLocallyInjective_forget_iff, Presheaf.isLocallySurjective_iff_whisker_forget]
  have h := ((J).W_iff_isLocallyBijective _).mp ((J).W_toSheafify P)
  exact ⟨(Presheaf.isLocallyInjective_forget_iff J (toSheafify J P)).mpr h.1,
    (Presheaf.isLocallySurjective_iff_whisker_forget J (toSheafify J P)).mp h.2⟩

end Extension

section Comparison

variable {Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "V" => (ModuleCat R : Type 1)
local notation "Pairs" => Comma (𝟭 Y.AffineEtale) (openChart Y)
local notation "π" => Comma.fst (𝟭 Y.AffineEtale) (openChart Y)
local notation "O" => openChart Y
local notation "S" => Scheme.AffineEtale.Spec Y
local notation "J" => Scheme.AffineEtale.topology Y
local notation "K" => Y.smallEtaleTopology

private theorem appLE_of_chart {U : Y.Opens} (h : IsAffineOpen U) {T : CommRingCat.{0}}
    (f : Spec T ⟶ Y) (g : Γ(Y,U) ⟶ T) (w : Spec.map g ≫ h.fromSpec = f)
    (e : ⊤ ≤ f ⁻¹ᵁ U) :
    g ≫ (Scheme.ΓSpecIso T).inv = f.appLE U ⊤ e := by
  subst f
  have a : h.fromSpec.appLE U ⊤ h.fromSpec_preimage_self.symm.le = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, h.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rw [show (eqToHom h.fromSpec_preimage_self).op ≫ _ = 𝟙 (op ⊤) from
      Subsingleton.elim _ _, (Spec Γ(Y,U)).presheaf.map_id, Category.comp_id]
  rw [Scheme.ΓSpecIso_inv_naturality, ← a]
  exact Scheme.Hom.appLE_comp_appLE (Spec.map g) h.fromSpec U ⊤ ⊤ _ le_top

private theorem transport_tensor {k T B M N : Type} [CommRing k] [CommRing T] [CommRing B]
    [Algebra k T] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N]
    (a : T ≃ₐ[k] B) (b : (B ⊗[k] M) ≃+ N) :
    ∃ c : (T ⊗[k] M) ≃+ N, ∀ t x, c (t ⊗ₜ[k] x) = b (a t ⊗ₜ[k] x) := by
  let d := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl k M)
  refine ⟨d.toAddEquiv.trans b, fun t x => ?_⟩
  exact congrArg b (TensorProduct.congr_tmul a.toLinearEquiv (LinearEquiv.refl k M) t x)

open scoped ChangeOfRings in
private theorem tensor_sections {k B M N : Type} [CommRing k] [CommRing B]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module B N]
    (f : k →+* B) (c : (ModuleCat.extendScalars f).obj (ModuleCat.of k M) ≅ ModuleCat.of B N)
    (p : M → N) (hp : ∀ x, c.hom ((1 : B) ⊗ₜ[k,f] x) = p x) :
    letI := f.toAlgebra
    ∃ b : (B ⊗[k] M) ≃+ N, ∀ t x, b (t ⊗ₜ[k] x) = t • p x := by
  let := f.toAlgebra
  refine ⟨c.toLinearEquiv.toAddEquiv, fun t x => ?_⟩
  rw [← hp]
  have ht := ModuleCat.ExtendScalars.smul_tmul f (M := ModuleCat.of k M) t 1 x
  rw [mul_one] at ht
  exact (congrArg c.hom ht.symm).trans (map_smul c.hom.hom _ _)

private theorem pullback_change (Q : Y.Modules) [Q.IsQuasicoherent]
    {U : Y.Opens} (h : IsAffineOpen U) {T : CommRingCat.{0}}
    (f : Spec T ⟶ Y) (g : Γ(Y,U) ⟶ T) (w : Spec.map g ≫ h.fromSpec = f)
    (e : ⊤ ≤ f ⁻¹ᵁ U) :
    letI := g.hom.toAlgebra
    ∃ b : (T ⊗[Γ(Y,U)] Γ(Q,U)) ≃+ Γ((Scheme.Modules.pullback f).obj Q, ⊤),
      ∀ t x, b (t ⊗ₜ[Γ(Y,U)] x) =
        (Scheme.ΓSpecIso T).inv t • (pullbackSectionHom f Q U ⊤ e x :
          Γ((Scheme.Modules.pullback f).obj Q, ⊤)) := by
  let := g.hom.toAlgebra
  let := (f.appLE U ⊤ e).hom.toAlgebra
  let a : T ≃ₐ[Γ(Y,U)] Γ(Spec T, ⊤) :=
    AlgEquiv.ofCommutes (Scheme.ΓSpecIso T).symm.commRingCatIsoToRingEquiv
      (fun x => ConcreteCategory.congr_hom (appLE_of_chart h f g w e) x)
  let c := affinePullbackSectionsBaseChangeIso f Q h (isAffineOpen_top _) e
  obtain ⟨d, hd⟩ := tensor_sections (M := Γ(Q,U)) (N := Γ((Scheme.Modules.pullback f).obj Q, ⊤))
    (f.appLE U ⊤ e).hom c (Scheme.Modules.pullbackSection f Q U ⊤ e)
    (affinePullbackSectionsBaseChangeIso_one_tmul f Q h (isAffineOpen_top _) e)
  obtain ⟨b, hb⟩ := transport_tensor a d
  exact ⟨b, fun t x => (hb t x).trans (hd (a t) x)⟩

variable (P : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} R)
  [act : ∀ T : Y.AffineEtale, Module T.left.unop (P.obj (op T))]

/-- The restriction of the diagram along each chart morphism exhibits a base change. -/
@[expose] public def Cartesian : Prop :=
  ∀ {T U : Y.AffineEtale} (i : T ⟶ U),
    letI := i.left.unop.hom.toAlgebra
    ∃ a : (T.left.unop ⊗[U.left.unop] (P.obj (op U))) ≃ₗ[T.left.unop] P.obj (op T),
      ∀ t x, a (t ⊗ₜ[U.left.unop] x) = t • P.map i.op x

/-- Restrict the chart action to the canonical chart of an affine open. -/
@[expose, instance_reducible] public def openAction (U : Y.affineOpens) :
    Module Γ(Y,U.val) (P.obj (op ((O).obj U))) :=
  act ((O).obj U)
attribute [local instance] openAction

variable (Q : Y.Modules) [Q.IsQuasicoherent]
  (a : ∀ U : Y.affineOpens, P.obj (op ((openChart Y).obj U)) ≃ₗ[Γ(Y,U.val)] Γ(Q,U.val))

private theorem pair_iso (hc : Cartesian P) {T : Y.AffineEtale} {U : Y.affineOpens}
    (i : T ⟶ (O).obj U) (h : ⊤ ≤ T.hom ⁻¹ᵁ U.val) :
    ∃ b : P.obj (op T) ≃+ Γ((Scheme.Modules.pullback T.hom).obj Q, ⊤),
      ∀ (t : T.left.unop) x, b (t • P.map i.op x) =
        (Scheme.ΓSpecIso T.left.unop).inv t • (pullbackSectionHom T.hom Q U.val ⊤ h
          (a U x) : Γ((Scheme.Modules.pullback T.hom).obj Q, ⊤)) := by
  let : Algebra Γ(Y,U.val) T.left.unop := i.left.unop.hom.toAlgebra
  obtain ⟨u, hu⟩ := hc i
  obtain ⟨v, hv⟩ := pullback_change Q U.property T.hom i.left.unop i.w h
  let w := TensorProduct.congr (LinearEquiv.refl Γ(Y,U.val) T.left.unop) (a U)
  refine ⟨(u.symm.toAddEquiv.trans w.toAddEquiv).trans v, fun t x => ?_⟩
  change v (w (u.symm (t • P.map i.op x))) = _
  rw [← hu, u.symm_apply_apply]
  exact (congrArg v (TensorProduct.congr_tmul (LinearEquiv.refl Γ(Y,U.val) T.left.unop)
    (a U) t x)).trans (hv t (a U x))

private theorem cartesian_smul (hc : Cartesian P) {T U : Y.AffineEtale}
    (i : T ⟶ U) (t : U.left.unop) (x : P.obj (op U)) :
    P.map i.op (t • x) = i.left.unop t • P.map i.op x := by
  let := i.left.unop.hom.toAlgebra
  obtain ⟨u, hu⟩ := hc i
  have ht : (1 : T.left.unop) ⊗ₜ[U.left.unop] (t • x) =
      i.left.unop t ⊗ₜ[U.left.unop] x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  exact (one_smul T.left.unop _).symm.trans
    ((hu _ _).symm.trans ((congrArg u ht).trans (hu _ _)))

private theorem cartesian_ext (hc : Cartesian P) {T U : Y.AffineEtale}
    (i : T ⟶ U) {N : Ab} {b c : (forget₂ V Ab).obj (P.obj (op T)) ⟶ N}
    (h : ∀ (t : T.left.unop) x, b (t • P.map i.op x) = c (t • P.map i.op x)) : b = c := by
  let := i.left.unop.hom.toAlgebra
  obtain ⟨u, hu⟩ := hc i
  ext y
  obtain ⟨z, rfl⟩ := u.surjective y
  change b (u z) = c (u z)
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | tmul t x => rw [hu, h]

private def openPair (U : Y.affineOpens) : Pairs :=
  ⟨(O).obj U, U, 𝟙 _⟩

private def pairMap (B : Pairs) : B.left ⟶ (O).obj B.right := B.hom

/-- Compare on charts lying over a chosen affine open. The tensor generators
reduce naturality to restriction of the given affine sections and functoriality
of pullback. -/
private theorem pairComparison (hc : Cartesian P)
    (ha : ∀ {U W : Y.affineOpens} (i : U ⟶ W) x,
      a U (P.map ((O).map i).op x) =
        Q.val.map (homOfLE (show U.val ≤ W.val from leOfHom i)).op (a W x)) :
    ∃ b : (π).op ⋙ P ⋙ forget₂ V Ab ≅
        (π).op ⋙ (S).op ⋙ (smallEtaleAssociatedSheaf Y Q).obj,
      ∀ (U : Y.affineOpens) x, b.hom.app (op (openPair U)) x =
        pullbackSectionHom U.property.fromSpec Q U.val ⊤ U.property.fromSpec_preimage_self.symm.le
          (a U x) := by
  choose b hb using fun B : Pairs => pair_iso P Q a hc (pairMap B) (fun y _ => chart_mem Y B y)
  let L := (π).op ⋙ P ⋙ forget₂ V Ab
  let H := (π).op ⋙ (S).op ⋙ (smallEtaleAssociatedSheaf Y Q).obj
  let c (B : Pairsᵒᵖ) : L.obj B ≅ H.obj B := (b B.unop).toAddCommGrpIso
  refine ⟨NatIso.ofComponents c ?_, ?_⟩
  · rintro ⟨B⟩ ⟨C⟩ i
    let f := i.unop.left
    let k := (O).map i.unop.right
    have w : pairMap C ≫ k = f ≫ pairMap B := i.unop.w.symm
    have w' (x : P.obj (op ((O).obj B.right))) :
        P.map f.op (P.map (pairMap B).op x) = P.map (pairMap C).op (P.map k.op x) :=
      ConcreteCategory.congr_hom ((P.map_comp (pairMap B).op f.op).symm.trans
        ((congrArg P.map (congrArg Quiver.Hom.op w.symm)).trans (P.map_comp k.op (pairMap C).op))) x
    apply cartesian_ext P hc (pairMap B)
    intro t x
    let g := (S ⋙ Scheme.Etale.forget Y).map f
    change b C (P.map f.op (t • P.map (pairMap B).op x)) =
      pullbackSectionsMap Q g (b B (t • P.map (pairMap B).op x))
    rw [cartesian_smul P hc, w', hb C, hb B]
    erw [pullbackSectionsMap_smul Q g]
    have e : (Scheme.ΓSpecIso C.left.left.unop).inv (f.left.unop t) =
        g.left.appTop ((Scheme.ΓSpecIso B.left.left.unop).inv t) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f.left.unop) t
    erw [e, ha i.unop.right]
    congr 1
    have h : ⊤ ≤ C.left.hom ⁻¹ᵁ B.right.val :=
      fun y _ => (show C.right.val ≤ B.right.val from leOfHom i.unop.right) (chart_mem Y C y)
    exact (pullbackSectionHom_map C.left.hom Q _ _ _ ⊤ _ h (a B.right x)).trans
      (pullbackSectionsMap_pullbackSectionHom Q g B.right.val _ h (a B.right x)).symm
  · intro U x
    have h := hb (openPair U) 1 x
    rw [map_one, one_smul, one_smul] at h
    change b (openPair U) (P.map (𝟙 (op ((O).obj U))) x) = _ at h
    rw [P.map_id] at h
    exact h

private theorem associatedCharts (hc : Cartesian P)
    (ha : ∀ {U W : Y.affineOpens} (i : U ⟶ W) x,
      a U (P.map ((O).map i).op x) =
        Q.val.map (homOfLE (show U.val ≤ W.val from leOfHom i)).op (a W x))
    (B : Sheaf K V) (η : P ⟶ (S).op ⋙ B.obj)
    (hη : (J).W (Functor.whiskerRight η (forget₂ V Ab)))
    [(K).HasSheafCompose (forget₂ V Ab)] :
    ∃ e : (sheafCompose K (forget₂ V Ab)).obj B ≅ smallEtaleAssociatedSheaf Y Q,
    ∀ (U : Y.affineOpens) x, e.hom.hom.app (op ((S).obj ((O).obj U)))
        (η.app (op ((O).obj U)) x) =
      pullbackSectionHom U.property.fromSpec Q U.val ⊤ U.property.fromSpec_preimage_self.symm.le
        (a U x) := by
  let d := (S).sheafPushforwardContinuous Ab J K
  let L := (sheafCompose K (forget₂ V Ab)).obj B
  let H := smallEtaleAssociatedSheaf Y Q
  obtain ⟨b, hb⟩ := pairComparison P Q a hc ha
  obtain ⟨c, hc⟩ := extend_iso (π) _ (d.obj L) (d.obj H) _ hη b
  let e := d.preimageIso c
  have h : Functor.whiskerLeft (S).op e.hom.hom = c.hom.hom :=
    congrArg (fun m : d.obj L ⟶ d.obj H => m.hom) (d.map_preimage c.hom)
  refine ⟨e, fun U x => ?_⟩
  rw [← h] at hc
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op (openPair U))) x).trans (hb U x)

private def affineArrow (U : Y.affineOpens) :
    (opensToEtale Y).obj U.val ⟶ (S).obj ((O).obj U) :=
  MorphismProperty.Over.homMk U.property.isoSpec.hom U.property.isoSpec_hom_fromSpec trivial

/-- A cartesian diagram with the given restriction to affine opens represents the
associated sheaf. On each open the comparison factors through the linear map from
the chart to sections of the sheafification. -/
public theorem associated (hc : Cartesian P)
    (ha : ∀ {U W : Y.affineOpens} (i : U ⟶ W) x,
      a U (P.map ((O).map i).op x) =
        Q.val.map (homOfLE (show U.val ≤ W.val from leOfHom i)).op (a W x))
    [(K).HasSheafCompose (forget₂ V Ab)] :
    let F := (presheafToSheaf J V).obj P
    let B := (Scheme.AffineEtale.sheafEquiv Y V).functor.obj F
    ∃ e : (sheafCompose K (forget₂ V Ab)).obj B ≅ smallEtaleAssociatedSheaf Y Q,
      ∀ U : Y.affineOpens, ∃ l : P.obj (op ((O).obj U)) ⟶
          B.obj.obj (op ((opensToEtale Y).obj U.val)),
        ∀ x, e.hom.hom.app (op ((opensToEtale Y).obj U.val)) (l x) =
          (smallEtaleSectionsUnitIso Y Q).hom.hom.app (op U.val) (a U x) := by
  intro F B
  let E := Scheme.AffineEtale.sheafEquiv Y V
  let u := (sheafToPresheaf J V).mapIso (E.unitIso.app F)
  let η : P ⟶ (S).op ⋙ B.obj := toSheafify J P ≫ u.hom
  have hη : (J).W (Functor.whiskerRight η (forget₂ V Ab)) := by
    dsimp only [η]
    erw [Functor.whiskerRight_comp]
    exact (J).W.comp_mem _ _ (forget_unit Y R P)
      ((J).W.of_isIso (Functor.whiskerRight u.hom (forget₂ V Ab)))
  obtain ⟨e, he⟩ := associatedCharts P Q a hc ha B η hη
  refine ⟨e, fun U => ⟨η.app _ ≫ B.obj.map (affineArrow U).op, fun x => ?_⟩⟩
  have h := ConcreteCategory.congr_hom (e.hom.hom.naturality (affineArrow U).op)
    (η.app (op ((O).obj U)) x)
  refine h.trans ?_
  change (smallEtaleAssociatedSheaf Y Q).obj.map (affineArrow U).op
    (e.hom.hom.app (op ((S).obj ((O).obj U))) (η.app _ x)) = _
  rw [he]
  exact pullbackSectionsMap_pullbackSectionHom Q
    ((Scheme.Etale.forget Y).map (affineArrow U)) U.val
    U.property.fromSpec_preimage_self.symm.le (Scheme.Opens.top_le_ι_preimage le_rfl) _

end Comparison

end Masullo.PartII.Chapter3.UncompletedHodgeTate.AffineDescent
