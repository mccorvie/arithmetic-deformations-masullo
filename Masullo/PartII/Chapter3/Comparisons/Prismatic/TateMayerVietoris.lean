module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_MayerVietoris
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : D}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

local notation "ev" => evaluation Dᵒᵖ (ModuleCat S)
local notation "E" V => Functor.mapHomologicalComplex (Functor.obj ev (op V)) (ComplexShape.up ℤ)
local notation "R" V => evalDerived (R := S) (op V)

/-- Restrictions to the charts followed by the restriction from chart one minus
the restriction from chart zero. This short complex makes sense before descent. -/
@[expose] def sequence (h : TwoCharts J f₀ f₁ a b) (K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{u + 1} S) ℤ) :=
  ShortComplex.mk
    (biprod.lift ((((ev).map f₀.op).mapHomologicalComplex (ComplexShape.up ℤ)).app K)
      ((((ev).map f₁.op).mapHomologicalComplex (ComplexShape.up ℤ)).app K))
    (biprod.snd ≫ (((ev).map b.op).mapHomologicalComplex (ComplexShape.up ℤ)).app K -
      biprod.fst ≫ (((ev).map a.op).mapHomologicalComplex (ComplexShape.up ℤ)).app K) (by
        rw [Preadditive.comp_sub, biprod.lift_snd_assoc, biprod.lift_fst_assoc, sub_eq_zero]
        ext i : 1
        change (K.X i).map f₁.op ≫ (K.X i).map b.op = (K.X i).map f₀.op ≫ (K.X i).map a.op
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h.square.w])

section Exact

private theorem pair_ext {A B : CochainComplex (ModuleCat.{u + 1} S) ℤ} {i : ℤ} {x y : (A ⊞ B).X i}
    (h₀ : (biprod.fst : A ⊞ B ⟶ A).f i x = (biprod.fst : A ⊞ B ⟶ A).f i y)
    (h₁ : (biprod.snd : A ⊞ B ⟶ B).f i x = (biprod.snd : A ⊞ B ⟶ B).f i y) :
    x = y := by
  have e (z : (A ⊞ B).X i) := ConcreteCategory.congr_hom
    (HomologicalComplex.biprod_total_f A B i) z
  exact (e x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : A ⟶ A ⊞ B).f i) h₀)
    (congrArg ((biprod.inr : B ⟶ A ⊞ B).f i) h₁)).trans (e y))

/-- For complexes of injective sheaves this is a short exact sequence of complexes. -/
theorem sequence_shortExact (h : TwoCharts J f₀ f₁ a b)
    (I : CochainComplex (Sheaf J (ModuleCat.{u + 1} S)) ℤ) [∀ i, Injective (I.X i)] :
    (h.sequence (((sheafToPresheaf J (ModuleCat.{u + 1} S)).mapHomologicalComplex _).obj I)).ShortExact := by
  let K := ((sheafToPresheaf J (ModuleCat.{u + 1} S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let A := (E V₀).obj K
  let B := (E V₁).obj K
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let p := (biprod.fst : A ⊞ B ⟶ A).f i
  let q := (biprod.snd : A ⊞ B ⟶ B).f i
  let r := (h.sequence K).f.f i
  have hp (x : (I.X i).obj.obj (op W)) : p (r x) = (I.X i).obj.map f₀.op x :=
    ConcreteCategory.congr_hom (HomologicalComplex.biprod_lift_fst_f (((ev).map f₀.op).mapHomologicalComplex (ComplexShape.up ℤ) |>.app K)
      (((ev).map f₁.op).mapHomologicalComplex (ComplexShape.up ℤ) |>.app K) i) x
  have hq (x : (I.X i).obj.obj (op W)) : q (r x) = (I.X i).obj.map f₁.op x :=
    ConcreteCategory.congr_hom (HomologicalComplex.biprod_lift_snd_f (((ev).map f₀.op).mapHomologicalComplex (ComplexShape.up ℤ) |>.app K)
      (((ev).map f₁.op).mapHomologicalComplex (ComplexShape.up ℤ) |>.app K) i) x
  have hg (x : (A ⊞ B).X i) : (h.sequence K).g.f i x =
      (I.X i).obj.map b.op (q x) - (I.X i).obj.map a.op (p x) := rfl
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change (h.sequence K).g.f i x = 0 at hx
    have he := sub_eq_zero.mp ((hg x).symm.trans hx)
    obtain ⟨y, ⟨hy, hz⟩, -⟩ := h.glue (I.X i) (p x) (q x) he.symm
    exact ⟨y, pair_ext (A := A) (B := B) ((hp y).trans hy) ((hq y).trans hz)⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y e
    change r x = r y at e
    have hx := (hp x).symm.trans ((congrArg p e).trans (hp y))
    have hy := (hq x).symm.trans ((congrArg q e).trans (hq y))
    have hw := ConcreteCategory.congr_hom ((I.X i).obj.map_comp f₀.op a.op) y
    rw [← op_comp, h.square.w, op_comp, Functor.map_comp] at hw
    exact (h.glue (I.X i) _ _ hw.symm).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    have := h.mono₀
    have : Mono b := h.square.mono_snd_of_mono ‹_›
    obtain ⟨y, rfl⟩ := injective_restrict_surjective b (I.X i) x
    let z := (biprod.inr : B ⟶ A ⊞ B).f i y
    have hz : q z = y := ConcreteCategory.congr_hom
      (HomologicalComplex.biprod_inr_snd_f A B i) y
    have hz₀ : p z = 0 := ConcreteCategory.congr_hom
      (HomologicalComplex.biprod_inr_fst_f A B i) y
    refine ⟨z, (hg z).trans ?_⟩
    rw [hz, hz₀, map_zero, sub_zero]

end Exact

section Cone

open CochainComplex
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private theorem iso_pair {C C₁ : Type*} [Category* C] [Category* C₁]
    [Abelian C] [Preadditive C₁] [HasBinaryBiproducts C₁] (F : C ⥤ C₁) [F.Additive]
    {A B A₁ B₁ : C} (x : A ⟶ A₁) (y : B ⟶ B₁) [IsIso (F.map x)] [IsIso (F.map y)] :
    IsIso (F.map (biprod.map x y)) := by
  have e : F.map (biprod.map x y) ≫ (F.mapBiprod A₁ B₁).hom =
      (F.mapBiprod A B).hom ≫ (biprod.mapIso (asIso (F.map x)) (asIso (F.map y))).hom := by
    apply biprod.hom_ext <;>
      simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.mapIso, asIso_hom, biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc,
        biprod.lift_snd_assoc, ← F.map_comp]
  rw [← isIso_comp_right_iff _ (F.mapBiprod A₁ B₁).hom, e]
  infer_instance

private theorem cone_iso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T U : ShortComplex (CochainComplex C ℤ)} (φ : T ⟶ U)
    (hx : IsIso (Q.map φ.τ₁)) (hy : IsIso (Q.map φ.τ₂)) :
    IsIso (Q.map (mappingCone.map T.f U.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)) :=
  isIso₃_of_isIso₁₂ (Q.mapTriangle.map
    (mappingCone.triangleMap T.f U.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm))
    (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _) hx hy

private theorem cone_nat {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T U : ShortComplex (CochainComplex C ℤ)} (φ : T ⟶ U) (hu : U.ShortExact) :
    Q.map (mappingCone.descShortComplex T) ≫ Q.map φ.τ₃ ≫ triangleOfSESδ hu =
      Q.map (mappingCone.triangle T.f).mor₃ ≫ (Q.commShiftIso 1).hom.app T.X₁ ≫
        (Q.map φ.τ₁)⟦(1 : ℤ)⟧' := by
  rw [← Q.map_comp_assoc, ← mappingCone.descShortComplex_naturality φ, Q.map_comp_assoc,
    descShortComplex_triangleOfSESδ, ← Functor.comp_map (F := Q),
    ← (Q.commShiftIso (1 : ℤ)).hom.naturality]
  simp only [Functor.comp_map, ← Q.map_comp_assoc]
  congr 2
  exact (mappingCone.triangleMap T.f U.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm).comm₃.symm

private theorem roof {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T U V : ShortComplex (CochainComplex C ℤ)} (s : T ⟶ U) (g : T ⟶ V)
    (hu : U.ShortExact) (hv : V.ShortExact)
    (hx : IsIso (Q.map s.τ₁)) (hy : IsIso (Q.map s.τ₂))
    {x : Q.obj U.X₁ ⟶ Q.obj V.X₁} {z : Q.obj U.X₃ ⟶ Q.obj V.X₃}
    (ex : Q.map s.τ₁ ≫ x = Q.map g.τ₁) (ez : Q.map s.τ₃ ≫ z = Q.map g.τ₃) :
    z ≫ triangleOfSESδ hv = triangleOfSESδ hu ≫ x⟦(1 : ℤ)⟧' := by
  have := cone_iso s hx hy
  have := mappingCone.quasiIso_descShortComplex hu
  have hi : IsIso (Q.map (mappingCone.descShortComplex T) ≫ Q.map s.τ₃) := by
    rw [← Q.map_comp, ← mappingCone.descShortComplex_naturality s, Q.map_comp]
    infer_instance
  rw [← cancel_epi (Q.map (mappingCone.descShortComplex T) ≫ Q.map s.τ₃),
    Category.assoc, ← Category.assoc (Q.map s.τ₃), ez, cone_nat g hv,
    ← Category.assoc _ (triangleOfSESδ hu), Category.assoc _ (Q.map s.τ₃), cone_nat s hu,
    Category.assoc, Category.assoc, ← Functor.map_comp, ex]

end Cone

section Naturality

private def sequenceMap (h : TwoCharts J f₀ f₁ a b)
    {K L : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (g : K ⟶ L) : h.sequence K ⟶ h.sequence L where
  τ₁ := (E W).map g
  τ₂ := biprod.map ((E V₀).map g) ((E V₁).map g)
  τ₃ := (E V₀₁).map g
  comm₁₂ := by
    dsimp only [sequence]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact NatTrans.naturality _ g
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      exact NatTrans.naturality _ g
  comm₂₃ := by
    dsimp only [sequence]
    rw [Preadditive.comp_sub, Preadditive.sub_comp, biprod.map_snd_assoc, biprod.map_fst_assoc,
      Category.assoc, Category.assoc, NatTrans.naturality, NatTrans.naturality]

private theorem iso_eval {K L : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (g : K ⟶ L)
    [IsIso (Q.map g)] (U : D) : IsIso (Q.map ((E U).map g)) := by
  let F := (ev).obj (op U)
  rw [← isIso_comp_left_iff (F.mapDerivedCategoryFactors.hom.app K),
    ← F.mapDerivedCategoryFactors_hom_naturality]
  infer_instance

end Naturality

section Models
open ZeroObject

/-- A diagram with a representative whose two-chart section sequence is short exact. -/
@[expose] def Resolved (h : TwoCharts J f₀ f₁ a b) (X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))) : Prop :=
  ∃ K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ, (h.sequence K).ShortExact ∧ Nonempty (X ≅ Q.obj K)

theorem resolved_sections (h : TwoCharts J f₀ f₁ a b)
    (X : DerivedCategory (Sheaf J (ModuleCat.{u + 1} S))) :
    h.Resolved ((sheafToPresheaf J (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj X) := by
  let L := Q.objPreimage X
  let I := CochainComplex.monoQuasiIsoMapFactorizationDataRlp.{u+1} (0 : L ⟶ 0)
  let F := sheafToPresheaf J (ModuleCat.{u + 1} S)
  exact ⟨_, h.sequence_shortExact I.Z,
    ⟨F.rightDerivedFunctor.mapIso ((Q.objObjPreimageIso X).symm ≪≫ asIso (Q.map I.i)) ≪≫
      F.rightDerivedFunctorObjIso I.Z⟩⟩

theorem resolved_local (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : IsLocalComplex (presheafToSheaf J (ModuleCat.{u + 1} S)) X) : h.Resolved X := by
  let adj := sheafificationAdjunction J (ModuleCat.{u + 1} S)
  have := isIso_unit_of_local adj X hx
  obtain ⟨K, hK, ⟨e⟩⟩ := h.resolved_sections ((presheafToSheaf J (ModuleCat.{u + 1} S)).mapDerivedCategory.obj X)
  exact ⟨K, hK, ⟨asIso ((derivedReflection adj).unit.app X) ≪≫ e⟩⟩

/-- Evaluation of an isomorphism from the diagram to a cochain model. -/
@[expose] def atModel {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : X ≅ Q.obj K) (U : D) : (R U).obj X ≅ Q.obj ((E U).obj K) :=
  (R U).mapIso e ≪≫ (((ev).obj (op U)).mapDerivedCategoryFactors.app K)

/-- The boundary computed on a specified model, with the sign of the short exact sequence. -/
@[expose] def modelBoundary (h : TwoCharts J f₀ f₁ a b)
    {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : X ≅ Q.obj K) (hK : (h.sequence K).ShortExact) :
    (R V₀₁).obj X ⟶ ((R W).obj X)⟦(1 : ℤ)⟧ :=
  (atModel e V₀₁).hom ≫ triangleOfSESδ hK ≫ (atModel e W).inv⟦(1 : ℤ)⟧'

private theorem atModel_fac {X Y : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (f : X ⟶ Y)
    {K L T : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (e : X ≅ Q.obj K) (d : Y ≅ Q.obj L)
    (s : T ⟶ K) (g : T ⟶ L) (hf : Q.map s ≫ e.inv ≫ f ≫ d.hom = Q.map g) (U : D) :
    Q.map ((E U).map s) ≫ (atModel e U).inv ≫ (R U).map f ≫ (atModel d U).hom =
      Q.map ((E U).map g) := by
  let F := (ev).obj (op U)
  rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app T),
    ← Category.assoc, ← F.mapDerivedCategoryFactors_hom_naturality,
    ← F.mapDerivedCategoryFactors_hom_naturality g]
  dsimp only [atModel, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv, evalDerived]
  simp only [F, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, hf]

private theorem paste {C : Type*} [Category* C] [HasShift C ℤ]
    {A B A₁ B₁ U V U₁ V₁ : C} (i : A ≅ U) (j : B ≅ V) (k : A₁ ≅ U₁) (l : B₁ ≅ V₁)
    (x : A ⟶ A₁) (y : B ⟶ B₁) (p : U ⟶ V⟦(1 : ℤ)⟧) (q : U₁ ⟶ V₁⟦(1 : ℤ)⟧)
    (e : (i.inv ≫ x ≫ k.hom) ≫ q = p ≫ (j.inv ≫ y ≫ l.hom)⟦(1 : ℤ)⟧') :
    x ≫ k.hom ≫ q ≫ l.inv⟦(1 : ℤ)⟧' =
      (i.hom ≫ p ≫ j.inv⟦(1 : ℤ)⟧') ≫ y⟦(1 : ℤ)⟧' := by
  rw [← cancel_epi i.inv, reassoc_of% e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    Category.comp_id]

/-- Naturality for arbitrary derived morphisms, allowing different resolutions on both sides. -/
theorem modelBoundary_natural (h : TwoCharts J f₀ f₁ a b)
    {X Y : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (f : X ⟶ Y) {K L : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : X ≅ Q.obj K) (d : Y ≅ Q.obj L)
    (hK : (h.sequence K).ShortExact) (hL : (h.sequence L).ShortExact) :
    (R V₀₁).map f ≫ h.modelBoundary d hL =
      h.modelBoundary e hK ≫ ((R W).map f)⟦(1 : ℤ)⟧' := by
  obtain ⟨T, s, hs, g, eq⟩ := right_fac (e.inv ≫ f ≫ d.hom)
  have hf := (IsIso.eq_inv_comp (Q.map s)).mp eq
  apply paste (atModel e V₀₁) (atModel e W) (atModel d V₀₁) (atModel d W)
  have := iso_eval s V₀
  have := iso_eval s V₁
  exact roof (h.sequenceMap s) (h.sequenceMap g) hK hL (iso_eval s W)
    (iso_pair Q ((E V₀).map s) ((E V₁).map s))
    (atModel_fac f e d s g hf W) (atModel_fac f e d s g hf V₀₁)

end Models

section Derived

/-- Paper: Complete, II.3.8.1.2, p. 207. Mayer–Vietoris connecting arrow for a coherent
diagram satisfying descent on the two charts. It uses the difference one minus zero. -/
def boundary (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (hx : h.Resolved X) :
    (R V₀₁).obj X ⟶ ((R W).obj X)⟦(1 : ℤ)⟧ :=
  h.modelBoundary hx.choose_spec.2.some hx.choose_spec.1

theorem boundary_def (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (hx : h.Resolved X)
    {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ} (e : X ≅ Q.obj K) (hK : (h.sequence K).ShortExact) :
    h.boundary hx = h.modelBoundary e hK := by
  have he := h.modelBoundary_natural (𝟙 X) e hx.choose_spec.2.some hK hx.choose_spec.1
  rw [(R V₀₁).map_id, (R W).map_id, (shiftFunctor _ (1 : ℤ)).map_id, Category.id_comp, Category.comp_id] at he
  exact he

theorem boundary_natural (h : TwoCharts J f₀ f₁ a b) {X Y : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : h.Resolved X) (hy : h.Resolved Y) (f : X ⟶ Y) :
    (R V₀₁).map f ≫ h.boundary hy = h.boundary hx ≫ ((R W).map f)⟦(1 : ℤ)⟧' :=
  h.modelBoundary_natural f hx.choose_spec.2.some hy.choose_spec.2.some
    hx.choose_spec.1 hy.choose_spec.1

/-- The signed degree-one connecting morphism, from overlap cohomology to global degree two. -/
@[expose] def boundaryOne (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : h.Resolved X) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((R V₀₁).obj X) ⟶ (homologyFunctor (ModuleCat.{u + 1} S) 2).obj ((R W).obj X) :=
  (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (h.boundary hx) 1 2 rfl

theorem boundaryOne_natural (h : TwoCharts J f₀ f₁ a b) {X Y : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : h.Resolved X) (hy : h.Resolved Y) (f : X ⟶ Y) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).map ((R V₀₁).map f) ≫ h.boundaryOne hy =
      h.boundaryOne hx ≫ (homologyFunctor (ModuleCat.{u + 1} S) 2).map ((R W).map f) :=
  ((homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap_comp' _ _ 1 2 rfl).symm.trans
    ((congrArg (fun t => (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap t 1 2 rfl)
      (h.boundary_natural hx hy f)).trans ((homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap_comp _ _ 1 2 rfl))

end Derived

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
