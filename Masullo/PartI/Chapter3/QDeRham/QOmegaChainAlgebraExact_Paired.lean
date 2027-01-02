module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Labels
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Pullback
public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Paired_Imports

/-!
# Comparing the additive site unit on all smooth schemes

Factor maps on smooth rings before restricting them to charts. The
degreewise monomorphisms allow strict extensions to the injective models.
The retractions remain homotopy equivalences after taking chart limits.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
  Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline PairedSite

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Sm" => smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex ModH ℤ : Type 1)
local notation "Q" => DerivedCategory.Q (C := ModH)
local notation "upZ" => ComplexShape.up ℤ
local notation "R(" X ")" => Descent.chartRings X

section
variable {I : Type 1} [Category.{0} I]

private def complex : (I ⥤ Cx) ⥤ CochainComplex (I ⥤ ModH) ℤ where
  obj F := {
    X := fun i => F ⋙ HomologicalComplex.eval _ _ i
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

private theorem iso_lim [HasLimitsOfShape I ModH] [HasLimitsOfShape I Cx]
    {A B : I ⥤ Cx} (u : A ⟶ B) (e : HomotopyEquiv (complex.obj A) (complex.obj B))
    (h : e.hom = complex.map u) : IsIso ((Q).map (limMap u)) := by
  let L : (I ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let T := L.mapHomologicalComplex upZ
  let a (F : I ⥤ Cx) : limit F ≅ T.obj (complex.obj F) :=
    (limit.isLimit F).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval F)
  have hn : limMap u ≫ (a B).hom = (a A).hom ≫ T.map (complex.map u) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality u
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, ← quasiIso_iff_comp_right _ (a B).hom, hn,
    quasiIso_iff_comp_left, ← h]
  exact (L.mapHomotopyEquiv e).quasiIso_hom

private theorem replace {A B : Sm ⥤ Cx} (u : A ⟶ B) :
    ∃ (D : Sm ⥤ Cx) (a : A ⟶ D) (p : D ⟶ B) (i : B ⟶ D),
      a ≫ p = u ∧ i ≫ p = 𝟙 _ ∧ (∀ x n, Mono ((a.app x).f n)) ∧
      (∀ x, QuasiIso (p.app x)) ∧
      ∀ X : Sch, IsIso ((Q).map (limMap (Functor.whiskerLeft R(X) p))) := by
  obtain ⟨K, b, q, j, hb, hm, hj, ⟨hh⟩, -, -⟩ :=
    CochainComplex.exists_factorization_isDegreewiseSplitMono (complex.map u)
  let T := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Sm) (V := ModH) (c := upZ)
  let e : HomotopyEquiv K (complex.obj B) := ⟨q, j, hh, Homotopy.ofEq hj⟩
  refine ⟨T.obj K, T.map b, T.map q, T.map j, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.map_comp b q).symm.trans (congrArg T.map hb)
  · exact (T.map_comp j q).symm.trans ((congrArg T.map hj).trans (T.map_id _))
  · intro x n
    have := hm n
    exact ((evaluation _ ModH).obj x).map_mono (b.f n)
  · exact (HomologicalComplex.quasiIso_iff_evaluation q).mp e.quasiIso_hom
  · intro X
    have : HasLimitsOfShape X.obj.AffineEtaleᵒᵖ ModH := hasLimitsOfShape_of_essentiallySmall.{0} _ _
    let W := (Functor.whiskeringLeft _ _ ModH).obj R(X)
    exact iso_lim _ (W.mapHomotopyEquiv e) rfl

end

section
variable {I : Type 1} [Category.{0} I] [EssentiallySmall.{0} I]
  {A B C : Iᵒᵖ ⥤ Cx}

private theorem local_of_weak (J : GrothendieckTopology I)
    {u : A ⟶ B} (hu : ∀ x, QuasiIso (u.app x)) : IsLocalQuasiIso J u := by
  intro n
  let v := Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH upZ n)
  have : IsIso v := (NatTrans.isIso_iff_isIso_app _).mpr fun x => by
    have := hu x
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (u.app x) n))
  exact (J.W_iff v).mpr (Functor.map_isIso _ _)

private theorem local_comp {J : GrothendieckTopology I} {u : A ⟶ B} {v : B ⟶ C}
    (hu : IsLocalQuasiIso J u) (hv : IsLocalQuasiIso J v) : IsLocalQuasiIso J (u ≫ v) := by
  intro n
  erw [Functor.whiskerRight_comp]
  exact J.W.comp_mem _ _ (hu n) (hv n)

private theorem local_cancel {J : GrothendieckTopology I} {u : A ⟶ B} {v : B ⟶ C}
    (h : IsLocalQuasiIso J (u ≫ v)) (hv : IsLocalQuasiIso J v) : IsLocalQuasiIso J u := by
  intro n
  have e := (J.W_iff _).mp (h n)
  have := (J.W_iff _).mp (hv n)
  erw [Functor.whiskerRight_comp, Functor.map_comp, isIso_comp_right_iff] at e
  exact (J.W_iff _).mpr e

private theorem bot_weak (B : HyperModel ⊥ A) (U : Iᵒᵖ) : QuasiIso (B.unit.app U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight B.unit (HomologicalComplex.homologyFunctor ModH upZ n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (B.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private theorem extend_mono {J : GrothendieckTopology I} {u : A ⟶ B}
    (hu : IsLocalQuasiIso J u) (hm : ∀ x n, Mono ((u.app x).f n))
    (T : HyperModel J C) (v : A ⟶ T.val) (hv : IsLocalQuasiIso J v) :
    ∃ z : B ⟶ T.val, u ≫ z = v := by
  let N : HyperModel J A := { T with unit := v, isLocal := hv }
  apply ChartResolution.factor_mono u hu _ N
  intro n
  have h : Mono (Functor.whiskerRight u (HomologicalComplex.eval _ _ n)) :=
    (NatTrans.mono_iff_mono_app _).mpr fun x => hm x n
  exact (presheafToSheaf J ModH).map_mono _

private theorem mono_bot {U V : Iᵒᵖ ⥤ ModH} (u : U ⟶ V)
    (h : Mono ((presheafToSheaf ⊥ ModH).map u)) : Mono u := by
  have h₁ := isIso_toSheafify ⊥ (Presheaf.isSheaf_bot U)
  have h₂ : Mono (sheafifyMap ⊥ u) := (sheafToPresheaf _ _).map_mono _
  have : Mono (u ≫ toSheafify ⊥ V) := by rw [toSheafify_naturality]; infer_instance
  exact mono_of_mono u (toSheafify ⊥ V)

end

section
variable (M : HabiroModel) (X : Sch)

/-- Resolve the chart rule over the trivial topology with a factorization
of the prescribed étale resolution unit. -/
public theorem resolve_to_etale :
    ∃ (B : HyperModel ⊥ (chartRule X)) (d : B.val ⟶ (M.model X).val),
      B.unit ≫ d = (M.model X).unit := by
  have hb (n : ℤ) (hn : n < -1) (U : X.obj.AffineEtaleᵒᵖ) :
      IsZero (((chartRule X).obj U).X n) := by
    let K := (totalComplex habiroData ((R(X)).obj U)).extend ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
    exact (cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn
  obtain ⟨B, hm⟩ := ChartResolution.resolve_mono ⊥ (chartRule X) (-1) hb
  refine ⟨B, ChartResolution.factor_mono B.unit (local_of_weak (Scheme.AffineEtale.topology X.obj) (bot_weak B)) ?_ (M.model X)⟩
  intro n
  have := mono_bot _ (hm n)
  exact (presheafToSheaf (Scheme.AffineEtale.topology X.obj) ModH).map_mono _

end

local notation "Sp" => TaylorNatural.smoothSpec.rightOp
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Z" => (Descent.smoothSchemes.ι.op ⋙ Comparison.globalAlgebra) ⋙ Ev
local notation "A₀" => habiroAlgebraFunctor ⋙ Ev
local notation "ιD" => DerivedCategory.Plus.ι
local notation "res(" X ")" => Functor.obj (Functor.whiskeringLeft _ _ Cx) R(X)

private def alpha : (A₀) ⟶ (Sp) ⋙ Z := Functor.whiskerRight Comparison.affineMap Ev

private def beta : (A₀) ⟶ habiroCohomologyComplex :=
  habiroAlgebraToAlternating ≫ habiroCohomologyComplexUnit

private theorem alpha_weak (x : Sm) : QuasiIso (alpha.app x) := Comparison.affineMap_weak x

private theorem beta_weak (x : Sm) : QuasiIso (beta.app x) :=
  quasiIso_comp _ _ (hφ := quasiIso_habiroAlgebraToAlternating x)
    (hφ' := Comparison.actual_unit x)

/-- Map a section to the limit of a diagram on affine étale charts. -/
@[expose] public def lift (F : Schᵒᵖ ⥤ Cx) (X : Sch)
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : R(X) ⋙ (Sp) ⋙ F ⟶ V) :
    F.obj (op X) ⟶ limit V := by
  let c : (Functor.const X.obj.AffineEtaleᵒᵖ).obj (F.obj (op X)) ⟶ R(X) ⋙ (Sp) ⋙ F :=
    { app := fun U => F.map (ObjectProperty.homMk U.unop.hom).op
      naturality := fun U V f => by
        erw [Functor.const_obj_map, Category.id_comp, ← F.map_comp]
        exact congrArg F.map (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
          (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w f.unop).symm)) }
  exact limit.lift V ⟨_, c ≫ l⟩

private theorem lift_π (F : Schᵒᵖ ⥤ Cx) (X : Sch)
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : R(X) ⋙ (Sp) ⋙ F ⟶ V) (U : X.obj.AffineEtaleᵒᵖ) :
    lift F X l ≫ limit.π V U =
      F.map (ObjectProperty.homMk U.unop.hom).op ≫ l.app U :=
  limit.lift_π _ _

private theorem lift_comp (F : Schᵒᵖ ⥤ Cx) (X : Sch)
    {V W : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : R(X) ⋙ (Sp) ⋙ F ⟶ V) (d : V ⟶ W) :
    lift F X (l ≫ d) = lift F X l ≫ limMap d := by
  apply limit.hom_ext
  intro U
  rw [lift_π, NatTrans.comp_app, Category.assoc, limMap_π, ← Category.assoc (lift F X l), lift_π, Category.assoc]

private theorem lift_pre {F G : Schᵒᵖ ⥤ Cx} (u : F ⟶ G) (X : Sch)
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : R(X) ⋙ (Sp) ⋙ G ⟶ V) :
    u.app (op X) ≫ lift G X l =
      lift F X ((res(X)).map (Functor.whiskerLeft (Sp) u) ≫ l) := by
  apply limit.hom_ext
  intro U
  erw [Category.assoc, lift_π, ← Category.assoc, ← u.naturality, Category.assoc, lift_π]
  rfl

section
variable (X : Sch) (b : (R(X) ⋙ (Sp) ⋙ Z) ⋙ Q ≅ chartRule X ⋙ Q)

private theorem section_iso (B : HyperModel ⊥ (chartRule X))
    (z : R(X) ⋙ (Sp) ⋙ Z ⟶ B.val)
    (hz : ∀ U, (Q).map (z.app U) = b.hom.app U ≫ (Q).map (B.unit.app U)) :
    IsIso ((Q).map (lift (Z) X z)) := by
  obtain ⟨n, hn⟩ := B.bounded
  have hw (U) : QuasiIso (z.app U) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hz]
    exact IsIso.comp_isIso' (by infer_instance)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (bot_weak B U))
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (Comparison.Replacement.injective_iff (equivSmallModel.{0} X.obj.AffineEtale).symm.op
    (Comparison.restrict Comparison.globalAlgebra X) z hw n hn
    (fun i => (sheafBotEquivalence (C := X.obj.AffineEtale) ModH).functor.injective_obj_of_injective
      (B.injective i))
    _ (limit.isLimit B.val) _ (lift_π (Z) X z)).mp (Comparison.chart_descent X)

private def projectionAt (U : X.obj.AffineEtale) :
    (Q).obj ((Z).obj (op X)) ⟶ (Q).obj ((chartRule X).obj (op U)) :=
  (Q).map ((Z).map (ObjectProperty.homMk U.hom).op) ≫ b.hom.app (op U)

private theorem section_fac (B : HyperModel ⊥ (chartRule X))
    (z : R(X) ⋙ (Sp) ⋙ Z ⟶ B.val)
    (hz : ∀ U, (Q).map (z.app U) = b.hom.app U ≫ (Q).map (B.unit.app U))
    (U : X.obj.AffineEtale) :
    projectionAt X b U ≫ (Q).map (B.unit.app (op U)) =
      (Q).map (lift (Z) X z) ≫ (Q).map (limit.π B.val (op U)) := by
  erw [projectionAt, Category.assoc, ← hz, ← (Q).map_comp, ← (Q).map_comp, lift_π]

end

section
variable (M : HabiroModel) {X Y : Sch} (g : X ⟶ Y)
local notation "TY" => pairTarget g
local notation "SX" => pairSource g

private theorem natural {F : Schᵒᵖ ⥤ Cx} {D : Sm ⥤ Cx} (j : (Sp) ⋙ F ⟶ D)
    (l : ∀ W : Sch, R(W) ⋙ D ⟶ (M.model W).val)
    (a : (A₀) ⟶ D) (ha : IsLocalQuasiIso (Scheme.AffineEtale.topology Y.obj) ((res(Y)).map a))
    (hl : ∀ W, (res(W)).map a ≫ l W = (res(W)).map beta ≫ (M.model W).unit) :
    (Q).map (F.map g.op) ≫ (Q).map (lift F X ((res(X)).map j ≫ l X)) =
      (Q).map (lift F Y ((res(Y)).map j ≫ l Y)) ≫ M.pullback g := by
  let s := Functor.whiskerRight (pairRingMap g) D ≫ Functor.whiskerLeft (SX) (l X)
  let t := Functor.whiskerLeft (TY) (l Y) ≫ M.pull g
  have h : Functor.whiskerLeft (TY) ((res(Y)).map a) ≫ s =
      Functor.whiskerLeft (TY) ((res(Y)).map a) ≫ t := by
    apply NatTrans.ext
    funext p
    let u := (pairRingMap g).app p
    have ex := NatTrans.congr_app (hl X) ((SX).obj p)
    have ey := NatTrans.congr_app (hl Y) ((TY).obj p)
    erw [NatTrans.comp_app, NatTrans.comp_app] at ex ey
    erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      ← Category.assoc, ← a.naturality u, Category.assoc, ex,
      ← Category.assoc _ _ ((M.pull g).app p), ey, Category.assoc _ ((M.model Y).unit.app _),
      M.unit_pull_app, ← Category.assoc _ (habiroCohomologyComplex.map u), ← beta.naturality u,
      Category.assoc]
    rfl
  let q := limit.pre (M.model X).val (SX)
  let r := lift F Y ((res(Y)).map j)
  let left := F.map g.op ≫ lift F X ((res(X)).map j ≫ l X)
  let right := lift F Y ((res(Y)).map j ≫ l Y) ≫ M.pullbackComplex g
  have hs : left ≫ q = r ≫ limit.pre _ (TY) ≫ limMap s := by
    apply limit.hom_ext
    intro p
    let u := (pairRingMap g).app p
    let w : op Y ⟶ (Sp).obj ((R(Y)).obj ((TY).obj p)) := (ObjectProperty.homMk
      ((TY).obj p).unop.hom).op
    have eq : g.op ≫ (ObjectProperty.homMk ((SX).obj p).unop.hom).op =
        w ≫ (Sp).map u := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (pairArrow_over g p).symm)
    erw [Category.assoc, limit.pre_π, Category.assoc, lift_π, ← Category.assoc,
      ← F.map_comp, eq, F.map_comp, Category.assoc, NatTrans.comp_app,
      ← Category.assoc (F.map ((Sp).map u)), j.naturality u, Category.assoc,
      Category.assoc r, Category.assoc (limit.pre _ _), limMap_π, limit.pre_π_assoc, ← Category.assoc r, lift_π, Category.assoc]
    rfl
  have ht : right ≫ q = r ≫ limit.pre _ (TY) ≫ limMap t := by
    apply limit.hom_ext
    intro p
    erw [Category.assoc, limit.pre_π, Category.assoc, M.pullbackComplex_π,
      ← Category.assoc, lift_π, NatTrans.comp_app, Category.assoc, Category.assoc,
      Category.assoc r, Category.assoc (limit.pre _ _), limMap_π, limit.pre_π_assoc, ← Category.assoc r, lift_π, Category.assoc]
    rfl
  have : IsIso q := pairSections_isIso g (M.model X)
  have he := cancel_pairs g _ ha s t h
  apply (cancel_mono ((Q).map q)).mp
  change ((Q).map _ ≫ (Q).map _) ≫ _ = ((Q).map _ ≫ (Q).map (M.pullbackComplex g)) ≫ _
  erw [← (Q).map_comp, ← (Q).map_comp, hs, ← (Q).map_comp (lift _ _ _),
    ← (Q).map_comp, ht, (Q).map_comp r, (Q).map_comp r, he]

end

section
variable {P : Sm ⥤ Cx} (a : (A₀) ⟶ P) (p : P ⟶ (Sp) ⋙ Z) (i : (Sp) ⋙ (Z) ⟶ P)

private theorem raw (ha : a ≫ p = alpha) (hi : i ≫ p = 𝟙 _)
    (hm : ∀ x n, Mono ((a.app x).f n)) (hp : ∀ x, QuasiIso (p.app x))
    (X : Sch) (b : (R(X) ⋙ (Sp) ⋙ Z) ⋙ Q ≅ chartRule X ⋙ Q)
    (hb : ∀ U, (Q).map (alpha.app ((R(X)).obj U)) ≫ b.hom.app U =
      (Q).map (beta.app ((R(X)).obj U)))
    (B : HyperModel ⊥ (chartRule X)) :
    ∃ z : R(X) ⋙ P ⟶ B.val,
      (res(X)).map a ≫ z = (res(X)).map beta ≫ B.unit ∧
      (∀ U, QuasiIso (z.app U)) ∧
      ∀ U, (Q).map (((res(X)).map i ≫ z).app U) =
        b.hom.app U ≫ (Q).map (B.unit.app U) := by
  have hw (x) : QuasiIso (a.app x) := by
    have := hp x
    rw [← quasiIso_iff_comp_right _ (p.app x), ← NatTrans.comp_app, ha]
    exact alpha_weak x
  obtain ⟨z, hz⟩ := extend_mono (u := (res(X)).map a)
    (local_of_weak ⊥ fun _ => hw _) (fun _ => hm _) B ((res(X)).map beta ≫ B.unit)
    (local_comp (local_of_weak ⊥ fun _ => beta_weak _) B.isLocal)
  refine ⟨z, hz, fun U => ?_, fun U => ?_⟩
  · have : QuasiIso (((res(X)).map a).app U) := hw _
    erw [← quasiIso_iff_comp_left (((res(X)).map a).app U), ← NatTrans.comp_app, hz,
      NatTrans.comp_app]
    exact quasiIso_comp _ _ (hφ := beta_weak _) (hφ' := bot_weak B _)
  · let x := (R(X)).obj U
    have hp' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hp x)
    have he : (Q).map (p.app x) ≫ (Q).map (i.app x) = 𝟙 _ := by
      apply (cancel_mono ((Q).map (p.app x))).mp
      rw [Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app, hi, NatTrans.id_app,
        (Q).map_id, Category.comp_id, Category.id_comp]
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (alpha_weak x)
    apply (cancel_epi ((Q).map (alpha.app x))).mp
    rw [← Category.assoc _ (b.hom.app U), hb, ← ha, NatTrans.comp_app, Functor.map_comp,
      NatTrans.comp_app, Functor.map_comp]
    erw [Category.assoc, ← Category.assoc ((Q).map (p.app x)), he, Category.id_comp,
      ← (Q).map_comp, ← (Q).map_comp]
    exact congrArg (Q).map (NatTrans.congr_app hz U)

private theorem lift_eq {F : Schᵒᵖ ⥤ Cx} (u : (Z) ⟶ F)
    {D : Sm ⥤ Cx} (k : P ⟶ D) (q : D ⟶ (Sp) ⋙ F) (j : (Sp) ⋙ F ⟶ D)
    (hi : i ≫ p = 𝟙 _) (hk : k ≫ q = p ≫ Functor.whiskerLeft (Sp) u) (hj : j ≫ q = 𝟙 _)
    (X : Sch) (hq : IsIso ((Q).map (limMap ((res(X)).map q))))
    {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx} (l : R(X) ⋙ D ⟶ V) :
    (Q).map (u.app (op X)) ≫ (Q).map (lift F X ((res(X)).map j ≫ l)) =
      (Q).map (lift (Z) X ((res(X)).map i ≫ (res(X)).map k ≫ l)) := by
  let T := (res(X)) ⋙ lim ⋙ Q
  have h : T.map (Functor.whiskerLeft (Sp) u ≫ j) = T.map (i ≫ k) := by
    have : IsIso (T.map q) := hq
    apply (cancel_mono (T.map q)).mp
    rw [← T.map_comp, ← T.map_comp, Category.assoc, hj, Category.comp_id, Category.assoc, hk,
      ← Category.assoc, hi, Category.id_comp]
  let w := lift (Z) X (𝟙 _)
  have hl (v : (Sp) ⋙ (Z) ⟶ D) :
      (Q).map (lift (Z) X ((res(X)).map v ≫ l)) = (Q).map w ≫ T.map v ≫ (Q).map (limMap l) := by
    rw [lift_comp, Functor.map_comp]
    have e : lift (Z) X ((res(X)).map v) = w ≫ limMap ((res(X)).map v) := by
      simpa only [Category.id_comp] using lift_comp (Z) X (𝟙 _) ((res(X)).map v)
    rw [e, Functor.map_comp, Category.assoc]
    rfl
  rw [← Functor.map_comp, lift_pre, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, hl, hl, h]

end

section
variable {P D : Sm ⥤ Cx} (a : (A₀) ⟶ P) (p : P ⟶ (Sp) ⋙ Z) (i : (Sp) ⋙ (Z) ⟶ P)
  {F : Schᵒᵖ ⥤ Cx} (u : (Z) ⟶ F) (k : P ⟶ D) (q : D ⟶ (Sp) ⋙ F) (j : (Sp) ⋙ F ⟶ D)
  (X : Sch)

private theorem point_eq (hi : i ≫ p = 𝟙 _) (hk : k ≫ q = p ≫ Functor.whiskerLeft (Sp) u)
    (hj : j ≫ q = 𝟙 _) (hq : ∀ x, QuasiIso (q.app x)) (B : HyperModel ⊥ (chartRule X))
    (M : HabiroModel) (d : B.val ⟶ (M.model X).val) (hd : B.unit ≫ d = (M.model X).unit)
    (b : (R(X) ⋙ (Sp) ⋙ Z) ⋙ Q ≅ chartRule X ⋙ Q)
    (z : R(X) ⋙ P ⟶ B.val) (l : R(X) ⋙ D ⟶ (M.model X).val)
    (hl : (res(X)).map k ≫ l = z ≫ d)
    (hz : ∀ U, (Q).map (((res(X)).map i ≫ z).app U) = b.hom.app U ≫ (Q).map (B.unit.app U))
    (U : X.obj.AffineEtaleᵒᵖ) :
    (Q).map ((Functor.whiskerLeft (R(X) ⋙ Sp) u).app U) ≫
      (Q).map (((res(X)).map j ≫ l).app U) =
        b.hom.app U ≫ (Q).map ((M.model X).unit.app U) := by
  let T := (res(X)) ⋙ (evaluation _ Cx).obj U ⋙ Q
  have h : T.map (Functor.whiskerLeft (Sp) u ≫ j) = T.map (i ≫ k) := by
    have : IsIso (T.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hq _)
    apply (cancel_mono (T.map q)).mp
    rw [← T.map_comp, ← T.map_comp, Category.assoc, hj, Category.comp_id, Category.assoc, hk,
      ← Category.assoc, hi, Category.id_comp]
  have e : (res(X)).map (i ≫ k) ≫ l = ((res(X)).map i ≫ z) ≫ d := by
    erw [Functor.map_comp, Category.assoc, hl, Category.assoc]
  erw [NatTrans.comp_app, Functor.map_comp, ← Category.assoc]
  change (T.map (Functor.whiskerLeft (Sp) u) ≫ T.map j) ≫ _ = _
  rw [← T.map_comp, h]
  change (Q).map (((res(X)).map (i ≫ k)).app U) ≫ _ = _
  erw [← (Q).map_comp, ← NatTrans.comp_app, e, NatTrans.comp_app, (Q).map_comp,
    hz, Category.assoc, ← (Q).map_comp, ← NatTrans.comp_app, hd]

private theorem local_k (hk : k ≫ q = p ≫ Functor.whiskerLeft (Sp) u)
    (hp : ∀ x, QuasiIso (p.app x)) (hq : ∀ x, QuasiIso (q.app x))
    (hu : IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj) (Functor.whiskerLeft (R(X) ⋙ Sp) u)) :
    IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj) ((res(X)).map k) := by
  apply local_cancel (v := (res(X)).map q) _ (local_of_weak _ fun _ => hq _)
  rw [← Functor.map_comp, hk, Functor.map_comp]
  exact local_comp (local_of_weak _ fun _ => hp _) hu

private theorem one (N : NaturalComparison) (M : HabiroModel)
    (ha : a ≫ p = alpha) (hi : i ≫ p = 𝟙 _)
    (hm : ∀ x n, Mono ((a.app x).f n)) (hp : ∀ x, QuasiIso (p.app x))
    (hk : k ≫ q = p ≫ Functor.whiskerLeft (Sp) u) (hj : j ≫ q = 𝟙 _)
    (hkm : ∀ x n, Mono ((k.app x).f n)) (hq : ∀ x, QuasiIso (q.app x))
    (hlq : IsIso ((Q).map (limMap ((res(X)).map q))))
    (b : (R(X) ⋙ (Sp) ⋙ Z) ⋙ Q ≅ chartRule X ⋙ Q)
    (hb : ∀ U, (Q).map (alpha.app ((R(X)).obj U)) ≫ b.hom.app U =
      (Q).map (beta.app ((R(X)).obj U)))
    (hu : IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj) (Functor.whiskerLeft (R(X) ⋙ Sp) u)) :
    ∃ (c : (Q).obj ((Z).obj (op X)) ≅ (ιD).obj (cohomology X))
      (l : R(X) ⋙ D ⟶ (M.model X).val),
      IsChartProjection X (fun U => c.inv ≫ projectionAt X b U) ∧
      (∀ U, (Q).map ((Functor.whiskerLeft (R(X) ⋙ Sp) u).app U) ≫
        (Q).map (((res(X)).map j ≫ l).app U) = b.hom.app U ≫ (Q).map ((M.model X).unit.app U)) ∧
      (Q).map (u.app (op X)) ≫ (Q).map (lift F X ((res(X)).map j ≫ l)) =
        c.hom ≫ siteToEtale N M X ∧
      (res(X)).map (a ≫ k) ≫ l = (res(X)).map beta ≫ (M.model X).unit := by
  let J := Scheme.AffineEtale.topology X.obj
  obtain ⟨B, d, hd⟩ := resolve_to_etale M X
  obtain ⟨z, hz, hzw, hzb⟩ := raw a p i ha hi hm hp X b hb B
  have hdloc : IsLocalQuasiIso J d := by
    intro n
    have e := (J.W_iff _).mp ((show IsLocalQuasiIso J (B.unit ≫ d) from hd.symm ▸
      (M.model X).isLocal) n)
    have := (J.W_iff _).mp (local_of_weak J (bot_weak B) n)
    erw [Functor.whiskerRight_comp, Functor.map_comp, isIso_comp_left_iff] at e
    exact (J.W_iff _).mpr e
  obtain ⟨l, hl⟩ := extend_mono (local_k p u k q X hk hp hq hu) (fun _ => hkm _)
    (M.model X) (z ≫ d) (local_comp (local_of_weak J hzw) hdloc)
  obtain ⟨c, hc, he⟩ := site N M X B d hd (projectionAt X b)
    (@asIso _ _ _ _ _ (section_iso X b B _ hzb)) (section_fac X b B _ hzb) (by
      intro T
      obtain ⟨z', -, -, hz'⟩ := raw a p i ha hi hm hp X b hb T
      exact ⟨@asIso _ _ _ _ _ (section_iso X b T _ hz'), section_fac X b T _ hz'⟩)
  refine ⟨c, l, hc, point_eq p i u k q j X hi hk hj hq B M d hd b z l hl hzb, ?_, ?_⟩
  · refine (lift_eq p i u k q j hi hk hj X hlq l).trans ?_
    erw [hl, ← Category.assoc, lift_comp, Functor.map_comp]
    exact he
  · erw [Functor.map_comp, Category.assoc, hl, ← Category.assoc, hz, Category.assoc, hd]

end

/-- Paper: Complete (I.2.3.1.3), p. 63. Transport the additive comparison
along a local equivalence on charts. The common factorizations on smooth
rings serve simultaneously for every scheme and every pair of charts. -/
public theorem comparison (N : NaturalComparison) (M : HabiroModel)
    {F : Schᵒᵖ ⥤ Cx} (u : (Z) ⟶ F)
    (hu : ∀ X : Sch, IsLocalQuasiIso (Scheme.AffineEtale.topology X.obj)
      (Functor.whiskerLeft (R(X) ⋙ Sp) u))
    (b : ∀ X : Sch, (R(X) ⋙ (Sp) ⋙ Z) ⋙ Q ≅ chartRule X ⋙ Q)
    (hb : ∀ X U, (Q).map ((Ev).map (Comparison.affineMap.app ((R(X)).obj U))) ≫
      (b X).hom.app U = (Q).map (habiroAlgebraToAlternating.app ((R(X)).obj U) ≫
        habiroCohomologyComplexUnit.app ((R(X)).obj U))) :
    ∃ (c : ∀ X : Sch, (Q).obj ((Z).obj (op X)) ≅ (ιD).obj (cohomology X))
      (l : ∀ X : Sch, (R(X) ⋙ Sp) ⋙ F ⟶ (M.model X).val),
      (∀ X, IsChartProjection X (fun U => (c X).inv ≫
        (Q).map ((Z).map (ObjectProperty.homMk U.hom).op) ≫ (b X).hom.app (op U))) ∧
      (∀ X U, (Q).map ((Functor.whiskerLeft (R(X) ⋙ Sp) u).app U) ≫ (Q).map ((l X).app U) =
        (b X).hom.app U ≫ (Q).map ((M.model X).unit.app U)) ∧
      (∀ X, (Q).map (u.app (op X)) ≫ (Q).map (lift F X (l X)) =
        (c X).hom ≫ siteToEtale N M X) ∧
      (∀ {X Y : Sch} (g : X ⟶ Y), (Q).map (F.map g.op) ≫ (Q).map (lift F X (l X)) =
        (Q).map (lift F Y (l Y)) ≫ M.pullback g) := by
  obtain ⟨P, a, p, i, ha, hi, hm, hp, -⟩ := replace alpha
  obtain ⟨D, k, q, j, hk, hj, hkm, hq, hlq⟩ := replace (p ≫ Functor.whiskerLeft (Sp) u)
  choose c l hc hl he hcompat using fun X =>
    one a p i u k q j X N M ha hi hm hp hk hj hkm hq (hlq X) (b X) (hb X) (hu X)
  refine ⟨c, fun X => (res(X)).map j ≫ l X, hc, hl, he, ?_⟩
  intro X Y g
  apply natural M g j l (a ≫ k) _ hcompat
  rw [Functor.map_comp]
  apply local_comp _ (local_k p u k q Y hk hp hq (hu Y))
  apply local_cancel (v := (res(Y)).map p) _ (local_of_weak _ fun _ => hp _)
  rw [← Functor.map_comp, ha]
  exact local_of_weak _ fun _ => alpha_weak _

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Paired
