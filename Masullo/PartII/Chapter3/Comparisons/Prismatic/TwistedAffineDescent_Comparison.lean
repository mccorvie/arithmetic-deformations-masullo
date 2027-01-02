module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Injective
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Limit
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Model
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Derived sections as a derived limit over a local family of charts

Complete, Theorem II.3.8.2.1, p. 208 (TeX 17242–17261); BS Construction 4.4, p. 37.

We use the coherent section diagram on all formal étale charts (`sectionDiagram_deltaEtPre`) and
étale descent (`bs_4_4_etale_descent`). On a model by injective étale sheaves the derived limit over
the family is the ordinary limit of sections, which is the module of global sections by the sheaf
condition. This gives `isIso_toRlim`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.ChartSite
open DerivedCategory SectionModels OpenDescent

attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section Square

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

private theorem pos_square (F : A ⥤ C) [F.Additive] (G : B ⥤ C) [G.Additive]
    (L : A ⥤ B) [L.Additive] (t : F ⟶ L ⋙ G)
    {K : CochainComplex A ℕ} {T : CochainComplex B ℕ} {S : CochainComplex C ℕ}
    (w : T ⟶ (mc L).obj K) (x : S ⟶ (mc F).obj K) (y : S ⟶ (mc G).obj T)
    (h : ∀ n, y.f n ≫ G.map (w.f n) = x.f n ≫ t.app (K.X n)) :
    posAfter G y ≫ G.mapCochainComplexPlus.map (posAfter L w) =
      posAfter F x ≫ t.mapCochainComplexPlus.app (pos K) := by
  apply ObjectProperty.hom_ext
  change extendAfter G y ≫ (G.mapHomologicalComplex (.up ℤ)).map (extendAfter L w) =
    extendAfter F x ≫ (t.mapHomologicalComplex (.up ℤ)).app (K.extend emb)
  apply SectionModels.ext_nat
  intro n
  have h1 : (extendAfter G y).f (n : ℤ) ≫ G.map (T.extendXIso emb (i := n) rfl).hom =
    (S.extendXIso emb (i := n) rfl).hom ≫ y.f n := extendAfter_f G y n
  have h2 : (extendAfter L w).f (n : ℤ) ≫ L.map (K.extendXIso emb (i := n) rfl).hom =
    (T.extendXIso emb (i := n) rfl).hom ≫ w.f n := extendAfter_f L w n
  have h3 : (extendAfter F x).f (n : ℤ) ≫ F.map (K.extendXIso emb (i := n) rfl).hom =
    (S.extendXIso emb (i := n) rfl).hom ≫ x.f n := extendAfter_f F x n
  rw [← cancel_mono (G.map (L.map (K.extendXIso emb (i := n) rfl).hom))]
  calc _ = (extendAfter G y).f (n : ℤ) ≫ G.map ((extendAfter L w).f (n : ℤ) ≫
        L.map (K.extendXIso emb (i := n) rfl).hom) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _).symm)
    _ = ((extendAfter G y).f (n : ℤ) ≫ G.map (T.extendXIso emb (i := n) rfl).hom) ≫
        G.map (w.f n) := by rw [h2, G.map_comp, Category.assoc]
    _ = ((extendAfter F x).f (n : ℤ) ≫ F.map (K.extendXIso emb (i := n) rfl).hom) ≫
        t.app (K.X n) := by rw [h1, h3, Category.assoc, Category.assoc, h]
    _ = (extendAfter F x).f (n : ℤ) ≫ t.app ((K.extend emb).X n) ≫
        G.map (L.map (K.extendXIso emb (i := n) rfl).hom) := by
        rw [Category.assoc, t.naturality]; rfl
    _ = _ := (Category.assoc _ _ _).symm

private theorem paste {A₀ A₁ L₀ L₁ E₀ E₁ : A} {a : A₀ ⟶ L₀} {m : L₀ ⟶ L₁}
    {q' : L₁ ⟶ E₁} {q : L₀ ⟶ E₀} {e : E₀ ⟶ E₁} {d : A₀ ⟶ A₁} {b : A₁ ⟶ L₁} {r : A₀ ⟶ E₀}
    {r' : A₁ ⟶ E₁} (h₁ : m ≫ q' = q ≫ e) (h₂ : a ≫ q = r) (h₃ : b ≫ q' = r')
    (h : r ≫ e = d ≫ r') : (a ≫ m) ≫ q' = (d ≫ b) ≫ q' := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, h, Category.assoc, h₃]

private theorem posAfter_iso (F : A ⥤ B) [F.Additive] {K : CochainComplex B ℕ}
    {L : CochainComplex A ℕ} (f : K ⟶ (mc F).obj L) [IsIso f] : IsIso (posAfter F f) := by
  have : IsIso ((CochainComplex.Plus.ι _).map (posAfter F f)) :=
    IsIso.comp_isIso' (((emb).extendFunctor _).map_isIso f)
      (inferInstanceAs (IsIso (HomologicalComplex.mapExtendIso F L emb).inv))
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)

end Square

section Derived

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]

/-- Combine the comparison of complexes with the strict square of models. -/
private theorem isIso_model (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : B ⥤ C) [G.Additive]
    (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (t : F ⟶ L ⋙ G)
    {K : CochainComplex A ℕ} {K' : CochainComplex.Plus A} (e : Plus.Q.obj (pos K) ≅ Plus.Q.obj K')
    (h₁ : ∀ n, Injective (L.obj (K'.obj.X n))) (h₂ : ∀ n, IsIso (t.app (K'.obj.X n)))
    {T : CochainComplex B ℕ} {S : CochainComplex C ℕ}
    (w : T ⟶ (mc L).obj K) [IsIso w] (x : S ⟶ (mc F).obj K) [IsIso x] (y : S ⟶ (mc G).obj T)
    (h : ∀ n, y.f n ≫ G.map (w.f n) = x.f n ≫ t.app (K.X n)) :
    IsIso (Plus.Q.map (posAfter G y) ≫ G.rightDerivedFunctorPlusUnit.app (pos T)) := by
  have h3 : IsIso (Plus.Q.map (t.mapCochainComplexPlus.app (pos K)) ≫
      G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj (pos K))) :=
    isIso_compare F G L t e (fun n => by
      have := h₁ n
      exact G.rightAcyclic_of_injective _) h₂
  have sq := pos_square F G L t w x y h
  have h4 : IsIso (posAfter F x) := posAfter_iso F x
  have h5 : IsIso (posAfter L w) := posAfter_iso L w
  have h6 := G.rightDerivedFunctorPlus.map_isIso (Plus.Q.map (posAfter L w))
  rw [← isIso_comp_right_iff _ (G.rightDerivedFunctorPlus.map (Plus.Q.map (posAfter L w)))]
  have e1 := G.rightDerivedFunctorPlusUnit.naturality (posAfter L w)
  have e2 : (Plus.Q.map (posAfter G y) ≫ G.rightDerivedFunctorPlusUnit.app (pos T)) ≫
      G.rightDerivedFunctorPlus.map (Plus.Q.map (posAfter L w)) =
      Plus.Q.map (posAfter F x) ≫ Plus.Q.map (t.mapCochainComplexPlus.app (pos K)) ≫
        G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj (pos K)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e1.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    exact (Plus.Q.map_comp _ _).symm.trans ((congrArg Plus.Q.map sq).trans (Plus.Q.map_comp _ _))
  rw [e2]
  exact IsIso.comp_isIso' (Plus.Q.map_isIso _) h3

end Derived

namespace FormalEt

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)

/-- The whole formal scheme is the final chart. -/
def wholeTerminal : IsTerminal (whole X) :=
  IsTerminal.ofUniqueHom (fun V => ⟨V.hom, Category.comp_id _⟩) fun _ m =>
    Hom.ext ((Category.comp_id _).symm.trans m.w)

/-- The structure map of a chart is its map to the terminal chart. -/
theorem wholeTerminal_left (V : FormalEt X) : ((wholeTerminal X).from V).left = V.hom :=
  (Category.comp_id _).symm.trans ((wholeTerminal X).from V).w

end FormalEt

section Family

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)
  {D : Type (u + 1)} [SmallCategory D] (W : D ⥤ FormalEt X)

/-- The structure maps of a diagram of charts to the whole target. -/
@[expose] def chartCone : (Functor.const Dᵒᵖ).obj (op X) ⟶ W.op ⋙ (forgetEt X).op where
  app d := (W.obj d.unop).hom.op
  naturality d e f := by
    refine (Category.id_comp _).trans ?_
    exact congrArg Quiver.Hom.op (W.map f.unop).w.symm

section Restrict

variable {P} (R : Type u) [CommRing R]

/-- Restrict presheaves on charts to a diagram of charts. -/
private def restrictAlong : ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} R) ⥤ (Dᵒᵖ ⥤ ModuleCat.{u + 1} R) :=
  (Functor.whiskeringLeft Dᵒᵖ (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} R)).obj W.op

private instance restrictAlong_additive : (restrictAlong X W R).Additive where
  map_add := by intros; rfl

private instance restrictAlong_limits : PreservesFiniteLimits (restrictAlong X W R) :=
  inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft Dᵒᵖ (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} R)).obj W.op))

private instance restrictAlong_colimits : PreservesFiniteColimits (restrictAlong X W R) :=
  inferInstanceAs (PreservesFiniteColimits
    ((Functor.whiskeringLeft Dᵒᵖ (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} R)).obj W.op))

private def globalCone (M : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} R) :
    Cone ((restrictAlong X W R).obj M) where
  pt := M.obj (op (FormalEt.whole X))
  π :=
    { app := fun d => M.map ((FormalEt.wholeTerminal X).from (W.obj d.unop)).op
      naturality := fun d e f => by
        refine (Category.id_comp _).trans ?_
        change _ = M.map _ ≫ M.map (W.map f.unop).op
        rw [← M.map_comp, ← op_comp]
        exact congrArg (fun g => M.map (Quiver.Hom.op g)) ((FormalEt.wholeTerminal X).hom_ext _ _) }

private def globalRestrict : (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} R)).obj
    (op (FormalEt.whole X)) ⟶ restrictAlong X W R ⋙ lim where
  app M := limit.lift _ (globalCone X W R M)
  naturality M N f := by
    refine limit.hom_ext fun d => ?_
    change (f.app _ ≫ limit.lift _ (globalCone X W R N)) ≫ limit.π _ d =
      (limit.lift _ (globalCone X W R M) ≫ limMap ((restrictAlong X W R).map f)) ≫ limit.π _ d
    exact (paste (limMap_π ((restrictAlong X W R).map f) d) (limit.lift_π (globalCone X W R M) d)
      (limit.lift_π (globalCone X W R N) d) (f.naturality _)).symm

private theorem globalRestrict_π (M : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} R) (d : Dᵒᵖ) :
    (globalRestrict X W R).app M ≫ limit.π ((restrictAlong X W R).obj M) d =
      M.map ((FormalEt.wholeTerminal X).from (W.obj d.unop)).op :=
  limit.lift_π _ _

/-- The sheaf condition computes sections on the whole target as compatible families. -/
private theorem globalRestrict_iso (hW : IsLocalFamily (JEt X) W)
    (M : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} R) (hM : Presieve.IsSheaf (JEt X) (M ⋙ forget _)) :
    IsIso ((globalRestrict X W R).app M) := by
  let N := (restrictAlong X W R).obj M
  have hπ (d : D) (x : M.obj (op (FormalEt.whole X))) :
      limit.π N (op d) ((globalRestrict X W R).app M x) =
        M.map ((FormalEt.wholeTerminal X).from (W.obj d)).op x :=
    ConcreteCategory.congr_hom (globalRestrict_π X W R M (op d)) x
  have compat (y : (limit N : ModuleCat.{u + 1} R)) {d e : D} (a : d ⟶ e) :
      M.map (W.map a).op (limit.π N (op e) y) = limit.π N (op d) y :=
    ConcreteCategory.congr_hom (limit.w N a.op) y
  have glue (y : (limit N : ModuleCat.{u + 1} R)) :=
    existsUnique_glue hW (M ⋙ forget _) hM (FormalEt.wholeTerminal X)
      (fun d => limit.π N (op d) y) (compat y)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x x' h
    refine (glue ((globalRestrict X W R).app M x)).unique (fun d => (hπ d x).symm) fun d => ?_
    exact (hπ d x').symm.trans (congrArg (ConcreteCategory.hom (limit.π N (op d))) h.symm)
  · intro y
    obtain ⟨x, hx, -⟩ := glue y
    refine ⟨x, Concrete.limit_ext N _ _ fun d => ?_⟩
    exact (hπ d.unop x).trans (hx d.unop)

end Restrict

private theorem isLocal_iso {B D : Type*} [Category* B] [Abelian B] [Category* D] [Abelian D]
    {L : B ⥤ D} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {K M : DerivedCategory B} (e : K ≅ M) (h : IsLocalComplex L M) : IsLocalComplex L K := by
  intro T hT g
  rw [← cancel_mono e.hom, h T hT (g ≫ e.hom), zero_comp]

/-- The section diagram on all charts has a model by injective étale sheaves. -/
private theorem sheaf_model (hX : SmoothPadic P X) :
    ∃ I : CochainComplex.Plus (Sheaf (JEt X) (ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))),
      (∀ n, Injective (I.obj.X n)) ∧
      Nonempty (sectionDiagram P (forgetEt X).op ≅
        Plus.Q.obj ((lowerDiagFunctor P.obj.carrier).mapCochainComplexPlus.obj
          ((sheafToPresheaf (JEt X) _).mapCochainComplexPlus.obj I))) := by
  obtain ⟨θ, -⟩ := sectionDiagram_deltaEtPre P X
  have hd := bs_4_4_etale_descent P X hX
  let Δ := (sliceSections X (ULift.{u + 1} P.obj.carrier)).rightDerivedFunctorPlus.obj
    (Plus.Q.obj (inDegreeZero (deltaO P X)))
  have := Localization.essSurj (Plus.Q (C := (FormalEt X)ᵒᵖ ⥤
    ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))) (CochainComplex.Plus.quasiIso _)
  let K := Plus.Q.objPreimage Δ
  let e : Plus.Q.obj K ≅ Δ := Plus.Q.objObjPreimageIso Δ
  have hK : IsLocalComplex (presheafToSheaf (JEt X)
      (ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))) (Q.obj K.obj) :=
    isLocal_iso (Plus.ι.mapIso e) hd
  obtain ⟨I, hI, ⟨f⟩⟩ := injective_model (sheafificationAdjunction (JEt X) _) K hK
  refine ⟨I, hI, ⟨?_⟩⟩
  let T := lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier
  let θ' : sectionDiagram P (forgetEt X).op ≅ T.mapDerivedCategoryPlus.obj Δ :=
    ObjectProperty.isoMk _ θ
  exact θ' ≪≫ T.mapDerivedCategoryPlus.mapIso (e.symm ≪≫ f) ≪≫
    (plusFactors T).app _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208; BS Construction 4.4, p. 37. Derived sections over a
smooth target are the derived limit of the derived sections over a local family of étale charts.
The hypothesis `hflat` holds as soon as the charts are pulled back from a locally directed family
of open subsets. -/
theorem isIso_toRlim (hX : SmoothPadic P X) (hW : IsLocalFamily (JEt X) W)
    (hflat : ∀ I : (FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier),
      Injective I → Presieve.IsSheaf (JEt X) (I ⋙ forget _) → Injective (W.op ⋙ I)) :
    IsIso (toRlim P (W.op ⋙ (forgetEt X).op) X (chartCone P X W)) := by
  let R := P.obj.carrier
  let V := W.op ⋙ (forgetEt X).op
  let F := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} R)).obj (op (FormalEt.whole X))
  let L := restrictAlong X W R
  let G : (Dᵒᵖ ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R := lim
  let t : F ⟶ L ⋙ G := globalRestrict X W R
  let S := sectionComplex P (forgetEt X).op
  let T := sectionComplex P V
  let w : T ≅ (mc L).obj S := HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
  let x := (evalSectionComplexIso P (forgetEt X).op (op (FormalEt.whole X))).inv
  let y := familyComplex P V X (chartCone P X W)
  obtain ⟨I, hI, ⟨e⟩⟩ := sheaf_model P X hX
  let K' := (lowerDiagFunctor R).mapCochainComplexPlus.obj
    ((sheafToPresheaf (JEt X) (ModuleCat.{u + 1} (ULift.{u + 1} R))).mapCochainComplexPlus.obj I)
  have hs (n : ℤ) : Presieve.IsSheaf (JEt X) ((I.obj.X n).obj ⋙ forget _) := by
    have h := (I.obj.X n).property
    rwa [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type] at h
  have h1 (n : ℤ) : Injective (L.obj (K'.obj.X n)) := by
    have hi : Injective (I.obj.X n) := hI n
    exact (lowerDiagEquiv R Dᵒᵖ).symm.toAdjunction.map_injective _
      (hflat _ ((sheafificationAdjunction (JEt X) _).map_injective _ hi) (hs n))
  have h2 (n : ℤ) : IsIso (t.app (K'.obj.X n)) := globalRestrict_iso X W R hW _ (hs n)
  have h7 := isIso_model F G L t (K := S) (K' := K') e h1 h2 w.hom x y fun n => by
    refine limit.hom_ext fun d => ?_
    have e1 : (y.f n ≫ G.map (w.hom.f n)) ≫ limit.π ((mc L).obj S |>.X n) d =
        (sectionMapC P (W.obj d.unop).hom).f n := by
      refine (Category.assoc _ _ _).trans ((congrArg (y.f n ≫ ·)
        (limMap_π (w.hom.f n) d)).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ 𝟙 _) (familyComplex_π P V X (chartCone P X W) n d)).trans
        (Category.comp_id _)
    have e2 : (x.f n ≫ t.app (S.X n)) ≫ limit.π ((mc L).obj S |>.X n) d =
        (sectionMapC P ((FormalEt.wholeTerminal X).from (W.obj d.unop)).left).f n :=
      (Category.assoc _ _ _).trans ((Category.id_comp _).trans (globalRestrict_π X W R (S.X n) d))
    exact e1.trans ((congrArg (fun u => (sectionMapC P u).f n)
      (FormalEt.wholeTerminal_left X (W.obj d.unop)).symm).trans e2.symm)
  exact IsIso.comp_isIso' inferInstance (@Functor.map_isIso _ _ _ _ _ _ Plus.ι _ h7)

end Family

end Masullo.Foundations.PrismaticSite

end
end
