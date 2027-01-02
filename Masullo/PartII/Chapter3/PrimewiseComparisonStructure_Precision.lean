module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact
public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctorPullbacks
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Precision_Imports

/-!
# The comparison with the full precision diagram

Complete, Lemma II.2.1.2.1, p. 159. The cohomology of the site of charts is compared with the
derived limit over all the indices `(U, V, a, r)` at once, before any vertex is chosen. The map is
the value at `O_fac[0]` of a natural transformation of derived functors (`derivedComposite`), so it
involves no choice of a resolution or of an isomorphism. Affine acyclicity of the charts `T_i` makes
it an equivalence (`precisionComparison`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

/-! ### A composite of additive functors -/

section Unit

variable {B H : Type*} [Category* B] [Category* H] [Abelian B] [Abelian H] [EnoughInjectives B]

/-- A right derived functor is computed on a bounded below complex of injectives. -/
theorem unit_isIso_of_injective (F : B ⥤ H) [F.Additive] (I : CochainComplex.Plus B)
    (hI : ∀ n, Injective (I.obj.X n)) : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
  let L : CochainComplex (InjectiveObject B) ℤ := HomologicalComplex.liftObjectProperty _ I.obj hI
  obtain ⟨n, hn⟩ := I.property
  have hL : L.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hn
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι B).mapCochainComplexPlus.obj ⟨L, n, hL⟩)))

end Unit

section Composite

variable {B E M : Type*} [Category* B] [Category* E] [Category* M]
  [Abelian B] [Abelian E] [Abelian M] [EnoughInjectives B] [EnoughInjectives E]
  (Γ : B ⥤ M) (P : B ⥤ E) (L : E ⥤ M) [Γ.Additive] [P.Additive] [L.Additive]
  (ρ : Γ ⟶ P ⋙ L)

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

private theorem pcp_inverts :
    (CochainComplex.Plus.quasiIso B).IsInvertedBy
      (Q ⋙ R(P) ⋙ R(L)) := by
  intro K K' i hi
  have : IsIso (Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  exact Functor.map_isIso (R(P) ⋙ R(L)) _

/-- The map `RΓ ⟶ RP ⋙ RL` of derived functors induced by `Γ ⟶ P ⋙ L`, as a natural
transformation on bounded below complexes. It is characterized by `derivedComposite_fac`. -/
def derivedComposite : Q ⋙ R(Γ) ⟶ Q ⋙ R(P) ⋙ R(L) :=
  derivedDesc Γ _ (pcp_inverts P L)
    (Functor.whiskerRight ρ.mapCochainComplexPlus Q ≫
      Functor.whiskerLeft P.mapCochainComplexPlus η(L) ≫ Functor.whiskerRight η(P) R(L))

/-- Characterizing lemma for `derivedComposite`: its value on ordinary sections. -/
theorem derivedComposite_fac (K : CochainComplex.Plus B) :
    η(Γ).app K ≫ (derivedComposite Γ P L ρ).app K =
      Q.map (ρ.mapCochainComplexPlus.app K) ≫ η(L).app (P.mapCochainComplexPlus.obj K) ≫
        R(L).map (η(P).app K) :=
  NatTrans.congr_app (derivedDesc_fac Γ _ (pcp_inverts P L) _) K

/-- If `P` computes its derived functor on `K`, then `Γ ⟶ P ⋙ L` gives
`RΓ(K) ⟶ RL(P K)`. -/
@[expose] def comparisonAlong (K : CochainComplex.Plus B) (h : IsIso (η(P).app K)) :
    R(Γ).obj (Q.obj K) ⟶ R(L).obj (Q.obj (P.mapCochainComplexPlus.obj K)) :=
  (derivedComposite Γ P L ρ).app K ≫ R(L).map (inv (η(P).app K))

/-- On ordinary sections the comparison is the given map `Γ(K) ⟶ L(P K)`. -/
theorem comparisonAlong_unit (K : CochainComplex.Plus B) (h : IsIso (η(P).app K)) :
    η(Γ).app K ≫ comparisonAlong Γ P L ρ K h =
      Q.map (ρ.mapCochainComplexPlus.app K) ≫ η(L).app (P.mapCochainComplexPlus.obj K) := by
  have e := derivedComposite_fac Γ P L ρ K
  unfold comparisonAlong
  rw [← Category.assoc, e, Category.assoc, Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The comparison is natural in the complex of coefficients. -/
theorem comparisonAlong_natural {K K' : CochainComplex.Plus B} (g : K ⟶ K')
    (h : IsIso (η(P).app K)) (h' : IsIso (η(P).app K')) :
    R(Γ).map (Q.map g) ≫ comparisonAlong Γ P L ρ K' h' =
      comparisonAlong Γ P L ρ K h ≫ R(L).map (Q.map (P.mapCochainComplexPlus.map g)) := by
  have e : R(Γ).map (Q.map g) ≫ (derivedComposite Γ P L ρ).app K' =
      (derivedComposite Γ P L ρ).app K ≫ R(L).map (R(P).map (Q.map g)) :=
    (derivedComposite Γ P L ρ).naturality g
  have n : Q.map (P.mapCochainComplexPlus.map g) ≫ η(P).app K' =
      η(P).app K ≫ R(P).map (Q.map g) := η(P).naturality g
  have n' : R(P).map (Q.map g) ≫ inv (η(P).app K') =
      inv (η(P).app K) ≫ Q.map (P.mapCochainComplexPlus.map g) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, n]
  unfold comparisonAlong
  rw [← Category.assoc, e, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, n']

/-- If a quasi-isomorphism to a complex of injectives is preserved by `P`, then `P` computes its
derived functor on the source. -/
theorem unit_isIso_of_resolution {K X : CochainComplex.Plus B} (i : K ⟶ X) (hi : QuasiIso i.hom)
    (hX : IsIso (η(P).app X)) (hP : QuasiIso (P.mapCochainComplexPlus.map i).hom) :
    IsIso (η(P).app K) := by
  have h₁ : IsIso (Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  have h₂ : IsIso (Q.map (P.mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ hP
  have n : Q.map (P.mapCochainComplexPlus.map i) ≫ η(P).app X =
      η(P).app K ≫ R(P).map (Q.map i) := η(P).naturality i
  have : IsIso (η(P).app K ≫ R(P).map (Q.map i)) := n ▸ inferInstance
  exact IsIso.of_isIso_comp_right (η(P).app K) (R(P).map (Q.map i))

/-- The comparison is an isomorphism when `Γ ≃ P ⋙ L`, and `P` carries injectives to injectives. -/
theorem comparisonAlong_isIso [IsIso ρ] (hP : ∀ X, Injective X → Injective (P.obj X))
    (K : CochainComplex.Plus B) (h : IsIso (η(P).app K)) :
    IsIso (comparisonAlong Γ P L ρ K h) := by
  let X := injectiveModel K
  let i := toInjectiveModel K
  have hi : IsIso (Q.map i) := isIso_Q_toInjectiveModel K
  have hx := isIso_unit_injectiveModel P K
  have hu := isIso_unit_injectiveModel Γ K
  have hl : IsIso (η(L).app (P.mapCochainComplexPlus.obj X)) :=
    unit_isIso_of_injective L _ fun n => hP _ (injectiveModel_injective K n)
  have hr : IsIso (ρ.mapCochainComplexPlus.app X) := by
    refine ⟨(inv ρ).mapCochainComplexPlus.app X, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, IsIso.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, IsIso.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  have hX : IsIso (comparisonAlong Γ P L ρ X hx) := by
    have e := comparisonAlong_unit Γ P L ρ X hx
    have : IsIso (η(Γ).app X ≫ comparisonAlong Γ P L ρ X hx) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_left (η(Γ).app X) _
  have n := comparisonAlong_natural Γ P L ρ i h hx
  have hm : IsIso (Q.map (P.mapCochainComplexPlus.map i)) := by
    have n' : Q.map (P.mapCochainComplexPlus.map i) ≫ η(P).app X =
      η(P).app K ≫ R(P).map (Q.map i) := η(P).naturality i
    have : IsIso (Q.map (P.mapCochainComplexPlus.map i) ≫ η(P).app X) := n' ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (η(P).app X)
  have : IsIso (comparisonAlong Γ P L ρ K h ≫
      R(L).map (Q.map (P.mapCochainComplexPlus.map i))) := n ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (R(L).map (Q.map (P.mapCochainComplexPlus.map i)))

end Composite

/-! ### Change of the pair of categories -/

section Square

variable {B E B' E' M : Type*} [Category* B] [Category* E] [Category* B'] [Category* E']
  [Category* M] [Abelian B] [Abelian E] [Abelian B'] [Abelian E'] [Abelian M]
  [EnoughInjectives B] [EnoughInjectives E] [EnoughInjectives B'] [EnoughInjectives E']
  (Γ : B ⥤ M) (P : B ⥤ E) (L : E ⥤ M) [Γ.Additive] [P.Additive] [L.Additive] (ρ : Γ ⟶ P ⋙ L)
  (Γ' : B' ⥤ M) (P' : B' ⥤ E') (L' : E' ⥤ M) [Γ'.Additive] [P'.Additive] [L'.Additive]
  (ρ' : Γ' ⟶ P' ⋙ L')
  (R : B ⥤ B') (V : E ⥤ E') [R.Additive] [V.Additive]
  (s : Γ ⟶ R ⋙ Γ') (l : L ⟶ V ⋙ L') (μ : P ⋙ V ⟶ R ⋙ P')

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

/-- Naturality of the comparison `RΓ(K) ⟶ RL(P K)` in the categories. The maps `δ` and `ε` of
derived functors are only assumed to extend `s` and `l`. The proof evaluates both sides on an
injective model of `K`, where the square is the square of ordinary sections `sq`. -/
theorem comparisonAlong_square
    (sq : ∀ X, ρ.app X ≫ l.app (P.obj X) ≫ L'.map (μ.app X) = s.app X ≫ ρ'.app (R.obj X))
    (δ : Q ⋙ R(Γ) ⟶
      R.mapCochainComplexPlus ⋙ Q ⋙ R(Γ'))
    (hδ : ∀ K, η(Γ).app K ≫ δ.app K = Q.map (s.mapCochainComplexPlus.app K) ≫
      η(Γ').app (R.mapCochainComplexPlus.obj K))
    (ε : Q ⋙ R(L) ⟶
      V.mapCochainComplexPlus ⋙ Q ⋙ R(L'))
    (hε : ∀ K, η(L).app K ≫ ε.app K = Q.map (l.mapCochainComplexPlus.app K) ≫
      η(L').app (V.mapCochainComplexPlus.obj K))
    (K : CochainComplex.Plus B) (h : IsIso (η(P).app K))
    (h' : IsIso (η(P').app (R.mapCochainComplexPlus.obj K)))
    (hR : IsIso (Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K)))) :
    comparisonAlong Γ P L ρ K h ≫ ε.app (P.mapCochainComplexPlus.obj K) ≫
        R(L').map (Q.map (μ.mapCochainComplexPlus.app K)) =
      δ.app K ≫ comparisonAlong Γ' P' L' ρ' (R.mapCochainComplexPlus.obj K) h' := by
  let X := injectiveModel K
  let t := toInjectiveModel K
  let R₁ := R.mapCochainComplexPlus
  let P₁ := P.mapCochainComplexPlus
  let P₂ := P'.mapCochainComplexPlus
  let V₁ := V.mapCochainComplexPlus
  have ht : IsIso (Q.map t) := isIso_Q_toInjectiveModel K
  have hx : IsIso (η(P).app X) := isIso_unit_injectiveModel P K
  have hu : IsIso (η(Γ).app X) := isIso_unit_injectiveModel Γ K
  let ψ := R(L').map (η(P').app (R₁.obj K) ≫ R(P').map (Q.map (R₁.map t)))
  have hψ : IsIso ψ := inferInstance
  apply (cancel_mono ψ).mp
  have n₁ : η(P').app (R₁.obj K) ≫ R(P').map (Q.map (R₁.map t)) =
      Q.map (P₂.map (R₁.map t)) ≫ η(P').app (R₁.obj X) := (η(P').naturality (R₁.map t)).symm
  have n₂ : μ.mapCochainComplexPlus.app K ≫ P₂.map (R₁.map t) =
      V₁.map (P₁.map t) ≫ μ.mapCochainComplexPlus.app X :=
    (μ.mapCochainComplexPlus.naturality t).symm
  have n₃ : ε.app (P₁.obj K) ≫ R(L').map (Q.map (V₁.map (P₁.map t))) =
      R(L).map (Q.map (P₁.map t)) ≫ ε.app (P₁.obj X) := (ε.naturality (P₁.map t)).symm
  have n₄ := comparisonAlong_natural Γ P L ρ t h hx
  have n₅ : δ.app K ≫ R(Γ').map (Q.map (R₁.map t)) = R(Γ).map (Q.map t) ≫ δ.app X :=
    (δ.naturality t).symm
  have n₆ : (derivedComposite Γ' P' L' ρ').app (R₁.obj K) ≫
      R(L').map (R(P').map (Q.map (R₁.map t))) =
        R(Γ').map (Q.map (R₁.map t)) ≫ (derivedComposite Γ' P' L' ρ').app (R₁.obj X) :=
    ((derivedComposite Γ' P' L' ρ').naturality (R₁.map t)).symm
  -- The two sides at the injective model, on ordinary sections.
  have base : comparisonAlong Γ P L ρ X hx ≫ ε.app (P₁.obj X) ≫
      R(L').map (Q.map (μ.mapCochainComplexPlus.app X) ≫ η(P').app (R₁.obj X)) =
        δ.app X ≫ (derivedComposite Γ' P' L' ρ').app (R₁.obj X) := by
    apply (cancel_epi (η(Γ).app X)).mp
    have e₁ := comparisonAlong_unit Γ P L ρ X hx
    have e₂ := derivedComposite_fac Γ' P' L' ρ' (R₁.obj X)
    have e₃ : η(L').app (V₁.obj (P₁.obj X)) ≫ R(L').map (Q.map (μ.mapCochainComplexPlus.app X)) =
        Q.map (L'.mapCochainComplexPlus.map (μ.mapCochainComplexPlus.app X)) ≫
          η(L').app (P₂.obj (R₁.obj X)) :=
      (η(L').naturality (μ.mapCochainComplexPlus.app X)).symm
    have e₄ : ρ.mapCochainComplexPlus.app X ≫ l.mapCochainComplexPlus.app (P₁.obj X) ≫
        L'.mapCochainComplexPlus.map (μ.mapCochainComplexPlus.app X) =
          s.mapCochainComplexPlus.app X ≫ ρ'.mapCochainComplexPlus.app (R₁.obj X) :=
      ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => sq (X.obj.X n))
    calc
      _ = (η(Γ).app X ≫ comparisonAlong Γ P L ρ X hx) ≫ ε.app (P₁.obj X) ≫
          R(L').map (Q.map (μ.mapCochainComplexPlus.app X)) ≫
            R(L').map (η(P').app (R₁.obj X)) := by
        rw [Functor.map_comp, Category.assoc]
      _ = Q.map (ρ.mapCochainComplexPlus.app X) ≫ (η(L).app (P₁.obj X) ≫ ε.app (P₁.obj X)) ≫
          R(L').map (Q.map (μ.mapCochainComplexPlus.app X)) ≫
            R(L').map (η(P').app (R₁.obj X)) := by
        rw [e₁, Category.assoc, Category.assoc]
      _ = Q.map (ρ.mapCochainComplexPlus.app X) ≫ Q.map (l.mapCochainComplexPlus.app (P₁.obj X)) ≫
          (η(L').app (V₁.obj (P₁.obj X)) ≫ R(L').map (Q.map (μ.mapCochainComplexPlus.app X))) ≫
            R(L').map (η(P').app (R₁.obj X)) := by
        rw [hε, Category.assoc, Category.assoc]
      _ = Q.map (ρ.mapCochainComplexPlus.app X ≫ l.mapCochainComplexPlus.app (P₁.obj X) ≫
          L'.mapCochainComplexPlus.map (μ.mapCochainComplexPlus.app X)) ≫
          η(L').app (P₂.obj (R₁.obj X)) ≫ R(L').map (η(P').app (R₁.obj X)) := by
        rw [e₃, Functor.map_comp, Functor.map_comp]
        simp only [Category.assoc]
      _ = Q.map (s.mapCochainComplexPlus.app X) ≫ η(Γ').app (R₁.obj X) ≫
          (derivedComposite Γ' P' L' ρ').app (R₁.obj X) := by
        rw [e₄, e₂, Functor.map_comp, Category.assoc]
      _ = _ := by rw [← Category.assoc, ← hδ, Category.assoc]
  calc
    _ = comparisonAlong Γ P L ρ K h ≫ (ε.app (P₁.obj K) ≫
        R(L').map (Q.map (V₁.map (P₁.map t)))) ≫
          R(L').map (Q.map (μ.mapCochainComplexPlus.app X) ≫ η(P').app (R₁.obj X)) := by
      simp only [ψ, n₁, Category.assoc, ← Functor.map_comp]
      rw [← Category.assoc (Q.map (μ.mapCochainComplexPlus.app K)), ← Functor.map_comp, n₂]
      simp only [Functor.map_comp, Category.assoc, P₁]
    _ = R(Γ).map (Q.map t) ≫ comparisonAlong Γ P L ρ X hx ≫ ε.app (P₁.obj X) ≫
          R(L').map (Q.map (μ.mapCochainComplexPlus.app X) ≫ η(P').app (R₁.obj X)) := by
      rw [n₃, ← Category.assoc (R(Γ).map (Q.map t)), n₄]
      simp only [Category.assoc, P₁]
    _ = δ.app K ≫ (derivedComposite Γ' P' L' ρ').app (R₁.obj K) ≫
        R(L').map (R(P').map (Q.map (R₁.map t))) := by
      rw [base, n₆, ← Category.assoc, ← n₅, Category.assoc]
    _ = _ := by
      simp only [ψ, comparisonAlong, Category.assoc, ← Functor.map_comp]
      rw [IsIso.inv_hom_id_assoc]

end Square

/-! ### Evaluation on whole charts -/

section Whole

open AlgebraicGeometry Masullo.Foundations
attribute [local instance 2000] ChartSite.instHasSheafifyModule

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I]
  (D : I ⥤ CommAlgCat.{u} A)

/-- Maps into a whole chart are determined by the map of indices. -/
theorem hom_whole_ext {i : I} {W : ChartSite.EtaleChart D}
    {f g : W ⟶ ChartSite.EtaleChart.whole D i} (h : f.indices = g.indices) : f = g :=
  ChartSite.EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) h

/-- The whole charts `T_i`, contravariantly in the index. -/
@[expose] def wholeCharts : I ⥤ (ChartSite.EtaleChart D)ᵒᵖ where
  obj i := op (ChartSite.EtaleChart.whole D i)
  map f := (ChartSite.EtaleChart.wholeMap D f).op
  map_id _ := Quiver.Hom.unop_inj (hom_whole_ext D rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (hom_whole_ext D rfl)

private def pcp_index : (ChartSite.EtaleChart D)ᵒᵖ ⥤ I where
  obj W := W.unop.index
  map f := f.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private def pcp_adj : wholeCharts D ⊣ pcp_index D :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ W :=
        { toFun f := f.unop.indices
          invFun g := (W.unop.toWhole ≫ ChartSite.EtaleChart.wholeMap D g).op
          left_inv f := Quiver.Hom.unop_inj (hom_whole_ext D (Category.comp_id f.unop.indices))
          right_inv g := Category.comp_id g }
      homEquiv_naturality_left_symm f g := Quiver.Hom.unop_inj
        (hom_whole_ext D ((Category.comp_id (f ≫ g)).trans
          (congrArg (f ≫ ·) (Category.comp_id g).symm)))
      homEquiv_naturality_right _ _ := rfl }

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The values of a sheaf on all the whole charts
`T_i`, as a diagram on the full index category, including the precision. -/
@[expose] def wholeValues :
    Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A) ⥤ I ⥤ ModuleCat.{u} A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (wholeCharts D)

/-- Evaluation on the whole charts is additive. -/
instance instAdditiveWholeValues : (wholeValues D).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

variable [EssentiallySmall.{u} I]

private theorem pcp_injective (X : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))
    (hX : Injective X) : Injective ((wholeValues D).obj X) :=
  ((Adjunction.whiskerLeft (C := ModuleCat.{u} A) (pcp_adj D)).comp
    (sheafificationAdjunction (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))).map_injective X hX

/-- Restriction of a global section to all whole charts. -/
@[expose] def sectionsToWhole :
    ChartSite.globalSections A (ChartSite.EtaleChart.topology D) ⟶ wholeValues D ⋙ lim :=
  Functor.whiskerLeft (sheafToPresheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))
    (limitRestriction (V := ModuleCat.{u} A) (wholeCharts D))

/-- Characterizing lemma for `sectionsToWhole`. -/
theorem sectionsToWhole_π (X : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A)) (i : I) :
    (sectionsToWhole D).app X ≫ limit.π ((wholeValues D).obj X) i =
      limit.π X.obj (op (ChartSite.EtaleChart.whole D i)) :=
  limit.pre_π X.obj (wholeCharts D) i

private theorem pcp_sections_isIso : IsIso (sectionsToWhole D) := by
  have := Functor.initial_of_adjunction (pcp_adj D)
  have (X : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A)) :
      IsIso ((sectionsToWhole D).app X) :=
    inferInstanceAs (IsIso (limit.pre X.obj (wholeCharts D)))
  exact NatIso.isIso_of_isIso_app _

end Whole

/-! ### Affine acyclicity on whole charts -/

section Acyclic

open AlgebraicGeometry Masullo.Foundations
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance 2000] ChartSite.instHasSheafifyModule
open scoped AlgebraicGeometry

private theorem pcp_transport {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives E]
    (F : B ⥤ E) [F.Additive] [F.PreservesHomology] (G : E ⥤ H) [G.Additive]
    (T : B ⥤ H) [T.Additive] (e : T ≅ F ⋙ G)
    (hF : ∀ X, Injective X → G.rightAcyclic (F.obj X))
    (M : B) (hM : G.rightAcyclic (F.obj M))
    {X : CochainComplex.Plus B} (i : ChartSite.inDegreeZero M ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((T.mapHomologicalComplex _).map i.hom) := by
  let k := F.mapCochainComplexPlus.map i
  have hk : QuasiIso k.hom := HomologicalComplex.quasiIso_map_of_preservesHomology i.hom F
  have ha : ∀ n, G.rightAcyclic (F.obj ((ChartSite.inDegreeZero M).obj.X n)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact G.rightAcyclic.prop_of_iso
        (F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M)).symm hM
    exact hF _ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).injective
  have hq : QuasiIso (((F ⋙ G).mapHomologicalComplex _).map i.hom) :=
    G.quasiIso_mapHomologicalComplex_of_rightAcyclic k.hom
      (F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero M)).property
      (F.mapCochainComplexPlus.obj X).property ha (fun n => hF _ (hX n))
  let a := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso
    ((T.mapHomologicalComplex _).map i.hom)
    (((F ⋙ G).mapHomologicalComplex _).map i.hom)
    (Arrow.isoMk (a.app (ChartSite.inDegreeZero M).obj) (a.app X.obj)
      (a.hom.naturality i.hom).symm)).mpr hq

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I]
  (D : I ⥤ CommAlgCat.{u} A)

private theorem pcp_quasi
    {X : CochainComplex.Plus (Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A))}
    (i : ChartSite.structureComplex D ⟶ X) (hi : QuasiIso i.hom)
    (hX : ∀ n, Injective (X.obj.X n)) :
    QuasiIso ((wholeValues D).mapCochainComplexPlus.map i).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun j => ?_
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{u} A) Ab.{u})).mp
  obtain ⟨F, hF, hp, ⟨e⟩, ⟨a⟩, hx⟩ := ChartSite.nc346_transfer D j
  let R := CommRingCat.of (D.obj j)
  let U := Scheme.Etale.mk (𝟙 (Spec R))
  let G := sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
    (evaluation _ _).obj (op U)
  exact pcp_transport F G _ e hx _ (G.rightAcyclic.prop_of_iso a.symm
    (ChartSite.fibreQC_rightAcyclic (ModuleCat.of R R) U
      (inferInstanceAs (IsAffine (Spec R))))) i hi hX

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The affine charts `T_i` have no higher cohomology:
evaluation on all the whole charts computes its derived functor on `O_fac[0]`. -/
theorem wholeValues_unit_isIso :
    IsIso ((wholeValues D).rightDerivedFunctorPlusUnit.app (ChartSite.structureComplex D)) :=
  unit_isIso_of_resolution (wholeValues D) (toInjectiveModel (ChartSite.structureComplex D))
    (exists_injectiveModel _).choose_spec.choose_spec (isIso_unit_injectiveModel _ _)
    (pcp_quasi D _ (exists_injectiveModel _).choose_spec.choose_spec (injectiveModel_injective _))

end Acyclic

/-! ### The comparison with the full precision diagram -/

section Comparison

open AlgebraicGeometry Masullo.Foundations
attribute [local instance 2000] ChartSite.instHasSheafifyModule

section Single
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]

/-- An additive functor applied to an object in degree zero, followed by a map of objects. -/
@[expose] def zeroMap (F : B ⥤ E) [F.Additive] {X : B} {Y : E} (e : F.obj X ⟶ Y) :
    F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero X) ⟶ ChartSite.inDegreeZero Y :=
  ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
    (HomologicalComplex.single E (.up ℤ) 0).map e)

/-- The component in degree zero of `zeroMap`. -/
theorem zeroMap_zero (F : B ⥤ E) [F.Additive] {X : B} {Y : E} (e : F.obj X ⟶ Y) :
    (zeroMap F e).hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e := by
  have h : (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X).f 0 ≫
      ((HomologicalComplex.single E (.up ℤ) 0).map e).f 0) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ e := by
    simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  exact h

/-- Maps into a complex in degree zero are determined in that degree. -/
theorem to_inDegreeZero_ext {K : CochainComplex.Plus E} {Y : E}
    {f g : K ⟶ ChartSite.inDegreeZero Y}
    (h : f.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
      g.hom.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom) : f = g :=
  ObjectProperty.hom_ext _ (HomologicalComplex.to_single_hom_ext
    ((cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom).mp h))

/-- An isomorphism in degree zero gives an isomorphism of complexes. -/
theorem zeroMap_isIso (F : B ⥤ E) [F.Additive] {X : B} {Y : E} (e : F.obj X ⟶ Y) (he : IsIso e) :
    IsIso (zeroMap F e) := by
  have h : IsIso ((CochainComplex.Plus.ι E).map (zeroMap F e)) :=
    IsIso.comp_isIso' (Iso.isIso_hom ((HomologicalComplex.singleMapHomologicalComplex
      F (.up ℤ) 0).app X)) (Functor.map_isIso _ e)
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι E)

end Single

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I]
  (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The identification `Γ(T_i, O_fac) = B_i`, for the
whole diagram of indices at once. -/
@[expose] def wholeLevels :
    (wholeValues D).obj (ChartSite.EtaleChart.structureSheaf D) ⟶ ChartSite.levelModules D where
  app i := ChartSite.EtaleChart.sectionsWhole D i
  naturality _ _ _ := rfl

private theorem pcp_wholeLevels_isIso : IsIso (wholeLevels D) := by
  have (i : I) : IsIso ((wholeLevels D).app i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  exact NatIso.isIso_of_isIso_app _

variable [EssentiallySmall.{u} I]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The canonical map from the cohomology of the site of
charts to the derived limit over the **full** index category, precision included. It is the value
at `O_fac[0]` of a natural transformation of derived functors, so no choice of a resolution or of
an isomorphism enters. -/
@[expose] def precisionArrow : ChartSite.siteCohomology D ⟶
    (ChartSite.derivedLimit A I).obj (Q.obj (ChartSite.inDegreeZero (ChartSite.levelModules D))) :=
  comparisonAlong (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)) (wholeValues D)
      lim (sectionsToWhole D) (ChartSite.structureComplex D) (wholeValues_unit_isIso D) ≫
    (ChartSite.derivedLimit A I).map (Q.map (zeroMap (wholeValues D) (wholeLevels D)))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The canonical comparison is an equivalence. -/
theorem precisionArrow_isIso : IsIso (precisionArrow D) := by
  have := pcp_sections_isIso D
  have h₁ := comparisonAlong_isIso (ChartSite.globalSections A (ChartSite.EtaleChart.topology D))
    (wholeValues D) lim (sectionsToWhole D) (pcp_injective D) (ChartSite.structureComplex D)
    (wholeValues_unit_isIso D)
  have h₂ := zeroMap_isIso (wholeValues D) (wholeLevels D) (pcp_wholeLevels_isIso D)
  let e := (ChartSite.derivedLimit A I).mapIso (Q.mapIso
    (@asIso _ _ _ _ (zeroMap (wholeValues D) (wholeLevels D)) h₂))
  exact IsIso.comp_isIso' h₁ e.isIso_hom

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The canonical comparison
`RΓ(O_fac) ≃ R lim_{(U,V,a,r)} B^a_{U,V,r}`. -/
@[expose] def precisionComparison : ChartSite.siteCohomology D ≅
    (ChartSite.derivedLimit A I).obj (Q.obj (ChartSite.inDegreeZero (ChartSite.levelModules D))) :=
  haveI := precisionArrow_isIso D
  asIso (precisionArrow D)

/-- Values of ordinary global sections of `O_fac[0]` on all the rings of the diagram. -/
@[expose] def precisionSections :
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
        (ChartSite.structureComplex D) ⟶
      (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj
        (ChartSite.inDegreeZero (ChartSite.levelModules D)) :=
  (sectionsToWhole D).mapCochainComplexPlus.app (ChartSite.structureComplex D) ≫
    (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map
      (zeroMap (wholeValues D) (wholeLevels D))

/-- The components of `precisionSections` are the values `sectionAt`. -/
theorem precisionSections_π (i : I) : (precisionSections D).hom.f 0 ≫
    lim.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ChartSite.levelModules D)).hom ≫
      limit.π (ChartSite.levelModules D) i = ChartSite.sectionAt D i := by
  let f := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ChartSite.EtaleChart.structureSheaf D)).hom
  let g := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ChartSite.levelModules D)).hom
  let z := (zeroMap (wholeValues D) (wholeLevels D)).hom.f 0
  have hz : z ≫ g = (wholeValues D).map f ≫ wholeLevels D := zeroMap_zero _ _
  let x := (sectionsToWhole D).app ((ChartSite.structureComplex D).obj.X 0)
  suffices (x ≫ lim.map z) ≫ lim.map g ≫ limit.π (ChartSite.levelModules D) i =
      ChartSite.sectionAt D i from this
  have h₁ : lim.map z ≫ lim.map g ≫ limit.π (ChartSite.levelModules D) i =
      limit.π _ i ≫ ((wholeValues D).map f).app i ≫ (wholeLevels D).app i := by
    refine (congrArg (lim.map z ≫ ·) (limit.map_π g i)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.app i) (limit.map_π z i)).trans ((Category.assoc _ _ _).trans ?_)))
    exact congrArg (limit.π _ i ≫ ·) (NatTrans.congr_app hz i)
  have h₂ : x ≫ limit.π ((wholeValues D).obj ((ChartSite.structureComplex D).obj.X 0)) i =
      limit.π ((ChartSite.structureComplex D).obj.X 0).obj
        (op (ChartSite.EtaleChart.whole D i)) := sectionsToWhole_π D _ i
  refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)))
  exact (limit.map_π_assoc f.hom (op (ChartSite.EtaleChart.whole D i)) _).symm

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The unit square: on ordinary global sections the
canonical comparison is restriction to all the charts. -/
theorem precisionComparison_unit :
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app
        (ChartSite.structureComplex D) ≫ (precisionComparison D).hom =
      Q.map (precisionSections D) ≫
        (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  have e := comparisonAlong_unit (ChartSite.globalSections A (ChartSite.EtaleChart.topology D))
    (wholeValues D) lim (sectionsToWhole D) (ChartSite.structureComplex D)
    (wholeValues_unit_isIso D)
  have n := (lim : (I ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.naturality
    (zeroMap (wholeValues D) (wholeLevels D))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Q.map_comp _ _).symm

end Comparison

end Masullo.ADIV.PrimewiseComparisonUncompleted
