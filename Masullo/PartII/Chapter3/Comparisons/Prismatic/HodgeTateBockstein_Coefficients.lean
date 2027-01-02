module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Sequence
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Square

/-!
# Derived sequences from two coefficient functors

Complete, Theorem II.3.8.3.1, pp. 209–210. For `J/J² → B/J² → B/J` the outer terms are obtained from
the same reduction modulo `J` by two exact functors: the tensor product with `J/J²`, and
restriction of scalars. `CoefficientData` records this situation for arbitrary abelian categories
and `CoefficientData.sequence` is its derived sequence. `CoefficientData.Map` compares two such
situations.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite.DiagramExtension (square)

/-- Two reduction functors `A ⥤ S` and `A ⥤ T` with derived functors, and two exact functors
`T ⥤ S`, connected by functorial sequences that are exact on the terms of regular complexes. -/
structure CoefficientData (A S T : Type*) [Category* A] [Category* S] [Category* T]
    [Abelian A] [Abelian S] [Abelian T]
    [HasDerivedCategory A] [HasDerivedCategory S] [HasDerivedCategory T] where
  /-- Reduction to the thickening. -/
  thick : A ⥤ S
  /-- Reduction to the quotient. -/
  red : A ⥤ T
  /-- The functor giving the first term. -/
  sub : T ⥤ S
  /-- The functor giving the third term. -/
  quo : T ⥤ S
  [thick_additive : thick.Additive]
  [red_additive : red.Additive]
  [sub_additive : sub.Additive]
  [quo_additive : quo.Additive]
  [sub_limits : PreservesFiniteLimits sub]
  [sub_colimits : PreservesFiniteColimits sub]
  [quo_limits : PreservesFiniteLimits quo]
  [quo_colimits : PreservesFiniteColimits quo]
  /-- The inclusion. -/
  i : red ⋙ sub ⟶ thick
  /-- The projection. -/
  p : thick ⟶ red ⋙ quo
  zero : ∀ M, i.app M ≫ p.app M = 0
  /-- The derived reduction to the thickening. -/
  dthick : DerivedCategory A ⥤ DerivedCategory S
  /-- The derived reduction to the quotient. -/
  dred : DerivedCategory A ⥤ DerivedCategory T
  /-- The comparison for the thickening. -/
  qthick : DerivedCategory.Q ⋙ dthick ⟶ thick.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  /-- The comparison for the quotient. -/
  qred : DerivedCategory.Q ⋙ dred ⟶ red.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  /-- The regular complexes. -/
  Reg : CochainComplex A ℤ → Prop
  models : HasModels Reg
  exact : ∀ K, Reg K → ∀ n, (ShortComplex.mk _ _ (zero (K.X n))).ShortExact
  iso_thick : ∀ K, Reg K → IsIso (qthick.app K)
  iso_red : ∀ K, Reg K → IsIso (qred.app K)

attribute [instance] CoefficientData.thick_additive CoefficientData.red_additive
  CoefficientData.sub_additive CoefficientData.quo_additive CoefficientData.sub_limits
  CoefficientData.sub_colimits CoefficientData.quo_limits CoefficientData.quo_colimits

namespace CoefficientData

variable {A S T : Type*} [Category* A] [Category* S] [Category* T]
  [Abelian A] [Abelian S] [Abelian T]
  [HasDerivedCategory A] [HasDerivedCategory S] [HasDerivedCategory T]
  (𝒞 : CoefficientData A S T)

/-- The sequence of complexes. -/
@[expose] def complexes (K : CochainComplex A ℤ) : ShortComplex (CochainComplex S ℤ) where
  X₁ := (𝒞.sub.mapHomologicalComplex (.up ℤ)).obj ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K)
  X₂ := (𝒞.thick.mapHomologicalComplex (.up ℤ)).obj K
  X₃ := (𝒞.quo.mapHomologicalComplex (.up ℤ)).obj ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K)
  f := { f := fun n => 𝒞.i.app (K.X n), comm' := fun _ _ _ => (𝒞.i.naturality _).symm }
  g := { f := fun n => 𝒞.p.app (K.X n), comm' := fun _ _ _ => (𝒞.p.naturality _).symm }
  zero := HomologicalComplex.hom_ext _ _ fun n => 𝒞.zero (K.X n)

/-- The functorial sequence of complexes. -/
@[expose] def seq : CochainComplex A ℤ ⥤ ShortComplex (CochainComplex S ℤ) where
  obj := 𝒞.complexes
  map f :=
    { τ₁ := (𝒞.sub.mapHomologicalComplex (.up ℤ)).map
        ((𝒞.red.mapHomologicalComplex (.up ℤ)).map f)
      τ₂ := (𝒞.thick.mapHomologicalComplex (.up ℤ)).map f
      τ₃ := (𝒞.quo.mapHomologicalComplex (.up ℤ)).map
        ((𝒞.red.mapHomologicalComplex (.up ℤ)).map f)
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => 𝒞.i.naturality (f.f n)
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => 𝒞.p.naturality (f.f n) }
  map_id K := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact (𝒞.red.mapHomologicalComplex (.up ℤ) ⋙ 𝒞.sub.mapHomologicalComplex (.up ℤ)).map_id K
    · exact (𝒞.thick.mapHomologicalComplex (.up ℤ)).map_id K
    · exact (𝒞.red.mapHomologicalComplex (.up ℤ) ⋙ 𝒞.quo.mapHomologicalComplex (.up ℤ)).map_id K
  map_comp f g := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact (𝒞.red.mapHomologicalComplex (.up ℤ) ⋙ 𝒞.sub.mapHomologicalComplex (.up ℤ)).map_comp
        f g
    · exact (𝒞.thick.mapHomologicalComplex (.up ℤ)).map_comp f g
    · exact (𝒞.red.mapHomologicalComplex (.up ℤ) ⋙ 𝒞.quo.mapHomologicalComplex (.up ℤ)).map_comp
        f g

/-- The comparison of an outer term. -/
@[expose] def outer (F : T ⥤ S) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    DerivedCategory.Q ⋙ 𝒞.dred ⋙ F.mapDerivedCategory ⟶
      (𝒞.red.mapHomologicalComplex (.up ℤ) ⋙ F.mapHomologicalComplex (.up ℤ)) ⋙
        DerivedCategory.Q where
  app K := F.mapDerivedCategory.map (𝒞.qred.app K) ≫ F.mapDerivedCategoryFactors.hom.app _
  naturality K K' f := by
    have h := 𝒞.qred.naturality f
    have h' := F.mapDerivedCategoryFactors.hom.naturality
      ((𝒞.red.mapHomologicalComplex (.up ℤ)).map f)
    dsimp only [Functor.comp_obj, Functor.comp_map] at h h' ⊢
    rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, h', Category.assoc]

theorem outer_isIso (F : T ⥤ S) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex A ℤ) (hK : 𝒞.Reg K) : IsIso ((𝒞.outer F).app K) := by
  have := 𝒞.iso_red K hK
  exact IsIso.comp_isIso' (F.mapDerivedCategory.map_isIso _) inferInstance

/-- The derived sequence of the coefficient data. -/
@[expose] def sequence : DerivedSequence A S where
  seq := 𝒞.seq
  Reg := 𝒞.Reg
  models := 𝒞.models
  exact K hK := HomologicalComplex.shortExact_of_degreewise_shortExact _ (𝒞.exact K hK)
  fst := 𝒞.dred ⋙ 𝒞.sub.mapDerivedCategory
  mid := 𝒞.dthick
  thd := 𝒞.dred ⋙ 𝒞.quo.mapDerivedCategory
  c₁ := 𝒞.outer 𝒞.sub
  c₂ := 𝒞.qthick
  c₃ := 𝒞.outer 𝒞.quo
  iso₁ := 𝒞.outer_isIso 𝒞.sub
  iso₂ := 𝒞.iso_thick
  iso₃ := 𝒞.outer_isIso 𝒞.quo

section Map

variable {A' S' T' : Type*} [Category* A'] [Category* S'] [Category* T']
  [Abelian A'] [Abelian S'] [Abelian T']
  [HasDerivedCategory A'] [HasDerivedCategory S'] [HasDerivedCategory T']
  (𝒞' : CoefficientData A' S' T')
  (P : A ⥤ A') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (PS : S ⥤ S') [PS.Additive] [PreservesFiniteLimits PS] [PreservesFiniteColimits PS]
  (PT : T ⥤ T') [PT.Additive] [PreservesFiniteLimits PT] [PreservesFiniteColimits PT]

/-- A comparison of coefficient data along exact functors. -/
structure Map where
  /-- Compatibility with reduction to the thickening. -/
  thick : 𝒞.thick ⋙ PS ⟶ P ⋙ 𝒞'.thick
  /-- Compatibility with reduction to the quotient. -/
  red : 𝒞.red ⋙ PT ⟶ P ⋙ 𝒞'.red
  /-- Compatibility with the first functor. -/
  sub : 𝒞.sub ⋙ PS ⟶ PT ⋙ 𝒞'.sub
  /-- Compatibility with the second functor. -/
  quo : 𝒞.quo ⋙ PS ⟶ PT ⋙ 𝒞'.quo
  i : ∀ M, PS.map (𝒞.i.app M) ≫ thick.app M =
    (sub.app (𝒞.red.obj M) ≫ 𝒞'.sub.map (red.app M)) ≫ 𝒞'.i.app (P.obj M)
  p : ∀ M, PS.map (𝒞.p.app M) ≫ quo.app (𝒞.red.obj M) ≫ 𝒞'.quo.map (red.app M) =
    thick.app M ≫ 𝒞'.p.app (P.obj M)
  /-- Compatibility with derived reduction to the thickening. -/
  dthick : 𝒞.dthick ⋙ PS.mapDerivedCategory ⟶ P.mapDerivedCategory ⋙ 𝒞'.dthick
  /-- Compatibility with derived reduction to the quotient. -/
  dred : 𝒞.dred ⋙ PT.mapDerivedCategory ⟶ P.mapDerivedCategory ⋙ 𝒞'.dred
  reg : ∀ K, 𝒞.Reg K → 𝒞'.Reg ((P.mapHomologicalComplex (.up ℤ)).obj K)
  hthick : ∀ K, dthick.app (DerivedCategory.Q.obj K) ≫
      𝒞'.dthick.map (P.mapDerivedCategoryFactors.hom.app K) ≫ 𝒞'.qthick.app _ =
    PS.mapDerivedCategory.map (𝒞.qthick.app K) ≫ PS.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex thick (.up ℤ)).app K)
  hred : ∀ K, dred.app (DerivedCategory.Q.obj K) ≫
      𝒞'.dred.map (P.mapDerivedCategoryFactors.hom.app K) ≫ 𝒞'.qred.app _ =
    PT.mapDerivedCategory.map (𝒞.qred.app K) ≫ PT.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex red (.up ℤ)).app K)

variable {𝒞 𝒞' P PS PT} (χ : Map 𝒞 𝒞' P PS PT)

/-- The comparison of an outer term. -/
@[expose] def Map.outer {F : T ⥤ S} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {F' : T' ⥤ S'} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (s : F ⋙ PS ⟶ PT ⋙ F') :
    (𝒞.dred ⋙ F.mapDerivedCategory) ⋙ PS.mapDerivedCategory ⟶
      P.mapDerivedCategory ⋙ 𝒞'.dred ⋙ F'.mapDerivedCategory where
  app K := (square s).app (𝒞.dred.obj K) ≫ F'.mapDerivedCategory.map (χ.dred.app K)
  naturality K K' f := by
    have h := (square s).naturality (𝒞.dred.map f)
    have h' := χ.dred.naturality f
    dsimp only [Functor.comp_obj, Functor.comp_map] at h h' ⊢
    rw [reassoc_of% h, ← Functor.map_comp, h', Functor.map_comp, Category.assoc]

private theorem outer_paste {C C' : Type*} [Category* C] [Category* C'] (F : C ⥤ C')
    {a b c d e k : C} {u v w x y z : C'} {t : a ⟶ b} {t' : b ⟶ c} {t'' : c ⟶ d}
    {m : a ⟶ e} {n : e ⟶ k} {l : k ⟶ d} {o : F.obj d ⟶ u} {s : v ⟶ F.obj a} {r : v ⟶ w}
    {s' : w ⟶ F.obj e} {g : w ⟶ x} {g' : x ⟶ y} {q : y ⟶ z} {o' : F.obj k ⟶ z} {q' : z ⟶ u}
    (h : t ≫ t' ≫ t'' = m ≫ n ≫ l) (hs : s ≫ F.map m = r ≫ s')
    (hq : s' ≫ F.map n ≫ o' = g ≫ g' ≫ q) (ho : F.map l ≫ o = o' ≫ q') :
    (s ≫ F.map t) ≫ F.map t' ≫ F.map t'' ≫ o = (r ≫ g) ≫ g' ≫ q ≫ q' := by
  have e₁ : F.map t ≫ F.map t' ≫ F.map t'' = F.map m ≫ F.map n ≫ F.map l := by
    rw [← F.map_comp, ← F.map_comp, h, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% hs, ho, reassoc_of% hq]

theorem Map.outer_factors {F : T ⥤ S} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {F' : T' ⥤ S'} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (s : F ⋙ PS ⟶ PT ⋙ F') (K : CochainComplex A ℤ) :
    (χ.outer s).app (DerivedCategory.Q.obj K) ≫
        F'.mapDerivedCategory.map (𝒞'.dred.map (P.mapDerivedCategoryFactors.hom.app K)) ≫
          (𝒞'.outer F').app _ =
      PS.mapDerivedCategory.map ((𝒞.outer F).app K) ≫ PS.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex s (.up ℤ)).app
            ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (F'.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex χ.red (.up ℤ)).app K)) := by
  refine (outer_paste F'.mapDerivedCategory (χ.hred K) ((square s).naturality (𝒞.qred.app K)).symm
    (square_factors s ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K))
    (F'.mapDerivedCategoryFactors.hom.naturality _)).trans ?_
  refine congrArg₂ (· ≫ ·) (PS.mapDerivedCategory.map_comp _ _).symm ?_
  exact congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _).symm

/-- A comparison of coefficient data gives a change of derived sequences. -/
@[expose] def Map.change : DerivedSequence.Change 𝒞.sequence 𝒞'.sequence P PS where
  σ K :=
    { τ₁ := (NatTrans.mapHomologicalComplex χ.sub (.up ℤ)).app
            ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (𝒞'.sub.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex χ.red (.up ℤ)).app K)
      τ₂ := (NatTrans.mapHomologicalComplex χ.thick (.up ℤ)).app K
      τ₃ := (NatTrans.mapHomologicalComplex χ.quo (.up ℤ)).app
            ((𝒞.red.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (𝒞'.quo.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex χ.red (.up ℤ)).app K)
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => (χ.i (K.X n)).symm
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => (χ.p (K.X n)).symm }
  e₁ := χ.outer χ.sub
  e₂ := χ.dthick
  e₃ := χ.outer χ.quo
  reg := χ.reg
  h₁ K _ := χ.outer_factors χ.sub K
  h₂ K _ := χ.hthick K
  h₃ K _ := χ.outer_factors χ.quo K

end Map

end CoefficientData

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
