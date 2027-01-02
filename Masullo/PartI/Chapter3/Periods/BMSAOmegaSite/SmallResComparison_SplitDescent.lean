module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Resolution
public import Mathlib.CategoryTheory.Adjunction.Whiskering
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_SplitDescent_Imports

/-!
# Split descent for derived limits

Let G adjoin a block to every object of a category C, as a left adjoint of
U : C₁ ⥤ C, where C₁ has an initial object. Coefficients pulled back along
G are acyclic. If the coefficients M split off from M ∘ UG on the objects
under each c, separately for each c, then M is resolved by such terms and
the derived restriction to the nerve of the block is invertible.

For BS, Remark 16.16, pp. 112–113, this takes the place of the comparison
of two nerves with classical crystalline cohomology. No reduction to q = 1
occurs and no conservativity is used at this stage.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.SplitDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard

section Initial

variable {C C₁ : Type 1} [SmallCategory C] [SmallCategory C₁] {A : Type 1} [CommRing A]

/-- The value at an initial object maps to the limit of every reindexing. -/
@[expose] def initialCone {o : C₁} (ho : IsInitial o) (H : C ⥤ C₁) (K : C₁ ⥤ (ModuleCat.{1} A)) :
    K.obj o ⟶ limit (H ⋙ K) :=
  limit.lift (H ⋙ K)
    { pt := K.obj o
      π := { app := fun c => K.map (ho.to (H.obj c))
             naturality := fun _ _ f => (Category.id_comp _).trans
              ((congrArg K.map (ho.hom_ext _ _)).trans (K.map_comp _ (H.map f))) } }

theorem initialCone_π {o : C₁} (ho : IsInitial o) (H : C ⥤ C₁) (K : C₁ ⥤ (ModuleCat.{1} A))
    (c : C) :
    initialCone ho H K ≫ limit.π (H ⋙ K) c = K.map (ho.to (H.obj c)) :=
  limit.lift_π _ _

variable {G : C ⥤ C₁} {U : C₁ ⥤ C} (adj : G ⊣ U)
include adj

/-- A left adjoint is initial, so its limits are values at an initial object. -/
theorem initialCone_isIso {o : C₁} (ho : IsInitial o) (K : C₁ ⥤ (ModuleCat.{1} A)) :
    IsIso (initialCone ho G K) := by
  have : G.Initial := Functor.initial_of_adjunction adj
  let c := coneOfDiagramInitial ho K
  have h : IsLimit (c.whisker G) :=
    (Functor.Initial.isLimitWhiskerEquiv G c).symm (limitOfDiagramInitial ho K)
  have e : initialCone ho G K = (h.conePointUniqueUpToIso (limit.isLimit _)).hom := by
    refine limit.hom_ext fun j => ?_
    rw [initialCone_π]
    exact (h.conePointUniqueUpToIso_hom_comp (limit.isLimit _) j).symm
  rw [e]
  infer_instance

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Pullback along a left adjoint to a category with an initial object is
acyclic for the limit functor. -/
theorem isZero_rightDerived_lim {o : C₁} (ho : IsInitial o) (K : C₁ ⥤ (ModuleCat.{1} A))
    (n : ℕ) (hn : 0 < n) :
    IsZero (((lim : (C ⥤ (ModuleCat.{1} A)) ⥤ (ModuleCat.{1} A)).rightDerived n).obj (G ⋙ K)) := by
  let P : (C₁ ⥤ (ModuleCat.{1} A)) ⥤ (C ⥤ (ModuleCat.{1} A)) :=
    (Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj G
  let L : (C ⥤ (ModuleCat.{1} A)) ⥤ (ModuleCat.{1} A) := lim
  let ev : (C₁ ⥤ (ModuleCat.{1} A)) ⥤ (ModuleCat.{1} A) := (evaluation _ _).obj o
  let t : ev ⟶ P ⋙ L :=
    { app := fun K => initialCone ho G K
      naturality := fun K K' f => by
        refine limit.hom_ext fun j => ?_
        have a : initialCone ho G K' ≫ limit.π (G ⋙ K') j = _ := initialCone_π ho G K' j
        have b : initialCone ho G K ≫ limit.π (G ⋙ K) j = _ := initialCone_π ho G K j
        have d : L.map (P.map f) ≫ limit.π (G ⋙ K') j = limit.π (G ⋙ K) j ≫ f.app (G.obj j) :=
          limMap_π _ _
        exact (Category.assoc _ _ _).trans ((congrArg (f.app o ≫ ·) a).trans
          ((f.naturality _).symm.trans ((congrArg (· ≫ f.app (G.obj j)) b.symm).trans
            ((Category.assoc _ _ _).trans ((congrArg (initialCone ho G K ≫ ·) d.symm).trans
              (Category.assoc _ _ _).symm))))) }
  have : ∀ K, IsIso (t.app K) := fun K => initialCone_isIso adj ho K
  have : IsIso t := NatIso.isIso_of_isIso_app t
  have hP (I : C₁ ⥤ (ModuleCat.{1} A)) (hI : Injective I) : L.rightAcyclic (P.obj I) := by
    have : Injective (P.obj I) :=
      Injective.injective_of_adjoint (adj.whiskerLeft (ModuleCat.{1} A)) I
    exact L.rightAcyclic_of_injective _
  have a : PreservesFiniteLimits (P ⋙ L) := preservesFiniteLimits_of_natIso (asIso t)
  have b : PreservesFiniteColimits (P ⋙ L) := preservesFiniteColimits_of_natIso (asIso t)
  have c := (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat (P ⋙ L) K).mp
    ((P ⋙ L).rightAcyclic_of_exact K) n hn
  exact c.of_iso
    (Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso P L hP K
      (P.rightAcyclic_of_exact K) n).symm

end Initial

section Restrict

variable {C C₁ D D₁ : Type 1} [SmallCategory C] [SmallCategory C₁] [SmallCategory D]
  [SmallCategory D₁] {A : Type 1} [CommRing A]

/-- The data comparing restriction along F with split descent in C. The
functor G adjoins a block to each object of C. On D the block is obtained
from the shift J. -/
structure Square (F : D ⥤ C) where
  G : C ⥤ C₁
  U : C₁ ⥤ C
  adj : G ⊣ U
  o : C₁
  ho : IsInitial o
  J : D ⥤ D₁
  V : D₁ ⥤ D
  adjD : J ⊣ V
  pointD : D₁
  initialD : IsInitial pointD
  functorD : D₁ ⥤ C₁
  initialF : IsInitial (functorD.obj pointD)
  θ : F ⋙ G ≅ J ⋙ functorD

variable {F : D ⥤ C} (S : @Square C C₁ D D₁ _ _ _ _ F)

theorem Square.restrict_isZero (K : C₁ ⥤ (ModuleCat.{1} A)) (n : ℕ) (hn : 0 < n) :
    IsZero (((lim : (D ⥤ (ModuleCat.{1} A)) ⥤ (ModuleCat.{1} A)).rightDerived n).obj
      (F ⋙ S.G ⋙ K)) :=
  (isZero_rightDerived_lim S.adjD S.initialD (S.functorD ⋙ K) n hn).of_iso
    (((lim : (D ⥤ (ModuleCat.{1} A)) ⥤ (ModuleCat.{1} A)).rightDerived n).mapIso
      (Functor.isoWhiskerRight S.θ K))

theorem Square.restrict_isIso (K : C₁ ⥤ (ModuleCat.{1} A)) :
    IsIso (limit.pre (S.G ⋙ K) F) := by
  have a := initialCone_isIso S.adj S.ho K
  have b := initialCone_isIso S.adjD S.initialD (S.functorD ⋙ K)
  let e := HasLimit.isoOfNatIso (Functor.isoWhiskerRight S.θ K)
  have h : initialCone S.ho S.G K ≫ limit.pre (S.G ⋙ K) F ≫ e.hom =
      K.map (S.ho.to (S.functorD.obj S.pointD)) ≫ initialCone S.initialD S.J (S.functorD ⋙ K) := by
    refine limit.hom_ext fun d => ?_
    have p : limit.pre (S.G ⋙ K) F ≫ limit.π ((F ⋙ S.G) ⋙ K) d = limit.π (S.G ⋙ K) (F.obj d) :=
      limit.pre_π (S.G ⋙ K) F d
    have q : initialCone S.ho S.G K ≫ limit.π (S.G ⋙ K) (F.obj d) =
      K.map (S.ho.to (S.G.obj (F.obj d))) := initialCone_π _ _ _ _
    have r : initialCone S.initialD S.J (S.functorD ⋙ K) ≫ limit.π ((S.J ⋙ S.functorD) ⋙ K) d =
      K.map (S.functorD.map (S.initialD.to (S.J.obj d))) := initialCone_π _ _ _ _
    rw [Category.assoc, Category.assoc, Category.assoc, HasLimit.isoOfNatIso_hom_π, r,
      ← Category.assoc (limit.pre _ _), p, ← Category.assoc, q]
    exact (K.map_comp _ _).symm.trans ((congrArg K.map (S.ho.hom_ext _ _)).trans (K.map_comp _ _))
  have c : IsIso (S.ho.to (S.functorD.obj S.pointD)) := (S.ho.uniqueUpToIso S.initialF).isIso_hom
  have d : IsIso (initialCone S.ho S.G K ≫ limit.pre (S.G ⋙ K) F ≫ e.hom) := by
    rw [h]
    infer_instance
  have d' := IsIso.of_isIso_comp_left (initialCone S.ho S.G K) (limit.pre (S.G ⋙ K) F ≫ e.hom)
  exact IsIso.of_isIso_comp_right _ e.hom

/-- For every object c, coefficients split off from their values after
adjoining one block, naturally in objects under c. -/
@[expose] def splitCoefficients {G : C ⥤ C₁} {U : C₁ ⥤ C} (adj : G ⊣ U) :
    ObjectProperty (C ⥤ (ModuleCat.{1} A)) := fun M => ∀ c : C,
  ∃ r : ∀ x : Under c, M.obj (U.obj (G.obj x.right)) ⟶ M.obj x.right,
    (∀ {x y : Under c} (f : x ⟶ y),
      M.map (U.map (G.map f.right)) ≫ r y = r x ≫ M.map f.right) ∧
    ∀ x, M.map (adj.unit.app x.right) ≫ r x = 𝟙 _

/-- The unit on coefficients. -/
@[expose] def unitMap {G : C ⥤ C₁} {U : C₁ ⥤ C} (adj : G ⊣ U) (M : C ⥤ (ModuleCat.{1} A)) :
    M ⟶ G ⋙ U ⋙ M where
  app c := M.map (adj.unit.app c)
  naturality _ _ f := (M.map_comp _ _).symm.trans
    ((congrArg M.map (adj.unit.naturality f)).trans (M.map_comp _ _))

theorem unitMap_mono {G : C ⥤ C₁} {U : C₁ ⥤ C} (adj : G ⊣ U) (M : C ⥤ (ModuleCat.{1} A))
    (h : splitCoefficients adj M) : Mono (unitMap adj M) := by
  have : ∀ c, Mono ((unitMap adj M).app c) := fun c => by
    obtain ⟨r, -, hr⟩ := h c
    exact mono_of_mono_fac (h := 𝟙 _) (hr (Under.mk (𝟙 c)))
  exact NatTrans.mono_of_mono_app _

/-- The split class is stable under passing to the cokernel of the unit. -/
theorem split_cokernel {G : C ⥤ C₁} {U : C₁ ⥤ C} (adj : G ⊣ U) (M : C ⥤ (ModuleCat.{1} A))
    (h : splitCoefficients adj M) : splitCoefficients adj (cokernel (unitMap adj M)) := by
  intro c
  obtain ⟨r₀, hn₀, hr₀⟩ := h c
  let N : C ⥤ (ModuleCat.{1} A) := G ⋙ U ⋙ M
  let i : M ⟶ N := unitMap adj M
  let r (x : Under c) : N.obj x.right ⟶ M.obj x.right := r₀ x
  have hn {x y : Under c} (f : x ⟶ y) : N.map f.right ≫ r y = r x ≫ M.map f.right := hn₀ f
  have hr (x : Under c) : i.app x.right ≫ r x = 𝟙 (M.obj x.right) := hr₀ x
  let Q := cokernel i
  let π : N ⟶ Q := cokernel.π i
  have hc (x : C) := (CokernelCofork.ofπ π (cokernel.condition i)).mapIsColimit
    (cokernelIsCokernel i) ((evaluation C (ModuleCat.{1} A)).obj x)
  have he (x : C) : Epi (π.app x) := epi_of_isColimit_cofork (hc x)
  have hw (x : Under c) : i.app x.right ≫ (𝟙 (N.obj x.right) - r x ≫ i.app x.right) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id]
    refine sub_eq_zero.mpr ?_
    rw [← Category.assoc]
    exact ((congrArg (· ≫ i.app x.right) (hr x)).trans (Category.id_comp _)).symm
  have hs (x : Under c) : ∃ s : Q.obj x.right ⟶ N.obj x.right,
      π.app x.right ≫ s = 𝟙 (N.obj x.right) - r x ≫ i.app x.right :=
    ⟨(hc x.right).desc (CokernelCofork.ofπ _ (hw x)),
      (hc x.right).fac (CokernelCofork.ofπ _ (hw x)) WalkingParallelPair.one⟩
  choose s hs using hs
  have hi (x : C) : i.app x ≫ π.app x = 0 := by
    rw [← NatTrans.comp_app, cokernel.condition]; rfl
  have hsp (x : Under c) : s x ≫ π.app x.right = 𝟙 _ := by
    have := he x.right
    rw [← cancel_epi (π.app x.right), ← Category.assoc, hs, Preadditive.sub_comp,
      Category.assoc, hi, comp_zero, sub_zero, Category.id_comp, Category.comp_id]
  have hsn {x y : Under c} (f : x ⟶ y) : Q.map f.right ≫ s y = s x ≫ N.map f.right := by
    have := he x.right
    rw [← cancel_epi (π.app x.right), ← Category.assoc, ← π.naturality, Category.assoc, hs,
      ← Category.assoc, hs, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
      Category.id_comp, Category.assoc, ← i.naturality]
    exact congrArg (N.map f.right - ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i.app y.right) (hn f)).trans (Category.assoc _ _ _)))
  let T (x : Under c) : Under c := Under.mk (x.hom ≫ adj.unit.app x.right)
  let Tη (x : Under c) : x ⟶ T x := Under.homMk (adj.unit.app x.right) rfl
  let Tm {x y : Under c} (f : x ⟶ y) : T x ⟶ T y := Under.homMk (U.map (G.map f.right)) (by
    change (x.hom ≫ adj.unit.app x.right) ≫ _ = y.hom ≫ _
    rw [Category.assoc, ← Under.w f, Category.assoc]
    exact congrArg (x.hom ≫ ·) (adj.unit.naturality f.right).symm)
  let μ (x : C) : N.obj (U.obj (G.obj x)) ⟶ N.obj x := M.map (U.map (adj.counit.app (G.obj x)))
  have hμn {x y : C} (f : x ⟶ y) : N.map (U.map (G.map f)) ≫ μ y = μ x ≫ N.map f := by
    refine (M.map_comp _ _).symm.trans (Eq.trans ?_ (M.map_comp _ _))
    refine congrArg M.map ((U.map_comp _ _).symm.trans (Eq.trans ?_ (U.map_comp _ _)))
    exact congrArg U.map (adj.counit.naturality (G.map f))
  have hμ (x : C) : N.map (adj.unit.app x) ≫ μ x = 𝟙 _ := by
    refine (M.map_comp _ _).symm.trans (Eq.trans (congrArg M.map ?_) (M.map_id _))
    refine (U.map_comp _ _).symm.trans (Eq.trans (congrArg U.map ?_) (U.map_id _))
    exact adj.left_triangle_components x
  refine ⟨fun x => s (T x) ≫ μ x.right ≫ π.app x.right, fun {x y} f => ?_, fun x => ?_⟩
  · have a := hsn (Tm f)
    calc Q.map (U.map (G.map f.right)) ≫ s (T y) ≫ μ y.right ≫ π.app y.right
        = (Q.map (U.map (G.map f.right)) ≫ s (T y)) ≫ μ y.right ≫ π.app y.right :=
          (Category.assoc _ _ _).symm
      _ = (s (T x) ≫ N.map (U.map (G.map f.right))) ≫ μ y.right ≫ π.app y.right :=
          congrArg (· ≫ μ y.right ≫ π.app y.right) a
      _ = s (T x) ≫ (N.map (U.map (G.map f.right)) ≫ μ y.right) ≫ π.app y.right := by
          simp only [Category.assoc]
      _ = s (T x) ≫ (μ x.right ≫ N.map f.right) ≫ π.app y.right := by rw [hμn]
      _ = (s (T x) ≫ μ x.right ≫ π.app x.right) ≫ Q.map f.right := by
          simp only [Category.assoc, π.naturality]
  · have a := hsn (Tη x)
    calc Q.map (adj.unit.app x.right) ≫ s (T x) ≫ μ x.right ≫ π.app x.right
        = (Q.map (adj.unit.app x.right) ≫ s (T x)) ≫ μ x.right ≫ π.app x.right :=
          (Category.assoc _ _ _).symm
      _ = (s x ≫ N.map (adj.unit.app x.right)) ≫ μ x.right ≫ π.app x.right :=
          congrArg (· ≫ μ x.right ≫ π.app x.right) a
      _ = s x ≫ (N.map (adj.unit.app x.right) ≫ μ x.right) ≫ π.app x.right := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [hμ]
          exact (congrArg (s x ≫ ·) (Category.id_comp (π.app x.right))).trans (hsp x)

/-- Split descent. The derived restriction of split coefficients along F is
invertible. No crystalline comparison and no conservativity is used. -/
theorem Square.diagramRestriction_isIso (M : C ⥤ (ModuleCat.{1} A))
    (hM : splitCoefficients S.adj M) :
    IsIso (diagramRestriction M F) := by
  refine transferZero_isIso_of_embedding lim lim
    ((Functor.whiskeringLeft D C (ModuleCat.{1} A)).obj F) (coneRestriction A F)
    (splitCoefficients S.adj) (fun M hM => ?_) M hM
  exact ⟨S.G ⋙ S.U ⋙ M, unitMap S.adj M, unitMap_mono S.adj M hM,
    isZero_rightDerived_lim S.adj S.ho (S.U ⋙ M), S.restrict_isZero (S.U ⋙ M),
    S.restrict_isIso (S.U ⋙ M), split_cokernel S.adj M hM⟩

end Restrict

end Masullo.Foundations.PrismaticSite.SplitDescent
