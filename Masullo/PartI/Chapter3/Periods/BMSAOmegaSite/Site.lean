module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Completion

/-!
# Affinoid perfectoid towers over the generic fibre of the formal affine

BMS1 §5, pp. 45–47. Keep the étale stages, not just the completed
perfectoid algebra. Morphisms must factor at finite stages. We use
the integral affinoid presentation predicates from Appendix A.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite Masullo.ADI.Scholze
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "SmoothZ" => smoothZ.FullSubcategory
variable (R : SmoothZ)
local notation "O" => (Masullo.ADII.Scholze.valuationRing c.C)
local notation "B" => (Functor.obj (qTarget (QBase.period c)) R : CommAlgCat O)

/-- Paper: BMS1 §5, p. 46. A presentation of a pro-étale affinoid over
the generic fibre of Spf B. The stages are embedded in the completed
integral ring. Saturation and density express completion of their union. -/
structure AffinoidTower where
  T : CommAlgCat.{0} O
  point : B →ₐ[O] T
  complete : IsAdicComplete (Ideal.span {(p.val : T)}) T
  regular : IsSMulRegular T (p.val : T)
  closed : IsIntegrallyClosedIn T (Localization.Away (p.val : T))
  stages : Set (Subalgebra O T)
  inhabited : stages.Nonempty
  directed : DirectedOn (· ≤ ·) stages
  base : ∀ S ∈ stages, ∀ b, point b ∈ S
  adic : ∀ S ∈ stages, S ≠ ⊤ → IsAdicComplete (Ideal.span {(p.val : S)}) S
  integral : ∀ S ∈ stages, S ≠ ⊤ → IsIntegrallyClosedIn S (Localization.Away (p.val : S))
  etale : ∀ S ∈ stages, ∃ f : B →+* S, S.val.toRingHom.comp f = point.toRingHom ∧
    (Function.Bijective f ∨ IsEtaleAffinoid p f)
  transition : ∀ S ∈ stages, ∀ U ∈ stages, ∀ h : S ≤ U,
    S = U ∨ IsFiniteEtaleCover p (Subalgebra.inclusion h).toRingHom
  dense : ∀ x : T, ∀ n : ℕ, ∃ S ∈ stages, ∃ y ∈ S, ∃ z : T, x = y + (p.val : T)^n * z
  saturated : ∀ S ∈ stages, ∀ x : T, (p.val : T) * x ∈ S → x ∈ S

namespace AffinoidTower
variable {c R}

/-- A pro-morphism in ring variance. The factorization condition retains
the uncompleted pro-object when passing to maps of completed rings. -/
@[ext] structure Hom (U V : AffinoidTower c R) where
  map : U.T ⟶ V.T
  over : ∀ b, map.hom (U.point b) = V.point b
  stage : ∀ S ∈ U.stages, ∃ T ∈ V.stages, ∀ x ∈ S, map.hom x ∈ T

instance instCategoryAffinoidTower : Category.{0} (AffinoidTower c R) where
  Hom := Hom
  id U := ⟨𝟙 _, fun _ => rfl, fun S h => ⟨S, h, fun _ hx => hx⟩⟩
  comp f g := ⟨f.map ≫ g.map, fun b => (congrArg g.map.hom (f.over b)).trans (g.over b),
    fun S h => by
      obtain ⟨T, ht, hf⟩ := f.stage S h
      obtain ⟨L, hl, hg⟩ := g.stage T ht
      exact ⟨L, hl, fun x hx => hg _ (hf x hx)⟩⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

/-- A one-stage tower, so that the chart itself is étale. -/
@[expose] def finiteStage (U : AffinoidTower c R) : Prop := ⊤ ∈ U.stages

/-- Base change of a morphism between ordinary affinoid charts.
A pushout in rings corresponds to a pullback on the analytic side. -/
@[expose] def chartChange {U V : AffinoidTower c R} (f : U ⟶ V) (finite : Bool) : Prop :=
  ∃ (S T : AffinoidTower c R) (g : S ⟶ T) (a : S ⟶ U) (b : T ⟶ V),
    S.finiteStage ∧ T.finiteStage ∧ IsPushout g a b f ∧
      (if finite then IsFiniteEtaleCover p g.map.hom.toRingHom
       else Function.Bijective g.map.hom ∨ IsEtaleAffinoid p g.map.hom.toRingHom)

/-- The map from the strict initial segment of a well-ordered diagram
to the given term. -/
@[expose] def segmentCone {I : Type} [LinearOrder I] (F : I ⥤ AffinoidTower c R) (i : I) :
    Cocone ((OrderHom.Subtype.val (· < i)).monotone.functor ⋙ F) where
  pt := F.obj i
  ι := { app := fun j => F.map (homOfLE j.property.le)
         naturality := by
           intro j k f
           change F.map _ ≫ F.map _ = _ ≫ 𝟙 _
           rw [← F.map_comp, Category.comp_id]
           rfl }

/-- Paper: BMS1 §5, pp. 45–46. An étale change followed by a possibly
transfinite sequence of finite étale surjections, continuous at limits. -/
@[expose] def coverMap {U V : AffinoidTower c R} (f : U ⟶ V) : Prop :=
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : OrderBot I) (_ : OrderTop I)
    (F : I ⥤ AffinoidTower c R) (a : U ⟶ F.obj ⊥) (e : F.obj ⊤ ≅ V),
    chartChange a false ∧ f = a ≫ F.map (homOfLE bot_le) ≫ e.hom ∧
    (∀ i j (h : i ⋖ j), chartChange (F.map (homOfLE h.le)) true) ∧
    ∀ i, i ≠ ⊥ → (¬∃ j, j ⋖ i) → Nonempty (IsColimit (segmentCone F i))

end AffinoidTower

/-- Paper: BMS1 §5, p. 46. The affinoid perfectoid objects among towers. -/
@[expose] def perfectoidTowers : ObjectProperty (AffinoidTower c R) :=
  fun U => IsPerfectoidTest p c.C U.T

local notation "PT" => ObjectProperty.FullSubcategory (perfectoidTowers c R)

/-- Paper: BMS1 §5, pp. 45–46. Covering families of the perfectoid basis
are jointly surjective, with the well-ordered presentation on every arrow. -/
@[expose] def towerCovers : Precoverage PTᵒᵖ where
  coverings U := {s | ∃ (m : ℕ) (V : Fin m → PT) (f : ∀ i, U.unop ⟶ V i),
    (∀ i, AffinoidTower.coverMap (f i).hom) ∧
    JointlySurjective p (T := fun i => (V i).obj.T) (fun i => (f i).hom.map.hom.toRingHom) ∧
    s = Presieve.ofArrows (fun i => op (V i)) (fun i => (f i).op)}

/-- The small pro-étale topology in this affinoid presentation. -/
@[expose] def JPro : GrothendieckTopology (AsSmall.{1} PTᵒᵖ) :=
  AsSmall.down.inducedTopology (towerCovers c R).toGrothendieck

/-- The structure map retains the completed integral ring, forgetting
both the stages and the point of the target. -/
@[expose] def completedIntegral :
    (AsSmall.{1} PTᵒᵖ)ᵒᵖ ⥤ PerfectoidTest p c.C where
  obj U := ⟨(AsSmall.down.obj U.unop).unop.obj.T, (AsSmall.down.obj U.unop).unop.property⟩
  map f := ObjectProperty.homMk (AsSmall.down.map f.unop).unop.hom.map

/-- The coefficient ring on the period base. -/
@[expose] def Ainf := (QBase.period c).ring

local instance bmsNonunit : Fact ¬IsUnit (p.val : O) := c.nonunit

/-- Paper: BMS1 Definition 5.4(v)–(vi), p. 46. On the perfectoid basis
use the Witt vectors of the tilt of the completed integral algebra.
Sheafification imposes descent before taking the derived completion. -/
@[expose] def wittSheaf :
    Sheaf (JPro c R) (ModuleCat.{1} (ULift.{1} (Ainf c))) :=
  (presheafToSheaf (JPro c R) _).obj (completedIntegral c R ⋙ testPeriodAlg p c.C ⋙
    forget₂ (CommAlgCat.{0} (Ainf c)) (AlgCat.{0} (Ainf c)) ⋙
    forget₂ (AlgCat.{0} (Ainf c)) (ModuleCat.{0} (Ainf c)) ⋙
    ModuleCat.uliftFunctor.{1,0} (Ainf c) ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Ainf c)).toRingHom)

/-- Paper: BMS1 Definition 5.4(vi), p. 46, and Remark 5.5, p. 47.
Fontaine's period complex is Rlim of the derived p-power reductions
in the pro-étale sheaf category. -/
@[expose] def AinfComplex :
    DerivedCategory (Sheaf (JPro c R) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  DerivedCategory.Plus.ι.obj (derivedPCompletion p.val (wittSheaf c R))

/-- Paper: BMS1 Definition 9.1, p. 69. The space underlying the formal
spectrum is the spectrum of its reduction modulo p. -/
@[expose] def JZar : GrothendieckTopology
    (AsSmall.{1} (TopologicalSpace.Opens (PrimeSpectrum (B ⧸ Ideal.span {(p.val : B)})))) :=
  AsSmall.down.inducedTopology (Opens.grothendieckTopology _)

/-- At ℤ the one-stage tower with completed integral algebra 𝒪 is an
object of the perfectoid basis. Its structure map is an isomorphism. -/
@[expose] def pointTower : (perfectoidTowers c integerPoint).FullSubcategory := by
  let : IsAdicComplete (Ideal.span {(p.val : (QBase.period c).V)}) (QBase.period c).V := c.adic
  let : IsAdicComplete (Ideal.span {(p.val : O)}) O := c.adic
  have h := isPerfectoidTest_valuationRing (p := p) (C := c.C)
  let e := integerTargetEquiv (QBase.period c)
  let T : CommAlgCat.{0} O := CommAlgCat.of O O
  let U : AffinoidTower c integerPoint :=
    { T := T
      point := e.toAlgHom
      complete := h.complete
      regular := h.regular
      closed := h.integrallyClosed
      stages := {⊤}
      inhabited := Set.singleton_nonempty _
      directed := fun _ _ _ _ => ⟨⊤, rfl, le_top, le_top⟩
      base := by rintro _ rfl b; exact Algebra.mem_top
      adic := fun _ hs ne => (ne hs).elim
      integral := fun _ hs ne => (ne hs).elim
      etale := by
        rintro S hs
        obtain rfl : S = ⊤ := hs
        let g := (Subalgebra.topEquiv (R := ↥O) (A := T)).symm
        exact ⟨g.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom, rfl,
          Or.inl (g.bijective.comp e.bijective)⟩
      transition := fun _ hs _ ht _ =>
        Or.inl ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)
      dense := fun x _ => ⟨⊤, rfl, x, Algebra.mem_top, 0, by simp⟩
      saturated := fun S hs x _ => by
        obtain rfl : S = ⊤ := hs
        exact Algebra.mem_top }
  exact ⟨U, h⟩

theorem periodPointTower :
    ∃ U : (perfectoidTowers c integerPoint).FullSubcategory,
      U.obj.finiteStage ∧ Function.Bijective U.obj.point := by
  let : IsAdicComplete (Ideal.span {(p.val : (QBase.period c).V)}) (QBase.period c).V := c.adic
  exact ⟨pointTower c, rfl, (integerTargetEquiv (QBase.period c)).bijective⟩

end Masullo.Foundations.PrismaticSite
