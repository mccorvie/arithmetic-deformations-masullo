module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Formal

/-!
# The coherent formal AΩ diagram on the intersections of a finite cover

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Theorem 17.2, pp. 117–120.
For a finite affine cover `U` of a smooth integral scheme `Y` and an integral
model `D` over `𝒪_C`, the preimages in the special fibre of the intersections
of `U` form a diagram of formal opens indexed by the same poset as the coherent
q-crystalline diagram. Derived sections of formal AΩ over this diagram give a
coherent diagram of `A_inf`-modules whose unbounded derived limit computes
formal sections by Zariski descent. This holds for an empty scheme and for
empty special fibres.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.DerivedFunctor
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Thin

variable (T : Type) [TopologicalSpace T]

instance formalOpensThin : Quiver.IsThin (FormalOpens T) :=
  fun X Y => inferInstanceAs (Subsingleton (X.down ⟶ Y.down))

end Thin

instance intersectionsThin {Y : Scheme.{0}} (U : FiniteAffines Y) :
    Quiver.IsThin U.intersections :=
  fun s t => inferInstanceAs (Subsingleton (s ⟶ t))

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (Y : SmSch)
  (U : FiniteAffines Y.obj) (D : QIntegralModel c Y)

/-- The formal open of the special fibre lying over an intersection of the cover. -/
@[expose] def formalCoverOpen (s : U.intersections) : FormalOpens (formalSpace D.a) :=
  ⟨⟨Subtype.val ⁻¹' ((D.π ⁻¹ᵁ U.meet s : D.Z.Opens) : Set D.Z),
    (D.π ⁻¹ᵁ U.meet s).isOpen.preimage continuous_subtypeVal⟩⟩

theorem mem_formalCoverOpen (s : U.intersections) (z : formalSpace D.a) :
    z ∈ (formalCoverOpen c Y U D s).down ↔ D.π z.val ∈ U.meet s := Iff.rfl

theorem formalCoverOpen_antitone {s t : U.intersections} (h : s ≤ t) :
    (formalCoverOpen c Y U D t).down ≤ (formalCoverOpen c Y U D s).down :=
  fun _ hz => U.antitone_meet h hz

/-- Paper: Complete I.3.5.3.2, p. 103. The diagram of formal opens over the
intersections of the cover, indexed by the same poset as the q-diagram. -/
@[expose] def formalCoverFun : U.intersections ⥤ (FormalOpens (formalSpace D.a))ᵒᵖ where
  obj s := op (formalCoverOpen c Y U D s)
  map {s t} h := (homOfLE (formalCoverOpen_antitone c Y U D (leOfHom h))).op

theorem formalCover_coversTop :
    (formalZariski D.a).CoversTop fun s => ((formalCoverFun c Y U D).obj s).unop := by
  intro W z hz
  obtain ⟨i, hi⟩ := U.covers (D.π z.val)
  let s : U.intersections := ⟨{i}, Set.singleton_nonempty _⟩
  have hs : U.opens i ≤ U.meet s :=
    U.le_meet fun j hj => le_of_eq (congrArg U.opens (Set.mem_singleton_iff.mp hj).symm)
  refine ⟨⟨W.down ⊓ (formalCoverOpen c Y U D s).down⟩, homOfLE inf_le_left, ?_, hz, hs hi⟩
  exact ⟨s, ⟨homOfLE inf_le_right⟩⟩

theorem formalCover_directed (W : (FormalOpens (formalSpace D.a))ᵒᵖ) (i j : U.intersections)
    (a : (formalCoverFun c Y U D).obj i ⟶ W) (b : (formalCoverFun c Y U D).obj j ⟶ W) :
    ∃ (k : U.intersections) (_ : i ⟶ k) (_ : j ⟶ k),
      Nonempty ((formalCoverFun c Y U D).obj k ⟶ W) := by
  let k : U.intersections := ⟨i.val ∪ j.val, i.property.inl⟩
  have ha : W.unop.down ≤ (formalCoverOpen c Y U D i).down := leOfHom a.unop
  have hb : W.unop.down ≤ (formalCoverOpen c Y U D j).down := leOfHom b.unop
  have hk : W.unop.down ≤ (formalCoverOpen c Y U D k).down := by
    intro z hz
    have hm : U.meet i ⊓ U.meet j ≤ U.meet k := by
      refine U.le_meet ?_
      rintro x (hx | hx)
      · exact inf_le_left.trans (U.meet_le i hx)
      · exact inf_le_right.trans (U.meet_le j hx)
    exact hm ⟨ha hz, hb hz⟩
  exact ⟨k, homOfLE (Set.subset_union_left : i ≤ k), homOfLE (Set.subset_union_right : j ≤ k),
    ⟨(homOfLE hk).op⟩⟩

/-- Left Kan extension along the formal cover diagram is exact. -/
theorem formalCover_exactLan :
    PreservesFiniteLimits ((formalCoverFun c Y U D).lan :
      (U.intersections ⥤ ModuleCat.{1} (ULift.{1} (Ainf c))) ⥤
        ((FormalOpens (formalSpace D.a))ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  coverLan_exact (formalCoverFun c Y U D) (ULift.{1} (Ainf c)) (formalCover_directed c Y U D)

/-- Zariski descent on the formal model for the cover diagram, valid for an empty
scheme and an empty special fibre. -/
theorem limit_formal (P : Sheaf (formalZariski D.a) (ModuleCat.{1} (ULift.{1} (Ainf c))))
    [HasLimit P.obj] [HasLimit (formalCoverFun c Y U D ⋙ P.obj)] :
    IsIso (limit.pre P.obj (formalCoverFun c Y U D)) :=
  coverLimit_isIso (formalZariski D.a) (formalCoverFun c Y U D) P.obj P.property
    (formalCover_coversTop c Y U D) (formalCover_directed c Y U D)

/-- Sections of sheaves of `A_inf`-modules over the cover diagram, with scalars
returned to `A_inf`. -/
@[expose] def formalCoverSections :
    Sheaf (formalZariski D.a) (ModuleCat.{1} (ULift.{1} (Ainf c))) ⥤
      (U.intersections ⥤ ModuleCat.{1} (Ainf c)) :=
  coverSiteSections (formalZariski D.a) (ULift.{1} (Ainf c)) (formalCoverFun c Y U D)
    (ULift.ringEquiv (R := Ainf c)).symm

/-- Paper: Complete I.3.5.3.2, p. 103. The coherent diagram of derived formal AΩ
sections over the intersections of the cover. -/
@[expose] def formalCoverDiagram : DerivedCategory (U.intersections ⥤ ModuleCat.{1} (Ainf c)) :=
  (coverDerivedSections (formalZariski D.a) (ULift.{1} (Ainf c)) (formalCoverFun c Y U D)
    (ULift.ringEquiv (R := Ainf c)).symm).obj (AΩ_formal c D.atlas)

/-- Paper: Complete I.3.5.3.2, p. 103. Zariski descent of formal AΩ along the
common-index cover diagram. -/
def formalCoverDescent :
    formalSections c D.atlas ≅
      (coverDerivedLimit U.intersections (Ainf c)).obj (formalCoverDiagram c Y U D) :=
  (coverDescent (formalZariski D.a) (ULift.{1} (Ainf c)) (formalCoverFun c Y U D)
    (ULift.ringEquiv (R := Ainf c)).symm (formalCover_exactLan c Y U D)
    (fun P => limit_formal c Y U D P)).app (AΩ_formal c D.atlas)

/-- The descent isomorphism of formal AΩ is the component of `coverDescent`. -/
theorem formalCoverDescent_eq :
    formalCoverDescent c Y U D =
      (coverDescent (formalZariski D.a) (ULift.{1} (Ainf c)) (formalCoverFun c Y U D)
        (ULift.ringEquiv (R := Ainf c)).symm (formalCover_exactLan c Y U D)
        (fun P => limit_formal c Y U D P)).app (AΩ_formal c D.atlas) := by rfl

end Masullo.Foundations.PrismaticSite.AOmega
