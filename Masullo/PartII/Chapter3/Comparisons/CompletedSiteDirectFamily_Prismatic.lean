module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality

/-!
# Functoriality of the geometric pullback of prismatic cohomology

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The Adams pullback
`X ↦ X_p^(1)` is functorial for arbitrary maps of smooth `A₀`-schemes. Hence so is the pullback
`prismaticPullback` of `RΓ_Δ(X_p^(1)/B)`, which is the target of the naturality squares of the theorem.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted
open PrimewiseComparisonUncompleted.AdamsPullback

universe u

section Formal

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) {X Y Z : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))
  (g : Y ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))
  (h : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))

private theorem formalMap_snd (v : Y ⟶ X) (e : v ≫ f = g) (n : ℕ) :
    (formalMap P g f v e).app n ≫ pullback.snd f (baseMap P n) = pullback.snd g (baseMap P n) :=
  pullback.lift_snd _ _ _

private theorem formalMap_id (v : X ⟶ X) (e : v ≫ f = f) (hv : v = 𝟙 X) :
    formalMap P f f v e = 𝟙 _ := by
  subst hv
  refine PadicFormalTarget.Hom.ext (funext fun n => pullback.hom_ext ?_ ?_)
  · exact (formalMap_fst P f f (𝟙 X) e n).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (formalMap_snd P f f (𝟙 X) e n).trans (Category.id_comp _).symm

private theorem formalMap_comp (w : Z ⟶ Y) (v : Y ⟶ X) (t : Z ⟶ X) (ew : w ≫ g = h)
    (ev : v ≫ f = g) (et : t ≫ f = h) (ht : t = w ≫ v) :
    formalMap P h f t et = formalMap P h g w ew ≫ formalMap P g f v ev := by
  subst ht
  refine PadicFormalTarget.Hom.ext (funext fun n => pullback.hom_ext ?_ ?_)
  · refine (formalMap_fst P h f (w ≫ v) et n).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ v) (formalMap_fst P h g w ew n)).symm.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (formalMap_fst P g f v ev n)).symm.trans (Category.assoc _ _ _).symm
  · refine (formalMap_snd P f h (w ≫ v) et n).trans ((formalMap_snd P g h w ew n).symm.trans ?_)
    exact (congrArg (_ ≫ ·) (formalMap_snd P f g v ev n)).symm.trans (Category.assoc _ _ _).symm

end Formal

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y Z : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (h : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "r" => Spec.map (CommRingCat.ofHom (completedResidue G p))

private theorem baseChange_fst (v : Y ⟶ X) (e : v ≫ f = g) :
    baseChange v g f p e ≫ pullback.fst f r = pullback.fst g r ≫ v := pullback.lift_fst _ _ _

private theorem baseChange_snd (v : Y ⟶ X) (e : v ≫ f = g) :
    baseChange v g f p e ≫ pullback.snd f r = pullback.snd g r := pullback.lift_snd _ _ _

variable [Fact p.val.Prime]

/-- The map of Adams pullbacks along the identity is the identity. -/
theorem adamsPullbackMap_id (e : 𝟙 X ≫ f = f) :
    AdamsPullback.map (𝟙 X) f f N p e = 𝟙 _ := by
  refine formalMap_id _ _ _ _ (pullback.hom_ext ?_ ?_)
  · exact (baseChange_fst f f p (𝟙 X) e).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (baseChange_snd f f p (𝟙 X) e).trans (Category.id_comp _).symm

/-- The map of Adams pullbacks along a composite is the composite of the maps. -/
theorem adamsPullbackMap_comp (w : Z ⟶ Y) (v : Y ⟶ X) (ew : w ≫ g = h) (ev : v ≫ f = g)
    (et : (w ≫ v) ≫ f = h) :
    AdamsPullback.map (w ≫ v) h f N p et =
      AdamsPullback.map w h g N p ew ≫ AdamsPullback.map v g f N p ev := by
  refine formalMap_comp _ _ _ _ _ _ _ _ _ _ (pullback.hom_ext ?_ ?_)
  · refine (baseChange_fst f h p (w ≫ v) et).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ v) (baseChange_fst g h p w ew)).symm.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (baseChange_fst f g p v ev)).symm.trans (Category.assoc _ _ _).symm
  · refine (baseChange_snd f h p (w ≫ v) et).trans ((baseChange_snd g h p w ew).symm.trans ?_)
    exact (congrArg (_ ≫ ·) (baseChange_snd f g p v ev)).symm.trans (Category.assoc _ _ _).symm

end Adams

section Smooth

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

/-- The map `X_p^(1) ⟶ X_p^(1)` attached to the identity is the identity. -/
theorem adamsMap_id : adamsMap N p J (𝟙 X) = 𝟙 _ :=
  adamsPullbackMap_id _ (JointCompletion.normalization J) p _

/-- The maps `Y_p^(1) ⟶ X_p^(1)` attached to maps of smooth `A₀`-schemes compose. -/
theorem adamsMap_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    adamsMap N p J (g ≫ h) = adamsMap N p J g ≫ adamsMap N p J h :=
  adamsPullbackMap_comp _ _ _ (JointCompletion.normalization J) p _ _ _ _ _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The geometric pullback of prismatic cohomology along the
identity is the identity. -/
theorem prismaticPullback_id : prismaticPullback N p J (𝟙 X) = 𝟙 _ :=
  (congrArg (deltaPullback _) (adamsMap_id N p J)).trans (deltaPullback_id _ _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The geometric pullback of prismatic cohomology along a
composite is the composite of the pullbacks. -/
theorem prismaticPullback_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    prismaticPullback N p J (g ≫ h) = prismaticPullback N p J h ≫ prismaticPullback N p J g :=
  (congrArg (deltaPullback _) (adamsMap_comp N p J g h)).trans (deltaPullback_comp _ _ _)

end Smooth

end Masullo.ADIV.CompletedEtaleComparison
