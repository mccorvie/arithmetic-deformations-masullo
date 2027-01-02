module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Alpha
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Homotopy

/-!
# The evaluation on smooth tests and the map `alphaB`

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Prismatic cochains of the Adams pullback are evaluated
on strings of smooth tests. The evaluation is natural for an arbitrary map `g : Y ⟶ X`. Restricted to
strings of affine étale charts and followed by the morphisms of tests `chartTests`, it is the
evaluation `alphaAlgebra` on the marked charts, hence `alphaB` and `adamsAlphaB`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimeComparison.Prismatic PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Replacements

variable {R : Type u} [CommRing R] {T : Type (u+1)} [SmallCategory T]
  {L : Type (u+1)} [Category.{u} L] {D₁ D₂ : L ⥤ CommAlgCat.{u} R}

-- A map of diagrams of algebras induces a map of cochains on strings.
private def ac_map (τ : D₁ ⟶ D₂) : replacement D₁ ⟶ replacement D₂ where
  app a := CommAlgCat.ofHom
    { toFun := fun x s => (τ.app (s.obj (Fin.last a.len))).hom (x s)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom
      (τ.naturality (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
      (x (θ.toOrderHom.toFunctor ⋙ s))

private theorem ac_follow {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z : C}
    {a b : X ⟶ Y} (h : F.map a = F.map b) (c : Y ⟶ Z) : F.map (a ≫ c) = F.map (b ≫ c) := by
  rw [F.map_comp, h, F.map_comp]

private theorem ac_ext {E : T ⥤ CommAlgCat.{u} R} {g h : replacement E ⟶ replacement D₂}
    (he : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L),
      (g.app a).hom x s = (h.app a).hom x s) : g = h :=
  NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => he a x s))

private theorem ac_slide (E : T ⥤ CommAlgCat.{u} R) {v w : L ⥤ T} (η : v ⟶ w) :
    (total R).map (evaluateStrings E v ≫ ac_map (Functor.whiskerRight η E)) =
      (total R).map (evaluateStrings E w) :=
  testFunctors_total_eq E η _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

-- The two descriptions of a map of test functors on strings agree on total complexes, when the values
-- are followed by a map of diagrams of algebras.
private theorem ac_total (E : T ⥤ CommAlgCat.{u} R) {v w : L ⥤ T} (η : v ⟶ w) (τ : w ⋙ E ⟶ D₂)
    (g h : replacement E ⟶ replacement D₂)
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L), (g.app a).hom x s =
      (τ.app (s.obj (Fin.last a.len))).hom
        ((E.map (η.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v))))
    (hh : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ L), (h.app a).hom x s =
      (τ.app (s.obj (Fin.last a.len))).hom (x (s ⋙ w))) :
    (total R).map g = (total R).map h := by
  have e₁ : g = (evaluateStrings E v ≫ ac_map (Functor.whiskerRight η E)) ≫ ac_map τ := ac_ext hg
  have e₂ : h = evaluateStrings E w ≫ ac_map τ := ac_ext hh
  subst e₁ e₂
  exact ac_follow (total R) (ac_slide E η) (ac_map τ)

end Replacements

section Evaluation

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  {N : AllOrders.Normalized G} {k : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N}
  (E : AdamsPresentations N k p J)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (g : Y ⟶ X)

local notation "N₁" => JointCompletion.normalization J
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "f₁" => JointCompletion.structureMap J f
local notation "R(" F ")" => PrismTest.rings (JointCompletion.structureMap J F) N₁ p
local notation "TC" => total B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "P₀" => completedBP p N₁
local notation "Dl(" F ")" => RGammaDelta P₀ (adamsOver p N₁ (JointCompletion.structureMap J F))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and Theorem II.3.7.1.4, p. 205. Cochains on strings of
smooth tests with values in the completed envelopes, as a cosimplicial `B`-algebra. -/
@[expose] def smoothAlgebra : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (smoothTests E f ⋙ R(f))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Evaluation of prismatic cochains on strings of smooth
tests. -/
@[expose] def smoothAlpha : replacement (R(f)) ⟶ smoothAlgebra E f :=
  evaluateStrings (R(f)) (smoothTests E f)

variable {f}

/-- Composition of the smooth tests of `Y` with `g : Y ⟶ X`, on cochains on strings with values in the
completed envelopes. -/
@[expose] def smoothAlgebraPull (w : g ≫ f = f') : smoothAlgebra E f ⟶ smoothAlgebra E f' where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ (SmoothChart.postcompose g w).prod (𝟭 SimplexCategory))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

-- The rings of a smooth test of `Y` and of its composite with `g` are equal.
private def ac_push (w : g ≫ f = f') :
    ((SmoothChart.postcompose g w).prod (𝟭 SimplexCategory) ⋙ smoothTests E f) ⋙
    R(f) ⟶ smoothTests E f' ⋙ R(f') where
  app i := 𝟙 (E.D.obj (i.1.presentation, i.2))
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On total complexes, evaluation on smooth tests is
natural for an arbitrary map `g : Y ⟶ X`. -/
theorem smoothAlpha_push (w : g ≫ f = f') :
    (TC).map (smoothAlpha E f) ≫ (TC).map (smoothAlgebraPull E g w) =
      (TC).map (pullTests N p J g w) ≫ (TC).map (smoothAlpha E f') := by
  refine ((TC).map_comp _ _).symm.trans (Eq.trans (Eq.symm ?_) ((TC).map_comp _ _))
  exact ac_total (R(f)) (smoothTestsPush E g w) (ac_push E g w) _ _
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

variable (f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The evaluation of the cohomology of the flat prismatic
site of `X_p^(1)` on strings of smooth tests. -/
@[expose] def smoothAdams [Fact p.val.Prime] : Dl(f) ⟶ (TC).obj (smoothAlgebra E f) :=
  (formerSectionsToTotal (J.structureMap f) J.normalization p).hom ≫ (TC).map (smoothAlpha E f)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The evaluation on smooth tests is natural for the
pullback `RΓ_Δ(X_p^(1)/B) ⟶ RΓ_Δ(Y_p^(1)/B)` along an arbitrary map `g : Y ⟶ X`. -/
theorem smoothAdams_push (w : g ≫ f = f') [Fact p.val.Prime] :
    smoothAdams E f ≫ (TC).map (smoothAlgebraPull E g w) =
      deltaPullback P₀ (pushMap N p J g w) ≫ smoothAdams E f' := by
  have h := formerSections_push N p J g w
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (smoothAlpha_push E g w)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

variable (f) [Smooth f] (M : MarkedCharts f N k p J)

local notation "c" => Functor.prod (SmoothChart.ofEtale f) (𝟭 SimplexCategory)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Restriction of cochains from strings of smooth tests to
strings of affine étale charts, with values transported to the rings of the marked charts by the
morphisms of tests `chartTests`. -/
@[expose] def smoothAlgebraCharts : smoothAlgebra E f ⟶ replacement (M.test ⋙ R(f)) where
  app a := CommAlgCat.ofHom
    { toFun := fun x s => (PrismTest.Hom.ring ((chartTests E M).app (s.obj (Fin.last a.len)))).hom
        (x (s ⋙ c))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact ConcreteCategory.congr_hom
      ((Functor.whiskerRight (chartTests E M) (R(f))).naturality
        (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
      (x (θ.toOrderHom.toFunctor ⋙ s ⋙ c))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On total complexes, evaluation on smooth tests
restricted to the affine étale charts is evaluation on the marked charts. -/
theorem smoothAlpha_charts :
    (TC).map (smoothAlpha E f) ≫ (TC).map (smoothAlgebraCharts E f M) =
      (TC).map (evaluateStrings (R(f)) M.test) := by
  refine ((TC).map_comp _ _).symm.trans ?_
  exact ac_total (R(f)) (chartTests E M) (𝟙 (M.test ⋙ R(f))) _ _
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the affine étale charts the evaluation on smooth
tests is the map `alphaB` of the primewise comparison. -/
theorem smoothAlpha_alphaB [Fact p.val.Prime] :
    (testTotal_exists f N p J).choose.hom ≫ (TC).map (smoothAlpha E f) ≫
        (TC).map (smoothAlgebraCharts E f (markedCharts f N k p J)) = alphaB f N k p J :=
  congrArg (_ ≫ ·) (smoothAlpha_charts E f (markedCharts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the affine étale charts the evaluation of the flat
prismatic site on smooth tests is the comparison `adamsAlphaB`. -/
theorem smoothAdams_charts [Fact p.val.Prime] :
    smoothAdams E f ≫ (TC).map (smoothAlgebraCharts E f (markedCharts f N k p J)) =
      (adamsAlphaB f N k p J).hom := by
  have h := smoothAlpha_charts E f (markedCharts f N k p J)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  have h' := adamsAlphaB_via_total f N k p J (testTotal_exists f N p J).choose
  refine Eq.trans ?_ h'
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm

end Evaluation

end Masullo.ADIV.CompletedEtaleComparison
