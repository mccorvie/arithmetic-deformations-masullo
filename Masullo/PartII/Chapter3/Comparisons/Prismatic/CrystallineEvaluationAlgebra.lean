module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoefficientAlgebras
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFlatAlgebra
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineQuotientTests

/-!
# Evaluation of the flat prismatic algebra on marked tests

Paper: Complete Theorem II.3.8.2.1, pp. 208–209, display (II.3.8.2.3),
using Theorem II.3.7.1.2, p. 202. Evaluation is multiplicative on strings
before totalization. We separate its construction from the identification
of the resulting additive maps with the marked comparisons.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineEvaluationAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.SmallModel
open Prismatic Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open CrystallineTower.Marked MarkedDescent

attribute [local instance] HasDerivedCategory.standard

universe u

section Strings

variable {I : Type u} [SmallCategory I]

section Reindex

variable {R : Type u} [CommRing R] (D : I ⥤ CommAlgCat.{u} R)

/-- Move the universe lift from the product algebra to the indexing category.
The last vertex and all maps out of the last selected vertex are unchanged. -/
@[expose] def stringsIso :
    (lift R).obj (strings D) ≅ replacement ((AsSmall.down : AsSmall.{u+1} I ⥤ I) ⋙ D) :=
  NatIso.ofComponents (fun _ =>
    { hom := CommAlgCat.ofHom
        { toFun := fun x s => x.down (s ⋙ AsSmall.down)
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      inv := CommAlgCat.ofHom
        { toFun := fun x => ULift.up (fun s => x (s ⋙ AsSmall.up))
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
      inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl) })
    (fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

theorem stringsIso_apply (a : SimplexCategory) (x : (strings D).obj a)
    (s : Fin (a.len + 1) ⥤ AsSmall.{u+1} I) :
    ((stringsIso D).hom.app a).hom (ULift.up x) s = x (s ⋙ AsSmall.down) := rfl

theorem stringsIso_inv_apply (a : SimplexCategory)
    (x : (replacement ((AsSmall.down : AsSmall.{u+1} I ⥤ I) ⋙ D)).obj a)
    (s : Fin (a.len + 1) ⥤ I) :
    (((stringsIso D).inv.app a).hom x).down s = x (s ⋙ AsSmall.up) := rfl

end Reindex

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}
  {D : I ⥤ CommAlgCat.{u} P.obj.carrier} (V : I ⥤ (Site P Y)ᵒᵖ)
  (e : V ⋙ deltaRings P Y ≅ D)

/-- Restrict site cochains to the strings of pointed tests indexed by the raised category. -/
@[expose] def readStrings :
    siteCochains P Y ⟶ replacement ((AsSmall.down : AsSmall.{u+1} I ⥤ I) ⋙ V ⋙ deltaRings P Y) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ AsSmall.down ⋙ V)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Read the site cochains on a
diagram of pointed tests and identify their coefficients at the last vertex. -/
@[expose] def evaluate :
    siteCochains P Y ⟶ (lift P.obj.carrier).obj (strings D) :=
  readStrings V ≫ (replacementMapIso (Functor.isoWhiskerLeft AsSmall.down e)).hom ≫
    (stringsIso D).inv

theorem evaluate_strings :
    evaluate V e ≫ (stringsIso D).hom =
      readStrings V ≫ (replacementMapIso (Functor.isoWhiskerLeft AsSmall.down e)).hom := by
  rw [evaluate, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem evaluate_apply (a : SimplexCategory) (x : (siteCochains P Y).obj a)
    (s : Fin (a.len + 1) ⥤ I) :
    (((evaluate V e).app a).hom x).down s =
      (e.hom.app (s.obj (Fin.last a.len))).hom (x (s ⋙ V)) := rfl

/-- On Roos cochains the input lift belongs to the last test ring, while
the output lift encloses the entire product over the small strings. -/
theorem evaluate_roos_apply (n : ℕ) (x : (sectionObjC P Y).X n)
    (s : Fin (n + 1) ⥤ I) :
    ((((cochains P.obj.carrier).map (evaluate V e)).f n).hom
      (((roosToTotalComplexIso P Y).hom.f n).hom x)).down s =
      (e.hom.app (s.obj (Fin.last n))).hom (x (s ⋙ V)).down := rfl

/-- A separately constructed additive evaluation agrees as
a cochain map once it has the same last-vertex formula. -/
theorem evaluate_roos_ext
    (g : sectionObjC P Y ⟶ (cochains P.obj.carrier).obj ((lift P.obj.carrier).obj (strings D)))
    (h : ∀ (n : ℕ) (x : (sectionObjC P Y).X n) (s : Fin (n + 1) ⥤ I),
      ((g.f n).hom x).down s =
        (e.hom.app (s.obj (Fin.last n))).hom (x (s ⋙ V)).down) :
    g = (roosToTotalComplexIso P Y).hom ≫ (cochains P.obj.carrier).map (evaluate V e) := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext (funext (h n x)))

end Strings

open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
attribute [local instance] uliftCategory

section Models

variable {R : Type} [CommRing R] {C : CosimplicialObject (CommAlgCat.{1} R)}
  {T : CosimplicialObject (CommAlgCat.{0} R)}

/-- For a lifted small algebra the original algebra is itself a small model. -/
@[expose] def liftModel (T : CosimplicialObject (CommAlgCat.{0} R)) :
    Model ((lift R).obj T) where
  alg := T
  map := 𝟙 _
  injective _ := Function.injective_id
  isIso := by rw [(total R).map_id]; infer_instance

/-- Restriction of a map to a small model, removing the lift at both ends. -/
@[expose] def restrictModelMap (M : Model C) (v : C ⟶ (lift R).obj T) : M.alg ⟶ T :=
  have : (lift R).Full := by unfold lift upAlg; infer_instance
  (lift R).preimage (M.map ≫ v)

theorem restrictModelMap_lift (M : Model C) (v : C ⟶ (lift R).obj T) :
    (lift R).map (restrictModelMap M v) ≫ (liftModel T).map = M.map ≫ v := by
  have : (lift R).Full := by unfold lift upAlg; infer_instance
  exact (Category.comp_id _).trans ((lift R).map_preimage _)

/-- Realize the target in the given resolution of its coefficient diagram. -/
@[expose] def stringsUnderlying {I : Type} [SmallCategory I] (D : I ⥤ CommAlgCat.{0} R)
    (K : InjectiveResolution (D ⋙ CechCochains.forgetMod R)) :
    (raise R).obj ((algebraToDerived (CommRingCat.of R)).obj (.mk (derivedAlgebra (strings D)))) ≅
      largeSections K :=
  (raise R).mapIso (derivedUnderlying (strings D)) ≪≫ totalSections D K

end Models

section Transport

variable {C : Type*} [Category* C] {X Y A B D E : C}

private theorem sections_square (i : X ≅ A) (j : Y ≅ B) (d : A ≅ D) (s : Y ≅ E)
    (f : X ⟶ Y) (g : A ⟶ B) (h : f ≫ j.hom = i.hom ≫ g) :
    f ≫ s.hom = (i ≪≫ d).hom ≫ d.inv ≫ g ≫ j.inv ≫ s.hom := by
  rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
    Category.assoc, Iso.hom_inv_id_assoc]

private theorem total_isIso (j : Y ≅ B) (d : A ≅ D) (s : Y ≅ E) (g : A ⟶ B)
    (h : IsIso (d.inv ≫ g ≫ j.inv ≫ s.hom)) : IsIso g := by
  have w : g = d.hom ≫ (d.inv ≫ g ≫ j.inv ≫ s.hom) ≫ s.inv ≫ j.hom := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [w]
  infer_instance

end Transport

section Evaluation

variable {I : Type} [SmallCategory I] {l : ℕ} [Fact l.Prime]
  {P : BP.{0} l} {Y : PadicFormalTarget P} {D : I ⥤ CommAlgCat.{0} P.obj.carrier}
  (V : I ⥤ (Site P Y)ᵒᵖ) (e : V ⋙ deltaRings P Y ≅ D)
  (M : Model (siteCochains P Y))

local notation "R" => PrismCat.carrier (ObjectProperty.FullSubcategory.obj P)
local notation "U" => algebraToDerived (CommRingCat.of R)

/-- The strict map of small cosimplicial algebras induces an edge without any
hypothesis on the cohomology of evaluation. -/
@[expose] def evaluationEdge : Edge (derivedAlgebra M.alg) (derivedAlgebra (strings D)) :=
  derivedMap (restrictModelMap M (evaluate V e))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Multiplicative evaluation
in the homotopy category of derived commutative algebras. -/
@[expose] def evaluationMap :
    HomotopyCategory.mk (derivedAlgebra M.alg) ⟶ HomotopyCategory.mk (derivedAlgebra (strings D)) :=
  homMk (evaluationEdge V e M)

/-- The underlying morphism on the two models is evaluation on total complexes. -/
theorem evaluationMap_total :
    (raise R).map ((U).map (evaluationMap V e M)) ≫
        (modelUnderlying (liftModel (strings D))).hom =
      (modelUnderlying M).hom ≫ (total R).map (evaluate V e) :=
  modelUnderlying_natural M (liftModel (strings D)) (evaluate V e)
    (restrictModelMap M (evaluate V e)) (restrictModelMap_lift M (evaluate V e))

theorem evaluationEdge_isEquivalence (h : IsIso ((total R).map (evaluate V e))) :
    (evaluationEdge V e M).IsEquivalence :=
  model_isEquivalence M (liftModel (strings D)) (evaluate V e)
    (restrictModelMap M (evaluate V e)) (restrictModelMap_lift M (evaluate V e)) h

theorem evaluationMap_isIso (h : IsIso ((total R).map (evaluate V e))) :
    IsIso (evaluationMap V e M) :=
  (evaluationEdge_isEquivalence V e M h).isIso_homotopyCategoryHomMk

variable (K : InjectiveResolution (D ⋙ CechCochains.forgetMod P.obj.carrier))

/-- Evaluation on total complexes between the specified additive models.
The identity model identifies the lifted product with its derived algebra. -/
@[expose] def evaluationSections : RGammaDelta P Y ⟶ largeSections K :=
  (toDelta P Y).inv ≫ (total R).map (evaluate V e) ≫
    (modelUnderlying (liftModel (strings D))).inv ≫ (stringsUnderlying D K).hom

theorem evaluationMap_sections :
    (raise R).map ((U).map (evaluationMap V e M)) ≫ (stringsUnderlying D K).hom =
      (modelUnderlying M ≪≫ toDelta P Y).hom ≫ evaluationSections V e K :=
  sections_square (modelUnderlying M) (modelUnderlying (liftModel (strings D)))
    (toDelta P Y) (stringsUnderlying D K) _ _ (evaluationMap_total V e M)

theorem evaluationMap_isIso_of_sections (h : IsIso (evaluationSections V e K)) :
    IsIso (evaluationMap V e M) :=
  evaluationMap_isIso V e M (total_isIso (modelUnderlying (liftModel (strings D)))
    (toDelta P Y) (stringsUnderlying D K) ((total R).map (evaluate V e)) h)

end Evaluation

section Adams

open Masullo.PartII.Chapter2
attribute [local instance] CanonicalComparison.smoothJoint

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (M : MarkedFamily p J.normalization (J.structureMap f))

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "U" => algebraToDerived (CommRingCat.of B)
local notation "𝐏" => completedBP p (JointCompletion.normalization J)
local notation "Y" => adamsOver p (JointCompletion.normalization J)
  (JointCompletion.structureMap J f)

/-- The source comparison uses the actual small model from the primewise theorem. -/
theorem flatUnderlying :
    flatSiteAlgebraUnderlying f N p J =
      modelUnderlying (flatSiteModel f N p J) ≪≫ toDelta 𝐏 Y := by
  rw [toDelta_completed]
  exact Iso.ext (flatSiteAlgebraUnderlying_roos f N p J)

/-- Paper: Complete Theorems II.3.7.1.2 and II.3.8.2.1, pp. 202 and 208.
Evaluate the flat-site algebra on the marked integral Adams diagonals. -/
@[expose] def adamsEvaluation :
    HomotopyCategory.mk (flatSiteDerivedAlgebra f N p J) ⟶
      HomotopyCategory.mk (derivedAlgebra (strings M.algebras)) :=
  evaluationMap M.adamsTests M.adamsTestsIso (flatSiteModel f N p J)

theorem adamsEvaluation_isIso_of_total
    (h : IsIso ((total B).map (evaluate M.adamsTests M.adamsTestsIso))) :
    IsIso (adamsEvaluation M) :=
  evaluationMap_isIso M.adamsTests M.adamsTestsIso (flatSiteModel f N p J) h

variable (K : InjectiveResolution
  (M.algebras ⋙ CechCochains.forgetMod (CompletedBase J.prism p)))

theorem adamsEvaluation_sections :
    (raise B).map ((U).map (adamsEvaluation M)) ≫ (stringsUnderlying M.algebras K).hom =
      (flatSiteAlgebraUnderlying f N p J).hom ≫
        evaluationSections M.adamsTests M.adamsTestsIso K := by
  rw [flatUnderlying]
  exact evaluationMap_sections M.adamsTests M.adamsTestsIso (flatSiteModel f N p J) K

/-- Identifying the additive evaluation with the marked source comparison in
one resolution suffices for multiplicative invertibility. -/
theorem adamsEvaluation_isIso
    (h : evaluationSections M.adamsTests M.adamsTestsIso K =
      (markedSourceComparison M).hom ≫ (raise B).map (Fibre.resolution K).hom) :
    IsIso (adamsEvaluation M) := by
  refine evaluationMap_isIso_of_sections M.adamsTests M.adamsTestsIso (flatSiteModel f N p J) K ?_
  rw [h]
  exact IsIso.comp_isIso' (markedSourceComparison M).isIso_hom
    ((raise B).mapIso (Fibre.resolution K)).isIso_hom

end Adams

section Composition

private theorem site_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} {A B E : D} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : F.obj X ≅ A) (j : F.obj Y ≅ B) (k : F.obj Z ≅ E) (a : A ⟶ B) (b : B ⟶ E)
    (h : F.map f ≫ j.hom = i.hom ≫ a) (w : F.map g ≫ k.hom = j.hom ≫ b) :
    F.map (f ≫ g) ≫ k.hom = i.hom ≫ a ≫ b := by
  rw [F.map_comp, Category.assoc, w, ← Category.assoc, h, Category.assoc]

end Composition

section Twist

open CrystallineTower.CechClosureAbelian CrystallineTower.Finite
open CrystallineTower.Marked.MarkedFamily

variable {A : Type} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} [Fact p.val.Prime]
  {N : Normalization G} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f] (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "cmp" => toDelta (crystallineBP p N) (twistedTarget f p N)

/-- The evaluation has precisely the coefficient change on quotient strings. -/
theorem twistedEvaluation_strings :
    evaluate M.twistedTests M.twistedTestsIso ≫ (stringsIso M.fibre).hom =
      readStrings M.twistedTests ≫ M.quotientStringsIso.hom :=
  evaluate_strings M.twistedTests M.twistedTestsIso

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluate the middle algebra
on the quotient tests of the twisted special fibre. -/
@[expose] def twistedEvaluation :
    HomotopyCategory.mk (middleAlgebra cmp) ⟶ HomotopyCategory.mk (markedAlgebra M) :=
  evaluationMap M.twistedTests M.twistedTestsIso (middleModel cmp)

/-- Continue from the marked reductions to the completed ordinary PD algebras. -/
@[expose] def crystallineEvaluation :
    HomotopyCategory.mk (middleAlgebra cmp) ⟶
      HomotopyCategory.mk (crystallineAlgebra p N f) :=
  twistedEvaluation M ≫ homMk (markedEdge M)

variable (K : InjectiveResolution M.fibreModules)
  (L : InjectiveResolution (completedModules p N f))

/-- The underlying evaluation computes the map into the specified marked resolution. -/
theorem twistedEvaluation_sections :
    (raise S).map ((U).map (twistedEvaluation M)) ≫ (markedUnderlying M K).hom =
      (middleUnderlying cmp).hom ≫ evaluationSections M.twistedTests M.twistedTestsIso K :=
  evaluationMap_sections M.twistedTests M.twistedTestsIso (middleModel cmp) K

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On underlying sections the
composite continues by the canonical crystalline comparison of the marked tower. -/
theorem crystallineEvaluation_site :
    (raise S).map ((U).map (crystallineEvaluation M)) ≫ (crystallineUnderlying M K L).hom =
      (middleUnderlying cmp).hom ≫ evaluationSections M.twistedTests M.twistedTestsIso K ≫
        (canonicalCrystallineIso K).hom :=
  site_square ((U) ⋙ raise S) (twistedEvaluation M) (homMk (markedEdge M))
    (middleUnderlying cmp) (markedUnderlying M K) (crystallineUnderlying M K L)
    _ _ (twistedEvaluation_sections M K) (markedEdge_site M K L)

theorem twistedEvaluation_isIso
    (h : IsIso ((total S).map (evaluate M.twistedTests M.twistedTestsIso))) :
    IsIso (twistedEvaluation M) :=
  evaluationMap_isIso M.twistedTests M.twistedTestsIso (middleModel cmp) h

/-- The remaining additive identification in a single resolution suffices
both for invertibility and for the prescribed canonical comparison on sections. -/
theorem crystallineEvaluation_canonical
    (h : evaluationSections M.twistedTests M.twistedTestsIso K =
      (CanonicalComparison.markedPresentation M K).hom) :
    IsIso (crystallineEvaluation M) ∧
    (raise S).map ((U).map (crystallineEvaluation M)) ≫ (crystallineUnderlying M K L).hom =
      (middleUnderlying cmp).hom ≫ (CanonicalComparison.canonicalComparison p N f).hom := by
  constructor
  · have h₁ : IsIso (twistedEvaluation M) :=
      evaluationMap_isIso_of_sections M.twistedTests M.twistedTestsIso (middleModel cmp) K
        (h.symm ▸ (CanonicalComparison.markedPresentation M K).isIso_hom)
    exact IsIso.comp_isIso' h₁ (markedEdge_isEquivalence M).isIso_homotopyCategoryHomMk
  · rw [crystallineEvaluation_site, h, CanonicalComparison.canonicalComparison_eq M K]
    rfl

end Twist

end Masullo.ADIV.PrimeComparison.CrystallineEvaluationAlgebra
