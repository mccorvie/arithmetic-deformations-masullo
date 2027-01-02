module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Comparison
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Equivalence

/-!
# Coefficient algebras for the crystalline comparison

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The two inputs to totalization are
the structure rings on the twisted prismatic site and the completed ordinary PD
envelopes on charts and simplices. The latter already form a small diagram.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineCoefficientAlgebras

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.SmallModel Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open CrystallineTower.Marked MarkedDescent
attribute [local instance] HasDerivedCategory.standard

universe u

section Replacement
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  (D : I ⥤ CommAlgCat.{u} R)

/-- The algebra at each string is the algebra at its last vertex. -/
@[expose] def strings : CosimplicialObject (CommAlgCat.{u} R) where
  obj a := CommAlgCat.of R
    (∀ s : Fin (a.len + 1) ⥤ I, D.obj (s.obj (Fin.last a.len)))
  map {a b} θ := CommAlgCat.ofHom
    { toFun := fun x s => (D.map (s.map (homOfLE
        (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))).hom (x (θ.toOrderHom.toFunctor ⋙ s))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    change (D.map (s.map (𝟙 (Fin.last a.len)))).hom (x s) = x s
    rw [s.map_id, D.map_id]
    rfl
  map_comp {a b c} θ η := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    let i := θ.toOrderHom (Fin.last a.len)
    let h := homOfLE (Fin.le_last (η.toOrderHom (Fin.last b.len)))
    let g := η.toOrderHom.toFunctor.map (homOfLE (Fin.le_last i))
    let y := x ((θ ≫ η).toOrderHom.toFunctor ⋙ s)
    change (D.map (s.map (g ≫ h))).hom y =
      (D.map (s.map h)).hom ((D.map (s.map g)).hom y)
    rw [s.map_comp, D.map_comp]
    rfl

/-- Apply a diagram map at each last vertex, retaining the products. -/
@[expose] def smallReplacement (I : Type u) [SmallCategory I] (R : Type u) [CommRing R] :
    (I ⥤ CommAlgCat.{u} R) ⥤ CosimplicialObject (CommAlgCat.{u} R) where
  obj := strings
  map f :=
    { app a := CommAlgCat.ofHom
        { toFun := fun x s => (f.app (s.obj (Fin.last a.len))).hom (x s)
          map_one' := funext fun _ => map_one _
          map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
          map_zero' := funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          commutes' := fun b => funext fun _ => AlgHom.commutes _ b }
      naturality := by
        intro a b θ
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
        exact ConcreteCategory.congr_hom (f.naturality
          (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))
          (x (θ.toOrderHom.toFunctor ⋙ s)) }
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

local notation "U" => CechCochains.forgetMod R
local notation "rep" => smallReplacement I R

/-- Forgetting the multiplication gives exactly the alternating Roos complex,
including its action on maps of diagrams. -/
@[expose] def cochainsIso :
    rep ⋙ cochains R ≅ (Functor.whiskeringRight I _ _).obj (U) ⋙ Masullo.Roos.complexFunctor :=
  Iso.refl _

/-- Realize algebra cochains by an arbitrary resolution of the underlying diagram. -/
@[expose] def totalSections (K : InjectiveResolution (D ⋙ U)) :
    (raise R).obj ((smallTotal R).obj (strings D)) ≅ largeSections K :=
  (raise R).mapIso ((Fibre.roosIso (D ⋙ U)).symm ≪≫ Fibre.resolution K)

variable {D} {E : I ⥤ CommAlgCat.{u} R}
  {K : InjectiveResolution (D ⋙ CechCochains.forgetMod R)}
  {L : InjectiveResolution (E ⋙ CechCochains.forgetMod R)}

/-- Naturality in the algebra diagram and in every lift of its map to resolutions. -/
theorem totalSections_natural (a : D ⟶ E)
    (x : InjectiveResolution.Hom (C := I ⥤ ModuleCat.{u} R) K L (Functor.whiskerRight a (U))) :
    (raise R).map ((smallTotal R).map ((rep).map a)) ≫ (totalSections E L).hom =
      (totalSections D K).hom ≫ largeMap x :=
  ((raise R).map_commSq ((CommSq.mk (Fibre.roosIso_natural
    (Functor.whiskerRight a (U)))).vert_inv.vert_comp
      (CommSq.mk (Fibre.resolution_natural x)))).w

/-- In particular, the total map for a diagram isomorphism is the isomorphism
of large sections induced by that same diagram isomorphism. -/
theorem totalSections_iso (a : D ≅ E) (K : InjectiveResolution (D ⋙ U))
    (L : InjectiveResolution (E ⋙ U)) :
    (raise R).map ((smallTotal R).map ((rep).map a.hom)) ≫ (totalSections E L).hom =
      (totalSections D K).hom ≫ (largeIso (Functor.isoWhiskerRight a (U)) K L).hom :=
  totalSections_natural a.hom (K := K) (L := L)
    ⟨InjectiveResolution.desc _ L K, congr($(InjectiveResolution.desc_commutes
      (Functor.whiskerRight a.hom (U)) L K).f 0)⟩

end Replacement

open TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
open CrystallineTower.Marked.MarkedFamily
open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] diagram_injectives

/-- Multiplicative replacement of the structure rings on a prismatic site. -/
@[expose] def siteCochains {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (Y : PadicFormalTarget P) :
    CosimplicialObject (CommAlgCat.{u+1} P.obj.carrier) :=
  replacement (deltaRings P Y)

section Models
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {p : Nat.Primes} {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "J" => DiagonalChart f × SimplexCategory

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The crystalline cochains are formed
directly from the completed ordinary PD envelopes, before any choice of marking. -/
@[expose] def pdCochains : CosimplicialObject (CommAlgCat.{u} S) :=
  strings (completedPDAlgebras p N f)

/-- The isomorphism of cosimplicial algebras obtained from the marked diagonals. -/
@[expose] def markedIso : strings M.fibre ≅ pdCochains p N f :=
  (smallReplacement (J) S).mapIso M.fibreIso

/-- On each string the algebra map is the given identification at the last vertex. -/
theorem markedIso_apply (a : SimplexCategory) (x : (strings M.fibre).obj a)
    (s : Fin (a.len + 1) ⥤ (J)) :
    ((markedIso M).hom.app a).hom x s =
      (M.fibreIso.hom.app (s.obj (Fin.last a.len))).hom (x s) := rfl

/-- The total of the crystalline cochains computes the completed PD sections. -/
@[expose] def pdSections (L : InjectiveResolution (completedModules p N f)) :
    (raise S).obj ((smallTotal S).obj (pdCochains p N f)) ≅ largeSections L :=
  totalSections (completedPDAlgebras p N f) L

/-- The total map on marked reductions is induced by the ordinary PD identification
on the underlying diagrams, for all choices of the two resolutions. -/
theorem markedIso_total (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (completedModules p N f)) :
    (raise S).map ((smallTotal S).map (markedIso M).hom) ≫ (pdSections L).hom =
      (totalSections M.fibre K).hom ≫ (M.sectionsCompletedIso K L).hom :=
  totalSections_iso M.fibreIso K L

variable [Fact p.val.Prime]
local notation "𝐐" => crystallineBP p N
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))
local notation "𝒞" => siteCochains 𝐐 𝐓

/-- Smallness of the twisted site follows from any marked family and resolution. -/
theorem twistedSmall (K : InjectiveResolution M.fibreModules) :
    HasSmallCohomology (RGammaDelta 𝐐 𝐓) :=
  .of_iso (Fibre.twistedSectionsIso M K (markedSourceComparison M)).symm
    (hasSmallCohomology_raise (diagramSections K))

/-- The single site comparison suffices for smallness of the replacement. -/
theorem middleSmall (e : (total S).obj 𝒞 ≅ RGammaDelta 𝐐 𝐓) :
    HasSmallCohomology ((total S).obj 𝒞) := by
  let M := (markedFamily_nonempty p N f).some
  exact .of_iso e.symm (twistedSmall M (InjectiveResolution.of _))

/-- A small subalgebra of the actual twisted site cochains with the same total. -/
def middleModel (e : (total S).obj 𝒞 ≅ RGammaDelta 𝐐 𝐓) : Model 𝒞 :=
  (model_nonempty (middleSmall e)).some

end Models

open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
attribute [local instance] uliftCategory

section Algebras

variable {A : Type} [CommRing A] {G : GlobalPrism A}
  {p : Nat.Primes} {N : Normalization G}
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "Sc" => CommRingCat.of (S)
local notation "U" => algebraToDerived Sc

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived commutative algebra
of completed ordinary PD envelopes on all charts and simplices. -/
@[expose] def crystallineAlgebra : (TotalLoc.derivedAlgebras Sc).obj _⦋0⦌ :=
  derivedAlgebra (pdCochains p N f)

variable (p N f) in
/-- The crystalline algebra is the limit in derived algebras of the discrete
levels of the completed PD replacement. -/
theorem crystallineAlgebra_isLimit :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Sc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Sc (pdCochains p N f) ∧ IsLimitCone c ∧
        apex c = crystallineAlgebra p N f :=
  derivedAlgebra_isLimit _

/-- The derived algebra of the marked reductions. -/
@[expose] def markedAlgebra : (TotalLoc.derivedAlgebras Sc).obj _⦋0⦌ :=
  derivedAlgebra (strings M.fibre)

/-- The edge induced by the isomorphism of the actual cosimplicial algebras. -/
@[expose] def markedEdge : Edge (markedAlgebra M) (crystallineAlgebra p N f) :=
  derivedMap (markedIso M).hom

/-- The marked map is an equivalence of derived commutative algebras. -/
theorem markedEdge_isEquivalence : (markedEdge M).IsEquivalence :=
  (derivedMap_isEquivalence_iff (markedIso M).hom).mpr
    ((smallTotal S).map_isIso (markedIso M).hom)

/-- The resulting isomorphism in the homotopy category of derived algebras. -/
@[expose] def markedAlgebraIso :
    HomotopyCategory.mk (markedAlgebra M) ≅ HomotopyCategory.mk (crystallineAlgebra p N f) :=
  @asIso _ _ _ _ (homMk (markedEdge M)) (markedEdge_isEquivalence M).isIso_homotopyCategoryHomMk

/-- Forgetting the edge gives the total of the cosimplicial algebra isomorphism. -/
theorem markedEdge_total :
    (U).map (homMk (markedEdge M)) ≫ (derivedUnderlying (pdCochains p N f)).hom =
      (derivedUnderlying (strings M.fibre)).hom ≫ (smallTotal S).map (markedIso M).hom :=
  derivedUnderlying_natural (markedIso M).hom

/-- The underlying object of the marked algebra, in a specified resolution. -/
@[expose] def markedUnderlying (K : InjectiveResolution M.fibreModules) :
    (raise S).obj ((U).obj (.mk (markedAlgebra M))) ≅ M.sections K :=
  (raise S).mapIso (derivedUnderlying (strings M.fibre)) ≪≫ totalSections M.fibre K

/-- Underlying object of the PD algebra, in any resolution of the PD diagram. -/
@[expose] def pdUnderlying (L : InjectiveResolution (completedModules p N f)) :
    (raise S).obj ((U).obj (.mk (crystallineAlgebra p N f))) ≅ largeSections L :=
  (raise S).mapIso (derivedUnderlying (pdCochains p N f)) ≪≫ pdSections L

/-- The derived algebra equivalence realizes the isomorphism induced by the
marked PD identification for every pair of resolutions. -/
theorem markedEdge_sections (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (completedModules p N f)) :
    (raise S).map ((U).map (homMk (markedEdge M))) ≫ (pdUnderlying L).hom =
      (markedUnderlying M K).hom ≫ (M.sectionsCompletedIso K L).hom :=
  (((raise S).map_commSq (CommSq.mk (markedEdge_total M))).vert_comp
    (CommSq.mk (markedIso_total M K L))).w


section Crystalline

open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.Coherent CrystallineTower.Evaluation
open CrystallineTower.SiteTower CrystallineTower.CechClosureAbelian
attribute [local instance] crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Charts" => chartEvaluation p N f

variable (K : InjectiveResolution M.fibreModules)
  (L : InjectiveResolution (completedModules p N f))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Identify the underlying PD algebra
with the crystalline site by passing from the completed diagram to the coherent tower
of the marked reductions and applying the canonical comparison. -/
@[expose] def crystallineUnderlying :
    letI := crystallineBaseAlgebra p N
    (raise S).obj ((U).obj (.mk (crystallineAlgebra p N f))) ≅
      crystallineSections p γ special (Ideal.mem_span_singleton_self _) :=
  letI := crystallineBaseAlgebra p N
  pdUnderlying L ≪≫ (M.sectionsCompletedIso K L).symm ≪≫ canonicalCrystallineIso K

/-- The underlying map of the marked equivalence to the site is the canonical
crystalline comparison in the specified resolution of the marked diagram. -/
theorem markedEdge_site :
    (raise S).map ((U).map (homMk (markedEdge M))) ≫ (crystallineUnderlying M K L).hom =
      (markedUnderlying M K).hom ≫ (canonicalCrystallineIso K).hom := by
  exact (Category.assoc _ (pdUnderlying L).hom _).symm.trans
    ((congrArg (· ≫ (M.sectionsCompletedIso K L).inv ≫ (canonicalCrystallineIso K).hom)
      (markedEdge_sections M K L)).trans
      ((Category.assoc _ _ _).trans (congrArg ((markedUnderlying M K).hom ≫ ·)
        ((M.sectionsCompletedIso K L).hom_inv_id_assoc _))))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Projecting the underlying edge
to precision p^(n+1) and evaluating on the thickenings gives the reduction map
followed by the finite PD identification, for every extension and all resolutions. -/
theorem markedEdge_precision (n : ℕ)
    (V : InjectiveResolution (M.quotientModules (n+1))) (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n T) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (markedEdge M))) ≫ (crystallineUnderlying M K L).hom ≫
      leg p γ special n ≫ (finiteComplexIso p γ special n).hom ≫
        DerivedCategory.Q.map (cechAlexander y) ≫ (restrictedLevelIso (red (n+1)) T H).hom =
      (markedUnderlying M K).hom ≫ M.sectionLeg n K V ≫
        (ModuleCat.restrictScalars.{1} (red (n+1))).mapDerivedCategory.map
          (M.levelSectionIso n V H).hom := by
  let := crystallineBaseAlgebra p N
  rw [← Category.assoc, markedEdge_site, Category.assoc]
  exact congrArg ((markedUnderlying M K).hom ≫ ·) (canonicalCrystallineIso_precision K n V H y)

section Independence

private theorem compareModels {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z : C} (i : X ≅ Z) (j : Y ≅ Z) (a : X ⟶ Y)
    (ha : a ≫ j.hom = i.hom) {P Q V W E : D}
    (b : F.obj X ⟶ P) (c : F.obj Y ⟶ Q) (d : F.obj Z ⟶ V) (e : F.obj Z ⟶ W)
    (s : P ≅ V) (t : Q ≅ W) (m : P ⟶ Q) (u : P ⟶ E) (v : Q ⟶ E)
    (hi : F.map i.hom ≫ d = b ≫ s.hom) (hj : F.map j.hom ≫ e = c ≫ t.hom)
    (hm : F.map a ≫ c = b ≫ m) (hv : m ≫ v = u) :
    d ≫ s.inv ≫ u = e ≫ t.inv ≫ v := by
  rw [← cancel_epi (F.map i.hom), ← Category.assoc, hi, Category.assoc,
    Iso.hom_inv_id_assoc, ← ha, F.map_comp, Category.assoc, ← Category.assoc (F.map j.hom),
    hj, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hm, Category.assoc, hv]

/-- The comparison out of the PD algebra is independent of the marked family
and of both resolutions, already before projecting to finite precision. -/
theorem crystallineUnderlying_independent (P : MarkedFamily p N f)
    (V : InjectiveResolution P.fibreModules) (W : InjectiveResolution (completedModules p N f)) :
    crystallineUnderlying M K L = crystallineUnderlying P V W := by
  let a := M.change P
  let x : InjectiveResolution.Hom K V (fibreModuleMap a) :=
    ⟨InjectiveResolution.desc _ V K, congr($(InjectiveResolution.desc_commutes
      (fibreModuleMap a) V K).f 0)⟩
  have ha := M.change_keepsLabels P
  have h := compareModels (smallReplacement (DiagonalChart f × SimplexCategory) S ⋙
      smallTotal S ⋙ raise S) M.fibreIso P.fibreIso (fibreMap a) (fibreMap_iso ha)
    (totalSections M.fibre K).hom (totalSections P.fibre V).hom (pdSections L).hom
    (pdSections W).hom (M.sectionsCompletedIso K L) (P.sectionsCompletedIso V W) (largeMap x)
    (canonicalCrystallineIso K).hom (canonicalCrystallineIso V).hom
    (markedIso_total M K L) (markedIso_total P V W)
    (totalSections_natural (fibreMap a) x) (canonicalCrystallineIso_natural K ha x)
  exact Iso.ext (by
    simp only [crystallineUnderlying, pdUnderlying, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact congrArg (_ ≫ ·) h)

end Independence

end Crystalline

section Middle
variable [Fact p.val.Prime]
local notation "𝐐" => crystallineBP p N
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))
local notation "𝒞" => siteCochains 𝐐 𝐓
local notation "Comparison" => Functor.obj (total S) 𝒞 ≅ RGammaDelta 𝐐 𝐓

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Totalize a small model of the
replacement of the structure rings on the twisted prismatic site. -/
@[expose] def middleAlgebra (e : Comparison) : (TotalLoc.derivedAlgebras Sc).obj _⦋0⦌ :=
  derivedAlgebra (middleModel e).alg

/-- The middle algebra is the limit of the discrete algebras of its small model. -/
theorem middleAlgebra_isLimit (e : Comparison) :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Sc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Sc (middleModel e).alg ∧ IsLimitCone c ∧
        apex c = middleAlgebra e :=
  derivedAlgebra_isLimit _

/-- The underlying complex is the twisted prismatic cohomology via the given
comparison from the total of the full site replacement. -/
@[expose] def middleUnderlying (e : Comparison) :
    (raise S).obj ((U).obj (.mk (middleAlgebra e))) ≅ RGammaDelta 𝐐 𝐓 :=
  modelUnderlying (middleModel e) ≪≫ e

end Middle
end Algebras
end Masullo.ADIV.PrimeComparison.CrystallineCoefficientAlgebras
