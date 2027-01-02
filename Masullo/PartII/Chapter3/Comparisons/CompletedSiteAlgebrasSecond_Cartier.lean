module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Identification
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasSecond_CartierRings
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteIdealChange

/-!
# The cosimplicial algebras completed at `(p, J_p)`

Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The rings of the factorial site and of
the étale site on the diagram of charts are completed at `(p, J_p)`. Their cochains on strings of
charts are cosimplicial commutative algebras over the completed base `B`. The change of ideal is an
isomorphism from the algebras completed at `(p, I)`, and commutes with the map from the factorial
site to the étale site.

Over the original base `A`, the completions `LΛ_(p,J_p) C_A^fac(X)` and `LΛ_(p,J_p) C_A^et(X)` are
identified with the complexes underlying these algebras. Each identification is the only one
compatible with the completion maps at `(p, J_p)` on the cohomology of the factorial site. The
change of ideal on algebras is then the canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction StringCobar
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open CompletedEtaleComparison
attribute [local instance] HasDerivedCategory.standard

universe u

section Replacement
variable {S : Type u} [CommRing S] {I : Type (u+1)} [Category.{u} I]
  {D D' D'' : I ⥤ CommAlgCat.{u} S}

theorem replacementMap_comp (ρ : D ⟶ D') (σ : D' ⟶ D'') :
    replacementMap (ρ ≫ σ) = replacementMap ρ ≫ replacementMap σ := by rfl

theorem replacementMap_id : replacementMap (𝟙 D) = 𝟙 (replacement D) := by rfl

/-- An isomorphism of diagrams of algebras gives an isomorphism of cosimplicial replacements. -/
@[expose] def replacementIso (ρ : D ≅ D') : replacement D ≅ replacement D' where
  hom := replacementMap ρ.hom
  inv := replacementMap ρ.inv
  hom_inv_id := (replacementMap_comp _ _).symm.trans
    ((congrArg replacementMap ρ.hom_inv_id).trans replacementMap_id)
  inv_hom_id := (replacementMap_comp _ _).symm.trans
    ((congrArg replacementMap ρ.inv_hom_id).trans replacementMap_id)

end Replacement

section Strings
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {𝒞 : Type (u+1)} [Category.{u} 𝒞] (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A
local notation "ψ" => toCompletedBase J.prism p
local notation "φ" => algebraMap A Â
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "St" => stringTotal A

/-- The modules over the original base underlying a diagram of algebras over the completed base. -/
@[expose] def baseModules (D : 𝒞 ⥤ CommAlgCat.{u} B) : 𝒞 ⥤ ModuleCat.{u+1} A :=
  algebraModules ψ D ⋙ ModuleCat.restrictScalars φ

/-- A map of diagrams of algebras on the underlying modules over the original base. -/
@[expose] def baseModulesMap {D D' : 𝒞 ⥤ CommAlgCat.{u} B} (ρ : D ⟶ D') :
    baseModules p J D ⟶ baseModules p J D' :=
  Functor.whiskerRight (Functor.whiskerRight ρ
    ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙ ModuleCat.restrictScalars ψ))
      (ModuleCat.restrictScalars φ)

/-- Cochains on strings with values in a diagram of algebras, over the original base, are the
complex underlying its cosimplicial replacement. -/
@[expose] def baseStrings (D : 𝒞 ⥤ CommAlgCat.{u} B) :
    (St).obj (chartStrings (baseModules p J D)) ≅ (V).obj ((Rs).obj ((TC).obj (replacement D))) :=
  restrictedStrings φ (algebraModules ψ D) ≪≫ (V).mapIso (algebraTotal ψ D)

private theorem total_map {D D' : 𝒞 ⥤ CommAlgCat.{u} B} (ρ : D ⟶ D') :
    (algebraTotal ψ D).hom ≫ (Rs).map ((TC).map (replacementMap ρ)) =
      (stringTotal Â).map (stringMap (Functor.whiskerRight ρ
        ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙ ModuleCat.restrictScalars ψ))) ≫
          (algebraTotal ψ D').hom :=
  algebraTotal_pull ψ (T := D) (T' := D') (𝟭 𝒞) (replacementMap ρ)
    (Functor.whiskerRight ρ
      ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙ ModuleCat.restrictScalars ψ))
    (fun _ _ _ => rfl)

/-- The identification with cochains on strings is natural in the diagram of algebras. -/
theorem baseStrings_map {D D' : 𝒞 ⥤ CommAlgCat.{u} B} (ρ : D ⟶ D') :
    (baseStrings p J D).hom ≫ (V).map ((Rs).map ((TC).map (replacementMap ρ))) =
      (St).map (stringMap (baseModulesMap p J ρ)) ≫ (baseStrings p J D').hom := by
  have h := restrictedStrings_pull φ (D := algebraModules ψ D) (D' := algebraModules ψ D')
    (𝟭 𝒞) (Functor.whiskerRight ρ
      ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙ ModuleCat.restrictScalars ψ))
  dsimp only [baseStrings, Iso.trans_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← Functor.map_comp, total_map, Functor.map_comp, ← Category.assoc,
    h, Category.assoc]
  rfl

end Strings

section Units
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {𝒞 : Type (u+1)} [Category.{u} 𝒞]
  (T : 𝒞 ⥤ CommAlgCat.{u} A) (N : AllOrders.Normalized G) (p : Nat.Primes)
  (J : JointCompletion N)

local notation "W" => projectionLift A
local notation "Y(" i ")" => (Functor.obj T i : CommAlgCat A)
local notation "κ(" i ")" => cartierUnit G T p i

private def cartierExtend (i : 𝒞) :
    (T ⋙ algebraModule A ⋙ W).obj i ⟶ (baseModules p J (cartierRings T N p J)).obj i :=
  ModuleCat.ofHom (X := (T ⋙ algebraModule A ⋙ W).obj i)
    (Y := (baseModules p J (cartierRings T N p J)).obj i)
    { toFun := fun x => ULift.up (κ(i) x.down)
      map_add' := fun x y => congrArg ULift.up (map_add κ(i) x.down y.down)
      map_smul' := fun a x => by
        apply ULift.ext
        let y : Y(i) := x.down
        change κ(i) (a • y) = cartierRingScalars T N p J i
          ((toCompletedBase J.prism p).comp (algebraMap A (AdicCompletion G.I A)) a) * κ(i) y
        rw [Algebra.smul_def a y, map_mul]
        exact congrArg (· * κ(i) y) (cartierRingScalars_apply T N p J i a).symm }

/-- The completion maps at `(p, J_p)`, on underlying modules over the original base. -/
def cartierModuleUnit :
    T ⋙ algebraModule A ⋙ W ⟶ baseModules p J (cartierRings T N p J) where
  app i := cartierExtend T N p J i
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (cartierRingMap_apply G p (T.map g) x.down).symm)

theorem cartierModuleUnit_apply (i : 𝒞) (x : Y(i)) :
    ((cartierModuleUnit T N p J).app i).hom (ULift.up x) = ULift.up (κ(i) x) := by rfl

/-- The change of ideal carries the completion maps at `(p, I)` to those at `(p, J_p)`, strictly on
the diagram of modules. -/
theorem jointModuleUnit_change :
    jointModuleUnit T N p J ≫ baseModulesMap p J (ringsChange T N p J).hom =
      cartierModuleUnit T N p J :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (congrArg ((baseModulesMap p J (ringsChange T N p J).hom).app i).hom
      (jointModuleUnit_apply T N p J i x.down)).trans
        (congrArg ULift.up (ringChange_apply T N p i x.down))))

end Units

section Sites
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "L" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "B" => CompletedBase J.prism p
local notation "R" => rings f N k
local notation "E" => etaleRings f N k
local notation "W" => projectionLift A
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "St" => stringTotal A
local notation "FS" => siteAlgebra f N k p J
local notation "FE" => etaleSiteAlgebra f N k p J

/-- The rings of the factorial site completed at `(p, J_p)`, on the chart diagram. -/
@[expose] def siteCartierRings : L ⥤ CommAlgCat.{u} B := cartierRings R N p J

/-- The rings of the étale site completed at `(p, J_p)`, on the chart diagram. -/
@[expose] def etaleCartierRings : L ⥤ CommAlgCat.{u} B := cartierRings E N p J

/-- The change of ideal on one ring of the factorial site. -/
@[expose] def siteRingChange (i : L) : completedRing f N k p i ≃+* cartierRing G R p i :=
  ringChange R N p i

theorem siteRingChange_apply (i : L) (x : (R).obj i) :
    siteRingChange f N k p i (FactorialProduct.completionUnit f N k p i x) =
      cartierUnit G R p i x :=
  ringChange_apply R N p i x

theorem siteRingChange_scalars (i : L) :
    (siteRingChange f N k p i).toRingHom.comp (scalars f N k p J i) =
      cartierRingScalars R N p J i := by
  refine (cartierRingScalars_exists R N p J i).unique ?_ (cartierRingScalars_base R N p J i)
  refine RingHom.ext fun x => ?_
  exact (congrArg (siteRingChange f N k p i) (scalars_apply f N k p J i x)).trans
    (siteRingChange_apply f N k p i _)

theorem siteRingChange_natural {i j : L} (g : i ⟶ j) :
    (siteRingChange f N k p j).toRingHom.comp (ringTransition f N k p g) =
      (cartierRingMap G p ((R).map g)).comp (siteRingChange f N k p i).toRingHom := by
  have h : ringTransition f N k p g = jointRingMap (T := R) (T' := R) N p ((R).map g) :=
    (jointMap_exists (T := R) (T' := R) N p ((R).map g)).unique (ringTransition_unit f N k p g)
      (jointRingMap_unit (T := R) (T' := R) N p ((R).map g))
  rw [h]
  exact ringChange_map N p ((R).map g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal on the completed
rings of the factorial site. -/
@[expose] def siteRingsChange : completedRings f N k p J ≅ siteCartierRings f N k p J :=
  NatIso.ofComponents (fun i =>
    letI := cartierRingAlgebra R N p J i
    CommAlgCat.isoMk (AlgEquiv.ofCommutes (siteRingChange f N k p i)
      (RingHom.congr_fun (siteRingChange_scalars f N k p J i))))
    fun g => CommAlgCat.hom_ext (AlgHom.ext
      (RingHom.congr_fun (siteRingChange_natural f N k p g)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal on the completed
rings of the étale site. -/
@[expose] def etaleRingsChange : etaleCompletedRings f N k p J ≅ etaleCartierRings f N k p J :=
  ringsChange E N p J

/-- The first arrow on rings completed at `(p, J_p)`. -/
@[expose] def firstCartierRings : siteCartierRings f N k p J ⟶ etaleCartierRings f N k p J :=
  cartierRingsMap N p J (etaleUnit f N k)

/-- The change of ideal commutes with the first arrow on rings. -/
theorem firstRings_change :
    firstRings f N k p J ≫ (etaleRingsChange f N k p J).hom =
      (siteRingsChange f N k p J).hom ≫ firstCartierRings f N k p J := by
  refine NatTrans.ext (funext fun i => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  have h : firstRing f N k p i = jointRingMap (T := R) (T' := E) N p ((etaleUnit f N k).app i) :=
    (firstRing_unique f N k p i _
      (jointRingMap_unit (T := R) (T' := E) N p ((etaleUnit f N k).app i))).symm
  exact (congrArg (fun t : completedRing f N k p i →+* jointRing G E p i =>
    ringChange E N p i (t x)) h).trans
      (RingHom.congr_fun (ringChange_map (T := R) (T' := E) N p ((etaleUnit f N k).app i)) x)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The cosimplicial commutative algebra
over `B` of the factorial site completed at `(p, J_p)`. -/
@[expose] def siteCartierCochains : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (siteCartierRings f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The cosimplicial commutative algebra
over `B` of the étale site completed at `(p, J_p)`. -/
@[expose] def etaleCartierCochains : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement (etaleCartierRings f N k p J)

local notation "FSJ" => siteCartierCochains f N k p J
local notation "FEJ" => etaleCartierCochains f N k p J

/-- The change of ideal on the cosimplicial algebra of the factorial site. -/
@[expose] def siteChange : FS ≅ FSJ := replacementIso (siteRingsChange f N k p J)

/-- The change of ideal on the cosimplicial algebra of the étale site. -/
@[expose] def etaleChange : FE ≅ FEJ := replacementIso (etaleRingsChange f N k p J)

/-- The first arrow for the ideal `(p, J_p)`, as a map of cosimplicial algebras over `B`. -/
@[expose] def firstCartierCochains : FSJ ⟶ FEJ := replacementMap (firstCartierRings f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal commutes strictly
with the first arrow of cosimplicial algebras. -/
theorem firstCochains_change :
    firstCochains f N k p J ≫ (etaleChange f N k p J).hom =
      (siteChange f N k p J).hom ≫ firstCartierCochains f N k p J :=
  congrArg replacementMap (firstRings_change f N k p J)

/-- The change of ideal on the complex underlying the algebra of the factorial site. -/
@[expose] def siteChangeBase :
    (V).obj ((Rs).obj ((TC).obj FS)) ≅ (V).obj ((Rs).obj ((TC).obj FSJ)) :=
  (V).mapIso ((Rs).mapIso ((TC).mapIso (siteChange f N k p J)))

/-- The change of ideal on the complex underlying the algebra of the étale site. -/
@[expose] def etaleChangeBase :
    (V).obj ((Rs).obj ((TC).obj FE)) ≅ (V).obj ((Rs).obj ((TC).obj FEJ)) :=
  (V).mapIso ((Rs).mapIso ((TC).mapIso (etaleChange f N k p J)))

/-- The map from the cohomology of the factorial site to its algebra completed at `(p, J_p)`: on
every string, the completion map at `(p, J_p)` of the ring at the last vertex. -/
@[expose] def fromSiteCartier :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj ((TC).obj FSJ)) :=
  (siteStrings f N k).hom ≫ (St).map (stringMap
    (Functor.whiskerRight (underlying f N k).inv W ≫ cartierModuleUnit R N p J)) ≫
      (baseStrings p J (siteCartierRings f N k p J)).hom

/-- The map from the cohomology of the factorial site to the étale algebra completed at `(p, J_p)`:
on every string, the map to the étale ring at the last vertex followed by its completion map at
`(p, J_p)`. -/
@[expose] def etaleFromSiteCartier :
    (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      (V).obj ((Rs).obj ((TC).obj FEJ)) :=
  (siteStrings f N k).hom ≫ (St).map (stringMap (etaleModuleUnit f N k)) ≫
    (St).map (stringMap (cartierModuleUnit E N p J)) ≫
      (baseStrings p J (etaleCartierRings f N k p J)).hom

private theorem diagramUnit_change :
    diagramUnit f N k p J ≫ baseModulesMap p J (siteRingsChange f N k p J).hom =
      Functor.whiskerRight (underlying f N k).inv W ≫ cartierModuleUnit R N p J := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨x⟩ := x
  obtain ⟨y, rfl⟩ := (asIso ((underlying f N k).hom.app i)).toLinearEquiv.surjective x
  refine (congrArg ((baseModulesMap p J (siteRingsChange f N k p J).hom).app i).hom
    (diagramUnit_apply f N k p J i y)).trans ?_
  refine (congrArg ULift.up (siteRingChange_apply f N k p i y)).trans ?_
  have h := ConcreteCategory.congr_hom ((underlying f N k).hom_inv_id_app i) y
  exact (congrArg (fun z : (R).obj i => ULift.up (cartierUnit G R p i z)) h).symm

private theorem string_change {D D' D'' : L ⥤ ModuleCat.{u+1} A} {a : D ⟶ D'} {b : D' ⟶ D''}
    {c : D ⟶ D''} (h : a ≫ b = c) :
    (St).map (stringMap a) ≫ (St).map (stringMap b) = (St).map (stringMap c) :=
  ((St).map_comp _ _).symm.trans (congrArg (fun t => (St).map (stringMap t)) h)

private theorem follow {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} {s : X₀ ⟶ X₁}
    {a : X₁ ⟶ X₂} {e : X₂ ⟶ X₃} {r : X₃ ⟶ X₄} {b : X₂ ⟶ X₅} {e' : X₅ ⟶ X₄} {c : X₁ ⟶ X₅}
    (h : e ≫ r = b ≫ e') (h' : a ≫ b = c) : (s ≫ a ≫ e) ≫ r = s ≫ c ≫ e' := by
  rw [Category.assoc, Category.assoc, h, ← Category.assoc a, h']

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. On the cohomology of the factorial
site, the change of ideal carries the completion map at `(p, I)` to the one at `(p, J_p)`. -/
theorem fromSite_change :
    fromSite f N k p J ≫ (siteChangeBase f N k p J).hom = fromSiteCartier f N k p J :=
  follow (baseStrings_map p J (siteRingsChange f N k p J).hom)
    (string_change f (diagramUnit_change f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. On the étale side, the change of
ideal carries the completion map at `(p, I)` to the one at `(p, J_p)`. -/
theorem etaleFromSite_change :
    etaleFromSite f N k p J ≫ (etaleChangeBase f N k p J).hom = etaleFromSiteCartier f N k p J := by
  have h := follow (s := (siteStrings f N k).hom ≫ (St).map (stringMap (etaleModuleUnit f N k)))
    (baseStrings_map p J (etaleRingsChange f N k p J).hom)
    (string_change f (jointModuleUnit_change E N p J))
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
  exact congrArg (· ≫ (etaleChangeBase f N k p J).hom) (Category.assoc _ _ _).symm

variable [Smooth f]

local notation "Ra" => raise A
local notation "Cf" => siteCohomology f N k
local notation "Ce" => etaleCohomology f N k
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "ηJ(" M ")" => NatTrans.app (cartierCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "χ(" M ")" => NatTrans.app (Iso.hom (completeAtChange G p)) M

section Categories
variable {C D : Type*} [Category* C] [Category* D]

private theorem conj_unit {P : C ⥤ D} {S X₁ X₂ : C} {s : S ⟶ X₁} {c : X₁ ≅ X₂} {s' : S ⟶ X₂}
    (h : s ≫ c.hom = s') {Y₁ Y₂ : D} {e : P.obj X₁ ≅ Y₁} {d : Y₁ ≅ Y₂} {m : P.obj S ⟶ Y₁}
    {m' : P.obj S ⟶ Y₂} (he : P.map s ≫ e.hom = m) (hm : m ≫ d.hom = m') :
    P.map s' ≫ (P.mapIso c.symm ≪≫ e ≪≫ d).hom = m' := by
  rw [← h, P.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) ((P.mapIso c).hom_inv_id_assoc _)).trans ?_
  rw [Iso.trans_hom, ← Category.assoc, he, hm]

private theorem conj_unique {P : C ⥤ D} {S X₁ X₂ : C} {s : S ⟶ X₁} {c : X₁ ≅ X₂} {s' : S ⟶ X₂}
    (h : s ≫ c.hom = s') {Y₁ Y₂ : D} {e : P.obj X₁ ≅ Y₁} {d : Y₁ ≅ Y₂} {m : P.obj S ⟶ Y₁}
    {m' : P.obj S ⟶ Y₂} (hu : ∀ t : P.obj X₁ ⟶ Y₁, P.map s ≫ t = m → t = e.hom)
    (hm : m ≫ d.hom = m') (t : P.obj X₂ ⟶ Y₂) (ht : P.map s' ≫ t = m') :
    t = (P.mapIso c.symm ≪≫ e ≪≫ d).hom := by
  have h₁ : P.map c.hom ≫ t ≫ d.inv = e.hom := hu _ (by
    rw [← Category.assoc, ← P.map_comp, h, ← Category.assoc, ht, ← hm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  rw [Iso.trans_hom, Iso.trans_hom, ← h₁, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact ((P.mapIso c).inv_hom_id_assoc t).symm

private theorem conj_change {P : C ⥤ D} {X₁ X₂ : C} {c : X₁ ≅ X₂} {Y₁ Y₂ : D}
    {e : P.obj X₁ ≅ Y₁} {d : Y₁ ≅ Y₂} :
    P.map c.hom ≫ (P.mapIso c.symm ≪≫ e ≪≫ d).hom = e.hom ≫ d.hom :=
  (P.mapIso c).hom_inv_id_assoc _

end Categories

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the derived
`(p, J_p)`-completion of `C_A^fac(X)` is the complex underlying the algebra of the factorial site
completed at `(p, J_p)`. -/
@[expose] def siteCartierIso :
    (Ra).obj ((completeAtCartier G p).obj Cf) ≅ (V).obj ((Rs).obj ((TC).obj FSJ)) :=
  (Ra).mapIso ((completeAtChange G p).app Cf).symm ≪≫ siteAlgebraIso f N k p J ≪≫
    siteChangeBase f N k p J

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the derived
`(p, J_p)`-completion of `C_A^et(X)` is the complex underlying the algebra of the étale site
completed at `(p, J_p)`. By `etaleCartierIso_unique` this is the only map which extends the
completion maps at `(p, J_p)`. -/
@[expose] def etaleCartierIso :
    (Ra).obj ((completeAtCartier G p).obj Ce) ≅ (V).obj ((Rs).obj ((TC).obj FEJ)) :=
  (Ra).mapIso ((completeAtChange G p).app Ce).symm ≪≫ etaleAlgebraIso f N k p J ≪≫
    etaleChangeBase f N k p J

/-- The identification of the factorial side extends the completion maps at `(p, J_p)`. -/
theorem siteCartierIso_unit :
    (Ra).map ηJ(Cf) ≫ (siteCartierIso f N k p J).hom = fromSiteCartier f N k p J :=
  conj_unit (c := (completeAtChange G p).app Cf) (completeAtChange_unit G p Cf)
    (siteAlgebraIso_unit f N k p J) (fromSite_change f N k p J)

private theorem etale_change_unit :
    (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ η(Ce)) ≫ χ(Ce) =
      DerivedCategory.Plus.ι.map (facToEt f N k) ≫ ηJ(Ce) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (completeAtChange_unit G p Ce))

/-- The identification of the étale side extends the completion maps at `(p, J_p)`. -/
theorem etaleCartierIso_unit :
    (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ ηJ(Ce)) ≫
      (etaleCartierIso f N k p J).hom = etaleFromSiteCartier f N k p J :=
  conj_unit (c := (completeAtChange G p).app Ce) (etale_change_unit f N k p)
    (etaleAlgebraIso_unit f N k p J) (etaleFromSite_change f N k p J)

/-- The identification of the factorial side is determined by the completion maps at `(p, J_p)`. -/
theorem siteCartierIso_unique
    (t : (Ra).obj ((completeAtCartier G p).obj Cf) ⟶ (V).obj ((Rs).obj ((TC).obj FSJ)))
    (ht : (Ra).map ηJ(Cf) ≫ t = fromSiteCartier f N k p J) :
    t = (siteCartierIso f N k p J).hom :=
  conj_unique (c := (completeAtChange G p).app Cf) (completeAtChange_unit G p Cf)
    (siteAlgebraIso_unique f N k p J) (fromSite_change f N k p J) t ht

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The identification of the étale side
is determined by the completion maps at `(p, J_p)`, restricted to the cohomology of the factorial
site. -/
theorem etaleCartierIso_unique
    (t : (Ra).obj ((completeAtCartier G p).obj Ce) ⟶ (V).obj ((Rs).obj ((TC).obj FEJ)))
    (ht : (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ ηJ(Ce)) ≫ t =
      etaleFromSiteCartier f N k p J) : t = (etaleCartierIso f N k p J).hom :=
  conj_unique (c := (completeAtChange G p).app Ce) (etale_change_unit f N k p)
    (etaleAlgebraIso_unique f N k p J) (etaleFromSite_change f N k p J) t ht

/-- The canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` at `C_A^fac(X)` is the change of ideal on
algebras. -/
theorem siteCartierIso_change :
    (Ra).map χ(Cf) ≫ (siteCartierIso f N k p J).hom =
      (siteAlgebraIso f N k p J).hom ≫ (siteChangeBase f N k p J).hom :=
  conj_change (c := (completeAtChange G p).app Cf)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The canonical isomorphism
`LΛ_(p,I) ≅ LΛ_(p,J_p)` at `C_A^et(X)` is the change of ideal on algebras. -/
theorem etaleCartierIso_change :
    (Ra).map χ(Ce) ≫ (etaleCartierIso f N k p J).hom =
      (etaleAlgebraIso f N k p J).hom ≫ (etaleChangeBase f N k p J).hom :=
  conj_change (c := (completeAtChange G p).app Ce)

/-- The first arrow for `(p, J_p)` is an isomorphism on total complexes. -/
theorem firstCartierCochains_isIso : IsIso ((TC).map (firstCartierCochains f N k p J)) := by
  have := firstCochains_isIso f N k p J
  have h : firstCartierCochains f N k p J =
      (siteChange f N k p J).inv ≫ firstCochains f N k p J ≫ (etaleChange f N k p J).hom :=
    ((Iso.inv_comp_eq _).mpr (firstCochains_change f N k p J)).symm
  rw [h, Functor.map_comp, Functor.map_comp]
  infer_instance

end Sites

end Masullo.ADIV.CompletedSiteAlgebras
