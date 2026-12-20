module

public import Masullo.Foundations.PrismaticSite.Basic
public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.DerivedComplete.AdicDerivedCompletion.Adjunction
import Masullo.Foundations.PrismaticSite.BaseChange_Imports

/-!
# Base change on the relative prismatic site

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4. We construct the
additive map before completion. No comparison isomorphism is assumed.

The topology on each category of tests is generated separately in Basic.
The direction that preserves covers is formal. For cover lifting, we isolate
the refinement used in the proof of BS Corollary 3.12, p. 33, proof of (c). This yields
the cocontinuity instance required by `rawBC`. For isomorphisms of prisms
we prove the instance directly.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)

/-- Paper: BS Theorem 1.8(5), p. 4. Unbounded derived extension of scalars,
retaining the module universe of the site. -/
@[expose] def ext : DerivedCategory (ModuleCat.{u+1} P.obj.carrier) ⥤
    DerivedCategory (ModuleCat.{u+1} Q.obj.carrier) :=
  (totalDerivedExtensionScalars.{u,u,u+1} f.hom.toRingHom).functor

/-- The tensor adjunction used to linearize the restriction of sections. -/
@[expose] def extAdj : ext f ⊣
    (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom).mapDerivedCategory :=
  (totalDerivedExtensionScalars.{u,u,u+1} f.hom.toRingHom).adjunction

section Formal

/-- The map induced by a morphism of bounded prisms on the residue rings. -/
@[expose] def residueMap : P.obj.carrier ⧸ P.obj.prism.ideal →+*
    Q.obj.carrier ⧸ Q.obj.prism.ideal :=
  Ideal.quotientMap _ f.hom.toRingHom (Ideal.map_le_iff_le_comap.mp f.hom.map_ideal_le)

/-- Change the residue base at precision `p^(n+1)`. -/
@[expose] def baseChangeLevel (n : ℕ) : baseLevel Q n ⟶ baseLevel P n :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (residueMap f)
    (Ideal.map_le_iff_le_comap.mp (by
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]))))

theorem baseChangeLevel_step (n : ℕ) :
    baseStep Q n ≫ baseChangeLevel f (n + 1) = baseChangeLevel f n ≫ baseStep P n := by
  unfold baseStep baseChangeLevel
  erw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (Ideal.Quotient.ringHom_ext rfl)

theorem testProjection_baseChange (n : ℕ) :
    testProjection Q n ≫ baseChangeLevel f n = testMap f n ≫ testProjection P n := by
  unfold testProjection testMap baseChangeLevel
  erw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g))
    (Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext rfl))

/-- Paper: BS Corollary 4.12, p. 40. The formal fibre product, constructed
by pulling back at each precision. Pasting and cancellation give its Cartesian
transition squares. -/
@[expose] def bc (X : PadicFormalTarget P) : PadicFormalTarget Q where
  level n := pullback (X.proj n) (baseChangeLevel f n)
  proj n := pullback.snd _ _
  step n := pullback.lift (pullback.fst _ _ ≫ X.step n) (pullback.snd _ _ ≫ baseStep Q n)
    (by rw [Category.assoc, (X.cartesian n).w, ← Category.assoc, pullback.condition,
      Category.assoc, ← baseChangeLevel_step, Category.assoc])
  cartesian n := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, baseChangeLevel_step]
    exact (IsPullback.of_hasPullback _ _).paste_horiz (X.cartesian n)

variable {X Y : PadicFormalTarget P}

/-- Base change on morphisms of p-adic formal targets. -/
@[expose] def bcMap (g : X ⟶ Y) : bc f X ⟶ bc f Y where
  app n := pullback.lift (pullback.fst _ _ ≫ g.app n) (pullback.snd _ _)
    (by erw [Category.assoc, g.over, pullback.condition]; rfl)
  over _ := pullback.lift_snd _ _ _
  naturality n := by
    dsimp only [bc]
    apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, g.naturality,
        Category.assoc]
    · erw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd, pullback.lift_snd_assoc]

@[reassoc] theorem bcMap_fst (g : X ⟶ Y) (n : ℕ) :
    (bcMap f g).app n ≫ pullback.fst (Y.proj n) (baseChangeLevel f n) =
      pullback.fst (X.proj n) (baseChangeLevel f n) ≫ g.app n :=
  pullback.lift_fst _ _ _

theorem bcMap_id (X : PadicFormalTarget P) : bcMap f (𝟙 X) = 𝟙 _ := by
  apply PadicFormalTarget.Hom.ext
  funext n
  change (bcMap f (𝟙 X)).app n = 𝟙 _
  apply pullback.hom_ext
  · erw [bcMap_fst, Category.id_comp]
    exact Category.comp_id _
  · erw [Category.id_comp]
    exact (bcMap f (𝟙 X)).over n

theorem bcMap_comp {Z : PadicFormalTarget P} (g : X ⟶ Y) (h : Y ⟶ Z) :
    bcMap f (g ≫ h) = bcMap f g ≫ bcMap f h := by
  apply PadicFormalTarget.Hom.ext
  funext n
  change (bcMap f (g ≫ h)).app n = (bcMap f g).app n ≫ (bcMap f h).app n
  apply pullback.hom_ext
  · erw [Category.assoc, bcMap_fst, bcMap_fst, bcMap_fst_assoc, Category.assoc]
    rfl
  · exact ((bcMap f (g ≫ h)).over n).trans ((Category.assoc _ _ ((bc f Z).proj n)).trans
      ((congrArg ((bcMap f g).app n ≫ ·) ((bcMap f h).over n)).trans
        ((bcMap f g).over n))).symm

/-- Formal base change is functorial in the target. -/
@[expose] def bcFunctor : PadicFormalTarget P ⥤ PadicFormalTarget Q where
  obj := bc f
  map := bcMap f
  map_id := bcMap_id f
  map_comp := bcMap_comp f

end Formal

section Completion

variable (Q)

/-- The finite family exists for every prism since the Cartier ideal is invertible. -/
theorem existsGenerators :
    ∃ n : ℕ, ∃ a : Fin n → Q.obj.carrier, Ideal.span (Set.range a) = Q.obj.prism.ideal := by
  have := Q.obj.prism.invertible
  exact Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.iff_fg.mp inferInstance)

/-- Adjoin p to a finite generating family of the prism ideal. -/
@[expose] def generators : Fin ((existsGenerators Q).choose + 1) → Q.obj.carrier :=
  Fin.cons p (existsGenerators Q).choose_spec.choose

theorem span_generators : Ideal.span (Set.range (generators Q)) =
    Ideal.span {(p : Q.obj.carrier)} ⊔ Q.obj.prism.ideal := by
  rw [generators, Fin.range_cons, Ideal.span_insert, (existsGenerators Q).choose_spec.choose_spec]

/-- Paper: BS Theorem 1.8(5), p. 4 and §1.2, p. 10. Derived (p,J)-completion
by the Milnor fibre of the tower of Koszul complexes on positive powers. -/
@[expose] def complete : DerivedCategory (ModuleCat.{u+1} Q.obj.carrier) ⥤
    DerivedCategory (ModuleCat.{u+1} Q.obj.carrier) :=
  KoszulCompletion.completionFunctor (generators Q)

/-- The localized augmentation of the Koszul tower. -/
@[expose] def completeUnit : 𝟭 _ ⟶ complete Q :=
  KoszulCompletion.completionUnit (generators Q)

end Completion

/-- Frobenius is a δ-map since a crystalline prism is p-torsion-free. -/
theorem crystalline_delta (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline) :
    DeltaRing.IsDeltaMap p (DeltaRing.frobenius p P.obj.carrier) :=
  (DeltaRing.isDeltaMap_iff_comp_frobenius hc.isRegular_natCast _).mpr rfl

/-- Paper: BS Notation 5.1, p. 45. Frobenius preserves the ideal of a
crystalline prism since that ideal is generated by p. -/
@[expose] def crysEnd (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline) : P ⟶ P :=
  ObjectProperty.homMk (⟨DeltaRing.frobenius p P.obj.carrier,
    crystalline_delta P hc,
    by rw [P.obj.prism.isCrystalline_iff.mp hc, Ideal.map_span, Set.image_singleton,
         map_natCast]⟩ : Prism.Hom P.obj.prism P.obj.prism)

theorem crysEnd_apply (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline) (x : P.obj.carrier) :
    (crysEnd P hc).hom.toRingHom x = DeltaRing.frobenius p P.obj.carrier x := by rfl

/-- Paper: BS Notation 5.1, p. 45. On the residue ring the crystalline
endomorphism induces absolute Frobenius. -/
theorem crysEnd_residue (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline)
    (x : P.obj.carrier ⧸ P.obj.prism.ideal) :
    residueMap (crysEnd P hc) x = x ^ p := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let π := Ideal.Quotient.mk P.obj.prism.ideal
  have hp : π (p : P.obj.carrier) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [P.obj.prism.isCrystalline_iff.mp hc]
    exact Ideal.subset_span (Set.mem_singleton _)
  change π (DeltaRing.frobenius p P.obj.carrier a) = (π a) ^ p
  rw [DeltaRing.frobenius_apply, map_add, map_mul, hp, zero_mul, add_zero, map_pow]

/-- First projection of the base change. -/
@[expose] def bcFst (X : PadicFormalTarget P) (n : ℕ) : (bc f X).level n ⟶ X.level n :=
  pullback.fst _ _

theorem bcFst_proj (X : PadicFormalTarget P) (n : ℕ) :
    bcFst f X n ≫ X.proj n = (bc f X).proj n ≫ baseChangeLevel f n :=
  pullback.condition

theorem bcFst_step (X : PadicFormalTarget P) (n : ℕ) :
    (bc f X).step n ≫ bcFst f X (n + 1) = bcFst f X n ≫ X.step n :=
  pullback.lift_fst _ _ _

theorem bcPoint_over (X : PadicFormalTarget P) (T : Under Q)
    (x : testPoint Q (bc f X) T) (n : ℕ) :
    (x.app n ≫ bcFst f X n) ≫ X.proj n =
      testMap (f ≫ T.hom) n ≫ testProjection P n := by
  rw [Category.assoc, bcFst_proj, ← Category.assoc, x.over,
    Category.assoc, testProjection_baseChange, ← Category.assoc, testMap_comp]

theorem bcPoint_step (X : PadicFormalTarget P) (T : Under Q)
    (x : testPoint Q (bc f X) T) (n : ℕ) :
    testStep T.right n ≫ x.app (n + 1) ≫ bcFst f X (n + 1) =
      (x.app n ≫ bcFst f X n) ≫ X.step n := by
  rw [← Category.assoc, x.naturality, Category.assoc, bcFst_step, Category.assoc]

/-- Paper: BS Corollary 4.12, p. 40. A Q-test of the fibre product
gives a P-test by composing its base map with f and projecting its point. -/
@[expose] def projectPoint (X : PadicFormalTarget P) :
    points Q (bc f X) ⟶ Under.map f ⋙ points P X where
  app T := TypeCat.ofHom fun x =>
    ⟨fun n => x.app n ≫ bcFst f X n, bcPoint_over f X T x, bcPoint_step f X T x⟩
  naturality T U g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    exact testPoint.ext (funext fun n => Category.assoc (testMap g.right n)
      (x.app n) (bcFst f X n))

theorem projectPoint_naturality {X Y : PadicFormalTarget P} (g : X ⟶ Y) :
    pointMap (bcMap f g) ≫ projectPoint f Y =
      projectPoint f X ≫ Functor.whiskerLeft (Under.map f) (pointMap g) := by
  apply NatTrans.ext
  funext T
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext x
  apply testPoint.ext
  funext n
  exact (Category.assoc (x.app n) ((bcMap f g).app n) (bcFst f Y n)).trans
    ((congrArg (x.app n ≫ ·) (bcMap_fst f g n)).trans (Category.assoc (x.app n) (bcFst f X n) (g.app n)).symm)

section Independence

open KoszulCompletion CochainComplex.DerivedTensor

variable {A : Type u} [CommRing A] {m n : ℕ} (a : Fin m → A) (b : Fin n → A)

theorem koszul_bijective (hab : Ideal.span (Set.range a) = Ideal.span (Set.range b))
    (X Y : DerivedCategory (ModuleCat.{u+1} A)) :
    Function.Bijective (fun g : (completionFunctor a).obj X ⟶ (completionFunctor b).obj Y =>
      (completionUnit a).app X ≫ g) := by
  let T := canonicalDerivedTensorProduct (ULift.{u+1} A)
  have h := koszulPowerCompletion_complete A b T (completionData b T) Y
  rw [← hab] at h
  have := (canonicalCompletion_criterion a T ((completionFunctor b).obj Y)).mp h
  have := canonicalCompletion_map_unit_isIso a T X
  exact AdicKoszulAdjunction.completion_hom_bijective _ (completionUnit a) _ _

/-- The natural comparison induced by the two augmentations. -/
@[expose] def koszulCompare (hab : Ideal.span (Set.range a) = Ideal.span (Set.range b)) :
    completionFunctor.{u,u+1} a ⟶ completionFunctor b where
  app X := ((koszul_bijective a b hab X X).surjective ((completionUnit b).app X)).choose
  naturality X Y g := by
    apply (koszul_bijective a b hab X Y).injective
    dsimp only
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc,
      ((koszul_bijective a b hab Y Y).surjective ((completionUnit b).app Y)).choose_spec,
      ← Category.assoc, ((koszul_bijective a b hab X X).surjective
        ((completionUnit b).app X)).choose_spec, NatTrans.naturality]

theorem koszulCompare_unit (hab : Ideal.span (Set.range a) = Ideal.span (Set.range b))
    (X : DerivedCategory (ModuleCat.{u+1} A)) :
    (completionUnit a).app X ≫ (koszulCompare a b hab).app X = (completionUnit b).app X :=
  ((koszul_bijective a b hab X X).surjective ((completionUnit b).app X)).choose_spec

theorem koszulCompare_comp (hab : Ideal.span (Set.range a) = Ideal.span (Set.range b)) :
    koszulCompare a b hab ≫ koszulCompare b a hab.symm = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply (koszul_bijective a a rfl X X).injective
  dsimp only [NatTrans.comp_app, NatTrans.id_app]
  rw [← Category.assoc, koszulCompare_unit, koszulCompare_unit, Category.comp_id]

/-- Paper: BS §1.2, p. 10. Any other generating family gives a naturally
isomorphic completion with the same unit. -/
@[expose] def completeIso (Q : BP.{u} p) {r : ℕ} (c : Fin r → Q.obj.carrier)
    (hc : Ideal.span (Set.range c) = Ideal.span {(p : Q.obj.carrier)} ⊔ Q.obj.prism.ideal) :
    complete Q ≅ completionFunctor c :=
  let e := (span_generators Q).trans hc.symm
  ⟨koszulCompare _ _ e, koszulCompare _ _ e.symm, koszulCompare_comp _ _ e,
    koszulCompare_comp _ _ e.symm⟩

theorem completeIso_unit (Q : BP.{u} p) {r : ℕ} (c : Fin r → Q.obj.carrier)
    (hc : Ideal.span (Set.range c) = Ideal.span {(p : Q.obj.carrier)} ⊔ Q.obj.prism.ideal)
    (X : DerivedCategory (ModuleCat.{u+1} Q.obj.carrier)) :
    (completeUnit Q).app X ≫ (completeIso Q c hc).hom.app X = (completionUnit c).app X :=
  koszulCompare_unit _ _ ((span_generators Q).trans hc.symm) X

end Independence

section BaseChange

open DerivedCategory

local notation "A" => P.obj.carrier
local notation "B" => Q.obj.carrier
/-- The identity on each test ring is linear into the restricted action. -/
@[expose] def testModules_res : Under.map f ⋙ testModules P ⟶
    testModules Q ⋙ ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1} where
  app T := ModuleCat.ofHom (X := (testModules P).obj ((Under.map f).obj T))
    (Y := (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1}).obj
      ((testModules Q).obj T))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        apply ULift.ext
        exact congrArg (· * (ULift.down x : T.right.obj.carrier))
          (Prism.Hom.comp_apply T.hom.hom f.hom a.down) }
  naturality _ _ g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

variable [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]

/-- Restrict sections to the Q-tests of the pullback and compare the two actions. -/
@[expose] def restrictDeltaUp (X : PadicFormalTarget P) :
    RGammaDeltaUp P X ⟶
      (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1}).mapDerivedCategory.obj
        (RGammaDeltaUp Q (bc f X)) :=
  Plus.ι.map (pullTests f (ULift.{u+1} A) (points P X) (testModules P) ≫
    pullSections (testTopology Q) (ULift.{u+1} A) (projectPoint f X) (Under.map f ⋙ testModules P) ≫
    scalarSections (testTopology Q) (ULift.{u+1} A) (ULift.{u+1} B)
      f.hom.toRingHom.ulift (testModules Q) (testModules_res f) (points Q (bc f X)))

theorem restrictDeltaUp_natural {X Y : PadicFormalTarget P} (g : X ⟶ Y) :
    Plus.ι.map (pullSections (testTopology P) (ULift.{u+1} A) (pointMap g) (testModules P)) ≫
        restrictDeltaUp f X =
      restrictDeltaUp f Y ≫
        (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1}).mapDerivedCategory.map
          (Plus.ι.map (pullSections (testTopology Q) (ULift.{u+1} B) (pointMap (bcMap f g)) (testModules Q))) := by
  let u := (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1}).mapDerivedCategoryPlus
  let v := u.map (pullSections (testTopology Q) (ULift.{u+1} B)
    (pointMap (bcMap f g)) (testModules Q))
  unfold restrictDeltaUp
  erw [← Plus.ι.map_comp]
  refine Eq.trans ?_ (Plus.ι.map_comp _ v)
  apply congrArg (Plus.ι.map ·)
  rw [← Category.assoc, pullTests_natural, Category.assoc, ← Category.assoc _ _
    (scalarSections _ _ _ _ _ _ _), ← pullSections_comp, ← projectPoint_naturality,
    pullSections_comp, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (scalarSections_natural (testTopology Q) (ULift.{u+1} A) (ULift.{u+1} B) f.hom.toRingHom.ulift
      (pointMap (bcMap f g)) (testModules Q) (testModules_res f)))

/-- Scalar restriction commutes with transport back down the two lift equivalences. -/
@[expose] def resLiftIso :
    (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom.ulift.{u+1,u+1}).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory ≅
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ (Functor.mapDerivedCategoryCompIso
    (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv.{u,u+1} (R := B)).symm.toRingHom)
    (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom)).symm

/-- The semilinear map of sections before tensor adjunction. -/
@[expose] def restrictDelta (X : PadicFormalTarget P) :
    RGammaDelta P X ⟶ (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom).mapDerivedCategory.obj
      (RGammaDelta Q (bc f X)) :=
  (ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := A)).symm.toRingHom).mapDerivedCategory.map
    (restrictDeltaUp f X) ≫ (resLiftIso f).hom.app (RGammaDeltaUp Q (bc f X))

theorem restrictDelta_natural {X Y : PadicFormalTarget P} (g : X ⟶ Y) :
    deltaPullback P g ≫ restrictDelta f X =
      restrictDelta f Y ≫ (ModuleCat.restrictScalars.{u+1} f.hom.toRingHom).mapDerivedCategory.map
        (deltaPullback Q (bcMap f g)) := by
  unfold restrictDelta deltaPullback
  erw [← Category.assoc, ← Functor.map_comp, restrictDeltaUp_natural,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((resLiftIso f).hom.naturality
    (Plus.ι.map (pullSections (testTopology Q) (ULift.{u+1} B) (pointMap (bcMap f g)) (testModules Q))))

/-- Paper: BS Theorem 1.8(5), p. 4. The map before derived completion is the
adjoint of restriction of sections along the functor on pointed tests.
The cover-lifting instance is needed for the two separately generated
topologies in Basic. See `cocontinuous_of_flat_refinement`. -/
@[expose] def rawBC (X : PadicFormalTarget P) :
    (ext f).obj (RGammaDelta P X) ⟶ RGammaDelta Q (bc f X) :=
  ((extAdj f).homEquiv _ _).symm (restrictDelta f X)

/-- Tensor adjunction recovers the map obtained by restricting tests. -/
theorem rawBC_adj (X : PadicFormalTarget P) :
    (extAdj f).homEquiv _ _ (rawBC f X) = restrictDelta f X :=
  Equiv.apply_symm_apply _ _

/-- Naturality for every morphism of p-adic targets, before completion. -/
theorem rawBC_naturality {X Y : PadicFormalTarget P} (g : X ⟶ Y) :
    (ext f).map (deltaPullback P g) ≫ rawBC f X =
      rawBC f Y ≫ deltaPullback Q (bcMap f g) := by
  unfold rawBC
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    restrictDelta_natural]

/-- The additive comparison as a natural transformation on all p-adic targets. -/
@[expose] def rawBCNat :
    deltaFunctor P ⋙ ext f ⟶ (bcFunctor f).op ⋙ deltaFunctor Q where
  app X := rawBC f X.unop
  naturality _ _ g := rawBC_naturality f g.unop

end BaseChange

/-- Crystalline Frobenius is invertible for a perfect base. -/
theorem crysEnd_iso (P : BP.{u} p) (hc : P.obj.prism.IsCrystalline)
    (hp : DeltaRing.IsPerfect p P.obj.carrier) :
    IsIso (crysEnd P hc) := by
  have : IsIso ((bounded p).ι.map (crysEnd P hc)) :=
    (PrismCat.isIso_iff_bijective _).mpr hp.bijective
  exact ((bounded p).isoMk (X := P) (Y := P) (asIso ((bounded p).ι.map (crysEnd P hc)))).isIso_hom

/-- Joint witness for the site condition, a smooth affine target, and nonidentity
Frobenius on the base. Use Witt vectors of the field of four elements. -/
theorem crystalline_example :
    ∃ (T : BP.{0} 2) (hc : T.obj.prism.IsCrystalline) (X : PadicFormalTarget T),
      SmoothPadic T X ∧ AffinePadic T X ∧
      (Under.map (crysEnd T hc)).op.IsCocontinuous (testTopology T) (testTopology T) ∧
      ∃ x : T.obj.carrier, (crysEnd T hc).hom.toRingHom x ≠ x := by
  let k := GaloisField 2 2
  let T : BP.{0} 2 := ⟨PrismCat.of (Prism.wittVector (p := 2) (k := k)), Prism.isBounded_wittVector⟩
  have hc : T.obj.prism.IsCrystalline := Prism.isCrystalline_wittVector
  have := crysEnd_iso T hc (TauCeti.isPerfect_wittVector (p := 2) (k := k))
  refine ⟨T, hc, baseTarget T, baseTarget_smooth T, baseTarget_affine T, inferInstance, ?_⟩
  have hk : Nat.card kˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 (by decide)]
    decide
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  let x := WittVector.mk 2 (fun _ => (g : k))
  refine ⟨x, fun h => ?_⟩
  change DeltaRing.frobenius 2 (WittVector 2 k) x = x at h
  rw [TauCeti.frobenius_wittVector] at h
  have e := congrArg (fun w : WittVector 2 k => w.coeff 0) h
  rw [WittVector.coeff_frobenius_charP] at e
  have eg : (g : k) ^ 2 = g := e
  rw [pow_two] at eg
  have g1 : g = 1 := Units.ext (mul_left_cancel₀ g.ne_zero (eg.trans (mul_one _).symm))
  rw [g1, orderOf_one, hk] at hg
  exact absurd hg (by decide)

end Masullo.Foundations.PrismaticSite
