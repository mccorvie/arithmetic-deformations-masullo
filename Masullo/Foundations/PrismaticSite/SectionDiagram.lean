module

public import Masullo.Foundations.PrismaticSite.TestSections
public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
public import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models
import Masullo.Foundations.PrismaticSite.SectionDiagram_Imports

/-!
# Coherent diagram of relative prismatic sections (G0)

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Remark 4.3 & Construction 4.4, p. 37;
Complete, Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762) and Theorem II.3.8.2.1, pp. 207–208
(TeX 17242–17261).

Builds a coherent derived diagram `sectionDiagram P V : DerivedCategory.Plus (D₀ ⥤ ModuleCat.{u+1} A)`
for any diagram `V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ` of `p`-adic formal targets using the Roos
cosimplicial replacement (`Masullo.Roos`), together with the strict change-of-prism diagram
morphism `prismChangeTests a V`, target-level comparison `roosToDelta`, and chartwise comparison with
`deltaEtPre`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section RoosPullback

variable {B : Type (u + 1)} [CommRing B]
  {J J' : Type (u + 1)} [SmallCategory J] [SmallCategory J']

/-- Pull back Roos cochains along an index functor `F : J' ⥤ J` and a natural transformation
`e : F ⋙ G ⟶ G'`. -/
@[expose] def roosPullₗ {G : J ⥤ ModuleCat.{u + 1} B} {G' : J' ⥤ ModuleCat.{u + 1} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) :
    Masullo.Roos.Cochains G n →ₗ[B] Masullo.Roos.Cochains G' n where
  toFun x σ := (e.app (σ.obj (Fin.last n))).hom (x (σ ⋙ F))
  map_add' x y := by funext σ; exact map_add _ _ _
  map_smul' c x := by funext σ; exact map_smul _ _ _

theorem roosPullₗ_apply {G : J ⥤ ModuleCat.{u + 1} B} {G' : J' ⥤ ModuleCat.{u + 1} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) (x : Masullo.Roos.Cochains G n)
    (σ : Fin (n + 1) ⥤ J') :
    roosPullₗ F e n x σ = (e.app (σ.obj (Fin.last n))).hom (x (σ ⋙ F)) := rfl

theorem roosPullₗ_cmapₗ {G : J ⥤ ModuleCat.{u + 1} B} {G' : J' ⥤ ModuleCat.{u + 1} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    (roosPullₗ F e n).comp (Masullo.Roos.cmapₗ G θ) =
      (Masullo.Roos.cmapₗ G' θ).comp (roosPullₗ F e m) := by
  ext x τ
  simp only [LinearMap.comp_apply, roosPullₗ_apply, Masullo.Roos.cmapₗ_apply]
  exact ConcreteCategory.congr_hom
    (e.naturality (τ.map (homOfLE (Fin.le_last (θ (Fin.last m))))))
    (x (θ.monotone.functor ⋙ (τ ⋙ F)))

/-- Pull back the Roos cosimplicial module along `F : J' ⥤ J` and `e : F ⋙ G ⟶ G'`. -/
@[expose] def roosPullCosimp {G : J ⥤ ModuleCat.{u + 1} B} {G' : J' ⥤ ModuleCat.{u + 1} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') :
    Masullo.Roos.cosimp G ⟶ Masullo.Roos.cosimp G' where
  app m := ModuleCat.ofHom (roosPullₗ F e m.len)
  naturality _ _ θ := by ext1; exact roosPullₗ_cmapₗ F e θ.toOrderHom

/-- Pull back the Roos cochain complex along `F : J' ⥤ J` and `e : F ⋙ G ⟶ G'`. -/
@[expose] def roosPullComplex {G : J ⥤ ModuleCat.{u + 1} B} {G' : J' ⥤ ModuleCat.{u + 1} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') :
    Masullo.Roos.complexFunctor.obj G ⟶ Masullo.Roos.complexFunctor.obj G' :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map (roosPullCosimp F e)

private theorem roos_eval_eq {G : J ⥤ ModuleCat.{u + 1} B} {n : ℕ}
    (x : Masullo.Roos.Cochains G n) {σ : Fin (n + 1) ⥤ J'} {F₁ F₂ : J' ⥤ J}
    (hF : F₁ = F₂) : HEq (x (σ ⋙ F₁)) (x (σ ⋙ F₂)) := by
  subst hF; rfl

end RoosPullback

section CoherentDiagram

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)
  {D₀ : Type (u + 1)} [SmallCategory D₀]

private theorem site_conj_eqToHom {X : PadicFormalTarget P} {A B A' B' : (Site P X)ᵒᵖ}
    (hA : A = A') (hB : B' = B) (f : A' ⟶ B') (g : A ⟶ B)
    (hg : HEq g.unop.unop.down.hom f.unop.unop.down.hom) :
    g = eqToHom hA ≫ f ≫ eqToHom hB := by
  subst hA; subst hB
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
  exact Functor.Elements.hom_ext (eq_of_heq hg)

private theorem sitePull_id {X : PadicFormalTarget P} :
    (onPoints (pointMap (𝟙 X))).op = 𝟭 (Site P X)ᵒᵖ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro T
    apply Opposite.unop_injective; apply Opposite.unop_injective; apply ULift.ext
    refine Functor.Elements.ext _ _ rfl ?_
    exact (ConcreteCategory.congr_hom ((points P X).map_id _) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pointMap_id X) _) _)
  · intro T U g
    exact site_conj_eqToHom P _ _ _ _ HEq.rfl

private theorem sitePull_comp {X Y Z : PadicFormalTarget P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (onPoints (pointMap (f ≫ g))).op =
      (onPoints (pointMap f)).op ⋙ (onPoints (pointMap g)).op := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro T
    apply Opposite.unop_injective; apply Opposite.unop_injective; apply ULift.ext
    refine Functor.Elements.ext _ _ rfl ?_
    exact (ConcreteCategory.congr_hom ((points P Z).map_id _) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pointMap_comp f g) _) _)
  · intro T U u
    exact site_conj_eqToHom P _ _ _ _ HEq.rfl

/-- Pointwise Roos cochain complex of `deltaPre P X` with scalars lowered to `P.obj.carrier`. -/
@[expose] def sectionObjC (X : PadicFormalTarget P) :
    CochainComplex (ModuleCat.{u + 1} P.obj.carrier) ℕ :=
  ((ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom).mapHomologicalComplex
      (.up ℕ)).obj (Masullo.Roos.complexFunctor.obj (deltaPre P X))

/-- Pullback on `sectionObjC` induced by a morphism `u : X ⟶ Y` of `l`-adic formal targets. -/
@[expose] def sectionMapC {X Y : PadicFormalTarget P} (u : X ⟶ Y) :
    sectionObjC P Y ⟶ sectionObjC P X :=
  ((ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom).mapHomologicalComplex
      (.up ℕ)).map (roosPullComplex (onPoints (pointMap u)).op (𝟙 _))

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762) and Theorem II.3.8.2.1, pp. 207–208 (TeX 17242–17261).
Strict Roos cochain complex of diagrams representing `i ↦ RΓ_Δ((V.obj i).unop / P)`
over `P.obj.carrier`, with transitions given by precomposition on strings of pointed tests. -/
@[expose] def sectionComplex (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) :
    CochainComplex (D₀ ⥤ ModuleCat.{u + 1} P.obj.carrier) ℕ where
  X n :=
    { obj := fun i => (sectionObjC P (V.obj i).unop).X n
      map := fun g => (sectionMapC P (V.map g).unop).f n
      map_id := fun i => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
        have h1 : (V.map (𝟙 i)).unop = 𝟙 (V.obj i).unop := by rw [V.map_id]; rfl
        have h2 : (onPoints (pointMap (V.map (𝟙 i)).unop)).op = 𝟭 _ :=
          (congrArg (fun u => (onPoints (pointMap u)).op) h1).trans (sitePull_id P)
        exact eq_of_heq (roos_eval_eq x h2)
      map_comp := fun {i j k} g h => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
        have h1 : (V.map (g ≫ h)).unop = (V.map h).unop ≫ (V.map g).unop := by
          rw [V.map_comp]; rfl
        have h2 : (onPoints (pointMap (V.map (g ≫ h)).unop)).op =
            (onPoints (pointMap (V.map h).unop)).op ⋙
              (onPoints (pointMap (V.map g).unop)).op :=
          (congrArg (fun u => (onPoints (pointMap u)).op) h1).trans (sitePull_comp P _ _)
        exact eq_of_heq (roos_eval_eq x h2) }
  d n m :=
    { app := fun i => (sectionObjC P (V.obj i).unop).d n m
      naturality := fun _ _ g => (sectionMapC P (V.map g).unop).comm n m }
  shape n m h := NatTrans.ext (funext fun i => (sectionObjC P (V.obj i).unop).shape n m h)
  d_comp_d' n m k _ _ :=
    NatTrans.ext (funext fun i => (sectionObjC P (V.obj i).unop).d_comp_d n m k)

private theorem sectionComplex_d_app (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (n : ℕ) (i : D₀) :
    ((sectionComplex P V).d n (n + 1)).app i = (sectionObjC P (V.obj i).unop).d n (n + 1) :=
  rfl

/-- Bounded-below `ℤ`-indexed extension of `sectionComplex`. -/
@[expose] def sectionComplexPlus (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) :
    CochainComplex.Plus (D₀ ⥤ ModuleCat.{u + 1} P.obj.carrier) :=
  ⟨(sectionComplex P V).extend ComplexShape.embeddingUpNat,
    ⟨0, ⟨fun k hk =>
      (sectionComplex P V).isZero_extend_X ComplexShape.embeddingUpNat k (fun n h =>
        hk n ((zero_add (n : ℤ)).trans h))⟩⟩⟩

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762) and Theorem II.3.8.2.1, pp. 207–208 (TeX 17242–17261).
The coherent bounded-below derived diagram of relative prismatic sections attached to a
diagram `V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ` of `l`-adic formal targets. -/
@[expose] def sectionDiagram (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) :
    DerivedCategory.Plus (D₀ ⥤ ModuleCat.{u + 1} P.obj.carrier) :=
  Plus.Q.obj (sectionComplexPlus P V)

/-- Exact derived evaluation of a bounded-below diagram at an index `i : D₀`. -/
@[expose] def evalD {R : Type u} [CommRing R] (i : D₀) :
    DerivedCategory.Plus (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ DerivedCategory (ModuleCat.{u + 1} R) :=
  ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i).mapDerivedCategoryPlus ⋙ Plus.ι

/-- Exact derived evaluation of a derived diagram at an index `i : D₀`. -/
@[expose] def evalDerived {R : Type u} [CommRing R] (i : D₀) :
    DerivedCategory (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ DerivedCategory (ModuleCat.{u + 1} R) :=
  ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i).mapDerivedCategory

private def whiskerAdj {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (Functor.whiskeringRight D₀ C D).obj L ⊣ (Functor.whiskeringRight D₀ D C).obj R :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun F => Functor.whiskerLeft F adj.unit }
      counit := { app := fun G => Functor.whiskerLeft G adj.counit }
      left_triangle := by
        ext F d
        simp
      right_triangle := by
        ext G d
        simp }

/-- Pointwise scalar restriction functor on diagrams of modules along a ring map `σ : R →+* S`. -/
@[expose] def resDiagFunctor {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    (D₀ ⥤ ModuleCat.{u + 1} S) ⥤ (D₀ ⥤ ModuleCat.{u + 1} R) :=
  (Functor.whiskeringRight D₀ (ModuleCat.{u + 1} S) (ModuleCat.{u + 1} R)).obj
    (ModuleCat.restrictScalars.{u + 1} σ)

theorem resDiagFunctor_obj {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (F : D₀ ⥤ ModuleCat.{u + 1} S) (i : D₀) :
    ((resDiagFunctor (D₀ := D₀) σ).obj F).obj i =
      (ModuleCat.restrictScalars.{u + 1} σ).obj (F.obj i) := rfl

instance instResDiagFunctorAdditive {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    (resDiagFunctor (D₀ := D₀) σ).Additive where
  map_add := by intros; ext; rfl

instance instResDiagFunctorLimits {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    PreservesFiniteLimits (resDiagFunctor (D₀ := D₀) σ) where
  preservesFiniteLimits _ _ _ :=
    (whiskerAdj (D₀ := D₀)
      (ModuleCat.extendRestrictScalarsAdj.{u + 1} σ)).rightAdjoint_preservesLimits.preservesLimitsOfShape

instance instResDiagFunctorColimits {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    PreservesFiniteColimits (resDiagFunctor (D₀ := D₀) σ) where
  preservesFiniteColimits _ _ _ :=
    (whiskerAdj (D₀ := D₀)
      (ModuleCat.restrictCoextendScalarsAdj.{u + 1} σ)).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- Paper: BS Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208 (TeX 17242–17261).
Pointwise scalar restriction on derived diagrams along a prism morphism `a : P ⟶ Q'`. -/
@[expose] def resDiagram {P Q' : BP.{u} l} (a : P ⟶ Q') :
    DerivedCategory (D₀ ⥤ ModuleCat.{u + 1} Q'.obj.carrier) ⥤
      DerivedCategory (D₀ ⥤ ModuleCat.{u + 1} P.obj.carrier) :=
  (resDiagFunctor (D₀ := D₀) a.hom.toRingHom).mapDerivedCategory

/-- Pull back a pointed `Q'`-test of `bc a X` to a pointed `P`-test of `X` via `projectPoint`. -/
@[expose] def changeTestsSite {P Q' : BP.{u} l} (a : P ⟶ Q') (X : PadicFormalTarget P) :
    (Site Q' (bc a X))ᵒᵖ ⥤ (Site P X)ᵒᵖ where
  obj T := op (op (AsSmall.up.obj ((points P X).elementsMk
    ((Under.map a).obj (ULift.down T.unop.unop).1)
    ((projectPoint a X).app (ULift.down T.unop.unop).1 (ULift.down T.unop.unop).2))))
  map {T U} g := Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk
    ((Under.map a).map g.unop.unop.down.hom)
    (by
      have hnat := ConcreteCategory.congr_hom
        ((projectPoint a X).naturality g.unop.unop.down.hom) (ULift.down T.unop.unop).2
      exact hnat.symm.trans (congrArg
        ((projectPoint a X).app (ULift.down U.unop.unop).1) g.unop.unop.down.map_val)))))
  map_id _ := by
    apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (Under.map a).map_id _
  map_comp f g := by
    apply Quiver.Hom.unop_inj; apply Quiver.Hom.unop_inj; apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (Under.map a).map_comp f.unop.unop.down.hom g.unop.unop.down.hom

/-- Pointwise change-of-prism map on `sectionObjC` at a single target `X`. -/
@[expose] def changeTestsAt {P Q' : BP.{u} l} (a : P ⟶ Q') (X : PadicFormalTarget P) :
    sectionObjC P X ⟶
      ((ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapHomologicalComplex (.up ℕ)).obj
        (sectionObjC Q' (bc a X)) :=
  let lowP := ModuleCat.restrictScalars.{u + 1}
    (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom
  let lowQ := ModuleCat.restrictScalars.{u + 1}
    (ULift.ringEquiv.{u, u + 1} (R := Q'.obj.carrier)).symm.toRingHom
  let resU := ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom.ulift.{u + 1, u + 1}
  let resA := ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom
  let e : changeTestsSite a X ⋙ deltaPre P X ⟶ deltaPre Q' (bc a X) ⋙ resU :=
    { app := fun T => (testModules_res a).app ((toUnder Q' (bc a X)).obj T)
      naturality := fun _ _ g => (testModules_res a).naturality ((toUnder Q' (bc a X)).map g) }
  let r1 := (lowP.mapHomologicalComplex (.up ℕ)).map (roosPullComplex (changeTestsSite a X) e)
  let r2 : (lowP.mapHomologicalComplex (.up ℕ)).obj
      (Masullo.Roos.complexFunctor.obj (deltaPre Q' (bc a X) ⋙ resU)) ⟶
      (resA.mapHomologicalComplex (.up ℕ)).obj
        ((lowQ.mapHomologicalComplex (.up ℕ)).obj
          (Masullo.Roos.complexFunctor.obj (deltaPre Q' (bc a X)))) :=
    { f := fun n => ModuleCat.ofHom
        (X := lowP.obj ((Masullo.Roos.complexFunctor.obj (deltaPre Q' (bc a X) ⋙ resU)).X n))
        (Y := resA.obj (lowQ.obj ((Masullo.Roos.complexFunctor.obj (deltaPre Q' (bc a X))).X n)))
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm' := fun n m h => by
        obtain rfl : n + 1 = m := h
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
        exact (Masullo.Roos.dₗ_apply (deltaPre Q' (bc a X)) n x σ).trans
          (Masullo.Roos.dₗ_apply (deltaPre Q' (bc a X) ⋙ resU) n x σ).symm }
  r1 ≫ r2

/-- Paper: BS Theorem 1.8(5), p. 4 & Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208
(TeX 17242–17261). Strict complex map implementing change of prisms on `sectionComplex` by
precomposition on strings along `changeTestsSite` and scalar restriction `testModules_res`. -/
@[expose] def changeTestsComplex {P Q' : BP.{u} l} (a : P ⟶ Q')
    (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) :
    sectionComplex P V ⟶
      ((resDiagFunctor (D₀ := D₀) a.hom.toRingHom).mapHomologicalComplex (.up ℕ)).obj
        (sectionComplex Q' (V ⋙ (bcFunctor a).op)) where
  f n :=
    { app := fun i => (changeTestsAt a (V.obj i).unop).f n
      naturality := fun i j g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
        have hsq : changeTestsSite a (V.obj j).unop ⋙
            (onPoints (pointMap (V.map g).unop)).op =
            (onPoints (pointMap (bcMap a (V.map g).unop))).op ⋙
            changeTestsSite a (V.obj i).unop := by
          refine CategoryTheory.Functor.ext ?_ ?_
          · intro T
            apply Opposite.unop_injective; apply Opposite.unop_injective; apply ULift.ext
            refine Functor.Elements.ext _ _ rfl ?_
            exact (ConcreteCategory.congr_hom ((points P (V.obj i).unop).map_id _) _).trans
              (ConcreteCategory.congr_hom
                (NatTrans.congr_app (projectPoint_naturality a (V.map g).unop).symm _) _)
          · intro T U u
            exact site_conj_eqToHom P _ _ _ _ HEq.rfl
        exact eq_of_heq (roos_eval_eq x hsq) }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    apply NatTrans.ext; funext i
    rw [NatTrans.comp_app, NatTrans.comp_app]
    have h1 : (((resDiagFunctor (D₀ := D₀) a.hom.toRingHom).mapHomologicalComplex (.up ℕ)).obj
        (sectionComplex Q' (V ⋙ (bcFunctor a).op))).d n (n + 1) =
      (resDiagFunctor (D₀ := D₀) a.hom.toRingHom).map
        ((sectionComplex Q' (V ⋙ (bcFunctor a).op)).d n (n + 1)) := rfl
    rw [h1]
    change (changeTestsAt a (V.obj i).unop).f n ≫
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).map
          (((sectionComplex Q' (V ⋙ (bcFunctor a).op)).d n (n + 1)).app i) =
      ((sectionComplex P V).d n (n + 1)).app i ≫ (changeTestsAt a (V.obj i).unop).f (n + 1)
    rw [sectionComplex_d_app, sectionComplex_d_app]
    exact (changeTestsAt a (V.obj i).unop).comm n (n + 1)

/-- Paper: BS Theorem 1.8(5), p. 4 & Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208
(TeX 17242–17261). The coherent change-of-prism morphism on `sectionDiagram` in `D(D₀ ⥤ Mod_A)`. -/
@[expose] def prismChangeTests {P Q' : BP.{u} l} (a : P ⟶ Q')
    (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) :
    Plus.ι.obj (sectionDiagram P V) ⟶
      (resDiagram a).obj (Plus.ι.obj (sectionDiagram Q' (V ⋙ (bcFunctor a).op))) :=
  let KP := sectionComplexPlus P V
  let KQ := sectionComplexPlus Q' (V ⋙ (bcFunctor a).op)
  (Plus.QCompιIso (D₀ ⥤ ModuleCat.{u + 1} P.obj.carrier)).hom.app KP ≫
    DerivedCategory.Q.map
      (HomologicalComplex.extendMap (changeTestsComplex a V) ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.mapExtendIso
          (resDiagFunctor (D₀ := D₀) a.hom.toRingHom)
          (sectionComplex Q' (V ⋙ (bcFunctor a).op)) ComplexShape.embeddingUpNat).inv) ≫
    ((resDiagFunctor (D₀ := D₀) a.hom.toRingHom).mapDerivedCategoryFactors).inv.app KQ.obj ≫
    (resDiagram a).map
      ((Plus.QCompιIso (D₀ ⥤ ModuleCat.{u + 1} Q'.obj.carrier)).inv.app KQ)

/-- Strict identification between restricting scalars on a diagram and then evaluating at `i`,
versus evaluating at `i` and then restricting scalars. -/
@[expose] def evalResIso {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) (i : D₀) :
    resDiagFunctor (D₀ := D₀) σ ⋙ (evaluation D₀ (ModuleCat.{u + 1} R)).obj i ≅
      (evaluation D₀ (ModuleCat.{u + 1} S)).obj i ⋙ ModuleCat.restrictScalars.{u + 1} σ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Strict identification between evaluating `sectionComplex P V` at `i : D₀` and `sectionObjC`. -/
@[expose] def evalSectionComplexIso (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    (((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i).mapHomologicalComplex (.up ℕ)).obj
        (sectionComplex P V) ≅
      sectionObjC P (V.obj i).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm)

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). Canonical derived evaluation isomorphism identifying
`(evalDerived i).obj (Plus.ι.obj (sectionDiagram P V))` with the extended Roos complex
`DerivedCategory.Q.obj ((sectionObjC P (V.obj i).unop).extend ComplexShape.embeddingUpNat)`. -/
@[expose] def evalSectionObjIso (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    (evalDerived i).obj (Plus.ι.obj (sectionDiagram P V)) ≅
      DerivedCategory.Q.obj ((sectionObjC P (V.obj i).unop).extend ComplexShape.embeddingUpNat) :=
  (evalDerived i).mapIso ((Plus.QCompιIso _).app (sectionComplexPlus P V)) ≪≫
    ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i).mapDerivedCategoryFactors.app
      (sectionComplexPlus P V).obj ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.mapExtendIso
        ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
        (sectionComplex P V) ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor
        (ModuleCat.{u + 1} P.obj.carrier)).mapIso (evalSectionComplexIso P V i))

/-- Pointwise scalar lowering on diagrams from `ULift.{u+1} R` to `R`. -/
@[expose] def lowerDiagFunctor (R : Type u) [CommRing R] :
    (D₀ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ⥤ (D₀ ⥤ ModuleCat.{u + 1} R) :=
  (Functor.whiskeringRight D₀ (ModuleCat.{u + 1} (ULift.{u + 1} R)) (ModuleCat.{u + 1} R)).obj
    (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.{u, u + 1} (R := R)).symm.toRingHom)

instance instLowerDiagFunctorAdditive (R : Type u) [CommRing R] :
    (lowerDiagFunctor (D₀ := D₀) R).Additive where
  map_add := by intros; ext; rfl

instance instLowerDiagFunctorLimits (R : Type u) [CommRing R] :
    PreservesFiniteLimits (lowerDiagFunctor (D₀ := D₀) R) where
  preservesFiniteLimits _ _ _ :=
    (whiskerAdj (D₀ := D₀)
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u + 1, u + 1}
        (ULift.ringEquiv.{u, u + 1} (R := R)).symm).symm.toAdjunction).rightAdjoint_preservesLimits.preservesLimitsOfShape

instance instLowerDiagFunctorColimits (R : Type u) [CommRing R] :
    PreservesFiniteColimits (lowerDiagFunctor (D₀ := D₀) R) where
  preservesFiniteColimits _ _ _ :=
    (whiskerAdj (D₀ := D₀)
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u + 1, u + 1}
        (ULift.ringEquiv.{u, u + 1} (R := R)).symm).toAdjunction).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- Strict identification between lowering scalars on a diagram and then evaluating at `i`,
versus evaluating at `i` and then lowering scalars. -/
@[expose] def evalLowerNatIso (R : Type u) [CommRing R] (i : D₀) :
    lowerDiagFunctor (D₀ := D₀) R ⋙ (evaluation D₀ (ModuleCat.{u + 1} R)).obj i ≅
      (evaluation D₀ (ModuleCat.{u + 1} (ULift.{u + 1} R))).obj i ⋙
        ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.{u, u + 1} (R := R)).symm.toRingHom :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Natural isomorphism on derived categories induced by a natural isomorphism of exact functors. -/
@[expose] def natIsoMapDerivedCategory {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory where
  hom := NatTrans.mapDerivedCategory e.hom
  inv := NatTrans.mapDerivedCategory e.inv
  hom_inv_id := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    intro K
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.mapDerivedCategory_app_Q_obj,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    have h : (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K ≫
        (NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, e.hom_inv_id,
        NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
    rw [h, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  inv_hom_id := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    intro K
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.mapDerivedCategory_app_Q_obj,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    have h : (NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K ≫
        (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, e.inv_hom_id,
        NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
    rw [h, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl

/-- Derived identification between evaluating `(lowerDiagFunctor P.obj.carrier).mapDerivedCategory`
at `op U` and `chartValue P X U`. -/
@[expose] def evalLowerIso (X : PadicFormalTarget P) (U : FormalEt X) :
    (evalDerived (D₀ := (FormalEt X)ᵒᵖ) (op U)).obj
        ((lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier).mapDerivedCategory.obj
          (deltaEtPre P X)) ≅
      (chartValue P X U).obj (deltaEtPre P X) :=
  (Functor.mapDerivedCategoryCompIso
      (lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier)
      ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} P.obj.carrier)).obj (op U))).app
      (deltaEtPre P X) ≪≫
    (natIsoMapDerivedCategory (evalLowerNatIso (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier (op U))).app
      (deltaEtPre P X) ≪≫
    ((Functor.mapDerivedCategoryCompIso
      ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier))).obj (op U))
      (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom)).app
      (deltaEtPre P X)).symm

/-- Degree-0 augmentation from `lim (deltaPre P X)` (with scalars lowered from `ULift A` to `A`)
into the degree-0 term of the Roos complex `sectionObjC P X`. -/
@[expose] def roosAug₀ (P : BP.{u} l) (X : PadicFormalTarget P) :
    (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom).obj
      (lim.obj (deltaPre P X)) ⟶
      (sectionObjC P X).X 0 :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom).obj
        (lim.obj (deltaPre P X)))
    (Y := (sectionObjC P X).X 0)
    { toFun := fun x σ => (limit.π (deltaPre P X) (σ.obj 0)).hom x
      map_add' := fun x y => funext fun _ => map_add _ x y
      map_smul' := fun r x => funext fun σ =>
        map_smul (limit.π (deltaPre P X) (σ.obj 0)).hom (ULift.up r) x }

theorem roosAug₀_comp_d (P : BP.{u} l) (X : PadicFormalTarget P) :
    roosAug₀ P X ≫ (sectionObjC P X).d 0 1 = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
  change (Masullo.Roos.dₗ (deltaPre P X) 0
    (fun τ => (limit.π (deltaPre P X) (τ.obj 0)).hom x)) σ = 0
  rw [Masullo.Roos.dₗ_apply, Fin.sum_univ_two]
  have h0 : limit.π (deltaPre P X)
      (((SimplexCategory.δ (0 : Fin 2)).toOrderHom.toFunctor ⋙ σ).obj 0) ≫
      (deltaPre P X).map (σ.map (homOfLE
        (Fin.le_last ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.last 0))))) =
      limit.π (deltaPre P X) (σ.obj (Fin.last 1)) := limit.w _ _
  have h1 : limit.π (deltaPre P X)
      (((SimplexCategory.δ (1 : Fin 2)).toOrderHom.toFunctor ⋙ σ).obj 0) ≫
      (deltaPre P X).map (σ.map (homOfLE
        (Fin.le_last ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.last 0))))) =
      limit.π (deltaPre P X) (σ.obj (Fin.last 1)) := limit.w _ _
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
  exact (congrArg₂ (· + -·) (ConcreteCategory.congr_hom h0 x)
    (ConcreteCategory.congr_hom h1 x)).trans (add_neg_cancel _)

-- Keep the original additivity witness for the three augmentation statements.
-- The models import also makes Masullo.Roos.limAdditive available.
attribute [local instance 2000] Masullo.Foundations.ChartSite.instLimAdditive in
/-- Canonical cochain-level augmentation from the lowered degree-0 limit complex
`lim(deltaPre P X)[0]` to the extended Roos complex `(sectionObjC P X).extend`. -/
@[expose] def roosAug (P : BP.{u} l) (X : PadicFormalTarget P) :
    ((ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
      (lim.mapCochainComplexPlus.obj (inDegreeZero (deltaPre P X))).obj ⟶
    (sectionObjC P X).extend ComplexShape.embeddingUpNat :=
  let L := ModuleCat.restrictScalars.{u + 1}
    (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom
  let K₁ := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (lim.mapCochainComplexPlus.obj (inDegreeZero (deltaPre P X))).obj
  let K₂ := (sectionObjC P X).extend ComplexShape.embeddingUpNat
  { f := fun i =>
      if hi : i = 0 then
        eqToHom (congrArg K₁.X hi) ≫
          L.map (lim.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (deltaPre P X)).hom) ≫
          roosAug₀ P X ≫
          ((sectionObjC P X).extendXIso ComplexShape.embeddingUpNat
            (i := (0 : ℕ)) (i' := (0 : ℤ)) rfl).inv ≫
          eqToHom (congrArg K₂.X hi.symm)
      else 0
    comm' := fun i j hij => by
      by_cases hi : i = 0
      · subst hi
        have hj : j = 1 := by simpa using hij.symm
        subst hj
        simp only [↓reduceDIte, one_ne_zero, comp_zero, eqToHom_refl,
          Category.id_comp, Category.comp_id]
        rw [(sectionObjC P X).extend_d_eq ComplexShape.embeddingUpNat
          (i := (0 : ℕ)) (j := (1 : ℕ)) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (roosAug₀ P X), roosAug₀_comp_d, zero_comp, comp_zero]
      · have hz : IsZero (K₁.X i) :=
          L.map_isZero (lim.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi))
        exact hz.eq_of_src _ _ }

end CoherentDiagram

open SectionModels

section Comparisons
open Masullo.Roos HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F
local notation:max "fac" F:arg => CategoryTheory.Functor.mapDerivedCategoryFactors F

/-! ### Functoriality of the cobar comparison

Restriction along a functor acts on a cobar cochain by applying the functor
to the string and its initial arrow. Passing to the limit drops that arrow,
giving exactly the prescribed pullback of Roos cochains. -/

section CobarPull
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
  {M : J ⥤ ModuleCat.{u+1} B} {N : J' ⥤ ModuleCat.{u+1} B}
  (F : J' ⥤ J) (e : F ⋙ M ⟶ N)

private theorem cbRes_limit (n : ℕ) :
    (limCobarXIso M n).inv ≫ limit.pre (cbObj M n) F ≫ lim.map (cbRes F e n) =
      ModuleCat.ofHom (X := (complexFunctor.obj M).X n) (Y := (complexFunctor.obj N).X n)
        (roosPullₗ F e n) ≫ (limCobarXIso N n).inv := by
  refine limit.hom_ext fun k => ?_
  have h (T : J ⥤ ModuleCat.{u+1} B) (l : J) :
      (limCobarXIso T n).inv ≫ limit.π (cbObj T n) l = (limCone T n).π.app l :=
    limit.isoLimitCone_inv_π _ _
  have h' : (limCobarXIso N n).inv ≫ limit.π (cbObj N n) k = (limCone N n).π.app k :=
    limit.isoLimitCone_inv_π _ _
  erw [Category.assoc, Category.assoc (limit.pre _ _), lim_map, limMap_π, limit.pre_π_assoc,
    ← Category.assoc, h, Category.assoc, h']
  refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext N fun σ g => ?_)
  rfl

end CobarPull

section CobarNatural
variable {B : Type (u+1)} [CommRing B] {J J' : Type (u+1)} [SmallCategory J] [SmallCategory J']
  {M : J ⥤ ModuleCat.{u+1} B} {N : J' ⥤ ModuleCat.{u+1} B}
  (F : J' ⥤ J) (e : F ⋙ M ⟶ N)

private theorem roosLim_natural :
    roosLim M ≫ transferZero lim lim ((Functor.whiskeringLeft _ _ _).obj F)
        (testConeRestriction B F) (M := M) e =
      Plus.Q.map (posMap (roosPullComplex F e)) ≫ roosLim N := by
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} B)).obj F
  have hw := posBefore_aug L (cobarι M) (cobarι N) e (cbPull F e) (cbRes_aug F e)
  have h := realMap_transfer lim lim L (testConeRestriction B F) _ _ e _ hw
  have ht := posAfter_transfer lim lim L (testConeRestriction B F) (cbPull F e)
    (limCobarIso M).inv (limCobarIso N).inv (roosPullComplex F e) (cbRes_limit F e)
  unfold roosLim
  erw [Category.assoc, h, ← Category.assoc, ← Plus.Q.map_comp, ht, Plus.Q.map_comp,
    Category.assoc]
  rfl

end CobarNatural

section GeneralChange
attribute [local instance] scalarRight
variable {B D : Type (u+1)} [CommRing B] [CommRing D] {J J' : Type (u+1)}
  [SmallCategory J] [SmallCategory J'] (T : GrothendieckTopology J) (σ : B →+* D)
  (N : Jᵒᵖ ⥤ ModuleCat.{u+1} D) (M : J' ⥤ ModuleCat.{u+1} B) (F : Jᵒᵖ ⥤ J')
  [PreservesFiniteLimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]
  [PreservesFiniteColimits ((Functor.whiskeringRight Jᵒᵖ _ _).obj
    (ModuleCat.restrictScalars.{u+1} σ))]

private theorem general_change (e : F ⋙ M ⟶ N ⋙ ModuleCat.restrictScalars.{u+1} σ)
    (v : (presheafToSheaf T _).obj (F ⋙ M) ⟶
      (sheafCompose T (ModuleCat.restrictScalars.{u+1} σ)).obj ((presheafToSheaf T _).obj N))
    (hv : toSheafify T (F ⋙ M) ≫ v.hom =
      e ≫ Functor.whiskerRight (toSheafify T N) (ModuleCat.restrictScalars.{u+1} σ)) :
    roosLim M ≫ testDiagramRestriction M F ≫ testSheafComparison T B (F ⋙ M) ≫
        transferZero (globalSections B T) (globalSections B T) (𝟭 _) (𝟙 _) v ≫
        resSections T B D σ ((presheafToSheaf T _).obj N) =
      Plus.Q.map (posAfter (ModuleCat.restrictScalars.{u+1} σ)
        (roosPullComplex F e ≫ roosSc σ N)) ≫
      (plusFactors (ModuleCat.restrictScalars.{u+1} σ)).inv.app (pos (complexFunctor.obj N)) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map
        (roosLim N ≫ testSheafComparison T D N) := by
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} B)).obj F
  let S := presheafToSheaf T (ModuleCat.{u+1} B)
  let U := ModuleCat.restrictScalars.{u+1} σ
  have h := transfer_coeff lim lim (globalSections B T) L S (testConeRestriction B F)
    (testSheafCone T B) (M := M) e ((scSheaf T σ).app N)
  have he := transfer_end lim (globalSections B T) S (testSheafCone T B)
    (M := F ⋙ M) v
  have hp : posAfter U (roosPullComplex F e ≫ roosSc σ N) =
      posMap (roosPullComplex F e) ≫ posAfter U (roosSc σ N) := by
    apply ObjectProperty.hom_ext
    exact (congrArg (· ≫ (mapExtendIso U (complexFunctor.obj N) emb).inv)
      (extendMap_comp _ _ emb)).trans (Category.assoc _ _ _)
  erw [scCoeff T σ N e v hv] at h
  erw [← Category.assoc (testSheafComparison T B _), he,
    ← Category.assoc (testDiagramRestriction M F), h, Category.assoc (transferZero _ _ L _ _),
    ← Category.assoc (roosLim M), roosLim_natural, Category.assoc, scalarFormula T σ N, hp,
    Plus.Q.map_comp, Category.assoc (Plus.Q.map (posMap _))]

end GeneralChange

section Lower
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem act_iso {K : CochainComplex B ℕ} {L : CochainComplex A ℕ}
    (f : K ⟶ (mc F).obj L) [IsIso f] : IsIso (act F f) := by
  have h : IsIso (extendAfter F f) :=
    IsIso.comp_isIso' (((emb).extendFunctor _).map_isIso f)
      (inferInstanceAs (IsIso (mapExtendIso F L emb).inv))
  unfold act
  infer_instance

private theorem act_post {K : CochainComplex B ℕ} {L M : CochainComplex A ℕ}
    (f : K ⟶ (mc F).obj L) (g : L ⟶ M) :
    act F f ≫ (df F).map (Q.map (extendMap g emb)) = act F (f ≫ (mc F).map g) := by
  have h : extendAfter F f ≫ (mz F).map (extendMap g emb) =
      extendAfter F (f ≫ (mc F).map g) := by
    apply SectionModels.ext_nat
    intro n
    erw [← cancel_mono (F.map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f,
      comp_f (extendAfter F f), Category.assoc ((extendAfter F f).f _), Functor.mapHomologicalComplex_map_f, ← F.map_comp,
      extendMap_f g emb (i := n) rfl, Category.assoc _ _ (M.extendXIso emb (i := n) rfl).hom, Category.assoc (g.f _),
      Iso.inv_hom_id, Category.comp_id, F.map_comp, ← Category.assoc, extendAfter_f, Category.assoc]
    rfl
  have hf := (fac F).inv.naturality (extendMap g emb)
  dsimp only [Functor.comp_map] at hf
  rw [act, act, Category.assoc, ← hf, ← Q.map_comp_assoc, h]

end Lower

private theorem pasteThree {C : Type*} [Category* C] {a b c d a' b' c' d' : C}
    {l : a ⟶ a'} {m : b ⟶ b'} {n : c ⟶ c'} {p : d ⟶ d'}
    {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d}
    {x' : a' ⟶ b'} {y' : b' ⟶ c'} {z' : c' ⟶ d'}
    (h : l ≫ x' = x ≫ m) (i : m ≫ y' = y ≫ n) (j : n ≫ z' = z ≫ p) :
    l ≫ x' ≫ y' ≫ z' = (x ≫ y ≫ z) ≫ p := by
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc m, i, Category.assoc, j,
    Category.assoc, Category.assoc]

/-! ### Comparison and its normalization

Use the same comparison for every target. This lets us check the augmentation
before localization by evaluating at degree zero. -/

section DeltaComparison
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)

@[reducible] private def low (A : Type u) [CommRing A] :
    ModuleCat.{u+1} (ULift.{u+1} A) ⥤ ModuleCat.{u+1} A :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := A)).symm.toRingHom

private def compareMap (X : PadicFormalTarget P) :
    Q.obj ((sectionObjC P X).extend emb) ⟶ RGammaDelta P X :=
  act (low P.obj.carrier) (L := complexFunctor.obj (deltaPre P X)) (𝟙 _) ≫
    (testLowerSections P.obj.carrier).map (roosLim (deltaPre P X)) ≫
      (testSheafification P).app (op X)

private instance compareMapIso (X : PadicFormalTarget P) : IsIso (compareMap P X) := by
  have := testSections_iso P
  exact IsIso.comp_isIso' (act_iso (low P.obj.carrier)
    (L := complexFunctor.obj (deltaPre P X)) (𝟙 _)) (IsIso.comp_isIso'
      ((testLowerSections P.obj.carrier).map_isIso (roosLim (deltaPre P X)))
      (NatIso.isIso_app_of_isIso (testSheafification P) _))

private theorem compareMap_nat {X Y : PadicFormalTarget P} (v : X ⟶ Y) :
    Q.map (extendMap (sectionMapC P v) emb) ≫ compareMap P X =
      compareMap P Y ≫ deltaPullback P v := by
  let F := (onPoints (pointMap v)).op
  let M := deltaPre P Y
  let U := testLowerSections P.obj.carrier
  let f := roosPullComplex F (G := M) (𝟙 _)
  have h : U.map (Plus.Q.map (posMap f)) ≫ U.map (roosLim (deltaPre P X)) =
      U.map (roosLim M) ≫ (testDiagram P).map v.op := by
    exact ((U.map_comp _ _).symm.trans
      ((congrArg U.map (roosLim_natural F (M := M) (𝟙 _)).symm).trans (U.map_comp _ _)))
  have he : Q.map (extendMap (sectionMapC P v) emb) ≫
      act (low P.obj.carrier) (L := complexFunctor.obj (deltaPre P X)) (𝟙 _) =
      act (low P.obj.carrier) (L := complexFunctor.obj M) (𝟙 _) ≫ U.map (Plus.Q.map (posMap f)) := by
    refine (act_pre _ _ _).trans (Eq.trans ?_ (act_post (low P.obj.carrier) (𝟙 _) f).symm)
    erw [Category.comp_id]
    rfl
  have ht := (testSheafification P).naturality v.op
  exact pasteThree he h ht

end DeltaComparison

section AugComparison
variable {B : Type (u+1)} [CommRing B] {J : Type (u+1)} [SmallCategory J]

private theorem cbAugLim (M : J ⥤ ModuleCat.{u+1} B) :
    ModuleCat.ofHom (X := (limit M : ModuleCat.{u+1} B)) (Y := (complexFunctor.obj M).X 0)
      (Masullo.Roos.εₗ M) ≫ (limCobarXIso M 0).inv = lim.map (cbAug M) := by
  apply (cancel_mono (limCobarXIso M 0).hom).mp
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id, lim_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  change (limit.π M (σ.obj 0)).hom x =
    ((limCobarXIso M 0).hom.hom ((limMap (cbAug M)).hom x) : Cochains M 0) σ
  rw [limCobarXIso_hom_apply]
  change _ = cbEv M σ (𝟙 _) ((limMap (cbAug M) ≫ limit.π _ (σ.obj 0)).hom x)
  rw [limMap_π, ModuleCat.hom_comp, LinearMap.comp_apply, cbEv_cbAug, M.map_id]
  rfl

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)

private theorem augSquare :
    let L := low P.obj.carrier
    let M := deltaPre P X
    roosAug P X ≫ extendAfter L (L := complexFunctor.obj M) (𝟙 _) ≫
        (mz L).map (extendAfter lim (limCobarIso M).inv) =
      (mz L).map ((mz lim).map (augPos (cobarι M)).hom) := by
  intro L M
  ext i : 1
  by_cases hi : i = 0
  · subst i
    let t := (cobar M).extendXIso emb (i := 0) (i' := 0) rfl
    have h : (roosAug P X).f 0 = L.map (lim.map (singleObjXSelf (.up ℤ) 0 M).hom) ≫
        roosAug₀ P X ≫ ((sectionObjC P X).extendXIso emb (i := 0) (i' := 0) rfl).inv := by
      simp only [roosAug, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have he : roosAug₀ P X ≫ L.map (limCobarXIso M 0).inv = L.map (lim.map (cbAug M)) := by
      erw [← cbAugLim M, L.map_comp]
      rfl
    erw [← cancel_mono (L.map (lim.map t.hom)), comp_f, comp_f _ ((mz L).map _),
      h, Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_map_f, augPos_f, ← L.map_comp, ← lim.map_comp,
      Category.assoc _ _ t.hom, Category.assoc _ _ t.hom, Iso.inv_hom_id, Category.comp_id]
    erw [Category.assoc _ _ (L.map (lim.map t.hom)), Category.assoc _ _ (L.map (lim.map t.hom)),
      ← L.map_comp, extendAfter_f lim _ 0, L.map_comp, ← Category.assoc
        ((extendAfter L _).f 0), extendAfter_f L _ 0, id_f, Category.comp_id]
    erw [Category.assoc (L.map _), Category.assoc (roosAug₀ P X), Iso.inv_hom_id_assoc,
      he, lim.map_comp, L.map_comp]
    rfl
  · exact (L.map_isZero (lim.map_isZero (isZero_single_obj_X _ _ M _ hi))).eq_of_src _ _

end AugComparison

section Augment
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem act_augment {K : CochainComplex B ℕ} {M : CochainComplex A ℕ}
    {N T : CochainComplex.Plus A} {V : Plus A} {W : DerivedCategory B}
    (a : (mz L).obj N.obj ⟶ K.extend emb)
    (x : K ⟶ (mc L).obj M) (b : pos M ⟶ T) (c : N ⟶ T) (f : Plus.Q.obj T ⟶ V)
    (g : (df L).obj (Plus.ι.obj V) ⟶ W)
    (h : a ≫ extendAfter L x ≫ (mz L).map b.hom = (mz L).map c.hom) :
    Q.map a ≫ act L x ≫ (df L).map (Plus.ι.map (Plus.Q.map b ≫ f)) ≫ g =
      (fac L).inv.app N.obj ≫ (df L).map ((Plus.QCompιIso _).inv.app N) ≫
        (df L).map (Plus.ι.map (Plus.Q.map c ≫ f)) ≫ g := by
  have hb := (fac L).inv.naturality b.hom
  have hc := (fac L).inv.naturality c.hom
  dsimp only [Functor.comp_map] at hb hc
  have he : (Plus.QCompιIso A).inv.app N = 𝟙 _ := rfl
  erw [he, L.mapDerivedCategory.map_id, Category.id_comp,
    Plus.ι.map_comp, Plus.ι.map_comp, L.mapDerivedCategory.map_comp, L.mapDerivedCategory.map_comp]
  change Q.map a ≫ (Q.map (extendAfter L x) ≫ (fac L).inv.app (pos M).obj) ≫
      ((df L).map (Q.map b.hom) ≫ (df L).map (Plus.ι.map f)) ≫ g =
    (fac L).inv.app N.obj ≫ ((df L).map (Q.map c.hom) ≫ (df L).map (Plus.ι.map f)) ≫ g
  simp only [Category.assoc]
  erw [Category.assoc (Q.map (extendAfter L x)), ← Category.assoc ((fac L).inv.app (pos M).obj), ← hb,
    Category.assoc (Q.map ((mz L).map _)), ← Q.map_comp_assoc _ (extendAfter L x),
    ← Q.map_comp_assoc, Category.assoc a, h, ← Category.assoc, hc, Category.assoc]

private theorem compareMap_aug {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P) :
    let L := low P.obj.carrier
    let K := lim.mapCochainComplexPlus.obj (inDegreeZero (deltaPre P X))
    Q.map (roosAug P X) ≫ compareMap P X =
      (fac L).inv.app K.obj ≫ (df L).map ((Plus.QCompιIso _).inv.app K) ≫
        (testLowerSections P.obj.carrier).map
          (lim.rightDerivedFunctorPlusUnit.app (inDegreeZero (deltaPre P X))) ≫
        (testSheafification P).app (op X) := by
  intro L K
  rw [← realMap_aug lim (augPos (cobarι (deltaPre P X)))]
  exact act_augment L (roosAug P X) (M := complexFunctor.obj (deltaPre P X)) (𝟙 _)
    (posAfter lim (limCobarIso (deltaPre P X)).inv)
    (lim.mapCochainComplexPlus.map (augPos (cobarι (deltaPre P X))))
    (realMap lim (augPos (cobarι (deltaPre P X)))) ((testSheafification P).app (op X))
    (augSquare P X)

end Augment

/-! ### Change of prism

First compare the tests and sheafification with lifted coefficients.
Then paste the square of the two restrictions of scalars. -/

section TestBaseChange
variable {l : ℕ} [Fact l.Prime] {P P' : BP.{u} l} (a : P ⟶ P')
  [(Under.map a).op.IsCocontinuous (testTopology P') (testTopology P)]
  (R : Type (u+1)) [CommRing R] (H : Under P ⥤ Type u)
  (B : Under P ⥤ ModuleCat.{u+1} R)

private theorem testCone_base :
    let F := reindex (Under.map a) H
    let J := onElements H (testTopology P)
    let K := onElements (Under.map a ⋙ H) (testTopology P')
    (testConeRestriction R F.op ≫ Functor.whiskerLeft
      ((Functor.whiskeringLeft _ _ (ModuleCat.{u+1} R)).obj F.op) (testSheafCone K R)) ≫
      Functor.whiskerRight (F.pushforwardContinuousSheafificationCompatibility
        (ModuleCat.{u+1} R) K J).hom (globalSections R K) =
    testSheafCone J R ≫ Functor.whiskerLeft (presheafToSheaf J _) (preTests a R H) := by
  intro F J K
  apply NatTrans.ext; funext M
  let b := F.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u+1} R) K J
  change (limit.pre M F.op ≫ lim.map (toSheafify K (F.op ⋙ M))) ≫ lim.map (b.hom.app M).hom =
    lim.map (toSheafify J M) ≫ limit.pre (sheafify J M) F.op
  erw [Category.assoc, ← lim.map_comp, F.toSheafify_pullbackSheafificationCompatibility]
  exact (testConeRestriction R F.op).naturality (toSheafify J M) |>.symm

private theorem testSheaf_base :
    let F := reindex (Under.map a) H
    let J := onElements H (testTopology P)
    let K := onElements (Under.map a ⋙ H) (testTopology P')
    let M := (forgetPoint H).leftOp ⋙ B
    testSheafComparison J R M ≫ pullTests a R H B =
      testDiagramRestriction M F.op ≫ testSheafComparison K R (F.op ⋙ M) := by
  intro F J K M
  let b := F.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u+1} R) K J
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} R)).obj F.op
  let V := restrictTests a R H
  let SF := presheafToSheaf K (ModuleCat.{u+1} R)
  let SG := presheafToSheaf J (ModuleCat.{u+1} R)
  have h := transferZero_change lim (globalSections R K) (L ⋙ SF) (SG ⋙ V)
    _ b.hom _ (testCone_base a R H) (M := M) (b.inv.app M)
  erw [b.hom_inv_id_app] at h
  have h₁ := transferZero_comp lim lim L (testConeRestriction R F.op)
    (globalSections R K) SF (testSheafCone K R) (M := M) (𝟙 _) (𝟙 _)
  have h₂ := transferZero_comp lim (globalSections R J) SG (testSheafCone J R)
    (globalSections R K) V (preTests a R H) (M := M) (𝟙 _) (b.inv.app M)
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h₁ h₂
  exact h₂.symm.trans (h.symm.trans h₁)

private theorem change_pre (X : PadicFormalTarget P) :
    let M := deltaPre P X
    let K := flatTopology P' (bc a X)
    let U := ULift.{u+1} P.obj.carrier
    testSheafComparison (flatTopology P X) U M ≫
      pullTests a U (points P X) (testModules P) ≫
      pullSections (testTopology P') U (projectPoint a X) (Under.map a ⋙ testModules P) =
    testDiagramRestriction M (changeTestsSite a X) ≫
      testSheafComparison K U (changeTestsSite a X ⋙ M) := by
  intro M K U
  let F := (reindex (Under.map a) (points P X)).op
  let G := (onPoints (projectPoint a X)).op
  have h := testSheafComparison_natural (testTopology P') U
    (projectPoint a X) (Under.map a ⋙ testModules P)
  erw [← Category.assoc, testSheaf_base, Category.assoc, ← h,
    ← Category.assoc, ← testDiagramRestriction_comp M G F]
  rfl

end TestBaseChange

section UpperChange
variable {l : ℕ} [Fact l.Prime] {P P' : BP.{u} l} (a : P ⟶ P')
  [(Under.map a).op.IsCocontinuous (testTopology P') (testTopology P)]
  (X : PadicFormalTarget P)

private def upperMap (P : BP.{u} l) (X : PadicFormalTarget P) :
    Q.obj ((complexFunctor.obj (deltaPre P X)).extend emb) ⟶ RGammaDeltaUp P X :=
  Plus.ι.map (roosLim (deltaPre P X) ≫ testSheafComparison (flatTopology P X) _ (deltaPre P X))

private def upperChange : complexFunctor.obj (deltaPre P X) ⟶
    (mc (ModuleCat.restrictScalars.{u+1} a.hom.toRingHom.ulift.{u+1,u+1})).obj
      (complexFunctor.obj (deltaPre P' (bc a X))) :=
  let σ := a.hom.toRingHom.ulift.{u+1,u+1}
  let e : changeTestsSite a X ⋙ deltaPre P X ⟶
      deltaPre P' (bc a X) ⋙ ModuleCat.restrictScalars.{u+1} σ :=
    Functor.whiskerLeft (toUnder P' (bc a X)) (testModules_res a)
  roosPullComplex (changeTestsSite a X) e ≫ roosSc σ (deltaPre P' (bc a X))

private theorem upperChange_comm :
    let U := ModuleCat.restrictScalars.{u+1} a.hom.toRingHom.ulift.{u+1,u+1}
    upperMap P X ≫ restrictDeltaUp a X =
      act U (upperChange a X) ≫ (df U).map (upperMap P' (bc a X)) := by
  let U := ModuleCat.restrictScalars.{u+1} a.hom.toRingHom.ulift.{u+1,u+1}
  let σ := a.hom.toRingHom.ulift.{u+1,u+1}
  let F := changeTestsSite a X
  let K := flatTopology P' (bc a X)
  let N := deltaPre P' (bc a X)
  let M := deltaPre P X
  let W := (Functor.whiskeringRight (Site P' (bc a X))ᵒᵖ _ _).obj U
  have : PreservesFiniteLimits W :=
    ⟨fun _ _ _ => (whiskerAdj (D₀ := (Site P' (bc a X))ᵒᵖ)
      (ModuleCat.extendRestrictScalarsAdj.{u+1} σ)).rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have : PreservesFiniteColimits W :=
    ⟨fun _ _ _ => (whiskerAdj (D₀ := (Site P' (bc a X))ᵒᵖ)
      (ModuleCat.restrictCoextendScalarsAdj.{u+1} σ)).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩
  let e : F ⋙ M ⟶ N ⋙ U := Functor.whiskerLeft (toUnder P' (bc a X)) (testModules_res a)
  have h := general_change K σ N M F e _ (scalarCoeff_unit (testTopology P') _ _ σ
    (testModules P') (testModules_res a) (points P' (bc a X)))
  dsimp only
  unfold upperMap restrictDeltaUp
  erw [← Plus.ι.map_comp, Category.assoc (roosLim M), ← Category.assoc (testSheafComparison _ _ _),
    ← Category.assoc (testSheafComparison _ _ _ ≫ _), Category.assoc (testSheafComparison _ _ _)
      (pullTests _ _ _ _), change_pre, Category.assoc (testDiagramRestriction _ _)]
  erw [scalarSections, h, Plus.ι.map_comp, Plus.ι.map_comp, act, Category.assoc (Q.map (extendAfter _ _))]
  rfl

end UpperChange

section LowerChange
variable {l : ℕ} [Fact l.Prime] {P P' : BP.{u} l} (a : P ⟶ P')
  [(Under.map a).op.IsCocontinuous (testTopology P') (testTopology P)] (X : PadicFormalTarget P)

private theorem compareMap_eq (P : BP.{u} l) (X : PadicFormalTarget P) :
    compareMap P X =
      act (low P.obj.carrier) (L := complexFunctor.obj (deltaPre P X)) (𝟙 _) ≫
      (df (low P.obj.carrier)).map (upperMap P X) := by
  unfold upperMap
  erw [Plus.ι.map_comp, (df (low P.obj.carrier)).map_comp (Plus.ι.map _)]
  rfl

private theorem compareMap_change :
    let R := ModuleCat.restrictScalars.{u+1} a.hom.toRingHom
    act R (changeTestsAt a X) ≫ (df R).map (compareMap P' (bc a X)) =
      compareMap P X ≫ restrictDelta a X := by
  intro R
  let F := ModuleCat.restrictScalars.{u+1} a.hom.toRingHom.ulift.{u+1,u+1}
  let L := low P.obj.carrier
  let L' := low P'.obj.carrier
  let M := complexFunctor.obj (deltaPre P X)
  let N := complexFunctor.obj (deltaPre P' (bc a X))
  have h : act L (L := M) (𝟙 _) ≫ (df L).map (act F (upperChange a X)) ≫
        (F.mapDerivedCategoryCompIso L).hom.app (Q.obj (N.extend emb)) =
      act R (changeTestsAt a X) ≫ (df R).map (act L' (L := N) (𝟙 _)) ≫
        (L'.mapDerivedCategoryCompIso R).hom.app (Q.obj (N.extend emb)) := by
    erw [act_comp, act_comp L' R (changeTestsAt a X) (L := sectionObjC P' (bc a X)) (M := N) (𝟙 _), Category.id_comp]
    rfl
  have hx := (F.mapDerivedCategoryCompIso L).hom.naturality (upperMap P' (bc a X))
  have hy := (L'.mapDerivedCategoryCompIso R).inv.naturality (upperMap P' (bc a X))
  dsimp only [Functor.comp_map] at hx hy
  rw [compareMap_eq, compareMap_eq]
  unfold restrictDelta resLiftIso
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc (act L _),
    ← Functor.map_comp_assoc, upperChange_comm a X, (df L).map_comp,
    Category.assoc ((df L).map _), ← Category.assoc ((df L).map ((df F).map _)), hx,
    Category.assoc ((F.mapDerivedCategoryCompIso L).hom.app _), hy]
  erw [← Category.assoc _ ((F.mapDerivedCategoryCompIso L).hom.app _),
    ← Category.assoc (act L _), h,
    Category.assoc (act R _), Category.assoc ((df R).map _), Iso.hom_inv_id_app_assoc,
    (df R).map_comp (act L' _)]
  rfl
end LowerChange

private theorem pasting {C : Type*} [Category* C] {a b c d e f g h : C}
    {l : a ⟶ b} {m : b ⟶ c} {n : c ⟶ d} {p : d ⟶ e} {q : e ⟶ f} {x : a ⟶ g} {y : g ⟶ f}
    (w : l ≫ m ≫ n ≫ p ≫ q = x ≫ y) (z : f ⟶ h) :
    l ≫ m ≫ n ≫ p ≫ q ≫ z = x ≫ y ≫ z := by
  simp only [← Category.assoc] at w ⊢
  rw [w]

section Evaluations
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)
  {D₀ : Type (u + 1)} [SmallCategory D₀]

private theorem eval_inv (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    (evalSectionObjIso P V i).inv =
      act ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i) (evalSectionComplexIso P V i).inv ≫
        (evalDerived i).map ((Plus.QCompιIso _).inv.app (sectionComplexPlus P V)) := by
  unfold evalSectionObjIso act extendAfter
  erw [Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_inv, Iso.trans_inv,
    Category.assoc]

private theorem eval_nat (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) {i j : D₀} (g : i ⟶ j) :
    (evalSectionObjIso P V i).inv ≫
        (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).app (Plus.ι.obj (sectionDiagram P V)) =
      Q.map (extendMap (sectionMapC P (V.map g).unop) emb) ≫ (evalSectionObjIso P V j).inv := by
  have h : (evalSectionComplexIso P V i).inv ≫
      (((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g).mapHomologicalComplex (.up ℕ)).app (sectionComplex P V) =
      sectionMapC P (V.map g).unop ≫ (evalSectionComplexIso P V j).inv := by
    ext n : 1
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  erw [eval_inv, eval_inv, Category.assoc, (NatTrans.mapDerivedCategory
    ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).naturality, ← Category.assoc, act_nat, h, ← act_pre, Category.assoc]
  rfl

private theorem eval_change {P Q' : BP.{u} l} (a : P ⟶ Q')
    (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    let X := Plus.ι.obj (sectionDiagram Q' (V ⋙ (bcFunctor a).op))
    (evalSectionObjIso P V i).inv ≫
      (evalDerived i).map (prismChangeTests a V) ≫
      (Functor.mapDerivedCategoryCompIso
        (resDiagFunctor (D₀ := D₀) a.hom.toRingHom)
        ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).hom.app X ≫
      (NatTrans.mapDerivedCategory (evalResIso (D₀ := D₀) a.hom.toRingHom i).hom).app X ≫
      (Functor.mapDerivedCategoryCompIso
        ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).inv.app X =
      act (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom) (changeTestsAt a (V.obj i).unop) ≫
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategory.map
          (evalSectionObjIso Q' (V ⋙ (bcFunctor a).op) i).inv := by
  dsimp only
  erw [eval_inv, eval_inv, Category.assoc, ← Functor.map_comp_assoc]
  unfold prismChangeTests
  dsimp only
  erw [Iso.inv_hom_id_app_assoc, ← Category.assoc (Q.map _)]
  refine act_square (resDiagFunctor (D₀ := D₀) a.hom.toRingHom)
    ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
    ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
    (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom) (evalResIso a.hom.toRingHom i).hom
    (evalSectionComplexIso P V i).inv (changeTestsComplex a V) (changeTestsAt a (V.obj i).unop)
    (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv ?_
    ((Plus.QCompιIso _).inv.app (sectionComplexPlus Q' (V ⋙ (bcFunctor a).op)))
  ext n : 1
  exact ((Category.comp_id _).trans (Category.id_comp _)).trans (Category.comp_id _).symm

end Evaluations

/-! ### The coherent étale comparison

The isomorphisms on cochain complexes respect all arrows of the chart category.
The derived comparison is a morphism of diagrams. Evaluation detects that it
is an isomorphism, and the derived unit calculation identifies its components. -/

section Diagram
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)

private def assemble {D C : Type*} [Category* D] [Category* C] [Preadditive C]
    {K L : CochainComplex (D ⥤ C) ℕ}
    (v : ∀ i : D, (mc ((evaluation D C).obj i)).obj K ≅ (mc ((evaluation D C).obj i)).obj L)
    (hv : ∀ n {i j : D} (f : i ⟶ j), (K.X n).map f ≫ (v j).hom.f n =
      (v i).hom.f n ≫ (L.X n).map f) : K ≅ L :=
  Hom.isoOfComponents (fun n => NatIso.ofComponents
    (fun i => (HomologicalComplex.eval _ _ n).mapIso (v i)) (fun f => hv n f))
    (fun n m _ => NatTrans.ext (funext fun i => (v i).hom.comm n m))

private theorem point_nat {C : Type (u+1)} [Category.{u} C] {F G H : C ⥤ Type u}
    {B : Type (u+1)} [CommRing B] (T : C ⥤ ModuleCat.{u+1} B)
    (a : F ⟶ H) (b : G ⟶ H) (f : F ⟶ G)
    (hf : (onPoints f).op ⋙ (onPoints b).op = (onPoints a).op) (n : ℕ) :
    let M := (forgetPoint H).leftOp ⋙ T
    familyMap (cbObj M n) _ hf ≫ (sliceIso M (onPoints a).op (strings_points a)).hom.f n =
    (sliceIso M (onPoints b).op (strings_points b)).hom.f n ≫
      (roosPullComplex (onPoints f).op (G := (forgetPoint G).leftOp ⋙ T)
        (G' := (forgetPoint F).leftOp ⋙ T) (𝟙 _)).f n := by
  intro M
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  exact eq_of_heq (slice_family M (strings_points a) (strings_points b)
    _ hf n x σ)

private theorem μ_nat (i j : FormalEt X) (f : j ⟶ i) (n : ℕ) :
    familyMap (cbObj (deltaPre P X) n) _ (triangle X f) ≫ (μ P X j).hom.f n =
    (μ P X i).hom.f n ≫
      (roosPullComplex (siteMap f.left).op (G := deltaPre P i.obj)
        (G' := deltaPre P j.obj) (𝟙 _)).f n :=
  point_nat (testModules P) (pointMap j.hom) (pointMap i.hom) (pointMap f.left) (triangle X f) n

private theorem map_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b c d : C} {f : a ⟶ b} {g : b ⟶ d} {p : a ⟶ c} {q : c ⟶ d}
    (h : f ≫ g = p ≫ q) : F.map f ≫ F.map g = F.map p ≫ F.map q :=
  (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))

private def diagramIso :
    (mc (lowerDiagFunctor P.obj.carrier)).obj
      ((mc (preSections X _)).obj (cobar (deltaPre P X))) ≅ sectionComplex P (forgetEt X).op :=
  assemble (fun i => (mc (low P.obj.carrier)).mapIso (μ P X i.unop))
    (fun n i j f => map_square (low P.obj.carrier) (μ_nat P X i.unop j.unop f.unop n))
end Diagram

section Coherence
variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P)

private theorem upper_eval (V : FormalEt X) :
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))).obj (op V)
    (act E (μ P X V).inv ≫ (df E).map (Plus.ι.map (sliceMap P X))) ≫
        (deltaEtPreEval P X V).hom = upperMap P V.obj := by
  intro E
  have h := congrArg (fun g => Plus.ι.map g) (slice_eval P X V)
  rw [Plus.ι.map_comp, Plus.ι.map_comp, Plus.ι.map_comp] at h
  erw [Category.assoc, act, Category.assoc]
  exact h

private def coherentMap :
    Plus.ι.obj (sectionDiagram P (forgetEt X).op) ⟶
      (df (lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier)).obj (deltaEtPre P X) :=
  let D := lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier
  (Plus.QCompιIso _).hom.app (sectionComplexPlus P (forgetEt X).op) ≫
    act D (diagramIso P X).inv ≫ (df D).map (Plus.ι.map (sliceMap P X))

private theorem coherent_square (V : FormalEt X) :
    let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))).obj (op V)
    let L := low P.obj.carrier
    (evalSectionObjIso P (forgetEt X).op (op V)).inv ≫
      (evalDerived (op V)).map (coherentMap P X) ≫ (evalLowerIso P X V).hom =
    act L (L := complexFunctor.obj (deltaPre P V.obj)) (𝟙 _) ≫
      (df L).map (act E (μ P X V).inv ≫ (df E).map (Plus.ι.map (sliceMap P X))) := by
  intro E L
  erw [eval_inv, Category.assoc, ← Functor.map_comp_assoc, coherentMap, Iso.inv_hom_id_app_assoc]
  refine act_square (lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier)
    ((evaluation _ (ModuleCat.{u+1} P.obj.carrier)).obj (op V)) E L
    (evalLowerNatIso P.obj.carrier (op V)).hom
    (evalSectionComplexIso P (forgetEt X).op (op V)).inv (diagramIso P X).inv
    (𝟙 _) (μ P X V).inv ?_ (Plus.ι.map (sliceMap P X))
  ext n : 1
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _).symm)

private theorem coherent_eval (V : FormalEt X) :
    (evalDerived (op V)).map (coherentMap P X) ≫
      (evalLowerIso P X V).hom ≫ (chartValueIso P X V).hom =
      (evalSectionObjIso P (forgetEt X).op (op V)).hom ≫ compareMap P V.obj := by
  apply (cancel_epi (evalSectionObjIso P (forgetEt X).op (op V)).inv).mp
  erw [Iso.inv_hom_id_assoc, ← Category.assoc _ (evalLowerIso P X V).hom,
    ← Category.assoc, coherent_square, Category.assoc, chartValueIso,
    Functor.mapIso_hom, ← Functor.map_comp, upper_eval, compareMap_eq]
  rfl

private instance coherent_iso : IsIso (coherentMap P X) := by
  apply detect
  intro i
  let V := i.unop
  have h : IsIso ((evalDerived (op V)).map (coherentMap P X) ≫
      (evalLowerIso P X V).hom ≫ (chartValueIso P X V).hom) := by
    rw [coherent_eval]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) (compareMapIso P V.obj)
  have : IsIso ((evalLowerIso P X V).hom ≫ (chartValueIso P X V).hom) :=
    IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)
  exact IsIso.of_isIso_comp_right ((evalDerived (op V)).map (coherentMap P X)) ((evalLowerIso P X V).hom ≫ (chartValueIso P X V).hom)

end Coherence

end Comparisons

section CoherentDiagram

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)
  {D₀ : Type (u + 1)} [SmallCategory D₀]

attribute [local instance 2000] Masullo.Foundations.ChartSite.instLimAdditive in
/-- Paper: BS Remark 4.3, Construction 4.4 & 4.9, pp. 37, 39, & Theorem 1.8(5), p. 4;
Complete Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762) and Theorem II.3.8.2.1, p. 208
(TeX 17242–17261). Target-level canonical isomorphism from the Roos cochain complex
`sectionObjC P X` to `RGammaDelta P X`, jointly pinned by:
1. naturality in target morphisms `u : X ⟶ Y` (`sectionMapC` ↔ `deltaPullback`),
2. compatibility with prism base change `a : P ⟶ Q'` (`changeTestsAt` ↔ `restrictDelta`),
3. coherent diagram lift `θ` on `(FormalEt X)ᵒᵖ` against `deltaEtPre P X` and `chartValueIso`,
4. compatibility with the degree-0 limit augmentation `roosAug` ↔ `lim.rightDerivedFunctorPlusUnit ≫ testSheafification` (pinning the unit sign). -/
theorem roosToDelta_exists :
    ∃ e : ∀ (P : BP.{u} l) (X : PadicFormalTarget P),
        DerivedCategory.Q.obj ((sectionObjC P X).extend ComplexShape.embeddingUpNat) ≅
          RGammaDelta P X,
      (∀ (P : BP.{u} l) {X Y : PadicFormalTarget P} (u : X ⟶ Y),
        DerivedCategory.Q.map (HomologicalComplex.extendMap (sectionMapC P u)
          ComplexShape.embeddingUpNat) ≫ (e P X).hom =
          (e P Y).hom ≫ deltaPullback P u) ∧
      (∀ {P Q' : BP.{u} l} (a : P ⟶ Q') (X : PadicFormalTarget P),
        letI := instCocontinuous_of_bs_3_12 a
        DerivedCategory.Q.map (HomologicalComplex.extendMap (changeTestsAt a X)
          ComplexShape.embeddingUpNat) ≫
          DerivedCategory.Q.map (HomologicalComplex.mapExtendIso
            (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)
            (sectionObjC Q' (bc a X)) ComplexShape.embeddingUpNat).inv ≫
          ((ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategoryFactors).inv.app
            ((sectionObjC Q' (bc a X)).extend ComplexShape.embeddingUpNat) ≫
          (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategory.map
            (e Q' (bc a X)).hom =
          (e P X).hom ≫ restrictDelta a X) ∧
      (∀ (P : BP.{u} l) (X : PadicFormalTarget P),
        ∃ θ : Plus.ι.obj (sectionDiagram P (forgetEt X).op) ≅
            (lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier).mapDerivedCategory.obj
              (deltaEtPre P X),
          ∀ U : FormalEt X,
            (evalDerived (D₀ := (FormalEt X)ᵒᵖ) (op U)).map θ.hom ≫
              (evalLowerIso P X U).hom ≫ (chartValueIso P X U).hom =
              (evalSectionObjIso P (forgetEt X).op (op U)).hom ≫ (e P U.obj).hom) ∧
      (∀ (P : BP.{u} l) (X : PadicFormalTarget P),
        let L := ModuleCat.restrictScalars.{u + 1}
          (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom
        let K := lim.mapCochainComplexPlus.obj (inDegreeZero (deltaPre P X))
        DerivedCategory.Q.map (roosAug P X) ≫ (e P X).hom =
          (L.mapDerivedCategoryFactors).inv.app K.obj ≫
          L.mapDerivedCategory.map ((Plus.QCompιIso _).inv.app K) ≫
          (testLowerSections P.obj.carrier).map
            (lim.rightDerivedFunctorPlusUnit.app (inDegreeZero (deltaPre P X))) ≫
          (testSheafification P).app (op X)) := by
  refine ⟨fun P X => asIso (compareMap P X), fun P _ _ v => compareMap_nat P v, ?_,
    fun P X => ⟨asIso (coherentMap P X), coherent_eval P X⟩, compareMap_aug⟩
  intro P Q' a X
  let := instCocontinuous_of_bs_3_12 a
  have h := compareMap_change a X
  dsimp only at h
  erw [act, extendAfter, Q.map_comp, Category.assoc, Category.assoc] at h
  exact h

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). The target-level Roos-to-derived-sections isomorphism given by the canonical
comparison of the Roos resolution with the derived limit, independent of any diagram shape `D₀`. -/
def roosToDelta (P : BP.{u} l) (X : PadicFormalTarget P) :
    DerivedCategory.Q.obj ((sectionObjC P X).extend ComplexShape.embeddingUpNat) ≅
      RGammaDelta P X :=
  asIso (compareMap P X)

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). Naturality of `roosToDelta` in target morphisms `u : X ⟶ Y`. -/
theorem roosToDelta_natural {X Y : PadicFormalTarget P} (u : X ⟶ Y) :
    DerivedCategory.Q.map (HomologicalComplex.extendMap (sectionMapC P u)
      ComplexShape.embeddingUpNat) ≫ (roosToDelta P X).hom =
      (roosToDelta P Y).hom ≫ deltaPullback P u :=
  compareMap_nat P u

/-- Paper: BS Theorem 1.8(5), p. 4 & Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208
(TeX 17242–17261). Compatibility of `roosToDelta` with change of prisms `a : P ⟶ Q'`. -/
theorem roosToDelta_changeTests {P Q' : BP.{u} l} (a : P ⟶ Q') (X : PadicFormalTarget P) :
    letI := instCocontinuous_of_bs_3_12 a
    DerivedCategory.Q.map (HomologicalComplex.extendMap (changeTestsAt a X)
      ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map (HomologicalComplex.mapExtendIso
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)
        (sectionObjC Q' (bc a X)) ComplexShape.embeddingUpNat).inv ≫
      ((ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategoryFactors).inv.app
        ((sectionObjC Q' (bc a X)).extend ComplexShape.embeddingUpNat) ≫
      (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategory.map
        (roosToDelta Q' (bc a X)).hom =
      (roosToDelta P X).hom ≫ restrictDelta a X := by
  let := instCocontinuous_of_bs_3_12 a
  have h := compareMap_change a X
  dsimp only at h
  erw [act, extendAfter, Q.map_comp, Category.assoc, Category.assoc] at h
  exact h

attribute [local instance 2000] Masullo.Foundations.ChartSite.instLimAdditive in
/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). Compatibility of `roosToDelta` with the degree-0 limit augmentation `roosAug`
and `testSheafification` (pinning the unit sign). -/
theorem roosToDelta_aug (X : PadicFormalTarget P) :
    let L := ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv.{u, u + 1} (R := P.obj.carrier)).symm.toRingHom
    let K := lim.mapCochainComplexPlus.obj (inDegreeZero (deltaPre P X))
    DerivedCategory.Q.map (roosAug P X) ≫ (roosToDelta P X).hom =
      (L.mapDerivedCategoryFactors).inv.app K.obj ≫
      L.mapDerivedCategory.map ((Plus.QCompιIso _).inv.app K) ≫
      (testLowerSections P.obj.carrier).map
        (lim.rightDerivedFunctorPlusUnit.app (inDegreeZero (deltaPre P X))) ≫
      (testSheafification P).app (op X) :=
  compareMap_aug P X

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762) and Theorem II.3.8.2.1, p. 208 (TeX 17242–17261).
Canonical pointwise evaluation isomorphism `(evalDerived i).obj (Plus.ι.obj (sectionDiagram P V)) ≅
RGammaDelta P (V.obj i).unop`, factored uniformly through `roosToDelta` (independent of `D₀`). -/
def sectionDiagramAt (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    (evalDerived i).obj (Plus.ι.obj (sectionDiagram P V)) ≅ RGammaDelta P (V.obj i).unop :=
  evalSectionObjIso P V i ≪≫ roosToDelta P (V.obj i).unop

/-- Definitional formula for `sectionDiagramAt` (purely additive; allows downstream modules to
identify `sectionDiagramAt` with `evalSectionObjIso ≪≫ roosToDelta` without unfolding). -/
theorem sectionDiagramAt_def (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    sectionDiagramAt P V i = evalSectionObjIso P V i ≪≫ roosToDelta P (V.obj i).unop := by rfl

/-- Paper: BS Remark 4.3 & Construction 4.4, p. 37; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). `sectionDiagramAt` intertwines diagram transition morphisms `g : i ⟶ j`
with `deltaPullback P (V.map g).unop`. -/
theorem sectionDiagramAt_natural (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) {i j : D₀} (g : i ⟶ j) :
    (NatTrans.mapDerivedCategory
        ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).app
          (Plus.ι.obj (sectionDiagram P V)) ≫ (sectionDiagramAt P V j).hom =
      (sectionDiagramAt P V i).hom ≫ deltaPullback P (V.map g).unop := by
  apply (cancel_epi (evalSectionObjIso P V i).inv).mp
  have h (k : D₀) : (evalSectionObjIso P V k).inv ≫ (sectionDiagramAt P V k).hom =
      (roosToDelta P (V.obj k).unop).hom :=
    Iso.inv_hom_id_assoc _ _
  erw [← Category.assoc _ ((NatTrans.mapDerivedCategory _).app _), eval_nat P V g,
    Category.assoc, h j, ← Category.assoc (evalSectionObjIso P V i).inv, h i, roosToDelta_natural]

/-- Paper: BS Theorem 1.8(5), p. 4 & Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208
(TeX 17242–17261). `sectionDiagramAt` intertwines the coherent prism base-change morphism
`prismChangeTests a V` with `restrictDelta a (V.obj i).unop`. -/
theorem sectionDiagramAt_changeTests {P Q' : BP.{u} l} (a : P ⟶ Q')
    (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    letI := instCocontinuous_of_bs_3_12 a
    let X := Plus.ι.obj (sectionDiagram Q' (V ⋙ (bcFunctor a).op))
    (evalDerived i).map (prismChangeTests a V) ≫
      (Functor.mapDerivedCategoryCompIso
        (resDiagFunctor (D₀ := D₀) a.hom.toRingHom)
        ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).hom.app X ≫
      (NatTrans.mapDerivedCategory (evalResIso (D₀ := D₀) a.hom.toRingHom i).hom).app X ≫
      (Functor.mapDerivedCategoryCompIso
        ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).inv.app X ≫
      (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategory.map
        (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom =
      (sectionDiagramAt P V i).hom ≫ restrictDelta a (V.obj i).unop := by
  let := instCocontinuous_of_bs_3_12 a
  dsimp only
  apply (cancel_epi (evalSectionObjIso P V i).inv).mp
  have h := pasting (eval_change a V i) (
    (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).mapDerivedCategory.map
      (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom)
  have e : (evalSectionObjIso Q' (V ⋙ (bcFunctor a).op) i).inv ≫
      (sectionDiagramAt Q' (V ⋙ (bcFunctor a).op) i).hom =
      (roosToDelta Q' (bc a (V.obj i).unop)).hom := Iso.inv_hom_id_assoc _ _
  have d : (evalSectionObjIso P V i).inv ≫ (sectionDiagramAt P V i).hom =
      (roosToDelta P (V.obj i).unop).hom := Iso.inv_hom_id_assoc _ _
  erw [h, ← Functor.map_comp, e, ← Category.assoc (evalSectionObjIso P V i).inv, d,
    act, extendAfter, Q.map_comp, Category.assoc, Category.assoc, roosToDelta_changeTests]
  rfl

/-- Paper: BS Construction 4.4 & 4.9, pp. 37, 39; Complete Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). On the formal étale site `(FormalEt X)ᵒᵖ`, `sectionDiagram P (forgetEt X).op`
agrees with `deltaEtPre P X` (after lowering scalars from `ULift A` to `A`), compatibly with
evaluation (`sectionDiagramAt` and `chartValueIso`) at every formal étale chart `U : FormalEt X`. -/
theorem sectionDiagram_deltaEtPre (X : PadicFormalTarget P) :
    ∃ θ : Plus.ι.obj (sectionDiagram P (forgetEt X).op) ≅
        (lowerDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) P.obj.carrier).mapDerivedCategory.obj
          (deltaEtPre P X),
      ∀ U : FormalEt X,
        (evalDerived (D₀ := (FormalEt X)ᵒᵖ) (op U)).map θ.hom ≫
          (evalLowerIso P X U).hom ≫ (chartValueIso P X U).hom =
          (sectionDiagramAt P (forgetEt X).op (op U)).hom :=
  ⟨asIso (coherentMap P X), coherent_eval P X⟩

end CoherentDiagram

/-- The defining composite of the comparison on the Roos complex. -/
theorem roosToDelta_hom {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (X : PadicFormalTarget P) :
    let L := ModuleCat.restrictScalars.{u+1} (ULift.ringEquiv (R := P.obj.carrier)).symm.toRingHom
    (roosToDelta P X).hom =
      act L (L := Masullo.Roos.complexFunctor.obj (deltaPre P X)) (𝟙 _) ≫
        (testLowerSections P.obj.carrier).map (roosLim (deltaPre P X)) ≫
          (testSheafification P).app (op X) := by rfl

end Masullo.Foundations.PrismaticSite

end
end
