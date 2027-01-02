module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Class
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtalePostcomposition

/-!
# Pullback along an étale morphism is restriction of sites

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. For an étale morphism `f` from `Y` to
`X`, an étale scheme over `Y` is an étale scheme over `X`. The resulting functor of small étale
sites is continuous and cocontinuous, and restriction of cohomology with constant coefficients
along it is the pullback along `f` in all degrees. This is applied to the étale coverings of the
circle by itself.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Etale)
open Stacks.EtaleCohomology IntegralEtale ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An étale scheme over `Y`, viewed as an étale scheme
over `X` through the étale morphism `f`. -/
@[expose] def compEtale : Y.Etale ⥤ X.Etale := smallEtalePostcomp f

@[simp] theorem compEtale_obj_left (U : Y.Etale) : ((compEtale f).obj U).left = U.left := rfl

@[simp] theorem compEtale_obj_hom (U : Y.Etale) : ((compEtale f).obj U).hom = U.hom ≫ f := rfl

@[simp] theorem compEtale_map_left {U V : Y.Etale} (g : U ⟶ V) :
    ((compEtale f).map g).left = g.left := rfl

instance compEtale_continuous :
    (compEtale f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  smallEtalePostcomp_isContinuous f

/-- A covering of an étale scheme over `Y` may be tested over `X`. -/
instance compEtale_cocontinuous :
    (compEtale f).IsCocontinuous Y.smallEtaleTopology X.smallEtaleTopology where
  cover_lift := by
    intro U S hS
    rw [mem_smallEtaleTopology_iff] at hS ⊢
    intro x
    obtain ⟨V, g, hg, y, hy⟩ := hS x
    let a : V.left ⟶ U.left := g.left
    have hw : a ≫ U.hom ≫ f = V.hom := MorphismProperty.Over.w g
    have : Etale ((a ≫ U.hom) ≫ f) := by
      rw [Category.assoc, hw]
      exact V.prop
    have : Etale (a ≫ U.hom) := Etale.of_comp _ f
    let W : Y.Etale := Scheme.Etale.mk (a ≫ U.hom)
    let k : W ⟶ U := MorphismProperty.Over.homMk a rfl trivial
    have he : 𝟙 V.left ≫ V.hom = (a ≫ U.hom) ≫ f := by
      rw [Category.id_comp, Category.assoc, hw]
    let e : (compEtale f).obj W ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) he trivial
    refine ⟨W, k, ?_, y, hy⟩
    have : e ≫ g = (compEtale f).map k := MorphismProperty.Over.Hom.ext (Category.id_comp _)
    exact (congrArg (fun r ↦ S r) this).mp (S.downward_closed hg e)

/-- The map from an étale scheme over `X`, restricted to `Y`, to its base change along the
identity. -/
private def toIdentity :
    smallEtaleBaseChange f ⋙ compEtale f ⟶ smallEtaleBaseChange (𝟙 X) :=
  (smallEtalePostcompAdj f).counit ≫
    conjugateEquiv Adjunction.id (smallEtalePostcompAdj (𝟙 X))
      { app _ := MorphismProperty.Over.homMk (𝟙 _)
          ((Category.id_comp _).trans (Category.comp_id _).symm) trivial
        naturality _ _ _ := MorphismProperty.Over.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm) }

/-- The corresponding map on sections of sheaves. -/
private def pullbackSections : SectionMap X.smallEtaleTopology Y.smallEtaleTopology
    X.smallEtaleTopology (smallEtaleBaseChange f) (compEtale f) (smallEtaleBaseChange (𝟙 X)) where
  app M := ⟨{ app U := M.obj.map ((toIdentity f).app (unop U)).op
              naturality U V g := by
                refine (M.obj.map_comp _ _).symm.trans (Eq.trans ?_ (M.obj.map_comp _ _))
                exact congrArg (fun k ↦ M.obj.map k.op) ((toIdentity f).naturality g.unop).symm }⟩
  naturality M N g := by
    apply ObjectProperty.hom_ext
    ext1
    ext1 U
    exact (g.hom.naturality ((toIdentity f).app (unop U)).op).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of étale cohomology with constant
coefficients along the functor of an étale morphism is the pullback, in all degrees. -/
theorem restrictH_compEtale (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) :
    restrictH.{2} Y.smallEtaleTopology X.smallEtaleTopology (compEtale f) n A x =
      (finiteEtaleMap f n).app A x := by
  have w := (etaleSiteTerminalIsTerminal X).isTerminalObj (smallEtaleBaseChange (𝟙 X)) _
  have h := restrictH_siteMap (etaleSiteTerminalIsTerminal X) (etaleSiteTerminalIsTerminal Y)
    (etaleSiteTerminalIsTerminal X) (pullbackSections f) w
    (fun M ↦ congrArg (fun k : (compEtale f).obj ((smallEtaleBaseChange f).obj
      (etaleSiteTerminal X)) ⟶ _ ↦ M.obj.map k.op)
        (w.hom_ext ((toIdentity f).app (etaleSiteTerminal X)) _)) n A x
  rw [← finiteEtaleMap_eq_siteMap, ← finiteEtaleMap_eq_siteMap, finiteEtaleMap_id] at h
  exact h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The two constructions of the pullback on étale
cohomology with constant coefficients agree, for every morphism of schemes. -/
theorem finiteEtaleMap_eq_constantPullback {V W : Scheme.{0}} (g : V ⟶ W) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf W.smallEtaleTopology Ab₁).obj A) n) :
    (finiteEtaleMap g n).app A x = constantPullback.{2} g A n x :=
  (finiteEtaleMap_apply g n A x).trans <|
    (EtaleComparison.finiteEtaleMap_eq_pullback g n A x).symm.trans
      (EtaleComparison.finiteEtaleMap_apply g n A x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along the functor of an étale morphism
is the pullback used for the étale cohomology of affine schemes. -/
theorem restrictH_compEtale_pullback (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) :
    restrictH.{2} Y.smallEtaleTopology X.smallEtaleTopology (compEtale f) n A x =
      constantPullback.{2} f A n x :=
  (restrictH_compEtale f n A x).trans (finiteEtaleMap_eq_constantPullback f n A x)

end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
