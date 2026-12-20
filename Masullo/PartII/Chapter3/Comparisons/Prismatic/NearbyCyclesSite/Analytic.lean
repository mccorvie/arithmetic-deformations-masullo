module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Valuation.ValuationRing

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}


section Analytic

/-- The morphism of formal models induced by an integral algebra map. -/
@[expose] def spfMap {S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (f : S ⟶ T) :
    PadicFormalTarget.ofScheme P (Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) T))) ⟶
    PadicFormalTarget.ofScheme P (Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) S))) where
  app n := pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom f.hom.toRingHom))
    (pullback.snd _ _) (by
      erw [Category.assoc, ← Spec.map_comp]
      have eq : CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) S) ≫ CommRingCat.ofHom f.hom.toRingHom =
          CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) T) := by
        ext a
        exact f.hom.commutes a
      erw [eq, pullback.condition]
      rfl)
  over n := pullback.lift_snd _ _ _
  naturality n := by
    apply pullback.hom_ext
    · simp only [PadicFormalTarget.ofScheme, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [PadicFormalTarget.ofScheme, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]

/-- Integral models over the actual residue ring, reduced at all precisions. -/
@[expose] def models (P : BP.{u} p) : (CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))ᵒᵖ ⥤ PadicFormalTarget P where
  obj S := PadicFormalTarget.ofScheme P
    (Spec.map (CommRingCat.ofHom (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) S.unop)))
  map f := spfMap (P := P) f.unop
  map_id S := by
    apply PadicFormalTarget.Hom.ext
    funext n
    apply pullback.hom_ext
    · dsimp only [spfMap]
      erw [pullback.lift_fst, Category.id_comp, Spec.map_id, Category.comp_id]
    · dsimp only [spfMap]
      erw [pullback.lift_snd, Category.id_comp]
  map_comp {S T U} f g := by
    apply PadicFormalTarget.Hom.ext
    funext n
    change (spfMap (P := P) _).app _ = (spfMap (P := P) _).app _ ≫ (spfMap (P := P) _).app _
    apply pullback.hom_ext
    · dsimp only [spfMap]
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc, ← Spec.map_comp]
      rfl
    · dsimp only [spfMap]
      erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- Integral rings of uniform affinoids with p as pseudouniformizer. -/
@[expose] def PlusRing (p : ℕ) (T : Type u) [CommRing T] : Prop :=
  IsAdicComplete (Ideal.span {(p : T)}) T ∧ IsRegular (p : T) ∧
    IsIntegrallyClosedIn T (Localization.Away (p : T))

/-- A rational localization by its mapping property on complete integral rings.
The numerators and the denominator generate an open ideal. -/
@[expose] def RationalChart {S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (f : S ⟶ T) : Prop :=
  PlusRing p T ∧ ∃ (n : ℕ) (a : Fin n → S) (g : S) (k : ℕ),
    (p : S) ^ k ∈ Ideal.span (insert g (Set.range a)) ∧
    (∀ i, f.hom g ∣ f.hom (a i)) ∧
    ∀ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)), PlusRing p B → ∀ h : S ⟶ B, (∀ i, h.hom g ∣ h.hom (a i)) →
      ∃! l : T ⟶ B, f ≫ l = h

/-- A finite étale affinoid over a rational chart, with the integral closure
as plus ring. Étaleness and finiteness are tested after inverting p. -/
@[expose] def FiniteEtaleChart {S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (f : S ⟶ T) : Prop :=
  PlusRing p T ∧ f.hom.toRingHom.IsIntegral ∧
  ∃ g : Localization.Away (p : S) →+* Localization.Away (p : T),
    g.comp (algebraMap S _) = (algebraMap T _).comp f.hom.toRingHom ∧ g.Finite ∧ g.Etale

/-- A functor of integral points with a specified basis of étale affinoids. -/
structure AffinoidPresentation (P : BP.{u} p) where
  points : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal) ⥤ Type u
  basis : ObjectProperty points.Elements

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The generic fibre in (II.3.8.4.1),
p. 210, presented on integral rings T of affinoids Spa(T[1/p],T). Its étale
basis consists of rational opens of finite étales of rational opens of the
generic fibres of formal affine opens. -/
@[expose] def eta (X : PadicFormalTarget P) : AffinoidPresentation P where
  points := (models P).rightOp ⋙ yoneda.obj X
  basis U := ∃ (S V W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (j : (models P).obj (op S) ⟶ X),
    IsAdicComplete (Ideal.span {(p : S)}) S ∧ (∀ n, IsOpenImmersion (j.app n)) ∧
    ∃ (a : S ⟶ V) (b : V ⟶ W) (c : W ⟶ U.obj),
      RationalChart (P := P) a ∧ FiniteEtaleChart (P := P) b ∧ RationalChart (P := P) c ∧
      (models P).map (a ≫ b ≫ c).op ≫ j = U.val

/-- The small étale site on the indicated basis. Arrows go opposite to
homomorphisms of plus rings, over the given point of the formal tower. -/
@[expose] def AdicEt (Y : AffinoidPresentation P) :=
  (AsSmall.{u+1} Y.basis.FullSubcategory)ᵒᵖ

instance instSmallCategoryAdicEt (Y : AffinoidPresentation P) : SmallCategory (AdicEt Y) :=
  inferInstanceAs (SmallCategory (AsSmall.{u+1} Y.basis.FullSubcategory)ᵒᵖ)

/-- Joint surjectivity on adic points, allowing all ranks. The p-adic
separation test expresses continuity. -/
@[expose] def JAdic (Y : AffinoidPresentation P) : GrothendieckTopology (AdicEt Y) :=
  Precoverage.toGrothendieck {
    coverings := fun U => {s | ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V],
      (p : V) ≠ 0 → ¬IsUnit (p : V) → IsHausdorff (Ideal.span {(p : V)}) V →
      ∀ x : (ULift.down U.unop).obj.obj →+* V, ∃ (D : AdicEt Y) (f : D ⟶ U), s f ∧
        ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (e : V →+* W) (y : (ULift.down D.unop).obj.obj →+* W), Function.Injective e ∧
          IsLocalHom e ∧ IsHausdorff (Ideal.span {(p : W)}) W ∧
          y.comp f.unop.down.hom.hom.hom.toRingHom = e.comp x} }

variable (X : PadicFormalTarget P)

/-- The category of points of a restricted representable over X. -/
@[expose] def modelOver {C : Type (u+1)} [Category.{u} C] {D : Type (u+1)} [Category.{u} D]
    (F : Cᵒᵖ ⥤ D) (Z : D) : (F.rightOp ⋙ yoneda.obj Z).Elementsᵒᵖ ⥤ Over Z where
  obj U := Over.mk (show F.obj (op U.unop.obj) ⟶ Z from U.unop.val)
  map f := Over.homMk (F.map f.unop.hom.op) f.unop.map_val
  map_id U := by
    apply Over.OverMorphism.ext
    exact F.map_id _
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact F.map_comp f.unop.hom.op g.unop.hom.op

/-- Regard an analytic chart as a formal test over X using its plus ring. -/
@[expose] def adicModel : AdicEt (eta X) ⥤ Over X :=
  AsSmall.down.op ⋙ (eta X).basis.ι.op ⋙ modelOver (models P) X

/-- Inclusion of the formal étale site in the category of all formal models. -/
@[expose] def formalModel : FormalEt X ⥤ AsSmall.{u+1} (Over X) :=
  let F : FormalEt X ⥤ Over X :=
    { obj := fun V => Over.mk V.hom
      map := fun f => Over.homMk f.left f.w
      map_id := fun _ => by apply Over.OverMorphism.ext; rfl
      map_comp := fun _ _ => by apply Over.OverMorphism.ext; rfl }
  F ⋙ AsSmall.up

/-- Generic-fibre restriction followed by analytic étale sheafification. -/
@[expose] def analyticPull :
    ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤
      Sheaf (JAdic (eta X)) AddCommGrpCat.{u+1} :=
  (Functor.whiskeringLeft _ _ _).obj (adicModel X ⋙ AsSmall.up).op ⋙
    presheafToSheaf (JAdic (eta X)) _

/-- The generic fibre of a formal étale chart V is evaluated by lifts to V of
the integral models over X. This does not require V to be affine. -/
@[expose] def etaEt : FormalEt X ⥤ (AdicEt (eta X))ᵒᵖ ⥤ Type (u+1) :=
  formalModel X ⋙ yoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (adicModel X ⋙ AsSmall.up).op

/-- Free abelian sheaves of the generic fibres of the charts. -/
@[expose] def etaFree : FormalEt X ⥤ Sheaf (JAdic (eta X)) AddCommGrpCat.{u+1} :=
  etaEt X ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (JAdic (eta X)) _

/-- Sections of an analytic sheaf on every generic fibre. Right Kan
extension evaluates on V by the limit over analytic charts mapping to V,
equivalently by maps from the free sheaf on `etaEt X` for étale V. -/
@[expose] def genericSections :
    Sheaf (JAdic (eta X)) AddCommGrpCat.{u+1} ⥤
      (AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  sheafToPresheaf _ _ ⋙ (adicModel X ⋙ AsSmall.up).op.ran

/-- Adjunction for the generic-fibre functor. -/
@[expose] def genericAdj : analyticPull X ⊣ genericSections X :=
  ((adicModel X ⋙ AsSmall.up).op.ranAdjunction _).comp (sheafificationAdjunction _ _)

instance instGenericSectionsAdditive : (genericSections X).Additive := by
  have := (genericAdj X).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Restriction to the formal étale site and exact sheafification. -/
@[expose] def formalSheaf :
    ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤
      Sheaf (JEt X) AddCommGrpCat.{u+1} :=
  (Functor.whiskeringLeft _ _ _).obj (formalModel X).op ⋙ presheafToSheaf (JEt X) _

instance instFormalSheafAdditive : (formalSheaf X).Additive := by unfold formalSheaf; infer_instance
instance instFormalSheafLimits : PreservesFiniteLimits (formalSheaf X) := by
  unfold formalSheaf
  infer_instance
instance instFormalSheafColimits : PreservesFiniteColimits (formalSheaf X) := by
  unfold formalSheaf
  infer_instance

instance instAnalyticPullAdditive : (analyticPull X).Additive := by unfold analyticPull; infer_instance
instance instAnalyticPullLimits : PreservesFiniteLimits (analyticPull X) := by
  unfold analyticPull
  infer_instance
instance instAnalyticPullColimits : PreservesFiniteColimits (analyticPull X) := by
  unfold analyticPull
  infer_instance

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Direct image for μ in
(II.3.8.4.1), restricted to formal étale charts. -/
@[expose] def muStar := genericSections X ⋙ formalSheaf X

/-- Derived direct image. The last restriction and sheafification are exact. -/
@[expose] def RmuStar :=
  (genericSections X).rightDerivedFunctor ⋙ (formalSheaf X).mapDerivedCategory

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Nearby cycles of the finite
constant sheaf on the adic generic fibre, in additive étale sheaves. -/
@[expose] def Rpsi (P : BP.{u} p) (_hp : DeltaRing.IsPerfect p P.obj.carrier)
    (X : PadicFormalTarget P) (_hs : SmoothPadic P X) (r : ℕ+) :
    DerivedCategory (Sheaf (JEt X) AddCommGrpCat.{u+1}) :=
  (RmuStar X).obj ((DerivedCategory.singleFunctor _ 0).obj
    ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r.val))))))

end Analytic


end Masullo.Foundations.PrismaticSite
