module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII.Higher

attribute [local instance] HasDerivedCategory.standard

variable (A : CommRingCat.{0})

/-- Singleton evaluation, in the same universe as derived site sections. -/
@[expose] def chainValue : ChainAlgebra A ⥤ DerivedCategory (ModuleCat.{1} A) :=
  ChainAlgebra.evaluation A ⋙ DerivedCategory.Q ⋙
    (ModuleCat.uliftFunctor.{1,0} A).mapDerivedCategory

/-- The weak equivalences in the positive fibrant model over A. -/
@[expose] def chainWeak : MorphismProperty (ChainAlgebra A) :=
  fun _ _ f => QuasiIso ((ChainAlgebra.evaluation A).map f)

theorem chainWeak_iff {X Y : ChainAlgebra A} (f : X ⟶ Y) :
    chainWeak A f ↔ IsIso ((chainValue A).map f) := by
  let F := ModuleCat.uliftFunctor.{1,0} A
  let g := (ChainAlgebra.evaluation A).map f
  exact ((NatIso.isIso_map_iff F.mapDerivedCategoryFactors g).trans
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
      (HomologicalComplex.quasiIso_map_iff_of_preservesHomology g F))).symm

variable {J : Type*} [Category* J]
  {X Y Z : J ⥤ ChainAlgebra A}
  (l : Z ⟶ X) (r : Z ⟶ Y)

local notation "W" => IAlgebra.diagramEquivalences (chainWeak A) J

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A strict span with weakly
invertible left leg gives an arrow of coherent algebra diagrams.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
@[expose] def algebraRoof (hl : W l) : (W).Q.obj X ⟶ (W).Q.obj Y :=
  have : IsIso ((W).Q.map l) := (W).Q_inverts _ hl
  inv ((W).Q.map l) ≫ (W).Q.map r

theorem algebraRoof_fac (hl : W l) :
    (W).Q.map l ≫ algebraRoof A l r hl = (W).Q.map r := by
  have : IsIso ((W).Q.map l) := (W).Q_inverts _ hl
  exact IsIso.hom_inv_id_assoc _ _

variable {H G : J ⥤ DerivedCategory (ModuleCat.{1} A)}
  (e : X ⋙ chainValue A ≅ H) (d : Y ⋙ chainValue A ≅ G) (a : H ⟶ G)

/-- Detect the right leg using the *specified* evaluated comparison.
Neither the algebra structure nor its maps are transported across a. -/
theorem diagramWeak_of_comparison (hl : W l) (ha : IsIso a)
    (h : ∀ j, (chainValue A).map (r.app j) ≫ d.hom.app j =
      (chainValue A).map (l.app j) ≫ e.hom.app j ≫ a.app j) : W r := by
  intro j
  apply (chainWeak_iff A _).mpr
  have : IsIso ((chainValue A).map (l.app j)) := (chainWeak_iff A _).mp (hl j)
  have hd : d.hom.app j ≫ d.inv.app j = 𝟙 ((chainValue A).obj (Y.obj j)) := d.hom_inv_id_app j
  rw [← Category.comp_id ((chainValue A).map (r.app j)), ← hd, ← Category.assoc, h j]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The evaluated square
and the additive equivalence suffice for a given roof of algebra maps.
Deviation: E∞-algebras are represented by commutative ℐ-chain algebras (ChainAlgebra); the equivalence with CAlg(D(R)) is from the literature and is not formalized.
-/
theorem algebraRoof_isIso (hl : W l) (ha : IsIso a)
    (h : ∀ j, (chainValue A).map (r.app j) ≫ d.hom.app j =
      (chainValue A).map (l.app j) ≫ e.hom.app j ≫ a.app j) :
    IsIso (algebraRoof A l r hl) := by
  have : IsIso ((W).Q.map l) := (W).Q_inverts _ hl
  have : IsIso ((W).Q.map r) := (W).Q_inverts _ (diagramWeak_of_comparison A l r e d a hl ha h)
  unfold algebraRoof
  infer_instance


/-- Singleton evaluation on strict diagrams inverts the objectwise
weak equivalences. -/
theorem chainValue_inverts (J : Type*) [Category* J] :
    (IAlgebra.diagramEquivalences (chainWeak A) J).IsInvertedBy
      ((Functor.whiskeringRight J _ _).obj (chainValue A)) := by
  intro U V f hf
  exact (NatTrans.isIso_iff_isIso_app _).mpr fun j => (chainWeak_iff A _).mp (hf j)

/-- Evaluation of coherent diagrams in the ordinary diagram category
of derived modules. -/
@[expose] def localizedValue (J : Type*) [Category* J] :=
  Localization.lift _ (chainValue_inverts A J) (IAlgebra.diagramEquivalences (chainWeak A) J).Q

/-- Evaluation of a strict object through the localization. -/
@[expose] def localizedValueIso (J : Type*) [Category* J] :
    (IAlgebra.diagramEquivalences (chainWeak A) J).Q ⋙ localizedValue A J ≅
      (Functor.whiskeringRight J _ _).obj (chainValue A) :=
  Localization.fac _ (chainValue_inverts A J) _

/-- The localized roof evaluates to the specified map itself.
This also applies before the additive map is known to be invertible. -/
theorem algebraRoof_evaluation (hl : W l)
    (h : ∀ j, (chainValue A).map (r.app j) ≫ d.hom.app j =
      (chainValue A).map (l.app j) ≫ e.hom.app j ≫ a.app j) :
    (localizedValue A J).map (algebraRoof A l r hl) ≫
      (localizedValueIso A J).hom.app Y ≫ d.hom =
      (localizedValueIso A J).hom.app X ≫ e.hom ≫ a := by
  have : IsIso ((W).Q.map l) := (W).Q_inverts _ hl
  let E := (Functor.whiskeringRight J _ _).obj (chainValue A)
  have hs : E.map r ≫ d.hom = E.map l ≫ e.hom ≫ a := NatTrans.ext (funext h)
  have hn {U V : J ⥤ ChainAlgebra A} (f : U ⟶ V) :
      (localizedValue A J).map ((W).Q.map f) ≫ (localizedValueIso A J).hom.app V =
        (localizedValueIso A J).hom.app U ≫ E.map f :=
    (localizedValueIso A J).hom.naturality f
  apply (cancel_epi ((localizedValue A J).map ((W).Q.map l))).mp
  rw [← Category.assoc, ← Functor.map_comp, algebraRoof_fac,
    ← Category.assoc, hn r, Category.assoc, hs, ← Category.assoc _ (E.map l), ← hn l,
    Category.assoc]

end Masullo.Foundations.PrismaticSite
