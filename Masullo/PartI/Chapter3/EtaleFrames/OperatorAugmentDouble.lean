module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Edge
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation

/-!
# Two orders of forming Čech cochains of a sheaf complex

Paper: Complete I.3.5.3.1, pp. 102–103. For an ordinary simplicial diagram,
compare taking alternating cochains degreewise with taking the total complex
of the complexes of sections. The comparison and its squares are strict.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ac" B:max => alternatingCofaceMapComplex B
local notation "ch" F:max => Functor.mapHomologicalComplex F (up ℤ)
local notation "emb" => embeddingUpNat
local notation "sing" B:max => HomologicalComplex.single B (up ℤ) 0

section Rows

variable {B : Type*} [Category* B] [Abelian B]
  (Z : CosimplicialObject (Ch B)) (p : ℤ)

local notation "ev" p:max => HomologicalComplex.eval B (up ℤ) p

/-- Evaluation at a fixed cochain degree commutes with extended alternating cochains. -/
@[expose] def rowIso :
    ((ac B).obj (Z ⋙ ev p)).extend emb ≅ (cechDouble.obj Z).X p :=
  mapChains (ev p) Z

theorem rowIso_f (n : ℕ) : (rowIso Z p).hom.f (n : ℤ) =
    (extendXIso ((ac B).obj (Z ⋙ ev p)) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
      (cechDoubleTerm Z p n).inv :=
  mapChains_f (ev p) Z n

/-- In the simplex direction the row comparison intertwines the differential
with the alternating coface differential evaluated at cochain degree `p`. -/
theorem rowIso_d (n : ℕ) :
    (rowIso Z p).hom.f (n : ℤ) ≫ ((cechDouble.obj Z).X p).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
        (cechDoubleTerm Z p (n + 1)).hom =
      (extendXIso ((ac B).obj (Z ⋙ ev p)) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
        ((cechColumns.obj Z).d n (n + 1)).f p := by
  rw [cechDouble_d, rowIso_f]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

variable {Z p} {W : CosimplicialObject (Ch B)} {q : ℤ}

private theorem rowSquare [HasCoproducts.{0} B] (a : (Z ⋙ ev p) ⟶ (W ⋙ ev q))
    (b : (cechDouble.obj Z).X p ⟶ (cechDouble.obj W).X q)
    (h : ∀ n : ℕ, (cechDoubleTerm Z p n).inv ≫ b.f (n : ℤ) =
      a.app ⦋n⦌ ≫ (cechDoubleTerm W q n).inv) :
    (rowIso Z p).hom ≫ b = extendMap ((ac B).map a) emb ≫ (rowIso W q).hom := by
  refine extend_hom_ext fun n => ?_
  rw [comp_f, comp_f, rowIso_f, rowIso_f, extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
  erw [Category.assoc, h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end Rows

attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J V
local notation "P" => (Cᵒᵖ ⥤ V)
local notation "forgetSheaf" => sheafToPresheaf J V
local notation "tot" => HomologicalComplex₂.totalFunctor V (up ℤ) (up ℤ) (up ℤ)

/-- The fixed Čech functor in integral degrees, extended by zero. -/
@[expose] def rows : S ⥤ Ch V :=
  FixedCech.cech J N.rightOp A ⋙ embeddingUpNat.extendFunctor _

instance rowsZero : (rows J N A).PreservesZeroMorphisms :=
  inferInstanceAs
    (FixedCech.cech J N.rightOp A ⋙ embeddingUpNat.extendFunctor _).PreservesZeroMorphisms

/-- Evaluate a presheaf complex on each simplex of the diagram. -/
@[expose] def evaluate : Ch P ⥤ CosimplicialObject (Ch V) :=
  complexOfFunctorsToFunctorToComplex ⋙ (Functor.whiskeringLeft _ _ _).obj N.rightOp

/-- Evaluate the underlying presheaf complex of a sheaf complex. -/
@[expose] def values : Ch S ⥤ CosimplicialObject (Ch V) :=
  ch (forgetSheaf) ⋙ evaluate N A

variable {J A}

/-- The comparison of double complexes before taking any total complex. -/
@[expose] def doubleIso (K : Ch S) :
    (ch (rows J N A)).obj K ≅ cechDouble.obj ((values J N A).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun p => rowIso ((values J N A).obj K) p)
    (fun p q _ => by
      refine rowSquare (Z := (values J N A).obj K) (W := (values J N A).obj K)
        (p := p) (q := q) (Functor.whiskerLeft N.rightOp ((K.d p q).hom))
        ((cechDouble.obj ((values J N A).obj K)).d p q) ?_
      intro n
      rw [← cancel_mono (cechDoubleTerm ((values J N A).obj K) q n).hom,
        Category.assoc, cechDouble_d_f, Iso.inv_hom_id_assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl)

theorem doubleIso_naturality {K L : Ch S} (f : K ⟶ L) :
    (ch (rows J N A)).map f ≫ (doubleIso N L).hom =
      (doubleIso N K).hom ≫ cechDouble.map ((values J N A).map f) := by
  refine HomologicalComplex.hom_ext _ _ fun p => Eq.symm ?_
  exact rowSquare (Z := (values J N A).obj K) (W := (values J N A).obj L)
    (p := p) (q := p) (Functor.whiskerLeft N.rightOp (f.f p).hom)
    ((cechDouble.map ((values J N A).map f)).f p)
    (cechDoubleTerm_naturality ((values J N A).map f) p)

/-- Totalizing the double comparison, with cochain degree first on both sides. -/
@[expose] def totalIso (K : Ch S) :
    (tot).obj ((ch (rows J N A)).obj K) ≅ cechTotal.obj ((values J N A).obj K) :=
  (tot).mapIso (doubleIso N K)

theorem totalIso_naturality {K L : Ch S} (f : K ⟶ L) :
    (tot).map ((ch (rows J N A)).map f) ≫ (totalIso N L).hom =
      (totalIso N K).hom ≫ cechTotal.map ((values J N A).map f) :=
  ((tot).map_comp _ _).symm.trans
    ((congrArg (tot).map (doubleIso_naturality N f)).trans ((tot).map_comp _ _))

variable (J A) in
/-- Paper: Complete I.3.5.3.1, pp. 102–103. The two totalizations are naturally
isomorphic on the category of sheaf complexes, for any simplicial diagram. -/
@[expose] def comparison :
    ch (FixedCech.cech J N.rightOp A ⋙ embeddingUpNat.extendFunctor V) ⋙ tot ≅
      values J N A ⋙ cechTotal :=
  NatIso.ofComponents (fun K => totalIso N K) (fun f => totalIso_naturality N f)

/-- The sections of a presheaf concentrated in degree zero. -/
@[expose] def evaluateSingle (M : P) :
    degreeZero.obj (N.rightOp ⋙ M) ≅ (evaluate N A).obj ((sing P).obj M) :=
  NatIso.ofComponents (fun i =>
    ((singleMapHomologicalComplex ((CategoryTheory.evaluation Cᵒᵖ V).obj (N.rightOp.obj i))
      (up ℤ) 0).app M).symm) (by
        intro i j f
        apply from_single_hom_ext
        rfl)

/-- Recover the whole underlying map from its degree-zero formula. -/
theorem lift_eq {M : S} {K : Ch S} (g : (sing S).obj M ⟶ K) :
    presheafLift g = (singleMapHomologicalComplex (forgetSheaf) (up ℤ) 0).inv.app M ≫
      (ch (forgetSheaf)).map g := by
  apply from_single_hom_ext
  rw [← cancel_epi (singleObjXSelf (up ℤ) 0 M.obj).inv, presheafLift_f,
    comp_f, singleMapHomologicalComplex_inv_app_self, Category.assoc, Functor.map_comp]
  erw [Iso.inv_hom_id_assoc]
  rfl

variable {M : Sheaf J (ModuleCat.{1} A)} {K : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}

/-- The degree-zero identification on the nerve for a sheaf. -/
@[expose] def valuesSingle (M : S) :
    degreeZero.obj (N.rightOp ⋙ M.obj) ≅ (values J N A).obj ((sing S).obj M) :=
  evaluateSingle N M.obj ≪≫ (evaluate N A).mapIso
    ((singleMapHomologicalComplex (forgetSheaf) (up ℤ) 0).app M).symm

/-- The two ways to restrict a strict lift agree as maps of cosimplicial complexes. -/
theorem valuesSingle_lift (g : (sing S).obj M ⟶ K) :
    (valuesSingle N M).hom ≫ (values J N A).map g =
      (evaluateSingle N M.obj).hom ≫ (evaluate N A).map (presheafLift g) := by
  rw [lift_eq, Functor.map_comp]
  exact Category.assoc (evaluateSingle N M.obj).hom
    ((evaluate N A).map ((singleMapHomologicalComplex (forgetSheaf) (up ℤ) 0).inv.app M))
    ((values J N A).map g)

/-- Identify ordinary cochains with the totalization for the single sheaf. -/
@[expose] def sourceIso (M : S) :
    (rows J N A).obj M ≅ (tot).obj ((ch (rows J N A)).obj ((sing S).obj M)) :=
  degreeZeroTotal (N.rightOp ⋙ M.obj) ≪≫ cechTotal.mapIso (valuesSingle N M) ≪≫
    (totalIso N ((sing S).obj M)).symm

/-- After both identifications the strict totalized map is the edge map
obtained by evaluating the underlying presheaf lift. -/
theorem totalIso_lift (g : (sing S).obj M ⟶ K) :
    (sourceIso N M).hom ≫ (tot).map ((ch (rows J N A)).map g) ≫ (totalIso N K).hom =
      edge ((evaluateSingle N M.obj).hom ≫ (evaluate N A).map (presheafLift g)) := by
  erw [totalIso_naturality, sourceIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Functor.mapIso_hom,
    ← cechTotal.map_comp, valuesSingle_lift]
  rfl

/-- The coefficient in simplex degree `n` is the value of the original degree-zero
sheaf map at the corresponding object. -/
theorem onZero_lift (g : (sing S).obj M ⟶ K) (n : ℕ) :
    onZero ((evaluateSingle N M.obj).hom ≫ (evaluate N A).map (presheafLift g)) n =
      ((singleObjXSelf (up ℤ) 0 M).inv ≫ g.f 0).hom.app (N.rightOp.obj ⦋n⦌) := by
  let E := (CategoryTheory.evaluation Cᵒᵖ V).obj (N.rightOp.obj ⦋n⦌)
  refine Eq.trans ?_ (congrArg E.map (presheafLift_f g))
  change (singleObjXSelf (up ℤ) 0 (E.obj M.obj)).inv ≫
    ((singleMapHomologicalComplex E (up ℤ) 0).inv.app M.obj).f 0 ≫
      E.map ((presheafLift g).f 0) = _
  rw [singleMapHomologicalComplex_inv_app_self, Category.assoc, Iso.inv_hom_id_assoc,
    E.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
