module

public import Masullo.GeneralBases.Sec5

/-! Proposition I.1.7.2.1, p. 50. Assemble the two augmentations
of a functorial first quadrant double complex into strict maps to its total.
The hypotheses about homology are on individual rows and columns. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Limits Preadditive HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

section

variable {J V : Type*} [Category* J] [Category* V] [Abelian V] [HasCountableCoproducts V]
local notation "row" => Functor.mapHomologicalComplex (CochainComplex.single₀ V) upN
local notation "flipB" => flipFunctor V upN upN
local notation "tot" => totalFunctor V upN upN upN

private def includeRow (L : CochainComplex V ℕ) : L ⟶ total ((row).obj L) upN :=
  CochainComplex.ofHom (fun p => ιTotal ((row).obj L) upN p 0 p rfl) (fun p => by
    let B : HomologicalComplex₂ V upN upN := (row).obj L
    have hd : (B.X p).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (L.X p) 0 1
    symm
    change B.ιTotal upN p 0 p rfl ≫ (B.total upN).d p (p+1) = _
    rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
      B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) 0 (p+1) rfl,
      B.d₂_eq upN p (show (upN).Rel 0 1 from rfl) (p+1) rfl,
      hd, zero_comp, smul_zero, add_zero]
    exact (one_smul ℤˣ _).trans
      (congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero (L.d p (p+1)))))

private def edge {L : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (u : (row).obj L ⟶ B) : L ⟶ B.total upN :=
  includeRow L ≫ total.map u upN

private theorem edge_f {L : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (u : (row).obj L ⟶ B) (p : ℕ) :
    (edge u).f p = (u.f p).f 0 ≫ B.ιTotal upN p 0 p rfl :=
  ιTotal_map _ _ u upN p 0 p rfl

private def includeColumn (L : CochainComplex V ℕ) : L ⟶ (flip ((row).obj L)).total upN :=
  CochainComplex.ofHom (fun q => ιTotal (flip ((row).obj L)) upN 0 q q (Nat.zero_add q)) (fun q => by
    let B := (flip ((row).obj L))
    have hd : (B.d 0 1).f q = 0 := HomologicalComplex.single_obj_d upN 0 (L.X q) 0 1
    symm
    change B.ιTotal upN 0 q q (Nat.zero_add q) ≫ (B.total upN).d q (q+1) = _
    rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
      B.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm 1 q),
      B.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _),
      hd, zero_comp, smul_zero, zero_add]
    exact (one_smul ℤˣ _).trans
      (congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero (L.d q (q+1)))))

private def flippedEdge {L : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (v : (row).obj L ⟶ B.flip) : L ⟶ B.total upN :=
  includeColumn L ≫ total.map ((flipB).map v) upN

private theorem flipped_edge_f {L : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (v : (row).obj L ⟶ B.flip) (q : ℕ) :
    (flippedEdge v).f q = (v.f q).f 0 ≫ B.ιTotal upN 0 q q (Nat.zero_add q) :=
  ιTotal_map _ _ ((flipB).map v) upN 0 q q (Nat.zero_add q)

variable {L R : J ⥤ CochainComplex V ℕ} {D : J ⥤ HomologicalComplex₂ V upN upN}

private theorem natural_component (u : L ⋙ row ⟶ D) {X Y : J} (f : X ⟶ Y) (p : ℕ) :
    (L.map f).f p ≫ ((u.app Y).f p).f 0 =
      ((u.app X).f p).f 0 ≫ ((D.map f).f p).f 0 := by
  have h := HomologicalComplex.congr_hom (HomologicalComplex.congr_hom (u.naturality f) p) 0
  exact (congrArg (· ≫ ((u.app Y).f p).f 0)
    (CochainComplex.single₀_map_f_zero ((L.map f).f p)).symm).trans h

/-- Paper: Proposition I.1.7.2.1, p. 50. The map from the Čech complex into
the total, functorial in a diagram of augmented columns. -/
def fromRow (u : L ⋙ row ⟶ D) : L ⟶ D ⋙ tot where
  app X := edge (u.app X)
  naturality := by
    intro X Y f
    apply HomologicalComplex.hom_ext
    intro p
    change (L.map f).f p ≫ (edge (u.app Y)).f p =
      (edge (u.app X)).f p ≫ (total.map (D.map f) upN).f p
    rw [edge_f, edge_f,
      ← Category.assoc, natural_component, Category.assoc, Category.assoc]
    exact congrArg (((u.app X).f p).f 0 ≫ ·) (ιTotal_map _ _ (D.map f) upN p 0 p rfl).symm

/-- Paper: Proposition I.1.7.2.1, p. 50. The map from the de Rham complex into
the same total. The Koszul flip has sign one in column zero. -/
def fromColumn (v : R ⋙ row ⟶ D ⋙ flipB) : R ⟶ D ⋙ tot where
  app X := flippedEdge (B := D.obj X) (v.app X)
  naturality := by
    intro X Y f
    apply HomologicalComplex.hom_ext
    intro q
    change (R.map f).f q ≫ (flippedEdge (B := D.obj Y) (v.app Y)).f q =
      (flippedEdge (B := D.obj X) (v.app X)).f q ≫ (total.map (D.map f) upN).f q
    erw [flipped_edge_f, flipped_edge_f,
      ← Category.assoc, natural_component, Category.assoc, Category.assoc]
    exact congrArg (((v.app X).f q).f 0 ≫ ·)
      (ιTotal_map _ _ (D.map f) upN 0 q q (Nat.zero_add q)).symm

/-- Paper: Proposition I.1.7.2.1, p. 50. Pointwise quasi-isomorphisms on
the augmented columns give a natural comparison into the total complex. -/
theorem fromRow_quasiIso (u : L ⋙ row ⟶ D) (hu : ∀ X p, QuasiIso ((u.app X).f p)) (X : J) :
    QuasiIso ((fromRow u).app X) :=
  AffineCris.quasiIso_of_rowEdge _ (u.app X) (hu X) _ (edge_f _)

/-- Paper: Proposition I.1.7.2.1, p. 50. The same conclusion on the other
edge follows from the row comparisons. -/
theorem fromColumn_quasiIso (v : R ⋙ row ⟶ D ⋙ flipB) (hv : ∀ X q, QuasiIso ((v.app X).f q)) (X : J) :
    QuasiIso ((fromColumn v).app X) :=
  AffineCris.quasiIso_of_columnEdge _ (B := D.obj X) (v.app X) (hv X) _ (flipped_edge_f _)

/-- The row augmentation includes the summand of vertical degree zero before totalization. -/
theorem fromRow_app_f (u : L ⋙ row ⟶ D) (X : J) (p : ℕ) :
    ((fromRow u).app X).f p = ιTotal ((row).obj (L.obj X)) upN p 0 p rfl ≫
      (total.map (u.app X) upN).f p := by rfl

/-- The column augmentation includes the summand of horizontal degree zero after flipping. -/
theorem fromColumn_app_f (v : R ⋙ row ⟶ D ⋙ flipB) (X : J) (q : ℕ) :
    ((fromColumn v).app X).f q =
      ιTotal (flip ((row).obj (R.obj X))) upN 0 q q (Nat.zero_add q) ≫
        (total.map ((flipB).map (v.app X)) upN).f q := by rfl

end

section

variable {J V : Type*} [Category* J] [Category* V] [Abelian V]
local notation "row" => Functor.mapHomologicalComplex (CochainComplex.single₀ V) upN
local notation "flipB" => flipFunctor V upN upN
local notation "tot" => totalFunctor V upN upN upN

/-- Paper: Proposition I.1.7.2.1, p. 50. Data still needed to differentiate
the rows in the distinguished copy. Each differential is natural and commutes
with the horizontal differential by its type. -/
structure VerticalDifferential (R : J ⥤ CochainComplex V ℕ) (W : ℕ → J ⥤ CochainComplex V ℕ)
    (a : ∀ q, R ⋙ HomologicalComplex.eval V upN q ⋙ CochainComplex.single₀ V ⟶ W q) where
  d : ∀ q, W q ⟶ W (q+1)
  sq : ∀ q X, (d q).app X ≫ (d (q+1)).app X = 0
  comm : ∀ q X, (CochainComplex.single₀ V).map ((R.obj X).d q (q+1)) ≫ (a (q+1)).app X =
    (a q).app X ≫ (d q).app X

namespace VerticalDifferential

variable {R : J ⥤ CochainComplex V ℕ} {W : ℕ → J ⥤ CochainComplex V ℕ}
  {a : ∀ q, R ⋙ HomologicalComplex.eval V upN q ⋙ CochainComplex.single₀ V ⟶ W q}
  (δ : VerticalDifferential R W a)

/-- The double complex with form degree first at one object. -/
@[expose] def atObject (X : J) : HomologicalComplex₂ V upN upN :=
  CochainComplex.of (fun q => (W q).obj X) (fun q => (δ.d q).app X) (fun q => δ.sq q X)

private theorem atObject_d (X : J) (q : ℕ) :
    (δ.atObject X).d q (q+1) = (δ.d q).app X :=
  CochainComplex.of_d (fun q => (W q).obj X) (fun q => (δ.d q).app X) q

/-- Functoriality of the double complex with form degree first. -/
@[expose] def byRows : J ⥤ HomologicalComplex₂ V upN upN where
  obj := δ.atObject
  map f := CochainComplex.ofHom (fun q => (W q).map f) (fun q => by
    rw [atObject_d, atObject_d]
    exact ((δ.d q).naturality f).symm)
  map_id X := HomologicalComplex.Hom.ext (funext fun q => (W q).map_id X)
  map_comp f g := HomologicalComplex.Hom.ext (funext fun q => (W q).map_comp f g)

/-- The double complex with horizontal degree first. -/
@[expose] def bicomplex : J ⥤ HomologicalComplex₂ V upN upN := δ.byRows ⋙ flipB

/-- The cochain map of double complexes extending the given row augmentations. -/
def augmentation : R ⋙ row ⟶ δ.bicomplex ⋙ flipB where
  app X := CochainComplex.ofHom (fun q => (a q).app X) (fun q => by
    change (CochainComplex.single₀ V).map ((R.obj X).d q (q+1)) ≫ (a (q+1)).app X =
      (a q).app X ≫ (δ.atObject X).d q (q+1)
    rw [atObject_d]
    exact δ.comm q X)
  naturality _ _ f := HomologicalComplex.Hom.ext (funext fun q => (a q).naturality f)

/-- The prescribed rows give the de Rham leg on diagrams once the partial
differential has been constructed. -/
theorem quasiIso [HasCountableCoproducts V] (ha : ∀ q X, QuasiIso ((a q).app X)) (X : J) :
    QuasiIso ((fromColumn (D := δ.bicomplex) δ.augmentation).app X) :=
  fromColumn_quasiIso (D := δ.bicomplex) δ.augmentation (fun Y q => ha q Y) X

/-- In form degree `q` the augmentation is the prescribed map of rows. -/
theorem augmentation_app_f (X : J) (q : ℕ) :
    (δ.augmentation.app X).f q = (a q).app X := by rfl

end VerticalDifferential

end

end Masullo.ADII.Affine.ClassicalCech
