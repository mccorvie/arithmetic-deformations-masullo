module

public import Masullo.GeneralBases.Sec5
import Masullo.GeneralBases.Sec6c
import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement

/-!
# Projection to the zeroth simplex

The collapse to the constant cosimplicial complex implements the vertical
comparison of GB §6.3. We use the sign convention of `totalAlexander`,
with form degree first and simplex degree second.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AffineCris HomologicalComplex₂
open scoped Simplicial

universe u

local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

section

variable {J : Type*} [Category* J] {V : Type*} [Category* V] [Abelian V]

/-- Read a diagram of complexes degree by degree, including on diagram maps. -/
@[expose] def degreewise :
    (J ⥤ CochainComplex V ℕ) ⥤ CochainComplex (J ⥤ V) ℕ where
  obj F := {
    X := fun p ↦ F ⋙ HomologicalComplex.eval _ _ p
    d := fun i j ↦ Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h ↦ NatTrans.ext (funext fun x ↦ (F.obj x).shape i j h)
    d_comp_d' := fun i j k _ _ ↦ NatTrans.ext (funext fun x ↦ (F.obj x).d_comp_d i j k) }
  map f := {
    f := fun p ↦ Functor.whiskerRight f (HomologicalComplex.eval _ _ p)
    comm' := fun i j _ ↦ NatTrans.ext (funext fun x ↦ (f.app x).comm i j) }
  map_id _ := by
    apply HomologicalComplex.hom_ext
    intro p
    exact NatTrans.ext (funext fun _ ↦ rfl)
  map_comp _ _ := by
    apply HomologicalComplex.hom_ext
    intro p
    exact NatTrans.ext (funext fun _ ↦ rfl)

/-- Alternating cochains take a zero transformation to the zero chain map. -/
theorem alternatingZero :
    (alternatingCofaceMapComplex V).PreservesZeroMorphisms where
  map_zero _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

/-- The alternating complex in the second degree, with form degree first. -/
@[expose] def double :
    (SimplexCategory ⥤ CochainComplex V ℕ) ⥤ HomologicalComplex₂ V upN upN :=
  letI := alternatingZero (V := V)
  degreewise ⋙ (alternatingCofaceMapComplex V).mapHomologicalComplex upN

variable [HasCountableCoproducts V] (Z : SimplexCategory ⥤ CochainComplex V ℕ)

private def projectF (n : ℕ) :
    (((double.obj Z).total upN).X n) ⟶ (Z.obj ⦋0⦌).X n :=
  (double.obj Z).totalDesc (c₁₂ := upN) (fun p q h ↦ by
    change p + q = n at h
    cases q with
    | zero => exact eqToHom (congrArg (Z.obj ⦋0⦌).X h)
    | succ => exact 0)

private theorem projectF_zero (p : ℕ) :
    (double.obj Z).ιTotal upN p 0 p rfl ≫ projectF Z p = 𝟙 _ := by
  rw [projectF, ι_totalDesc]
  rfl

private theorem projectF_succ (p q n : ℕ) (h : p + (q+1) = n) :
    (double.obj Z).ιTotal upN p (q+1) n h ≫ projectF Z n = 0 := by
  rw [projectF, ι_totalDesc]
  rfl

private theorem projectF_comm (n : ℕ) :
    projectF Z n ≫ (Z.obj ⦋0⦌).d n (n+1) =
      ((double.obj Z).total upN).d n (n+1) ≫ projectF Z (n+1) := by
  apply total.hom_ext
  intro p q h
  change p + q = n at h
  rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc,
    ← Category.assoc, ι_D₁, ← Category.assoc, ι_D₂,
    d₁_eq _ upN (show (upN).Rel p (p+1) from rfl) q _ (show p+1+q = n+1 by omega),
    d₂_eq _ upN p (show (upN).Rel q (q+1) from rfl) _ (show p+(q+1) = n+1 by omega),
    Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc _ _ (projectF Z _),
    Category.assoc _ _ (projectF Z _), projectF_succ, comp_zero, smul_zero, add_zero]
  cases q with
  | zero =>
    change p = n at h
    subst n
    erw [projectF_zero, projectF_zero, Category.id_comp, Category.comp_id]
    exact (one_smul ℤˣ _).symm
  | succ =>
    erw [projectF_succ, projectF_succ, zero_comp, comp_zero, smul_zero]

/-- The chain projection from the total to the zeroth simplex. -/
def project : (double.obj Z).total upN ⟶ Z.obj ⦋0⦌ :=
  CochainComplex.ofHom (projectF Z) (fun n ↦ (projectF_comm Z n).symm)

/-- The projection restricts to the identity on the zeroth simplex. -/
theorem project_f_zero (p : ℕ) :
    (double.obj Z).ιTotal upN p 0 p rfl ≫ (project Z).f p = 𝟙 _ :=
  projectF_zero Z p

/-- All positive simplex degrees are killed. -/
theorem project_f_succ (p q n : ℕ) (h : p + (q+1) = n) :
    (double.obj Z).ιTotal upN p (q+1) n h ≫ (project Z).f n = 0 :=
  projectF_succ Z p q n h

/-- The two summand formulas determine the projection uniquely. -/
theorem project_def (f : (double.obj Z).total upN ⟶ Z.obj ⦋0⦌)
    (hz : ∀ p, (double.obj Z).ιTotal upN p 0 p rfl ≫ f.f p = 𝟙 _)
    (hs : ∀ p q n (h : p + (q+1) = n), (double.obj Z).ιTotal upN p (q+1) n h ≫ f.f n = 0) :
    project Z = f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro p q h
  cases q with
  | zero =>
    change p = n at h
    subst n
    exact (project_f_zero Z p).trans (hz p).symm
  | succ q => exact (project_f_succ Z p q n h).trans (hs p q n h).symm

/-- Projection commutes with every morphism of cosimplicial complexes. -/
theorem project_naturality {Z W : SimplexCategory ⥤ CochainComplex V ℕ} (f : Z ⟶ W) :
    total.map (double.map f) upN ≫ project W = project Z ≫ f.app ⦋0⦌ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro p q h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTotal_map_assoc,
    ← Category.assoc _ ((project Z).f n)]
  cases q with
  | zero =>
    change p = n at h
    subst n
    erw [project_f_zero, project_f_zero, Category.id_comp, Category.comp_id]
    rfl
  | succ => rw [project_f_succ, project_f_succ, comp_zero, zero_comp]

end

section

variable {R : Type*} [CommRing R]

private theorem project_constant (L : CochainComplex (ModuleCat.{u} R) ℕ) :
    QuasiIso (project ((Functor.const SimplexCategory).obj L)) := by
  let B := double.obj ((Functor.const SimplexCategory).obj L)
  choose s hs he using fun p ↦ GlobalCris.CechComparison.constant_row (L.X p)
  let g : ((CochainComplex.single₀ (ModuleCat.{u} R)).mapHomologicalComplex upN).obj L ⟶ B := {
    f := s
    comm' := by
      intro i j _
      apply HomologicalComplex.from_single_hom_ext
      change (s i).f 0 ≫ L.d i j =
        ((CochainComplex.single₀ (ModuleCat.{u} R)).map (L.d i j)).f 0 ≫ (s j).f 0
      erw [CochainComplex.single₀_map_f_zero, he, he, Category.id_comp] }
  have hd (p : ℕ) : (B.X p).d 0 1 = 0 := by
    have e := (g.f p).comm 0 1
    have hz : (g.f p).f 0 = 𝟙 (L.X p) := he p
    have hz2 : ((((CochainComplex.single₀ (ModuleCat.{u} R)).mapHomologicalComplex upN).obj L).X p).d
        0 1 = 0 :=
      HomologicalComplex.single_obj_d upN 0 (L.X p) 0 1
    erw [hz, Category.id_comp, hz2, zero_comp] at e
    exact e
  let t : L ⟶ B.total upN := CochainComplex.ofHom (fun p ↦ B.ιTotal upN p 0 p rfl) (fun p ↦ by
    symm
    erw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
      d₁_eq _ upN (show (upN).Rel p (p+1) from rfl) 0 _ rfl,
      d₂_eq _ upN p (show (upN).Rel 0 1 from rfl) _ rfl, hd, zero_comp, smul_zero, add_zero]
    exact one_smul ℤˣ _)
  have ht : QuasiIso t := by
    apply quasiIso_of_rowEdge L g hs
    intro p
    change _ = (s p).f 0 ≫ _
    erw [he, Category.id_comp]
  apply (quasiIso_iff_comp_left t _).mp
  have eq : t ≫ project ((Functor.const SimplexCategory).obj L) = 𝟙 L :=
    HomologicalComplex.hom_ext _ _ (fun p ↦ project_f_zero _ p)
  rw [eq]
  infer_instance

end

section

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

/-- The unique arrows to the terminal simplex define the comparison with
the constant diagram on degree zero. -/
@[expose] def collapse (Z : SimplexCategory ⥤ CochainComplex V ℕ) :
    Z ⟶ (Functor.const SimplexCategory).obj (Z.obj ⦋0⦌) where
  app q := Z.map (SimplexCategory.const q ⦋0⦌ 0)
  naturality i j f := by
    erw [← Z.map_comp, Functor.const_obj_map, Category.comp_id]
    exact congrArg Z.map (Subsingleton.elim _ _)

/-- A quasi-isomorphism in each simplex degree induces one on total complexes. -/
theorem double_quasiIso {Z W : SimplexCategory ⥤ CochainComplex V ℕ} (f : Z ⟶ W)
    (hf : ∀ q, QuasiIso (f.app q)) : QuasiIso (total.map (double.map f) upN) :=
  Masullo.ADII.Descent.quasiIso_totalMap_of_rows (double.map f) (fun q ↦ hf ⦋q⦌)

end

/-- Paper: GB §6.3, pp. 39–41. The edge map is a quasi-isomorphism when
each collapse is one. Compare with the constant diagram before totalizing. -/
theorem project_quasiIso {R : Type*} [CommRing R]
    (Z : SimplexCategory ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ q, QuasiIso (Z.map (SimplexCategory.const q ⦋0⦌ 0))) :
    QuasiIso (project Z) := by
  have ht := double_quasiIso (collapse Z) h
  have hc := project_constant (Z.obj ⦋0⦌)
  have e := project_naturality (collapse Z)
  have hid : (collapse Z).app ⦋0⦌ = 𝟙 _ := by
    change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _
    rw [SimplexCategory.const_eq_id, Z.map_id]
  rw [hid, Category.comp_id] at e
  rw [← e]
  exact quasiIso_comp _ _

end Masullo.PartII.Chapter3.EtaleMixed.VerticalTotal
