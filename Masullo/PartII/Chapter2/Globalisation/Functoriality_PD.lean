module

public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre

/-! # The completed PD nerve

Complete II.2.3.2.1, pp. 166–167. Apply the substitutions of II.1.5.3.2
simultaneously to generators and vertices. Uniqueness on the ordinary PD
envelopes gives the functor laws at every factorial precision.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory MvPolynomial
open ADIV.AllOrders (Substitution)
open scoped Simplicial

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable {V W Z : Presentation (A ⧸ G.I)} {a b c : SimplexCategory}

/-- The polynomial presentation with one set of variables at each vertex. -/
@[expose] def chart (V : Presentation B) (n : ℕ) :
    ADIV.AllOrders.Presentation G V.R.ring (V.Variables n) where
  finite := inferInstanceAs (Finite (Fin (n + 1) × V.V))
  gen i := i.2.val
  adjoin := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := V.generates y
    refine ⟨MvPolynomial.rename (fun v : V.V => ((0, v) : V.Variables n)) x, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename (algebraMap B V.R.ring)
      (fun v : V.V => ((0, v) : V.Variables n)) (fun i => i.2.val) x).trans hx
  smooth := V.R.property

/-- The factorial completion on the ordinary PD side of II.1.5.3.2. -/
@[expose] def term (V : Presentation B) (a : SimplexCategory) : CommAlgCat.{u} B :=
  letI := (chart V a.len).pdLimitAlgebra
  CommAlgCat.of B (chart V a.len).pdLevels.limit

local notation "F(" V "," a ")" => chart (G := G) V (SimplexCategory.len a)
local notation "D(" V "," a ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V (SimplexCategory.len a))
local notation "S(" V "," a ")" => ADIV.AllOrders.Presentation.pdLevels (chart (G := G) V (SimplexCategory.len a))

/-- The simultaneous change of labels and vertices in the Adams comparison. -/
@[expose] def substitution (g : V ⟶ W) (θ : a ⟶ b) : Substitution (F(V,a)) (F(W,b)) :=
  Substitution.rename (SmoothAlgebra.map g.base) (Presentation.substitute g θ) (fun _ => rfl)

/-- The reduced substitution on a variable. -/
theorem sub_X (g : V ⟶ W) (θ : a ⟶ b) (i : V.Variables a.len) :
    (substitution g θ).reducedHom (X i) = X (Presentation.substitute g θ i) := by
  have h := (substitution g θ).reducedHom_map (X i)
  change (substitution g θ).reducedHom (MvPolynomial.map (Ideal.Quotient.mk G.I) (X i)) =
    MvPolynomial.map (Ideal.Quotient.mk G.I) (rename (Presentation.substitute g θ) (X i)) at h
  rwa [map_X, rename_X, map_X] at h

private theorem reduced_id (V : Presentation B) (a : SimplexCategory) :
    (substitution (𝟙 V) (𝟙 a)).reducedHom = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    exact (substitution (𝟙 V) (𝟙 a)).reducedHom_C x
  · intro i
    exact sub_X (𝟙 V) (𝟙 a) i

private theorem reduced_comp (g : V ⟶ W) (h : W ⟶ Z) (θ : a ⟶ b) (φ : b ⟶ c) :
    (substitution h φ).reducedHom.comp (substitution g θ).reducedHom =
      (substitution (g ≫ h) (θ ≫ φ)).reducedHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, (substitution g θ).reducedHom_C, (substitution h φ).reducedHom_C,
      (substitution (g ≫ h) (θ ≫ φ)).reducedHom_C]
  · intro i
    rw [RingHom.comp_apply, sub_X, sub_X, sub_X]
    rfl

private def changePD (g : V ⟶ W) (θ : a ⟶ b) : term V a ⟶ term W b :=
  letI := (F(V,a)).pdLimitAlgebra
  letI := (F(W,b)).pdLimitAlgebra
  CommAlgCat.ofHom (substitution g θ).pdLimitMap

private theorem identity (V : Presentation B) (a : SimplexCategory) :
    changePD (𝟙 V) (𝟙 a) = 𝟙 (term V a) := by
  let := (F(V,a)).pdLimitAlgebra
  let s := substitution (𝟙 V) (𝟙 a)
  have e : RingHom.id (D(V,a)).object = s.pdMap := by
    refine s.pdMap_unique _ (DividedPowers.DPMorphism.id _).isDPMorphism ?_
    rw [show s.reducedHom = _ from reduced_id V a]
    rfl
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun n => ?_))
  change (s.pdLimitMap x).val n = (show (S(V,a)).limit from x).val n
  erw [s.pdLimitMap_val]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((show (S(V,a)).limit from x).val n)
  erw [← hz, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun e.symm z)

private theorem composite (g : V ⟶ W) (h : W ⟶ Z) (θ : a ⟶ b) (φ : b ⟶ c) :
    changePD g θ ≫ changePD h φ = changePD (g ≫ h) (θ ≫ φ) := by
  let := (F(V,a)).pdLimitAlgebra
  let := (F(W,b)).pdLimitAlgebra
  let := (F(Z,c)).pdLimitAlgebra
  let s := substitution g θ
  let t := substitution h φ
  let p := substitution (g ≫ h) (θ ≫ φ)
  have e : t.pdMap.comp s.pdMap = p.pdMap := by
    refine p.pdMap_unique _ (t.pdMap_isDPMorphism.comp _ s.pdMap_isDPMorphism) ?_
    erw [RingHom.comp_assoc, s.pdMap_comp_algebraMap, ← RingHom.comp_assoc,
      t.pdMap_comp_algebraMap, RingHom.comp_assoc, show t.reducedHom.comp s.reducedHom =
        p.reducedHom from reduced_comp g h θ φ]
    rfl
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun n => ?_))
  change (t.pdLimitMap (s.pdLimitMap x)).val n = (p.pdLimitMap x).val n
  erw [t.pdLimitMap_val, s.pdLimitMap_val, p.pdLimitMap_val]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((show (S(V,a)).limit from x).val n)
  erw [← hz]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun e z)

private def joint (G : ADIV.AllOrders.Prism A) :
    Presentation (A ⧸ G.I) × SimplexCategory ⥤ CommAlgCat.{u} (A ⧸ G.I) where
  obj X := term X.1 X.2
  map f := changePD f.1 f.2
  map_id X := (identity X.1 X.2)
  map_comp f g := (composite f.1 g.1 f.2 g.2).symm

/-- The cosimplicial systems of factorial PD completions, on every presentation. -/
def diagram (G : ADIV.AllOrders.Prism A) :
    Presentation (A ⧸ G.I) ⥤ CosimplicialObject (CommAlgCat.{u} (A ⧸ G.I)) :=
  Functor.curry.obj (joint G)

/-- Identify each degree with the corresponding completed PD envelope. -/
def coord (V : Presentation B) (a : SimplexCategory) :
    ((diagram G).obj V).obj a ≅ term V a := Iso.refl _

/-- On the PD side the map is exactly the one of Theorem II.1.5.3.2. -/
theorem coord_map (g : V ⟶ W) (θ : a ⟶ b) :
    letI := (F(V,a)).pdLimitAlgebra
    letI := (F(W,b)).pdLimitAlgebra
    ((diagram G).map g).app a ≫ ((diagram G).obj W).map θ ≫ (coord W b).hom =
      (coord V a).hom ≫ CommAlgCat.ofHom (substitution g θ).pdLimitMap := by
  have h := composite g (𝟙 W) (𝟙 a) θ
  rw [Category.id_comp, Category.comp_id] at h
  exact h

end Masullo.PartII.Chapter2.FactorialNerve
