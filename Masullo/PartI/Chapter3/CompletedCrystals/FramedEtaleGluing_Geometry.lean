module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Family

/-! # Geometric double and triple intersections of distinct members -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale.Patch
open CategoryTheory Limits Opposite Masullo.ADII.Site Frame Lifting ListDescent Products
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
variable {F : Frame}

section
variable (X Y Z : Patch F)

/-- The edge containing vertex zero and a chosen vertex of the opposite edge. -/
theorem face {u : Y.ring ⟶ Z.ring} (h : Y.base ≫ u = Z.base) :
    ∃ k : (X.pair Y).ring ⟶ (X.pair Z).ring,
      (X.pair Y).base ≫ k = (X.pair Z).base ∧
      X.fst Y ≫ k = X.fst Z ∧ X.snd Y ≫ k = u ≫ X.snd Z := by
  have v : X.base ≫ X.fst Z = Y.base ≫ u ≫ X.snd Z := by
    rw [← Category.assoc, h, snd_over, fst_over]
  let a := X.pair_pushout Y
  have e : X.base.hom ≫ (X.fst Z).hom = Y.base.hom ≫ (u ≫ X.snd Z).hom :=
    congrArg (fun x => x.hom) v
  let k : (X.pair Y).ring ⟶ (X.pair Z).ring := ObjectProperty.homMk (a.desc _ _ e)
  have eq : X.fst Y ≫ k = X.fst Z := ObjectProperty.hom_ext _ (a.inl_desc _ _ e)
  exact ⟨k, by rw [← fst_over, Category.assoc, eq, fst_over], eq,
    ObjectProperty.hom_ext _ (a.inr_desc _ _ e)⟩

end

variable {I : Type} (X : I → Patch F) [Finite I]

/-- Joint surjectivity on the spectra of the given rings. -/
@[expose] def Covers : Prop := ∀ x : PrimeSpectrum F.R.obj,
  ∃ (i : I) (y : PrimeSpectrum (X i).ring.obj), PrimeSpectrum.comap (X i).base.hom.hom y = x

/-- The family covers every simplex at every pair of finite orders. -/
theorem family_ff (h : Covers X) (t : Shape) :
    (join _ fun i => (X i).restrict.app t).hom.FaithfullyFlat :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.FaithfullyFlat.isStableUnderBaseChange).of_isPushout
    (pushout_pi (fun i => (stage_pushout (A := root F) (B := X i)
      (X i).base (Category.id_comp _) t).flip)) (union_ff X h)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The geometric family on
the tower, with the three face maps from the actual affine projections. -/
@[expose] def intersections (h : Covers X) :
    Family (levels F) (fun i => levels (X i).frame)
      (fun i j => levels ((X i).pair (X j)).frame)
      (fun i j l => levels ((X i).pair ((X j).pair (X l))).frame) := by
  let D (i j) := (X i).pair (X j)
  let a (i j l) := (X i).face (X j) (D j l) ((X j).fst_over (X l))
  let b (i j l) := (X i).face (X l) (D j l) ((X j).snd_over (X l))
  let u (i j) := (X i).fst_over (X j)
  let v (i j) := (X i).snd_over (X j)
  let m (i j l) := (X i).snd_over (D j l)
  let r (i j l) := (X i).fst_over (D j l)
  have ak (i j l) := compLevels _ (u i j) _ (a i j l).choose_spec.1 _ (r i j l)
    (a i j l).choose_spec.2.1
  have bl (i j l) := compLevels _ (u i l) _ (b i j l).choose_spec.1 _ (r i j l)
    (b i j l).choose_spec.2.1
  refine ⟨fun i => levelMap (X i).restrict,fun i j => levelMap (changeChart _ (u i j)),
    fun i j => levelMap (changeChart _ (v i j)),
    fun i j l => levelMap (changeChart _ (a i j l).choose_spec.1),
    fun i j l => levelMap (changeChart _ (b i j l).choose_spec.1),
    fun i j l => levelMap (changeChart _ (m i j l)),?_,?_,?_,
    fun i j l => (bl i j l).trans (ak i j l).symm,?_,?_⟩
  · exact fun x => family_ff X h (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
  · exact fun x i j => (X i).pair_stage (X j) (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
  · intro x i j l
    let t : Shape := (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
    change IsPushout ((X i).restrict.app t) ((X j).restrict.app t ≫ stage _ (u j l) t)
      (stage _ (u i j) t ≫ stage _ (a i j l).choose_spec.1 t) (stage _ (m i j l) t)
    erw [restrict_comp, stage_comp _ (u i j) _ (a i j l).choose_spec.1 _ (r i j l)
      (a i j l).choose_spec.2.1]
    exact (X i).pair_stage (D j l) t
  · intro i j l
    have w : (X j).base ≫ (X j).fst (X l) ≫ (X i).snd (D j l) = ((X i).pair (D j l)).base := by
      rw [← Category.assoc, u j l, m i j l]
    exact (compLevels _ (v i j) _ (a i j l).choose_spec.1 _ w (a i j l).choose_spec.2.2).trans
      (compLevels _ (u j l) _ (m i j l) _ w rfl).symm
  · intro i j l
    have w : (X l).base ≫ (X j).snd (X l) ≫ (X i).snd (D j l) = ((X i).pair (D j l)).base := by
      rw [← Category.assoc, v j l, m i j l]
    exact (compLevels _ (v i l) _ (b i j l).choose_spec.1 _ w (b i j l).choose_spec.2.2).trans
      (compLevels _ (v j l) _ (m i j l) _ w rfl).symm

end Masullo.Complete.Crystals.FramedEtale.Patch
