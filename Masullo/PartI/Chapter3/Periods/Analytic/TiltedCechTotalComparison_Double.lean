module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Quadrant
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Double_Imports

/-!
# The augmented Čech double complex

We take sections over each simplex of a single injective resolution. The
cokernel of the augmentation is formed after taking sections. Its columns
have zero cohomology in degree zero and the given higher cohomology in
positive degrees.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Opposite
open scoped Simplicial

section

variable {C : Type 2} [Category.{1} C] [Abelian C]
  (G : C ⥤ AddCommGrpCat.{1}) [G.Additive] [PreservesFiniteLimits G]
  {F : C} (I : InjectiveResolution F)

private theorem mono_component (i : ℕ) : Mono (I.ι.f i) := by
  cases i with
  | zero => exact mono_of_isLimit_fork I.isLimitKernelFork
  | succ i =>
    exact (isZero_single_obj_X (.up ℕ) 0 F (i+1) (Nat.succ_ne_zero _)).mono _

private theorem augmentation_zero :
    QuasiIsoAt ((G.mapHomologicalComplex (.up ℕ)).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork G⟩
  · exact G.map_zero _ _
  · exact G.map_zero _ _
  · change G.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), G.map_zero]

private theorem vanish_cokernel [EnoughInjectives C] (u : F ⟶ F)
    (hu : ∀ i : ℕ, 0 < i → (G.rightDerived i).map u = 0)
    {K : CochainComplex AddCommGrpCat.{1} ℕ}
    (g : (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ K)
    (w : (G.mapHomologicalComplex (.up ℕ)).map I.ι ≫ g = 0)
    (hs : (ShortComplex.mk _ g w).ShortExact)
    (v : K ⟶ K)
    (e : (G.mapHomologicalComplex (.up ℕ)).map (InjectiveResolution.desc u I I) ≫ g = g ≫ v)
    (i : ℕ) : homologyMap v i = 0 := by
  have h : IsZero (((G.mapHomologicalComplex (.up ℕ)).obj
      ((CochainComplex.single₀ C).obj F)).homology (i+1)) :=
    IsZero.of_epi (homologyπ _ _) (IsZero.of_mono (iCycles _ _)
      (G.map_isZero (isZero_single_obj_X (.up ℕ) 0 F (i+1) (Nat.succ_ne_zero _))))
  have hepi : Epi (homologyMap g i) :=
    (hs.homology_exact₃ i (i+1) rfl).epi_f_iff.mpr (h.eq_of_tgt _ _)
  rw [← cancel_epi (homologyMap g i), comp_zero, ← homologyMap_comp, ← e, homologyMap_comp]
  cases i with
  | zero =>
    have := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (augmentation_zero G I)
    have hg : homologyMap g 0 = 0 := by
      rw [← cancel_epi (homologyMap ((G.mapHomologicalComplex (.up ℕ)).map I.ι) 0),
        comp_zero, ← homologyMap_comp, w, homologyMap_zero]
    rw [hg, comp_zero]
  | succ i =>
    have he := InjectiveResolution.isoRightDerivedObj_hom_naturality u I I
      (InjectiveResolution.desc u I I) (InjectiveResolution.desc_commutes_zero u I I) G (i+1)
    rw [hu _ (Nat.succ_pos i), zero_comp] at he
    rw [← cancel_epi (I.isoRightDerivedObj G (i+1)).hom, ← Category.assoc]
    rw [show (I.isoRightDerivedObj G (i+1)).hom ≫
      homologyMap ((G.mapHomologicalComplex (.up ℕ)).map
        (InjectiveResolution.desc u I I)) (i+1) = 0 from he.symm, zero_comp, comp_zero]

end

variable {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
  (U : SimplexCategory ⥤ Dᵒᵖ)


local notation "Γ" X:max => (sheafToPresheaf J AddCommGrpCat ⋙ Functor.obj (evaluation _ _) X)

section

private def restriction {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj X) ⟶ Γ Y :=
  Functor.whiskerLeft (sheafToPresheaf J _) ((evaluation _ _).map f)

private def simplices (K : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℕ) :
    CosimplicialObject (CochainComplex AddCommGrpCat.{1} ℕ) where
  obj i := ((Γ (U.obj i)).mapHomologicalComplex (.up ℕ)).obj K
  map f := ((restriction J (U.map f)).mapHomologicalComplex (.up ℕ)).app K
  map_id i := by
    ext n : 1
    rw [U.map_id]
    exact (K.X n).obj.map_id _
  map_comp f g := by
    ext n : 1
    rw [U.map_comp]
    exact (K.X n).obj.map_comp _ _

private def diagram : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℕ ⥤
    CosimplicialObject (CochainComplex AddCommGrpCat.{1} ℕ) where
  obj := simplices J U
  map f :=
    { app := fun i => ((Γ (U.obj i)).mapHomologicalComplex (.up ℕ)).map f
      naturality := fun _ _ g =>
        ((restriction J (U.map g)).mapHomologicalComplex (.up ℕ)).naturality f |>.symm }
  map_id K := NatTrans.ext <| funext fun i => ((Γ (U.obj i)).mapHomologicalComplex (.up ℕ)).map_id K
  map_comp f g := NatTrans.ext <| funext fun i =>
    ((Γ (U.obj i)).mapHomologicalComplex (.up ℕ)).map_comp f g

end

/-- Alternating Čech differential in the first degree and the resolution
differential in the second degree. -/
def double : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℕ ⥤
    HomologicalComplex₂ AddCommGrpCat.{1} (.up ℕ) (.up ℕ) :=
  diagram J U ⋙ alternatingCofaceMapComplex _

variable [HasSheafify J AddCommGrpCat.{1}] {F : Sheaf J AddCommGrpCat.{1}} (I : InjectiveResolution F)

/-- The map from ordinary Čech cochains to the double complex. -/
@[expose] def augmentation := (double J U).map I.ι

private theorem augmentation_column (k : ℕ) :
    (augmentation J U I).f k = ((Γ (U.obj ⦋k⦌)).mapHomologicalComplex (.up ℕ)).map I.ι := by
  rfl

/-- The cokernel of the comparison is computed column by column. -/
theorem augmentation_exact :
    (ShortComplex.mk (augmentation J U I) (cokernel.π _) (cokernel.condition _)).ShortExact := by
  have h : Mono (augmentation J U I) := by
    apply mono_of_mono_f
    intro k
    rw [augmentation_column]
    apply mono_of_mono_f
    intro i
    have := mono_component I i
    exact (Γ (U.obj ⦋k⦌)).map_mono (I.ι.f i)
  refine ShortComplex.ShortExact.mk' ?_ h (inferInstanceAs (Epi (cokernel.π (augmentation J U I))))
  exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (augmentation J U I))

/-- Endomorphism on the quotient induced by lifting an endomorphism of the sheaf. -/
@[expose] def quotientAction (u : F ⟶ F) :
    cokernel (augmentation J U I) ⟶ cokernel (augmentation J U I) :=
  cokernel.map _ _ ((double J U).map ((CochainComplex.single₀ _).map u))
    ((double J U).map (InjectiveResolution.desc u I I)) (by
      unfold augmentation
      rw [← Functor.map_comp, ← Functor.map_comp, InjectiveResolution.desc_commutes])

/-- The lift commutes with passage to the quotient. -/
theorem quotientAction_commutes (u : F ⟶ F) :
    (double J U).map (InjectiveResolution.desc u I I) ≫ cokernel.π (augmentation J U I) =
      cokernel.π _ ≫ quotientAction J U I u := by
  symm
  exact cokernel.π_desc _ _ _

/-- Total cohomology of the quotient is killed by the indicated power
whenever the input endomorphism kills the positive derived sections on each simplex. -/
theorem total_quotient [EnoughInjectives (Sheaf J AddCommGrpCat.{1})] (u : F ⟶ F)
    (h : ∀ (k i : ℕ), 0 < i → ((Γ (U.obj ⦋k⦌)).rightDerived i).map u = 0)
    (n : ℤ) (r : ℕ) (hr : n < r) :
    (End.of (homologyMap (totalize.map (quotientAction J U I u)) n) ^ r).asHom = 0 := by
  refine totalize_annihilation _ (fun k i => ?_) n r hr
  let E := HomologicalComplex.eval (CochainComplex AddCommGrpCat.{1} ℕ) (.up ℕ) k
  let g := (cokernel.π (augmentation J U I)).f k
  have w : ((Γ (U.obj ⦋k⦌)).mapHomologicalComplex (.up ℕ)).map I.ι ≫ g = 0 := by
    exact congrArg (fun v => v.f k) (cokernel.condition (augmentation J U I))
  refine vanish_cokernel (Γ (U.obj ⦋k⦌)) I u (h k) g w
    ((augmentation_exact J U I).map_of_exact E) _ ?_ i
  exact congrArg (fun v => v.f k) (quotientAction_commutes J U I u)

section

variable (K : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℕ)

/-- Evaluating the double complex vertically gives the alternating complex of sections. -/
def evaluatedRow (n : ℕ) :
    ((eval _ _ n).mapHomologicalComplex (.up ℕ)).obj ((double J U).obj K) ≅
      (alternatingCofaceMapComplex _).obj (U ⋙ (K.X n).obj) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change (AlternatingCofaceMapComplex.obj (U ⋙ (K.X n).obj)).d i (i+1) =
      (eval _ _ n).map ((AlternatingCofaceMapComplex.obj (simplices J U K)).d i (i+1))
    dsimp only [AlternatingCofaceMapComplex.obj]
    erw [CochainComplex.of_d, CochainComplex.of_d, AlternatingCofaceMapComplex.objD,
      AlternatingCofaceMapComplex.objD, Functor.map_sum]
    simp only [Functor.map_zsmul]
    rfl)

/-- An ordinary Čech complex placed in vertical degree zero vanishes in all other rows. -/
theorem singleRows_zero (A : Sheaf J AddCommGrpCat.{1}) (p q : ℕ) (hq : q ≠ 0) :
    IsZero ((((double J U).obj ((CochainComplex.single₀ _).obj A)).X p).X q) :=
  (Γ (U.obj ⦋p⦌)).map_isZero (isZero_single_obj_X (.up ℕ) 0 A q hq)

variable {T : D} (t : IsTerminal T)

private def restrictZero :
    ((Γ (op T)).mapHomologicalComplex (.up ℕ)).obj K ⟶ ((double J U).obj K).X 0 :=
  ((restriction J (t.from (U.obj ⦋0⦌).unop).op).mapHomologicalComplex (.up ℕ)).app K

private theorem restrictZero_d (i : ℕ) (hi : (ComplexShape.up ℕ).Rel 0 i) :
    restrictZero J U K t ≫ ((double J U).obj K).d 0 i = 0 := by
  obtain rfl : 0 + 1 = i := hi
  change _ ≫ (AlternatingCofaceMapComplex.obj (simplices J U K)).d 0 (0+1) = 0
  dsimp only [AlternatingCofaceMapComplex.obj]
  erw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg]
  erw [Preadditive.comp_sub, sub_eq_zero]
  ext n : 1
  change (K.X n).obj.map (t.from (U.obj ⦋0⦌).unop).op ≫ (K.X n).obj.map (U.map (SimplexCategory.δ (0 : Fin 2))) =
    (K.X n).obj.map (t.from (U.obj ⦋0⦌).unop).op ≫ (K.X n).obj.map (U.map (SimplexCategory.δ (1 : Fin 2)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (K.X n).obj.map (Quiver.Hom.unop_inj (t.hom_ext _ _))

/-- Restriction of the complex of global sections to the nerve. -/
def restrictColumn :
    (CochainComplex.single₀ _).obj (((Γ (op T)).mapHomologicalComplex (.up ℕ)).obj K) ⟶
      (double J U).obj K :=
  mkHomFromSingle (restrictZero J U K t) (restrictZero_d J U K t)

/-- The horizontal augmentation in each row is restriction of sections. -/
theorem restrictColumn_zero (n : ℕ) :
    (((eval _ _ n).mapHomologicalComplex (.up ℕ)).map (restrictColumn J U K t) ≫
      (evaluatedRow J U K n).hom).f 0 = (K.X n).obj.map (t.from (U.obj ⦋0⦌).unop).op := by
  rw [comp_f, Functor.mapHomologicalComplex_map_f, restrictColumn, mkHomFromSingle_f]
  change (𝟙 _ ≫ (K.X n).obj.map _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
