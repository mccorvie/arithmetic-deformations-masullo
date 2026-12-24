module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Cycles_Imports

/-!
# Reading a section cocycle as an Ext class

Evaluation on the generator identifies the Hom complex with the underlying
group of the complex of sections. We use the actual augmentation in degree
zero, so its comparison formula does not involve any choice of sign.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

section
variable {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  (f : A →+ B) (g : A →+ D)

private theorem descend (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : B ≃+ D, ∀ x, e (f x) = g x := by
  choose s hs using hf
  have w (x y : A) : f x = f y ↔ g x = g y := by
    simpa only [map_sub, sub_eq_zero] using h (x-y)
  have t (x : A) : g (s (f x)) = g x := (w _ _).mp (hs _)
  let a : B →+ D :=
    { toFun := fun b => g (s b)
      map_zero' := by rw [← f.map_zero, t, g.map_zero]
      map_add' := fun b c => by
        rw [← g.map_add, ← w, hs, f.map_add, hs, hs] }
  have ha : Function.Bijective a := by
    constructor
    · intro b c hbc
      exact (hs b).symm.trans (((w _ _).mpr hbc).trans (hs c))
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨f x, t x⟩
  exact ⟨AddEquiv.ofBijective a ha, t⟩
end

variable {R : Type 1} [CommRing R]

/-- The cohomology class represented by a section. -/
def cls (K : CochainComplex (ModuleCat.{1} R) ℕ) (n : ℕ) (x : K.X n) (h : K.d n (n+1) x = 0) :
    K.homology n :=
  K.homologyπ n (K.cyclesMk (i := n) x (n+1) (by simp) h)

theorem cls_map {K L : CochainComplex (ModuleCat.{1} R) ℕ} (a : K ⟶ L) (n : ℕ)
    {x : K.X n} (h : K.d n (n+1) x = 0) {y : L.X n} (h' : L.d n (n+1) y = 0)
    (w : a.f n x = y) :
    homologyMap a n (cls K n x h) = cls L n y h' := by
  unfold cls
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
  apply congrArg (L.homologyπ n)
  apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]
  exact (congrArg (a.f n) (K.i_cyclesMk (i := n) x (n+1) (by simp) h)).trans
    (w.trans (L.i_cyclesMk (i := n) y (n+1) (by simp) h').symm)

variable {B : Type 2} [Category.{1} B] [Abelian B] [HasExt.{2} B]
  {Z Y : B} (I : InjectiveResolution Y) (K : CochainComplex (ModuleCat.{1} R) ℕ)

/-- A representation of the terms of the section complex. -/
structure Reading (Z : B) where
  ev : ∀ n, (Z ⟶ I.cocomplex.X n) ≃+ K.X n
  diff : ∀ i j (f : Z ⟶ I.cocomplex.X i),
    ev j (f ≫ I.cocomplex.d i j) = K.d i j (ev i f)

namespace Reading

variable {I K} (r : Reading I K Z)

private def rep (n : ℕ) (z : K.cycles n) := (r.ev n).symm (K.iCycles n z)

private theorem closed (n : ℕ) (z : K.cycles n) :
    r.rep n z ≫ I.cocomplex.d n (n+1) = 0 := by
  apply (r.ev _).injective
  rw [r.diff, rep, AddEquiv.apply_symm_apply, map_zero, ← ModuleCat.comp_apply,
    iCycles_d]
  rfl

private def lift (z : K.cycles 0) : Z ⟶ Y :=
  I.exact₀.lift (r.rep 0 z) (r.closed 0 z)

private theorem lift_ι (z : K.cycles 0) :
    r.lift z ≫ I.ι.f 0 = r.rep 0 z :=
  I.exact₀.lift_f (r.rep 0 z) (r.closed 0 z)

private def read (n : ℕ) : K.cycles n →+ Ext.{2} Z Y n := by
  cases n with
  | zero =>
    refine { toFun := fun z => Ext.mk₀ (r.lift z)
             map_zero' := ?_, map_add' := ?_ }
    · rw [Ext.mk₀_eq_zero_iff, ← cancel_mono (I.ι.f 0), lift_ι, zero_comp]
      simp only [rep, map_zero]
    · intro x y
      rw [← Ext.mk₀_add]
      apply congrArg Ext.mk₀
      rw [← cancel_mono (I.ι.f 0), Preadditive.add_comp, lift_ι, lift_ι, lift_ι]
      simp only [rep, map_add]
  | succ n =>
    refine { toFun := fun z => I.extMk (r.rep (n+1) z) _ rfl (r.closed _ z)
             map_zero' := ?_, map_add' := ?_ }
    · simp only [rep, map_zero, InjectiveResolution.extMk_zero]
    · intro x y
      rw [I.add_extMk]
      simp only [rep, map_add]

private theorem rep_cycle (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (h : K.d n (n+1) (r.ev n f) = 0) :
    r.rep n (K.cyclesMk (i := n) (r.ev n f) (n+1) (by simp) h) = f := by
  apply (r.ev n).injective
  rw [rep, AddEquiv.apply_symm_apply]
  exact K.i_cyclesMk _ _ _ _

theorem closed_ev (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n+1) = 0) : K.d n (n+1) (r.ev n f) = 0 := by
  rw [← r.diff, hf, map_zero]

theorem closed_aug (f : Z ⟶ Y) : K.d 0 1 (r.ev 0 (f ≫ I.ι.f 0)) = 0 :=
  r.closed_ev 0 _ (by rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero])

private theorem read_aug (f : Z ⟶ Y) :
    r.read 0 (K.cyclesMk (i := 0) (r.ev 0 (f ≫ I.ι.f 0)) 1 (by simp) (r.closed_aug f)) =
      Ext.mk₀ f := by
  apply congrArg (Ext.mk₀ (X := Z) (Y := Y))
  rw [← cancel_mono (I.ι.f 0), lift_ι, rep_cycle]

private theorem read_pos (n : ℕ) (f : Z ⟶ I.cocomplex.X (n+1))
    (hf : f ≫ I.cocomplex.d (n+1) (n+2) = 0) :
    r.read (n+1) (K.cyclesMk (i := n+1) (r.ev (n+1) f) (n+2) (by simp)
      (r.closed_ev _ f hf)) = I.extMk f _ rfl hf := by
  change I.extMk (r.rep _ _) _ rfl (r.closed _ _) = _
  simp only [rep_cycle]

private theorem surj (n : ℕ) : Function.Surjective (r.read n) := by
  intro x
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective.{2} Z Y).surjective x
    exact ⟨_, r.read_aug f⟩
  | succ n =>
    obtain ⟨f, hf, rfl⟩ := I.extMk_surjective x _ rfl
    exact ⟨_, r.read_pos n f hf⟩

private theorem boundary (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ r.read n z = 0 := by
  have e : K.homologyπ n z = 0 ↔ ∃ x, (K.sc n).f x = K.iCycles n z := by
    rw [← (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance |>.eq_iff,
      map_zero, ← ModuleCat.comp_apply, homology_π_ι, ModuleCat.comp_apply]
    exact (K.sc n).moduleCat_pOpcycles_eq_zero_iff _
  rw [e]
  cases n with
  | zero =>
    change (∃ x, K.d ((ComplexShape.up ℕ).prev 0) 0 x = _) ↔ Ext.mk₀ (r.lift z) = 0
    rw [K.shape _ _ (by simp), Ext.mk₀_eq_zero_iff, ← cancel_mono (I.ι.f 0),
      lift_ι, zero_comp, rep]
    simp only [show ∀ x : K.X ((ComplexShape.up ℕ).prev 0), (0 : _ ⟶ K.X 0) x = 0 from fun _ => rfl, exists_const, map_eq_zero_iff _ (r.ev _).symm.injective,
      eq_comm]
  | succ n =>
    change (∃ x, K.d ((ComplexShape.up ℕ).prev (n+1)) (n+1) x = _) ↔
      I.extMk (r.rep (n+1) z) _ rfl (r.closed _ z) = 0
    rw [I.extMk_eq_zero_iff _ _ _ _ n rfl, (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(r.ev n).symm x, ?_⟩
      rw [rep, AddEquiv.eq_symm_apply, r.diff, AddEquiv.apply_symm_apply, hx]
    · rintro ⟨g, hg⟩
      exact ⟨r.ev n g, by rw [← r.diff, hg, rep, AddEquiv.apply_symm_apply]⟩

private theorem comparison (n : ℕ) :
    ∃ e : K.homology n ≃+ Ext.{2} Z Y n, ∀ z, e (K.homologyπ n z) = r.read n z :=
  descend (K.homologyπ n).hom.toAddMonoidHom (r.read n)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) (r.surj n) (r.boundary n)

/-- The comparison determined by the section cocycles. -/
def equiv (r : Reading (Z := Z) I K) (n : ℕ) : K.homology n ≃+ Ext.{2} Z Y n :=
  (r.comparison n).choose

theorem equiv_aug (f : Z ⟶ Y) :
    r.equiv 0 (cls K 0 _ (r.closed_aug f)) = Ext.mk₀ f :=
  ((r.comparison 0).choose_spec _).trans (r.read_aug f)

theorem equiv_pos (n : ℕ) (f : Z ⟶ I.cocomplex.X (n+1))
    (hf : f ≫ I.cocomplex.d (n+1) (n+2) = 0) :
    r.equiv (n+1) (cls K _ _ (r.closed_ev _ f hf)) = I.extMk f _ rfl hf :=
  ((r.comparison _).choose_spec _).trans (r.read_pos n f hf)

variable {Y' : B} {J : InjectiveResolution Y'} {L : CochainComplex (ModuleCat.{1} R) ℕ}

/-- An actual comparison of resolutions induces the covariant Ext map. -/
theorem equiv_change (s : Reading (Z := Z) J L) (u : Y ⟶ Y') (φ : I.Hom J u)
    (a : K ⟶ L)
    (w : ∀ i (f : Z ⟶ I.cocomplex.X i), a.f i (r.ev i f) = s.ev i (f ≫ φ.hom.f i))
    (n : ℕ) (x : K.homology n) :
    s.equiv n (homologyMap a n x) = (r.equiv n x).comp (Ext.mk₀ u) (add_zero _) := by
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := (Ext.mk₀_bijective.{2} Z Y).surjective (r.equiv 0 x)
    have hx := (r.equiv 0).injective ((r.equiv_aug f).trans hf)
    rw [← hx, r.equiv_aug, Ext.mk₀_comp_mk₀, ← s.equiv_aug]
    apply congrArg (s.equiv 0)
    apply cls_map
    rw [w, Category.assoc, φ.ι_f_zero_comp_hom_f_zero, Category.assoc]
    rw [CochainComplex.single₀_map_f_zero]
  | succ n =>
    obtain ⟨f,hf,he⟩ := I.extMk_surjective (r.equiv (n+1) x) _ rfl
    have hx := (r.equiv (n+1)).injective ((r.equiv_pos n f hf).trans he)
    rw [← hx, r.equiv_pos n f hf, InjectiveResolution.extMk_comp_mk₀ f _ rfl hf φ, ← s.equiv_pos]
    exact congrArg (s.equiv _) (cls_map a _ _ _ (w _ f))

end Reading

/-- Change just the source of the augmentation. -/
@[expose] def reindex {Y' : B} (b : Y' ≅ Y) (J : InjectiveResolution Y) :
    InjectiveResolution Y' where
  cocomplex := J.cocomplex
  ι := (CochainComplex.single₀ B).map b.hom ≫ J.ι

theorem reindex_zero {Y' : B} (b : Y' ≅ Y) (J : InjectiveResolution Y) :
    (reindex b J).ι.f 0 = b.hom ≫ J.ι.f 0 := by
  change ((CochainComplex.single₀ B).map b.hom ≫ J.ι).f 0 = _
  rw [comp_f]
  rw [CochainComplex.single₀_map_f_zero]

section
variable {D : Type 2} [Category.{1} D] [Abelian D] [HasExt.{2} D]
    {Z' Y' : D} (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (b : F.obj Y ≅ Y') (J : InjectiveResolution Y')
    (φ : (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)

private theorem transport (hφ : F.map (I.ι.f 0) ≫ φ.f 0 = b.hom ≫ J.ι.f 0)
    (n : ℕ) (f : Z ⟶ I.cocomplex.X (n+1)) (hf : f ≫ I.cocomplex.d _ (n+2) = 0) :
    (Ext.mapExactFunctor.{2,2} F (I.extMk f _ rfl hf)).comp
      (Ext.mk₀ b.hom) (add_zero _) =
    J.extMk (F.map f ≫ φ.f (n+1)) (n+2) rfl (by
      rw [Category.assoc, φ.comm, Functor.mapHomologicalComplex_obj_d,
        ← Category.assoc, ← Functor.map_comp, hf, Functor.map_zero, zero_comp]) := by
  let e : (reindex b J).Hom J b.hom :=
    ⟨𝟙 J.cocomplex, by rw [id_f, reindex_zero, CochainComplex.single₀_map_f_zero]; exact Category.comp_id _⟩
  rw [Stacks.Cohomology.ModuleComparison.mapExactFunctor_extMk F I (reindex b J) φ
    (hφ.trans (reindex_zero b J).symm), InjectiveResolution.extMk_comp_mk₀ _ _ _ _ e]
  simp only [e, reindex, id_f, Category.comp_id]

/-- The inverse-image formula with the specified maps at both ends. -/
theorem Reading.equiv_pull {K L : CochainComplex (ModuleCat.{1} R) ℕ}
    (r : Reading (Z := Z) I K) (s : Reading (Z := Z') J L)
    (hφ : F.map (I.ι.f 0) ≫ φ.f 0 = b.hom ≫ J.ι.f 0)
    (c : Z' ⟶ F.obj Z) (a : K ⟶ L)
    (w : ∀ i (f : Z ⟶ I.cocomplex.X i),
      a.f i (r.ev i f) = s.ev i (c ≫ F.map f ≫ φ.f i))
    (n : ℕ) (x : K.homology n) :
    s.equiv n (homologyMap a n x) = (Ext.mk₀ c).comp
      ((Ext.mapExactFunctor.{2,2} F (r.equiv n x)).comp (Ext.mk₀ b.hom) (add_zero _))
        (zero_add _) := by
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := (Ext.mk₀_bijective.{2} Z Y).surjective (r.equiv 0 x)
    have hx := (r.equiv 0).injective ((r.equiv_aug f).trans hf)
    rw [← hx, r.equiv_aug, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      ← s.equiv_aug]
    apply congrArg (s.equiv 0)
    apply cls_map
    rw [w, Functor.map_comp, Category.assoc, hφ, Category.assoc, Category.assoc]
  | succ n =>
    obtain ⟨f,hf,he⟩ := I.extMk_surjective (r.equiv (n+1) x) _ rfl
    have hx := (r.equiv (n+1)).injective ((r.equiv_pos n f hf).trans he)
    rw [← hx, r.equiv_pos n f hf, transport I F b J φ hφ n f hf, J.mk₀_comp_extMk, ← s.equiv_pos]
    exact congrArg (s.equiv _) (cls_map a _ _ _ (w _ f))

end

end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage
