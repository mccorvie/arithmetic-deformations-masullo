module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Cycles
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CocycleFormula
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Sections of a fixed injective resolution on the slice
Paper: Complete I.3.5.3.2, pp. 103–104. The identification is natural for every site
arrow. We use the sheaf free on a section, so no resolution choices vary with the tuple.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Abelian Opposite HomologicalComplex KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

section
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (V : C)

private def ev (M : Sheaf J Ab) : (freeOn J V ⟶ M) ≃+ M.obj.obj (op V) :=
  (AddEquiv.ofBijective
    (show (freeOn J V ⟶ M) →+ (Z₁ ⟶ M.obj.obj (op V)) from
      { toFun := fun f => freeSection J V ≫ f.hom.app (op V)
        map_zero' := comp_zero
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ })
    (freeSection_bijective J V M)).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

private theorem ev_map {W : C} (a : W ⟶ V) {M : Sheaf J Ab} (f : freeOn J V ⟶ M) :
    ev J W M (freeMap J a ≫ f) = M.obj.map a.op (ev J V M f) :=
  ConcreteCategory.congr_hom (freeSection_freeMap_comp J a f) (ULift.up 1)

end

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

section
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {M : Sheaf J Ab}
  (I : InjectiveResolution M) (V : C)
local notation "K(" X ")" => Functor.obj (Support.sect I.cocomplex) (op X)
private def value (n : ℕ) : (freeOn J V ⟶ I.cocomplex.X n) ≃+ (K(V)).X n :=
  ev J V _
local notation "E(" X "," n ")" => value I X n

private theorem diff {i j : ℕ} (f : freeOn J V ⟶ I.cocomplex.X i) :
    E(V,j) (f ≫ I.cocomplex.d i j) = (K(V)).d i j (E(V,i) f) := rfl

private def rep (n : ℕ) (z : (K(V)).cycles n) :=
  (E(V,n)).symm ((K(V)).iCycles n z)

private theorem closed (n : ℕ) (z : (K(V)).cycles n) :
    rep I V n z ≫ I.cocomplex.d n (n+1) = 0 := by
  apply (E(V,n+1)).injective
  rw [diff, rep, AddEquiv.apply_symm_apply, map_zero]
  exact ConcreteCategory.congr_hom ((K(V)).iCycles_d n (n+1)) z

private def lift (z : (K(V)).cycles 0) : freeOn J V ⟶ M :=
  I.exact₀.lift (rep I V 0 z) (closed I V 0 z)

private theorem lift_ι (z : (K(V)).cycles 0) :
    lift I V z ≫ I.ι.f 0 = rep I V 0 z :=
  I.exact₀.lift_f _ _

private def read (n : ℕ) : (K(V)).cycles n →+ Ext.{2} (freeOn J V) M n := by
  cases n with
  | zero =>
    refine { toFun := fun z => Ext.mk₀ (lift I V z)
             map_zero' := ?_, map_add' := ?_ }
    · rw [Ext.mk₀_eq_zero_iff, ← cancel_mono (I.ι.f 0), lift_ι, zero_comp]
      simp only [rep, map_zero]
    · intro x y
      rw [← Ext.mk₀_add]
      apply congrArg Ext.mk₀
      rw [← cancel_mono (I.ι.f 0), Preadditive.add_comp, lift_ι, lift_ι, lift_ι]
      simp only [rep, map_add]
  | succ n =>
    refine { toFun := fun z => I.extMk (rep I V (n+1) z) _ rfl (closed I V _ z)
             map_zero' := ?_, map_add' := ?_ }
    · simp only [rep, map_zero, InjectiveResolution.extMk_zero]
    · intro x y
      rw [I.add_extMk]
      simp only [rep, map_add]

private theorem rep_surj (n : ℕ) (f : freeOn J V ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n+1) = 0) : ∃ z, rep I V n z = f := by
  have h : (K(V)).d n (n+1) (E(V,n) f) = 0 := by
    exact (diff I V f).symm.trans ((congrArg (E(V,n+1)) hf).trans (map_zero _))
  have e := ((K(V)).cyclesIsKernel n (n+1) (by simp))
  have he := (ShortComplex.mk _ _ ((K(V)).iCycles_d n (n+1))).exact_of_f_is_kernel e
  obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _ |>.mp he) _ h
  exact ⟨z, (E(V,n)).injective ((AddEquiv.apply_symm_apply _ _).trans hz)⟩

private theorem surj (n : ℕ) : Function.Surjective (read I V n) := by
  intro x
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective.{2} (freeOn J V) M).surjective x
    obtain ⟨z,hz⟩ := rep_surj I V 0 (f ≫ I.ι.f 0)
      (by rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero])
    refine ⟨z, congrArg Ext.mk₀ ?_⟩
    rw [← cancel_mono (I.ι.f 0), lift_ι, hz]
  | succ n =>
    obtain ⟨f, hf, rfl⟩ := I.extMk_surjective x _ rfl
    obtain ⟨z,hz⟩ := rep_surj I V _ f hf
    refine ⟨z, ?_⟩
    subst f
    rfl

private theorem boundary (n : ℕ) (z : (K(V)).cycles n) :
    (K(V)).homologyπ n z = 0 ↔ read I V n z = 0 := by
  have e : (K(V)).homologyπ n z = 0 ↔ ∃ x, ((K(V)).sc n).f x = (K(V)).iCycles n z := by
    rw [← (AddCommGrpCat.mono_iff_injective ((K(V)).homologyι n)).mp inferInstance |>.eq_iff,
      map_zero, ← AddCommGrpCat.comp_apply, homology_π_ι, AddCommGrpCat.comp_apply]
    let S := (K(V)).sc n
    exact (ShortComplex.ab_exact_iff_function_exact _ |>.mp
      ((ShortComplex.mk _ _ S.f_pOpcycles).exact_of_g_is_cokernel S.opcyclesIsCokernel)) _
  rw [e]
  cases n with
  | zero =>
    change (∃ x, (K(V)).d ((ComplexShape.up ℕ).prev 0) 0 x = _) ↔ Ext.mk₀ (lift I V z) = 0
    rw [(K(V)).shape _ _ (by simp), Ext.mk₀_eq_zero_iff, ← cancel_mono (I.ι.f 0),
      lift_ι, zero_comp, rep]
    simp only [AddCommGrpCat.zero_apply, exists_const, map_eq_zero_iff _ (E(V,0)).symm.injective,
      eq_comm]
  | succ n =>
    change (∃ x, (K(V)).d ((ComplexShape.up ℕ).prev (n+1)) (n+1) x = _) ↔
      I.extMk (rep I V (n+1) z) _ rfl (closed I V _ z) = 0
    rw [I.extMk_eq_zero_iff _ _ _ _ n rfl, (ComplexShape.up ℕ).prev_eq'
      (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(E(V,n)).symm x, ?_⟩
      rw [rep, AddEquiv.eq_symm_apply, diff, AddEquiv.apply_symm_apply]
      exact hx
    · rintro ⟨g, hg⟩
      refine ⟨E(V,n) g, ?_⟩
      exact (diff I V g).symm.trans ((congrArg (E(V,n+1)) hg).trans
        (AddEquiv.apply_symm_apply _ _))

private theorem comparison (n : ℕ) :
    ∃ e : (K(V)).homology n ≃+ Ext.{2} (freeOn J V) M n,
      ∀ z, e ((K(V)).homologyπ n z) = read I V n z :=
  descend ((K(V)).homologyπ n).hom (read I V n)
    ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance) (surj I V n) (boundary I V n)


private theorem rep_map {W : C} (f : W ⟶ V) (n : ℕ) (z : (K(V)).cycles n) :
    rep I W n (cyclesMap ((Support.sect I.cocomplex).map f.op) n z) = freeMap J f ≫ rep I V n z := by
  apply (E(W,n)).injective
  have e (g : freeOn J V ⟶ I.cocomplex.X n) :
      E(W,n) (freeMap J f ≫ g) = ((Support.sect I.cocomplex).map f.op).f n (E(V,n) g) :=
    ev_map J V f g
  rw [e, rep, rep, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (cyclesMap_i ((Support.sect I.cocomplex).map f.op) n) z

private theorem compare_map {W : C} (f : W ⟶ V) (n : ℕ) (x : (K(V)).homology n) :
    (comparison I W n).choose (homologyMap ((Support.sect I.cocomplex).map f.op) n x) =
      (Ext.mk₀ (freeMap J f)).comp ((comparison I V n).choose x) (zero_add n) := by
  obtain ⟨z,rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((K(V)).homologyπ n)).mp inferInstance x
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply,
    (comparison I W n).choose_spec, (comparison I V n).choose_spec]
  cases n with
  | zero =>
    change Ext.mk₀ (lift I W _) = (Ext.mk₀ _).comp (Ext.mk₀ (lift I V z)) _
    rw [Ext.mk₀_comp_mk₀]
    apply congrArg Ext.mk₀
    rw [← cancel_mono (I.ι.f 0), Category.assoc, lift_ι, lift_ι, rep_map]
  | succ n =>
    change I.extMk _ _ rfl (closed I W _ _) =
      (Ext.mk₀ _).comp (I.extMk _ _ rfl (closed I V _ z)) _
    rw [I.mk₀_comp_extMk]
    simp only [rep_map]

end

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {A : Ab}
  (I : InjectiveResolution ((constantSheaf J Ab).obj A)) (V : C)

/-- Sections of the resolution compute cohomology on the slice. -/
def sliceEquiv (n : ℕ) :
    ((Support.sect I.cocomplex).obj (op V)).homology n ≃+
      Sheaf.H.{2} ((constantSheaf (J.over V) Ab).obj A) n :=
  (comparison I V n).choose.trans (AddEquiv.ofBijective _
    (@onSlice_bijective _ _ J V _ _ _
      ((constantRestrict (J.over V) J (Over.forget V)).app A).isIso_inv n))

theorem sliceEquiv_map {W : C} (f : W ⟶ V) (n : ℕ)
    (x : ((Support.sect I.cocomplex).obj (op V)).homology n) :
    sliceEquiv I W n (homologyMap ((Support.sect I.cocomplex).map f.op) n x) =
      restrictOver.{2} J f n A (sliceEquiv I V n x) := by
  refine Eq.trans ?_ (restrictOver_onSlice J f A n ((comparison I V n).choose x)).symm
  exact congrArg (onSlice J W ((constantRestrict (J.over W) J (Over.forget W)).inv.app A) n)
    (compare_map I V f n x)


/-- On a terminal object the restriction to the slice is invertible. -/
def terminalEquiv {T : C} (t : IsTerminal T) (n : ℕ) :
    ((Support.sect I.cocomplex).obj (op T)).homology n ≃+
      Sheaf.H.{2} ((constantSheaf J Ab).obj A) n :=
  (sliceEquiv I T n).trans (AddEquiv.ofBijective _
    (restrictH_bijective.{2} (J.over T) J (Over.forget T) (Over.mkIdTerminal (X := T))
      t (toSlice_injective J T) n A)).symm

theorem terminalEquiv_restrict {T : C} (t : IsTerminal T) (n : ℕ)
    (x : ((Support.sect I.cocomplex).obj (op T)).homology n) :
    restrictH.{2} (J.over T) J (Over.forget T) n A (terminalEquiv I t n x) =
      sliceEquiv I T n x :=
  (AddEquiv.ofBijective _ (restrictH_bijective.{2} (J.over T) J (Over.forget T)
    (Over.mkIdTerminal (X := T)) t (toSlice_injective J T) n A)).apply_symm_apply _


section
open ProperBeta Stacks.ConstantSheaf
attribute [local instance] inverseLimits inverseColimits inverseAdditive
local notation "Const(" J ")" => constantSheaf J Ab
local notation "S(" I "," V ")" => Functor.obj (Support.sect (InjectiveResolution.cocomplex I)) (op V)

private def generator (J : GrothendieckTopology C) (T : C) :
    freeOn J T ⟶ (Const(J)).obj Z₁ :=
  ofSection J T (constantSheafSection J Ab Z₁ T)

private theorem generator_unit (J : GrothendieckTopology C) (T : C) :
    freeUnit J T ≫ (toSlice J T).map (generator J T) =
      (constantRestrict (J.over T) J (Over.forget T)).hom.app Z₁ := by
  refine constantSheaf_hom_ext_terminal _ (Over.mkIdTerminal (X := T)) _ _ ?_
  refine Eq.trans ?_ (constantRestrict_section _ _ _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans
    (freeSection_ofSection J T (constantSheafSection J Ab Z₁ T))

private theorem terminal_read {T : C} (t : IsTerminal T) (n : ℕ)
    (x : (S(I,T)).homology n) :
    (comparison I T n).choose x =
      (Ext.mk₀ (generator J T)).comp (terminalEquiv I t n x) (zero_add n) := by
  apply (@onSlice_bijective _ _ J T _ _ _
    ((constantRestrict (J.over T) J (Over.forget T)).app A).isIso_inv n).1
  let i : (toSlice J T).obj ((Const(J)).obj A) ⟶ (Const(J.over T)).obj A :=
    (constantRestrict (J.over T) J (Over.forget T)).inv.app A
  refine (terminalEquiv_restrict I t n x).symm.trans (Eq.trans ?_
    (along_precomp (toSlice J T) (freeUnit J T) (generator J T) i n (terminalEquiv I t n x)).symm)
  exact congrArg (fun a => along.{2} (toSlice J T) a i n (terminalEquiv I t n x))
    (generator_unit J T).symm

private def fromGenerator (J : GrothendieckTopology C) {T : C} (t : IsTerminal T) :
    (Const(J)).obj Z₁ ⟶ freeOn J T :=
  ((constantSheafAdj J Ab t).homEquiv _ _).symm (freeSection J T)

private theorem generator_cancel (J : GrothendieckTopology C) {T : C} (t : IsTerminal T) :
    fromGenerator J t ≫ generator J T = 𝟙 _ := by
  apply ((constantSheafAdj J Ab t).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, fromGenerator, Equiv.apply_symm_apply,
    constantSheafAdj_homEquiv_apply_eq]
  refine (freeSection_ofSection J T _).trans ?_
  exact (Category.comp_id _).symm

variable {D : Type 1} [Category.{0} D] {K : GrothendieckTopology D}
  (L : InjectiveResolution ((Const(K)).obj A)) {T : C} {U : D}
  (F : Sheaf J Ab ⥤ Sheaf K Ab) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (b : F.obj ((Const(J)).obj A) ≅ (Const(K)).obj A)
  (φ : (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ L.cocomplex)
  (c : freeOn K U ⟶ F.obj (freeOn J T))

private def cochainValue (i : ℕ) : (S(I,T)).X i ⟶ (S(L,U)).X i :=
  AddCommGrpCat.ofHom (show (S(I,T)).X i →+ (S(L,U)).X i from
    { toFun := fun x => value L U i (c ≫ F.map ((value I T i).symm x) ≫ φ.f i)
      map_zero' := by simp only [map_zero, Functor.map_zero, zero_comp, comp_zero]
      map_add' := by
        intros
        simp only [map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] })

private theorem cochainValue_apply (i : ℕ) (f : freeOn J T ⟶ I.cocomplex.X i) :
    cochainValue I L F φ c i (value I T i f) = value L U i (c ≫ F.map f ≫ φ.f i) := by
  change value L U i (c ≫ F.map ((value I T i).symm (value I T i f)) ≫ φ.f i) = _
  rw [AddEquiv.symm_apply_apply]

private def pullCochain : S(I,T) ⟶ S(L,U) where
  f := cochainValue I L F φ c
  comm' i j _ := by
    refine AddCommGrpCat.ext fun x => ?_
    obtain ⟨f,rfl⟩ := (value I T i).surjective x
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, ← diff, cochainValue_apply,
      cochainValue_apply, ← diff, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, φ.comm, Functor.mapHomologicalComplex_obj_d]

private theorem pull_rep (i : ℕ) (z : (S(I,T)).cycles i) :
    rep L U i (cyclesMap (pullCochain I L F φ c) i z) = c ≫ F.map (rep I T i z) ≫ φ.f i := by
  apply (value L U i).injective
  rw [← cochainValue_apply, rep, rep, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (cyclesMap_i (pullCochain I L F φ c) i) z

open ProperBetaBMS57.FiniteStage (reindex reindex_zero)
private theorem transport (hφ : F.map (I.ι.f 0) ≫ φ.f 0 = b.hom ≫ L.ι.f 0)
    (n : ℕ) (f : freeOn J T ⟶ I.cocomplex.X (n+1)) (hf : f ≫ I.cocomplex.d _ (n+2) = 0) :
    (Ext.mapExactFunctor.{2,2} F (I.extMk f _ rfl hf)).comp
      (Ext.mk₀ b.hom) (add_zero _) =
    L.extMk (F.map f ≫ φ.f (n+1)) (n+2) rfl (by
      rw [Category.assoc, φ.comm, Functor.mapHomologicalComplex_obj_d,
        ← Category.assoc, ← Functor.map_comp, hf, Functor.map_zero, zero_comp]) := by
  let e : (reindex b L).Hom L b.hom :=
    ⟨𝟙 L.cocomplex, by rw [id_f, reindex_zero, CochainComplex.single₀_map_f_zero]; exact Category.comp_id _⟩
  rw [Stacks.Cohomology.ModuleComparison.mapExactFunctor_extMk F I (reindex b L) φ
    (hφ.trans (reindex_zero b L).symm), InjectiveResolution.extMk_comp_mk₀ _ _ _ _ e]
  simp only [e, reindex, id_f, Category.comp_id]

private theorem pull_read (hφ : F.map (I.ι.f 0) ≫ φ.f 0 = b.hom ≫ L.ι.f 0)
    (n : ℕ) (x : (S(I,T)).homology n) :
    (comparison L U n).choose (homologyMap (pullCochain I L F φ c) n x) =
      along.{2} F c b.hom n ((comparison I T n).choose x) := by
  obtain ⟨z,rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((S(I,T)).homologyπ n)).mp inferInstance x
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply,
    (comparison L U n).choose_spec, (comparison I T n).choose_spec]
  cases n with
  | zero =>
    change Ext.mk₀ (lift L U _) = along F c b.hom _ (Ext.mk₀ (lift I T z))
    rw [along_mk₀]
    apply congrArg Ext.mk₀
    rw [← cancel_mono (L.ι.f 0), lift_ι, pull_rep, ← lift_ι I T, Functor.map_comp,
      Category.assoc, hφ, Category.assoc, Category.assoc]
  | succ n =>
    change L.extMk _ _ rfl (closed L U _ _) =
      ((Ext.mk₀ c).comp (Ext.mapExactFunctor F (I.extMk _ _ rfl (closed I T _ z)))
        (zero_add _)).comp (Ext.mk₀ b.hom) (add_zero _)
    rw [Ext.comp_assoc_of_third_deg_zero, transport I L F b φ hφ, L.mk₀_comp_extMk]
    simp only [pull_rep]

private theorem pull_terminal (t : IsTerminal T) (u : IsTerminal U)
    (hφ : F.map (I.ι.f 0) ≫ φ.f 0 = b.hom ≫ L.ι.f 0)
    (a : (Const(K)).obj Z₁ ⟶ F.obj ((Const(J)).obj Z₁))
    (hc : c ≫ F.map (generator J T) = generator K U ≫ a)
    (n : ℕ) (x : (S(I,T)).homology n) :
    terminalEquiv L u n (homologyMap (pullCochain I L F φ c) n x) =
      along.{2} F a b.hom n (terminalEquiv I t n x) := by
  have h := pull_read I L F b φ c hφ n x
  rw [terminal_read I t, terminal_read L u, along_precomp, hc] at h
  have e := congrArg (fun y : Ext.{2} (freeOn K U) ((Const(K)).obj A) n =>
    (Ext.mk₀ (fromGenerator K u)).comp y (zero_add _)) h
  dsimp only at e
  rw [Ext.mk₀_comp_mk₀_assoc, generator_cancel, Ext.mk₀_id_comp] at e
  refine e.trans ?_
  change (Ext.mk₀ (fromGenerator K u)).comp (((Ext.mk₀ (generator K U ≫ a)).comp
    (Ext.mapExactFunctor F (terminalEquiv I t n x)) (zero_add n)).comp (Ext.mk₀ b.hom)
    (add_zero n)) (zero_add n) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    ← Category.assoc, generator_cancel, Category.id_comp]
  rfl

/-- An actual cochain lift of the site pullback, for any two fixed resolutions. -/
theorem exists_site_pull (t : IsTerminal T) (u : IsTerminal U)
    (ν : C ⥤ D) [ν.IsContinuous J K] [PreservesFiniteLimits ν] [HasFiniteLimits C] :
    ∃ a : S(I,T) ⟶ S(L,U), ∀ n (x : (S(I,T)).homology n),
      terminalEquiv L u n (homologyMap a n x) =
        (siteMap J K ν t u n).app A (terminalEquiv I t n x) := by
  let R := ν.sheafPullback Ab J K
  let e := constantIso J K ν t u
  let d := e.app A
  obtain ⟨ψ,hψ⟩ := Stacks.Cohomology.ModuleComparison.exists_mapResolutionComparison R I (reindex d L)
  have hp : R.map (I.ι.f 0) ≫ ψ.f 0 = d.hom ≫ L.ι.f 0 := hψ.trans (reindex_zero d L)
  let m := generator K U ≫ e.inv.app Z₁ ≫ R.map (fromGenerator J t)
  have hm : m ≫ R.map (generator J T) = generator K U ≫ e.inv.app Z₁ := by
    unfold m
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, generator_cancel,
      CategoryTheory.Functor.map_id]
    exact congrArg (fun z => generator K U ≫ z) (Category.comp_id _)
  refine ⟨pullCochain I L R ψ m, fun n x => ?_⟩
  refine (pull_terminal I L R d ψ m t u hp (e.inv.app Z₁) hm n x).trans ?_
  exact ((siteMap_apply J K ν t u n A _).trans
    (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm).symm

end
end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
