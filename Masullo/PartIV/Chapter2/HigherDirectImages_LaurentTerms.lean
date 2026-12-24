module

public import Masullo.PartIV.Chapter2.HigherDirectImages_LaurentCompletion
import Masullo.PartIV.Chapter2.HigherDirectImages_LaurentTerms_Imports

/-! Complete III.4.4.2.2, p. 339 and III.4.4.3.3, p. 341. A criterion
for a flat scalar extension of normalized cochains to be a completion.
The regular sequence can be tested on the unnormalized rings. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Laurent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CochainComplex Masullo.ADIII Masullo.ADII.Scholze Masullo.ADII.Higher
open CochainComplex.DerivedExtensionScalars StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
open scoped TensorProduct Simplicial Pointwise
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
local notation "bc" => derivedBaseChangeFunctor

-- Reduce the cone of a morphism by the successive regular scalars.
-- The cone at the last step is zero, so the preceding ones are left
-- orthogonal to every derived complete complex.
section Regular
open DerivedComplete
variable {R : Type} [CommRing R] (t : R)

private def red : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (QuotSMulTop t M)
  map f := ModuleCat.ofHom (QuotSMulTop.map t f.hom)
  map_id M := ModuleCat.hom_ext (QuotSMulTop.map_id t M)
  map_comp f g := ModuleCat.hom_ext (QuotSMulTop.map_comp t g.hom f.hom)

private instance red_additive : (red t).Additive where
  map_add {_X _Y} {f g} := ModuleCat.hom_ext (map_add (QuotSMulTop.map t) f.hom g.hom)

private def projection : 𝟭 (ModuleCat.{0} R) ⟶ red t where
  app M := ModuleCat.ofHom (Submodule.mkQ (t • (⊤ : Submodule R M)))
  naturality _ _ _ := rfl

private theorem reduction_triangle (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) t) :
    let L := ((red t).mapHomologicalComplex (.up ℤ)).obj K
    ∃ (v : Q.obj K ⟶ Q.obj L) (w : Q.obj L ⟶ (Q.obj K)⟦(1 : ℤ)⟧),
      Triangle.mk (t • 𝟙 (Q.obj K)) v w ∈ distTriang _ := by
  intro L
  let p : K ⟶ L := { f := fun n => (projection t).app (K.X n)
                     comm' := fun i j _ => (projection t).naturality (K.d i j) }
  have ex (n) : Function.Exact (fun z : K.X n => t • z) (p.f n).hom := by
    intro z
    change (Submodule.Quotient.mk z : QuotSMulTop t (K.X n)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  have hz : (t • 𝟙 K) ≫ p = 0 := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun z => (ex n).apply_apply_eq_zero z)
  have hs : (ShortComplex.mk (t • 𝟙 K) p hz).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun n =>
      ModuleCat.shortComplex_shortExact _ (ex n) (hK n) (Submodule.mkQ_surjective _)
  have h := DerivedCategory.triangleOfSES_distinguished hs
  refine ⟨Q.map p, (DerivedCategory.triangleOfSES hs).mor₃, ?_⟩
  rw [← Q.map_id, ← Functor.map_smul]
  exact h

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
private theorem cone_regular (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hL : ∀ n, IsSMulRegular (L.X n) t) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) t := by
  apply (ModuleCat.mono_iff_injective (t • 𝟙 ((mappingCone f).X n))).mp
  constructor
  intro Z u v he
  have aux {Y : ModuleCat.{0} R} (p : (mappingCone f).X n ⟶ Y)
      (hy : IsSMulRegular Y t) : u ≫ p = v ≫ p := by
    have hm : Mono (t • 𝟙 Y) := (ModuleCat.mono_iff_injective _).mpr hy
    rw [← cancel_mono (t • 𝟙 Y)]
    have hp := congrArg (· ≫ p) he
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id] using hp
  exact mappingCone.ext_to f n (n+1) rfl (aux _ (hK _)) (aux _ (hL _))

private def tests {M N : ModuleCat.{0} R} (v : M ⟶ N) (l : List R) : Prop :=
  match l with
  | List.nil => IsIso v
  | List.cons a l => IsSMulRegular M a ∧ IsSMulRegular N a ∧ tests ((red a).map v) l

private theorem tests_orthogonal (l : List R) (E : DerivedCategory (ModuleCat.{0} R))
    (he : ∀ a ∈ l, IsDerivedCompleteAt E a)
    (hf : ∀ n, tests (f.f n) l) : IsLeftOrthogonalShifts E (Q.obj (mappingCone f)) := by
  induction l generalizing K L with
  | nil =>
    have : ∀ n, IsIso (f.f n) := hf
    have := HomologicalComplex.Hom.isIso_of_components f
    have hz : IsZero (Q.obj (mappingCone f)) :=
      (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished f)).mpr
        (inferInstanceAs (IsIso (Q.map f)))
    exact fun k φ => ((CategoryTheory.shiftFunctor _ k).map_isZero hz).eq_of_src _ _
  | cons a l ih =>
    have hh : ∀ n, IsSMulRegular (K.X n) a ∧ IsSMulRegular (L.X n) a ∧
        tests ((red a).map (f.f n)) l := hf
    obtain ⟨v,w,h⟩ := reduction_triangle a (mappingCone f)
      (cone_regular a f (fun n => (hh n).1) (fun n => (hh n).2.1))
    apply isLeftOrthogonalShifts_of_distTriang (he a (List.mem_cons_self ..)) h
    have hu := ih (((red a).mapHomologicalComplex (.up ℤ)).map f)
      (fun b hb => he b (List.mem_cons_of_mem _ hb)) (fun n => (hh n).2.2)
    let e := Q.mapIso (mappingCone.mapHomologicalComplexIso f (red a))
    intro k φ
    let d := (CategoryTheory.shiftFunctor _ k).mapIso e
    rw [← cancel_epi d.inv, comp_zero]
    exact hu k _

private theorem tests_universal (l : List R) (I : Ideal R)
    (hI : ∀ a ∈ l, a ∈ I)
    (hL : IsDerivedComplete I (Q.obj L))
    (hf : ∀ n, tests (f.f n) l) : Completes I (Q.map f) := by
  refine ⟨hL, fun E hE => ?_⟩
  have h := tests_orthogonal f l E (fun a ha => hE a (hI a ha)) hf
  let T := Q.mapTriangle.obj (mappingCone.triangle f)
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  change Function.Bijective fun g : T.obj₂ ⟶ E => T.mor₁ ≫ g
  refine ⟨fun g k e => ?_, fun g => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨j, hj⟩ := T.yoneda_exact₂ hT (g - k) (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr e)
    have hz : j = 0 := by
      rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app T.obj₃), comp_zero]
      exact h 0 _
    rw [hj,hz,comp_zero]
  · obtain ⟨j, hj⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang _ hT) g
      (h (-1) (T.invRotate.mor₁ ≫ g))
    exact ⟨j, hj.symm⟩

private theorem test_retract {M N P Q' : ModuleCat.{0} R} {v : M ⟶ N} {w : P ⟶ Q'}
    (l : List R) (i : M ⟶ P) (p : P ⟶ M) (j : N ⟶ Q') (q : Q' ⟶ N)
    (hi : i ≫ p = 𝟙 _) (hj : j ≫ q = 𝟙 _) (e : i ≫ w = v ≫ j) (d : w ≫ q = p ≫ v)
    (h : tests w l) : tests v l := by
  induction l generalizing M N P Q' with
  | nil =>
    have : IsIso w := h
    exact (show IsIso v from ⟨j ≫ inv w ≫ p,
      by rw [← Category.assoc, ← e, Category.assoc, IsIso.hom_inv_id_assoc, hi],
      by rw [Category.assoc, Category.assoc, ← d, IsIso.inv_hom_id_assoc, hj]⟩)
  | cons a l ih =>
    change IsSMulRegular P a ∧ IsSMulRegular Q' a ∧ _ at h
    change IsSMulRegular M a ∧ IsSMulRegular N a ∧ _
    have aux {U V : ModuleCat.{0} R} (k : U ⟶ V) (r : V ⟶ U) (hk : k ≫ r = 𝟙 _)
        (hv : IsSMulRegular V a) : IsSMulRegular U a := by
      have : Mono k := mono_of_mono_fac hk
      intro x y he
      apply (ModuleCat.mono_iff_injective k).mp this
      apply hv
      simpa only [map_smul] using congrArg k.hom he
    refine ⟨aux i p hi h.1, aux j q hj h.2.1, ih ((red a).map i) ((red a).map p)
      ((red a).map j) ((red a).map q) ?_ ?_ ?_ ?_ h.2.2⟩
    all_goals simp only [← Functor.map_comp, hi, hj, e, d]
    all_goals exact (red a).map_id _

private theorem test_zero {M N : ModuleCat.{0} R} (v : M ⟶ N) (l : List R)
    (h : IsZero M) (k : IsZero N) : tests v l := by
  induction l generalizing M N with
  | nil => exact (show IsIso v from ⟨0, h.eq_of_src _ _, k.eq_of_src _ _⟩)
  | cons a l ih =>
    exact ⟨fun _ _ _ => (ModuleCat.isZero_iff_subsingleton.mp h).elim _ _,
      fun _ _ _ => (ModuleCat.isZero_iff_subsingleton.mp k).elim _ _,
      ih _ ((red a).map_isZero h) ((red a).map_isZero k)⟩
end Regular

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private def cmp (f : A →+* B) : Q ⋙ bc f ⟶
    (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ) ⋙ Q :=
  (derivedExtensionScalarsGeneral.{0,0,0} f).comparison

-- Adapt the adjunction argument of HigherDirectImages_Reduction to general composites.
private theorem ordinary_derived (f : A →+* B)
    {X : CochainComplex (ModuleCat.{0} A) ℤ} {Y : CochainComplex (ModuleCat.{0} B) ℤ}
    (u : X ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj Y)
    (k : (bc f).obj (Q.obj X) ⟶ Q.obj Y)
    (hk : (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv _ _ k ≫
        (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ = Q.map u) :
    k = (cmp f).app X ≫
      Q.map ((((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).homEquiv
        X Y).symm u) := by
  let T := derivedExtensionScalarsGeneral.{0,0,0} f
  let S := ModuleCat.restrictScalars.{0} f
  let adj := (ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)
  let v := (adj.homEquiv X Y).symm u
  have hu : T.adjunction.unit.app (Q.obj X) ≫ S.mapDerivedCategory.map ((cmp f).app X) =
      Q.map (adj.unit.app X) ≫ S.mapDerivedCategoryFactors.inv.app _ :=
    @derivedExtensionScalarsAdjunction_unit_app.{0,0,0} A B _ _ f _ _ T.functor T.comparison T.isLeftDerived X
  apply (T.adjunction.homEquiv (Q.obj X) (Q.obj Y)).injective
  apply (cancel_mono (S.mapDerivedCategoryFactors.hom.app Y)).mp
  refine hk.trans ?_
  change Q.map u = (T.adjunction.unit.app _ ≫ S.mapDerivedCategory.map
    ((cmp f).app X ≫ Q.map v)) ≫ _
  have hn : S.mapDerivedCategory.map (Q.map v) ≫ S.mapDerivedCategoryFactors.hom.app Y =
      S.mapDerivedCategoryFactors.hom.app _ ≫
        Q.map ((S.mapHomologicalComplex (.up ℤ)).map v) :=
    S.mapDerivedCategoryFactors.hom.naturality v
  erw [S.mapDerivedCategory.map_comp, Category.assoc, Category.assoc, hn, ← Category.assoc, hu,
    Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp]
  exact congrArg Q.map ((adj.homEquiv X Y).apply_symm_apply u).symm
variable (f : A →+* B)
private theorem transposed (g : B →+* C)
    {P : CochainComplex (ModuleCat.{0} A) ℤ} {L : CochainComplex (ModuleCat.{0} B) ℤ}
    {M : CochainComplex (ModuleCat.{0} C) ℤ}
    (p : ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P ⟶ L)
    (v : ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).obj L ⟶ M)
    (w : ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).obj P ⟶ M)
    (h : ∀ (n : ℤ) (z : P.X n),
      (((ModuleCat.extendRestrictScalarsAdj (g.comp f)).mapHomologicalComplex
        (.up ℤ)).homEquiv _ _ w).f n z =
        (((ModuleCat.extendRestrictScalarsAdj g).mapHomologicalComplex
        (.up ℤ)).homEquiv _ _ v).f n
          ((((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex
            (.up ℤ)).homEquiv _ _ p).f n z)) :
    (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
      (.up ℤ)).hom.app P ≫ w =
      ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).map p ≫ v := by
  let e := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
      (.up ℤ)).app P
  apply (cancel_epi e.inv).mp
  change e.inv ≫ e.hom ≫ w = _
  rw [Iso.inv_hom_id_assoc]
  apply (((ModuleCat.extendRestrictScalarsAdj (g.comp f)).mapHomologicalComplex
      (.up ℤ)).homEquiv P M).injective
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine (h n z).trans ?_
  have ha := ModuleCat.extendScalarsComp_hom_app_one_tmul f g (P.X n) z
  exact congrArg (fun y => (v.f n) (((ModuleCat.extendScalars g).map (p.f n)) y)) ha.symm

private theorem comp_rule (g : B →+* C)
    {P : CochainComplex (ModuleCat.{0} A) ℤ} {L : CochainComplex (ModuleCat.{0} B) ℤ}
    {M : CochainComplex (ModuleCat.{0} C) ℤ}
    (p : ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P ⟶ L)
    (v : ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).obj L ⟶ M)
    (w : ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).obj P ⟶ M)
    (h : (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
      (.up ℤ)).hom.app P ≫ w =
      ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).map p ≫ v) :
    (bc g).map ((cmp f).app P ≫ Q.map p) ≫ (cmp g).app L ≫ Q.map v =
      (derivedExtensionScalarsCompIsoGeneral f g).hom.app (Q.obj P) ≫ (cmp (g.comp f)).app P ≫ Q.map w := by
  have hc : (bc g).map ((cmp f).app P) ≫
        (cmp g).app (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P) ≫
        Q.map ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
          (.up ℤ)).hom.app P) =
      (derivedExtensionScalarsCompIsoGeneral f g).hom.app (Q.obj P) ≫ (cmp (g.comp f)).app P := by
    exact (derivedExtensionScalarsCompIsoGeneral_hom_app_comp_comparison f g P).symm
  have hn : (bc g).map (Q.map p) ≫ (cmp g).app L =
      (cmp g).app _ ≫ Q.map (((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).map p) :=
    (cmp g).naturality p
  erw [(bc g).map_comp, Category.assoc, ← Category.assoc _ ((cmp g).app L), hn,
    ← Category.assoc ((derivedExtensionScalarsCompIsoGeneral f g).hom.app _), ← hc]
  erw [Category.assoc, Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp, h]
  rfl
end

section
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
variable {X : SimplexCategory ⥤ CommAlgCat.{0} R} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
    {Z : SimplexCategory ⥤ CommAlgCat.{0} C}
variable {f : R →+* B} {g : B →+* C}
variable {u : ∀ a, X.obj a →+* Y.obj a} {v : ∀ a, Y.obj a →+* Z.obj a}
    {w : ∀ a, X.obj a →+* Z.obj a}

open Reduction (readTerm_inj readTerm_map)
private theorem comp_rule_normalized (U : NormalizedMap f X Y u) (V : NormalizedMap g Y Z v)
    (W : NormalizedMap (g.comp f) X Z w)
    (hw : ∀ a z, w a z = v a (u a z)) :
    (bc g).map U.derived ≫ V.derived =
      (derivedExtensionScalarsCompIsoGeneral f g).hom.app (Q.obj (prismCochains X)) ≫ W.derived := by
  rw [ordinary_derived f U.chain _ U.adjoint, ordinary_derived g V.chain _ V.adjoint,
    ordinary_derived (g.comp f) W.chain _ W.adjoint]
  apply comp_rule
  apply transposed
  intro a z
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases ha : 0 ≤ a
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le ha
    apply readTerm_inj (X := Z) n
    exact (readTerm_map W n z).trans ((hw _ _).trans
      ((congrArg (v ⦋n⦌) (readTerm_map U n z)).symm.trans (readTerm_map V _ _).symm))
  · have hz : IsZero ((prismCochains Z).X a) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by
        rw [ComplexShape.embeddingUpNat_f]; omega)
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _

/-- The units on cohomology compose when the ring maps on cosimplicial terms compose. -/
public theorem normalized_trans (U : NormalizedMap f X Y u) (V : NormalizedMap g Y Z v)
    (W : NormalizedMap (g.comp f) X Z w) (hw : ∀ a z, w a z = v a (u a z))
    (i : ℤ) (m : coh (Q.obj (prismCochains X)) i) :
    cohomologyUnit g V.derived i (cohomologyUnit f U.derived i m) =
      cohomologyUnit (g.comp f) W.derived i m :=
  unit_trans f g _ _ _ (comp_rule_normalized U V W hw) i m

end

section
variable {A B : Type} [CommRing A] [CommRing B]
section
open RelativeTotal AlgebraicTopology DoldKan SimplexCategory
variable (X : CosimplicialObject (ModuleCat.{0} A))

-- Dold–Kan projection as in RelativeTotal.Normalize.
private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop
private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ term X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : term X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (term X n) ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (term X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_term X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

end

local notation "Mod[" X "]" => Functor.obj (RelativeAlgebra.modules _) X
private theorem pcs (X : SimplexCategory ⥤ CommAlgCat.{0} A) (n : ℕ) :
    ∃ (i : (prismCochains X).X (n : ℤ) ⟶ Mod[X].obj ⦋n⦌) (p : _ ⟶ (prismCochains X).X (n : ℤ)),
      i ≫ p = 𝟙 _ ∧ p ≫ i = project Mod[X] n ∧ ∀ z, i z = Reduction.readTerm X n z := by
  let e := ((RelativeAlgebra.cochains A).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let i := ModuleCat.ofHom (RelativeTotal.term Mod[X] n).subtype
  let p := ModuleCat.ofHom ((project Mod[X] n).hom.codRestrict _ (project_mem Mod[X] n))
  have hi : i ≫ p = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (project_fixed Mod[X] n z))
  exact ⟨e.hom ≫ i, p ≫ e.inv, by erw [Category.assoc, ← Category.assoc i, hi, Category.id_comp,
    Iso.hom_inv_id], by erw [Category.assoc,Iso.inv_hom_id_assoc]; rfl,
    fun z => (RelativeTotal.inclusion_val _ n (e.hom z)).symm⟩

open AlgebraicTopology DoldKan
private theorem retract {M N : ModuleCat.{0} A} (i : M ⟶ N) (p : N ⟶ M) (hi : i ≫ p = 𝟙 M)
    {I : Ideal A} (hN : IsDerivedCompleteModule I N) : IsDerivedCompleteModule I M := by
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at hN ⊢
  intro f hf
  constructor
  · intro x y h
    have he : (fun n => i (x n)) = (fun n => i (y n)) := by
      apply (hN f hf).1
      funext n
      simpa only [map_sub,map_smul] using congrArg i.hom (congrFun h n)
    funext n
    exact (show p (i (x n)) = x n from ConcreteCategory.congr_hom hi _).symm.trans
      ((congrArg p (congrFun he n)).trans (ConcreteCategory.congr_hom hi _))
  · intro b
    obtain ⟨x,hx⟩ := (hN f hf).2 (fun n => i (b n))
    refine ⟨fun n => p (x n),?_⟩
    funext n
    simpa only [map_sub,map_smul] using (congrArg p.hom (congrFun hx n)).trans
      (show p (i (b n)) = b n from ConcreteCategory.congr_hom hi _)
private theorem normalized_complete (I : Ideal A) (X : SimplexCategory ⥤ CommAlgCat.{0} A)
    (h : ∀ a, IsAdicComplete (I.map (algebraMap A (X.obj a))) (X.obj a)) :
    IsDerivedComplete I (Q.obj (prismCochains X)) := by
  have hP (m : ℤ) : IsDerivedCompleteModule I ((prismCochains X).X m) := by
    by_cases hm : 0 ≤ m
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨i,p,hi,_⟩ := pcs X n
      exact retract _ _ hi
        ((isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective
          A I (X.obj ⦋n⦌)).1 ((IsAdicComplete.map_algebraMap_iff («S» := X.obj ⦋n⦌) I _).mp (h _)))
    have hX : IsZero ((prismCochains X).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    have := ModuleCat.isZero_iff_subsingleton.mp hX
    exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology _ hP i).of_iso
    ((DerivedCategory.homologyFunctorFactors _ i).app _).symm

-- The comparison proof from StacksFrontier.Homology.Tor.FlatExtendRestrictCounitComplex.
private theorem cmp_flat (f : A →+* B) (hf : f.Flat)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) : IsIso ((cmp f).app P) := by
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{0,0,0} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} f).isLeftAdjoint
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{0,0,0} f) := by
    intro K L φ hφ
    have : QuasiIso φ := hφ
    change IsIso (DerivedCategory.Q.map
      ((ModuleCat.extendScalars.{0,0,0} f).mapHomologicalComplex (ComplexShape.up ℤ) |>.map φ))
    infer_instance
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hF
  exact (inferInstanceAs (IsIso (D.comparison.app P)))

variable {X : SimplexCategory ⥤ CommAlgCat.{0} A} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
    {f : A →+* B} {u : ∀ a, X.obj a →+* Y.obj a}
local notation "E" => ModuleCat.extendScalars
local notation "Adj" => ModuleCat.extendRestrictScalarsAdj

private theorem pr_nat (w : ∀ a, (E f).obj (Mod[X].obj a) ⟶ Mod[Y].obj a)
    (hw : ∀ a z, ((Adj f).homEquiv _ _ (w a)) z = u a z)
    (hu : ∀ {a b} (g : a ⟶ b) (z : X.obj a), Y.map g (u a z) = u b (X.map g z))
    (n : ℕ) :
    (E f).map (project Mod[X] n) ≫ w ⦋n⦌ = w ⦋n⦌ ≫ project Mod[Y] n := by
  let q : (Mod[X] ⋙ E f) ⟶ Mod[Y] :=
    { app := w
      naturality := by
        intro a b g
        apply ((Adj f).homEquiv _ _).injective
        change (Adj f).homEquiv _ _ ((E f).map _ ≫ w b) = _
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact (hw b _).trans ((hu g z).symm.trans (congrArg (Y.map g) (hw a z).symm)) }
  have h : project (Mod[X] ⋙ E f) n = (E f).map (project Mod[X] n) :=
    congrArg Quiver.Hom.unop (map_PInfty_f (E f).op (Mod[X]).op n)
  rw [← h]
  exact congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op q))

private theorem norm_test (l : List B) (U : NormalizedMap f X Y u)
    (w : ∀ a, (E f).obj (Mod[X].obj a) ⟶ Mod[Y].obj a)
    (hw : ∀ a z, ((Adj f).homEquiv _ _ (w a)) z = u a z)
    (hu : ∀ {a b} (g : a ⟶ b) (z : X.obj a), Y.map g (u a z) = u b (X.map g z))
    (ht : ∀ a, tests (w a) l)
    (m : ℤ) :
    tests ((((Adj f).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm U.chain |>.f m) l := by
  let adj := (Adj f).mapHomologicalComplex (.up ℤ)
  let k := (adj.homEquiv _ _).symm U.chain
  by_cases hm : 0 ≤ m
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨i,p,hi,hi',hi''⟩ := pcs X n
    obtain ⟨j,q,hj,hj',hj''⟩ := pcs Y n
    have he : (E f).map i ≫ w ⦋n⦌ = k.f n ≫ j := by
      apply ((Adj f).homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
      have h : (Adj f).homEquiv _ _ (k.f n) = U.chain.f n :=
        congrArg (fun y => y.f (n : ℤ)) ((adj.homEquiv _ _).apply_symm_apply U.chain)
      rw [h]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (hw _ _).trans ((congrArg (u _) (hi'' z)).trans
        ((Reduction.readTerm_map U n z).symm.trans (hj'' _).symm))
    refine test_retract l ((E f).map i) ((E f).map p) j q ?_ hj he ?_ (ht ⦋n⦌)
    · rw [← Functor.map_comp, hi]
      exact (E f).map_id _
    · have : Mono j := mono_of_mono_fac hj
      rw [← cancel_mono j, Category.assoc, hj', ← pr_nat w hw hu, ← hi', Functor.map_comp,
        Category.assoc, he, Category.assoc]
  · have hX : IsZero ((prismCochains X).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    exact test_zero _ _ ((E f).map_isZero hX)
      (HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega))

/-- A term map becomes invertible after successive reductions by the given
sequence, which acts regularly at each step on both source and target. -/
public def passes {M N : ModuleCat.{0} B} (w : M ⟶ N) (l : List B) : Prop :=
  tests w l

/-- The completed extension criterion on the unnormalized cosimplicial terms. -/
public theorem completes_normalized (l : List B) (I : Ideal B) (hi : ∀ b ∈ l, b ∈ I)
    (U : NormalizedMap f X Y u) (hf : f.Flat)
    (hu : ∀ {a b} (g : a ⟶ b) (z : X.obj a), Y.map g (u a z) = u b (X.map g z))
    (hc : ∀ a, IsAdicComplete (I.map (algebraMap B (Y.obj a))) (Y.obj a))
    (hw : ∀ a, ∃ w : (E f).obj (ModuleCat.of A (X.obj a)) ⟶ ModuleCat.of B (Y.obj a),
      (∀ z, ((Adj f).homEquiv _ _ w) z = u a z) ∧ passes w l) :
    Completes I U.derived := by
  choose w h h' using hw
  rw [ordinary_derived f U.chain _ U.adjoint]
  have := cmp_flat f hf (prismCochains X)
  exact before_iso (asIso _) (tests_universal _ l I hi (normalized_complete I Y hc)
    (norm_test l U w h hu h'))

end

section
variable {B : Type} [CommRing B] (p t : B)
variable {M N : ModuleCat.{0} B}
private theorem iso_test {X Y : ModuleCat.{0} B} (v : X ⟶ Y)
    (i : M ⟶ X) (j : N ⟶ Y) (w : M ⟶ N)
    (h : ∀ x, v (i x) = j (w x))
    (hi : Function.Surjective i) (hj : Function.Surjective j)
    (hk : ∀ x, j (w x) = 0 → i x = 0)
    (hs : ∀ y, ∃ x, j (y - w x) = 0) : IsIso v := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero v.hom).mpr ?_, fun y => ?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := hi z
    exact hk _ ((h _).symm.trans hz)
  · obtain ⟨y,rfl⟩ := hj y
    obtain ⟨x,hx⟩ := hs y
    rw [map_sub, sub_eq_zero] at hx
    exact ⟨i x,(h x).trans hx.symm⟩

private theorem sur (M : ModuleCat.{0} B) : Function.Surjective ((projection p).app M) :=
  Submodule.mkQ_surjective _

variable {R T : Type} [CommRing R] [CommRing T] [Algebra B R] [Algebra B T]
local notation "pr[" R "]" => NatTrans.app (projection p) (ModuleCat.of B R)
local notation "pair[" R "]" => CategoryStruct.comp pr[R]
  (NatTrans.app (projection t) (Functor.obj (red p) (ModuleCat.of B R)))

private theorem single_zero (x : R) :
    pr[R] x = 0 ↔ algebraMap B R p ∣ x := by
  change (Submodule.Quotient.mk x : QuotSMulTop p R) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Algebra.smul_def, dvd_def, eq_comm]

private theorem second_regular
    (h : ∀ z : R, algebraMap B R p ∣ algebraMap B R t * z → algebraMap B R p ∣ z) :
    IsSMulRegular ((red p).obj (ModuleCat.of B R)) t := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨x,rfl⟩ := (show ∃ x : R, pr[R] x = z from sur p (ModuleCat.of B R) z)
  rw [← map_smul, single_zero] at hz
  exact (single_zero p x).mpr (h x (by rw [← Algebra.smul_def]; exact hz))

private theorem pair_zero (x : R) :
    pair[R] x = 0 ↔ x ∈ Ideal.span {algebraMap B R p, algebraMap B R t} := by
  change (Submodule.Quotient.mk (pr[R] x) : QuotSMulTop t ((red p).obj (ModuleCat.of B R))) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_pair]
  constructor
  · rintro ⟨z, -, hz⟩
    obtain ⟨y,rfl⟩ := (show ∃ y : R, pr[R] y = z from sur p (ModuleCat.of B R) z)
    have he : pr[R] (x - t • y) = 0 := by rw [map_sub, map_smul, hz, sub_self]
    obtain ⟨u,hu⟩ := (single_zero p _).mp he
    exact ⟨u,y,by rw [mul_comm u, mul_comm y, ← hu, Algebra.smul_def, sub_add_cancel]⟩
  · rintro ⟨a,b,rfl⟩
    have ha := (single_zero p _).mpr (dvd_mul_left (algebraMap B R p) a)
    refine ⟨pr[R] b, Submodule.mem_top, ?_⟩
    rw [map_add, ha, zero_add, ← map_smul]
    exact congrArg pr[R] ((Algebra.smul_def t b).trans (mul_comm _ _))

/-- Test one scalar using divisibility in the two algebras. -/
public theorem passes_one (w : ModuleCat.of B R ⟶ ModuleCat.of B T)
    (h : IsSMulRegular R (algebraMap B R p)) (h' : IsSMulRegular T (algebraMap B T p))
    (hk : ∀ x : R, algebraMap B T p ∣ w x → algebraMap B R p ∣ x)
    (hs : ∀ y : T, ∃ x : R, algebraMap B T p ∣ y - w x) : passes w [p] := by
  refine ⟨(isSMulRegular_algebraMap_iff R).mp h, (isSMulRegular_algebraMap_iff T).mp h',
    iso_test _ pr[R] pr[T] w (fun _ => rfl) (sur _ _) (sur _ _) ?_ ?_⟩
  · exact fun x e => (single_zero p _).mpr (hk _ ((single_zero p _).mp e))
  · exact fun y => (hs y).imp fun _ e => (single_zero p _).mpr e

/-- Test a pair by cancellation and comparison modulo the generated ideal. -/
public theorem passes_pair (w : ModuleCat.of B R ⟶ ModuleCat.of B T)
    (h : IsSMulRegular R (algebraMap B R p)) (h' : IsSMulRegular T (algebraMap B T p))
    (k : ∀ z : R, algebraMap B R p ∣ algebraMap B R t * z → algebraMap B R p ∣ z)
    (k' : ∀ z : T, algebraMap B T p ∣ algebraMap B T t * z → algebraMap B T p ∣ z)
    (hk : ∀ x : R, w x ∈ Ideal.span {algebraMap B T p, algebraMap B T t} →
      x ∈ Ideal.span {algebraMap B R p, algebraMap B R t})
    (hs : ∀ y : T, ∃ x : R, y - w x ∈ Ideal.span {algebraMap B T p, algebraMap B T t}) :
    passes w [p,t] := by
  refine ⟨(isSMulRegular_algebraMap_iff R).mp h, (isSMulRegular_algebraMap_iff T).mp h',
    second_regular p t k, second_regular p t k',
    iso_test _ pair[R] pair[T] w (fun _ => rfl)
      ((sur t _).comp (sur p _)) ((sur t _).comp (sur p _)) ?_ ?_⟩
  · exact fun x e => (pair_zero p t _).mpr (hk _ ((pair_zero p t _).mp e))
  · exact fun y => (hs y).imp fun _ e => (pair_zero p t _).mpr e
end

end Masullo.PartIV.Shtukas.DirectImage.Laurent
