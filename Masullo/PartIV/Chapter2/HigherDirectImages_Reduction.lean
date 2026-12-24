module

public import Masullo.PartIV.Chapter2.FixedVectorRank
import Masullo.PartIV.Chapter2.HigherDirectImages_Reduction_Imports

/-! Complete IV.2.5.2–3, pp. 424–426. Derived reduction of normalized cochains.

Use the Dold–Kan projection to lift normalized elements, then compare the quotient
with a flat resolution. Composition of adjoints gives the Frobenius square. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Reduction

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Limits
open CochainComplex.DerivedExtensionScalars
open StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
local notation "bc" => derivedBaseChangeFunctor
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def cmp (f : A →+* B) : Q ⋙ bc f ⟶
    (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ) ⋙ Q :=
  (derivedExtensionScalarsGeneral.{0,0,0} f).comparison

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
private theorem ordinary_unit_exact {R V : Type} [CommRing R] [CommRing V] (f : R →+* V)
    (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (M : ModuleCat.{0} R) :
    Function.Exact (fun z : M => t • z) ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom := by
  let : Algebra R V := f.toAlgebra
  intro z
  change TensorProduct.mk R V M 1 z = 0 ↔ ∃ y : M, t • y = z
  rw [← LinearMap.mem_ker, MilnorPatching.ker_tensorProductMk_of_surjective f hf, ht,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- The cone of multiplication by a regular element computes ordinary reduction. -/
public theorem reduction_shortExact {R V : Type} [CommRing R] [IsDomain R] [CommRing V]
    (f : R →+* V) (hf : Function.Surjective f) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (P : CochainComplex (ModuleCat.{0} R) ℤ) (hp : ∀ j, IsSMulRegular (P.X j) t) :
    let u := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).unit.app P
    ∃ h : (t • 𝟙 P) ≫ u = 0, (ShortComplex.mk (t • 𝟙 P) u h).ShortExact := by
  intro u
  have eq : (t • 𝟙 P) ≫ u = 0 := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => (ordinary_unit_exact f hf t ht (P.X j)).apply_apply_eq_zero z
  refine ⟨eq, (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j => ?_⟩
  let : Algebra R V := f.toAlgebra
  exact ModuleCat.shortComplex_shortExact _ (ordinary_unit_exact f hf t ht (P.X j))
    (hp j) (TensorProduct.mk_surjective R (P.X j) V hf)

private theorem isIso_reduction [IsDomain A] (f : A →+* B) (hf : Function.Surjective f)
    (t : A) (ht : RingHom.ker f = Ideal.span {t}) (ht0 : t ≠ 0)
    {X : CochainComplex (ModuleCat.{0} A) ℤ} {Y : CochainComplex (ModuleCat.{0} B) ℤ}
    (u : X ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj Y)
    (k : (bc f).obj (Q.obj X) ⟶ Q.obj Y)
    (hk : (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv _ _ k ≫
        (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ = Q.map u)
    (hz : (t • 𝟙 X) ≫ u = 0) (hs : (ShortComplex.mk (t • 𝟙 X) u hz).ShortExact) :
    IsIso k := by
  obtain ⟨P, l, hkf, hp, hl, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} X
  let S := ModuleCat.restrictScalars.{0} f
  let adj := (ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)
  let v := (adj.homEquiv P Y).symm (l ≫ u)
  have h : (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv _ _
      ((bc f).map (Q.map l) ≫ k) ≫ S.mapDerivedCategoryFactors.hom.app Y = Q.map (l ≫ u) := by
    erw [Adjunction.homEquiv_naturality_left, Category.assoc, hk, Q.map_comp]
  have he : (bc f).map (Q.map l) ≫ k = (cmp f).app P ≫ Q.map v :=
    ordinary_derived f (l ≫ u) _ h
  have h₁ : IsIso ((cmp f).app P) :=
    (derivedExtensionScalarsGeneral.{0,0,0} f).comparison_isIso_of_kFlat _ hkf
  obtain ⟨hP, hsP⟩ := reduction_shortExact f hf t ht P (fun j ↦ by
    have := hp j
    exact smul_right_injective (P.X j) ht0)
  let α : ShortComplex.mk (t • 𝟙 P) (adj.unit.app P) hP ⟶ ShortComplex.mk (t • 𝟙 X) u hz :=
    { τ₁ := l, τ₂ := l, τ₃ := (S.mapHomologicalComplex (.up ℤ)).map v
      comm₁₂ := by
        change l ≫ (t • 𝟙 X) = (t • 𝟙 P) ≫ l
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := ((adj.homEquiv P Y).apply_symm_apply (l ≫ u)).symm }
  have h₂ : QuasiIso v := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology v S).mp
    (HomologicalComplex.HomologySequence.quasiIso_τ₃ α hsP hs hl hl)
  have : IsIso ((bc f).map (Q.map l) ≫ k) := he.symm ▸ inferInstanceAs (IsIso ((cmp f).app P ≫ Q.map v))
  exact IsIso.of_isIso_comp_left ((bc f).map (Q.map l)) k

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

/-- Normalized cochains are a direct summand of the cosimplicial terms. -/
public theorem term_retract (n : ℕ) : ∃ (i : ModuleCat.of A (term X n) ⟶ X.obj ⦋n⦌)
    (p : X.obj ⦋n⦌ ⟶ ModuleCat.of A (term X n)), i ≫ p = 𝟙 _ := by
  exact ⟨ModuleCat.ofHom (term X n).subtype, ModuleCat.ofHom
    ((project X n).hom.codRestrict _ (project_mem X n)),
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (project_fixed X n z))⟩

private theorem project_lift {Y : CosimplicialObject (ModuleCat.{0} A)}
    (q : X ⟶ Y) (n : ℕ) (h : Function.Surjective (q.app ⦋n⦌))
    (z : term Y n) : ∃ y : term X n, q.app ⦋n⦌ y.val = z.val := by
  obtain ⟨x,hx⟩ := h z.val
  refine ⟨⟨project X n x,project_mem X n x⟩, ?_⟩
  have hn : project X n ≫ q.app ⦋n⦌ = q.app ⦋n⦌ ≫ project Y n :=
    congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op q))
  exact (ConcreteCategory.congr_hom hn x).trans
    ((congrArg (project Y n) hx).trans (project_fixed Y n z))
end

open RelativeTotal

private theorem term_exact {X Y : CosimplicialObject (ModuleCat.{0} A)}
    (q : X ⟶ Y) (t : A) (ht : ∀ a, IsSMulRegular (X.obj a) t)
    (he : ∀ a, Function.Exact (fun z : X.obj a => t • z) (q.app a))
    (hs : ∀ a, Function.Surjective (q.app a)) (n : ℕ)
    {M N : ModuleCat.{0} A} (u : M ⟶ N) (i : M ≃ₗ[A] (term X n))
    (j : N ≃ₗ[A] (term Y n)) (hu : ∀ z, (j (u z)).val = q.app ⦋n⦌ (i z).val) :
    Function.Exact (fun z : M => t • z) u ∧ IsSMulRegular M t ∧ Function.Surjective u := by
  have mem (y : X.obj ⦋n⦌) (hy : t • y ∈ term X n) : y ∈ term X n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      apply (mem_term X n y).mpr
      intro k
      apply ht ⦋n⦌
      dsimp only
      rw [smul_zero, ← map_smul]
      exact (mem_term X n _).mp hy k
  refine ⟨fun z => ?_, ?_, ?_⟩
  · constructor
    · intro hz
      have hv : q.app ⦋n⦌ (i z).val = 0 := by rw [← hu, hz, map_zero]; rfl
      obtain ⟨y,hy⟩ := (he _ _).mp hv
      dsimp only at hy
      let w : term X n := ⟨y, mem y (hy.symm ▸ (i z).property)⟩
      refine ⟨i.symm w, i.injective ?_⟩
      rw [map_smul, i.apply_symm_apply]
      exact Subtype.ext hy
    · rintro ⟨w, rfl⟩
      apply j.injective
      rw [map_zero]
      apply Subtype.ext
      rw [hu, map_smul]
      exact (he _ _).mpr ⟨(i w).val, rfl⟩
  · intro z w h
    apply i.injective
    apply Subtype.ext
    apply ht ⦋n⦌
    change (t • i z).val = (t • i w).val
    dsimp only at h
    rw [← map_smul, ← map_smul, h]
  · intro w
    obtain ⟨z, hz⟩ := project_lift X q n (hs _) (j w)
    refine ⟨i.symm z, j.injective (Subtype.ext ?_)⟩
    rw [hu, i.apply_symm_apply, hz]

variable {f : A →+* B} {X : SimplexCategory ⥤ CommAlgCat.{0} A}
    {Y : SimplexCategory ⥤ CommAlgCat.{0} B} {q : ∀ a, X.obj a →+* Y.obj a}

private theorem degree_exact (U : NormalizedMap f X Y q) (t : A)
    (hbase : ∀ a r, q a (algebraMap A _ r) = algebraMap B _ (f r))
    (hn : ∀ {a b} (g : a ⟶ b) z, Y.map g (q a z) = q b (X.map g z))
    (ht : ∀ a, IsSMulRegular (X.obj a) t)
    (he : ∀ a, Function.Exact (fun z : X.obj a => t • z) (q a))
    (hs : ∀ a, Function.Surjective (q a)) (n : ℕ) :
    Function.Exact (fun z : (prismCochains X).X (n : ℤ) => t • z) (U.chain.f n) ∧
    IsSMulRegular ((prismCochains X).X (n : ℤ)) t ∧ Function.Surjective (U.chain.f n) := by
  let S := ModuleCat.restrictScalars.{0} f
  let X' := (RelativeAlgebra.modules A).obj X
  let Y' := (RelativeAlgebra.modules B).obj Y ⋙ S
  have hsm (a) (r : A) (z : X.obj a) : q a (r • z) = f r • q a z := by
    simp only [Algebra.smul_def, map_mul, hbase]
  let p : X' ⟶ Y' :=
    { app := fun a => ModuleCat.ofHom (X := X'.obj a) (Y := Y'.obj a)
        { toFun := q a
          map_add' := map_add _
          map_smul' := fun r z => hsm a r z }
      naturality := fun a b g => ModuleCat.hom_ext (LinearMap.ext fun z => (hn g z).symm) }
  let e := ((RelativeAlgebra.cochains A).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let e' := ((RelativeAlgebra.cochains B).obj Y).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let i : (prismCochains X).X (n : ℤ) ≃ₗ[A] (term X' n) := e.toLinearEquiv
  have conv : ∀ z : term ((RelativeAlgebra.modules B).obj Y) n, z.val ∈ term Y' n := by
    cases n with
    | zero => exact fun _ => trivial
    | succ n => exact fun z => (mem_term Y' n _).mpr ((mem_term ((RelativeAlgebra.modules B).obj Y) n _).mp z.property)
  have back : ∀ z : term Y' n, z.val ∈ term ((RelativeAlgebra.modules B).obj Y) n := by
    cases n with
    | zero => exact fun _ => trivial
    | succ n => exact fun z => (mem_term ((RelativeAlgebra.modules B).obj Y) n _).mpr ((mem_term Y' n _).mp z.property)
  let j : S.obj ((prismCochains Y).X (n : ℤ)) ≃ₗ[A] (term Y' n) :=
    { toFun := fun z => ⟨_, conv (e'.hom z)⟩
      invFun := fun z => e'.inv ⟨_, back z⟩
      left_inv := fun z => ModuleCat.inv_hom_apply e' z
      right_inv := fun z => Subtype.ext (congrArg (fun a : term ((RelativeAlgebra.modules B).obj Y) n => a.val)
        (ModuleCat.hom_inv_apply e' ⟨_, back z⟩))
      map_add' := fun z w => Subtype.ext (congrArg (fun a : term ((RelativeAlgebra.modules B).obj Y) n => a.val) (map_add e'.hom.hom z w))
      map_smul' := fun r z => Subtype.ext (congrArg (fun a : term ((RelativeAlgebra.modules B).obj Y) n => a.val) (map_smul e'.hom.hom (f r) z)) }
  apply term_exact p t ht he hs n (U.chain.f n) i j
  intro z
  have h := U.onTerms n (e.hom z)
  have h' := (congrArg (fun w => ((inclusion B).app ((RelativeAlgebra.modules B).obj Y)).f n
    (e'.hom (U.chain.f n w))) (ModuleCat.inv_hom_apply e z).symm).trans h
  exact (inclusion_val ((RelativeAlgebra.modules B).obj Y) n (e'.hom (U.chain.f n z))).symm.trans
    (h'.trans (congrArg (q ⦋n⦌) (inclusion_val X' n (i z))))

private theorem normalized_iso [IsDomain A] (hf : Function.Surjective f)
    (t : A) (hk : RingHom.ker f = Ideal.span {t}) (ht : t ≠ 0)
    (U : NormalizedMap f X Y q)
    (hbase : ∀ a r, q a (algebraMap A _ r) = algebraMap B _ (f r))
    (hn : ∀ {a b} (g : a ⟶ b) z, Y.map g (q a z) = q b (X.map g z))
    (hflat : ∀ a, Module.Flat A (X.obj a))
    (he : ∀ a, RingHom.ker (q a) = Ideal.span {algebraMap A _ t})
    (hs : ∀ a, Function.Surjective (q a)) : IsIso U.derived := by
  have hr (a) : IsSMulRegular (X.obj a) t := by
    have := hflat a
    exact smul_right_injective (X.obj a) ht
  have hex (a) : Function.Exact (fun z : X.obj a => t • z) (q a) := by
    intro z
    rw [← RingHom.mem_ker, he, Ideal.mem_span_singleton, dvd_def]
    simp only [Algebra.smul_def, Set.mem_range, eq_comm]
  have hall (m : ℤ) : Function.Exact (fun z : (prismCochains X).X m => t • z) (U.chain.f m) ∧
      IsSMulRegular ((prismCochains X).X m) t ∧ Function.Surjective (U.chain.f m) := by
    by_cases hm : 0 ≤ m
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact degree_exact U t hbase hn hr hex hs n
    have hX : IsZero ((prismCochains X).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    have hY : IsZero ((prismCochains Y).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    have := ModuleCat.isZero_iff_subsingleton.mp hX
    have h := ModuleCat.isZero_iff_subsingleton.mp hY
    exact ⟨fun z => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => h.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, h.elim _ _⟩⟩
  have hz : (t • 𝟙 _) ≫ U.chain = 0 :=
    HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext
      (LinearMap.ext ((hall m).1.apply_apply_eq_zero))
  apply isIso_reduction f hf t hk ht U.chain U.derived U.adjoint hz
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun m =>
    ModuleCat.shortComplex_shortExact _ (hall m).1 (hall m).2.1 (hall m).2.2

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
      (baseChangeComp f g).hom.app (Q.obj P) ≫ (cmp (g.comp f)).app P ≫ Q.map w := by
  have hc : (bc g).map ((cmp f).app P) ≫
        (cmp g).app (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P) ≫
        Q.map ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
          (.up ℤ)).hom.app P) =
      (baseChangeComp f g).hom.app (Q.obj P) ≫ (cmp (g.comp f)).app P := by
    rw [baseChangeComp_def]
    exact comparison_comp_comparison_comp_mapHomologicalComplexCompIso f g P
  have hn : (bc g).map (Q.map p) ≫ (cmp g).app L =
      (cmp g).app _ ≫ Q.map (((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).map p) :=
    (cmp g).naturality p
  rw [(bc g).map_comp, Category.assoc, ← Category.assoc _ ((cmp g).app L), hn,
    ← Category.assoc ((baseChangeComp f g).hom.app _), ← hc]
  simp only [Category.assoc, ← Q.map_comp, h]
end

section
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
variable {X : SimplexCategory ⥤ CommAlgCat.{0} R} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
    {Z : SimplexCategory ⥤ CommAlgCat.{0} C}
variable {f : R →+* B} {g : B →+* C}
variable {u : ∀ a, X.obj a →+* Y.obj a} {v : ∀ a, Y.obj a →+* Z.obj a}
    {w : ∀ a, X.obj a →+* Z.obj a}

/-- Inclusion of a normalized cochain into its cosimplicial term. -/
@[expose] public def readTerm (X : SimplexCategory ⥤ CommAlgCat.{0} R) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) : X.obj ⦋n⦌ :=
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let i := ((RelativeTotal.inclusion R).app ((RelativeAlgebra.modules R).obj X)).f n
  i (e.hom z)

/-- The inclusion of normalized cochains is injective. -/
public theorem readTerm_inj (n : ℕ) : Function.Injective (readTerm X n) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  intro z w h
  apply e.toLinearEquiv.injective
  apply Subtype.ext
  exact (RelativeTotal.inclusion_val _ n (e.hom z)).symm.trans
    (h.trans (RelativeTotal.inclusion_val _ n (e.hom w)))

/-- A normalized map acts on cochains by its given termwise maps. -/
public theorem readTerm_map (U : NormalizedMap f X Y u) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) :
    readTerm Y n (U.chain.f n z) = u ⦋n⦌ (readTerm X n z) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  have h := U.onTerms n (e.hom z)
  exact (congrArg (fun w => readTerm Y n (U.chain.f n w))
    (ModuleCat.inv_hom_apply e z).symm).trans h

private theorem comp_rule_normalized (U : NormalizedMap f X Y u) (V : NormalizedMap g Y Z v)
    (W : NormalizedMap (g.comp f) X Z w)
    (hw : ∀ a z, w a z = v a (u a z)) :
    (bc g).map U.derived ≫ V.derived =
      (baseChangeComp f g).hom.app (Q.obj (prismCochains X)) ≫ W.derived := by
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

private theorem transport {a b : R →+* C} (h : a = b) (W : NormalizedMap a X Z w) :
    ∃ T : NormalizedMap b X Z w, W.derived =
      eqToHom (congrArg (fun f : R →+* C => (bc f).obj (Q.obj (prismCochains X))) h) ≫ T.derived := by
  subst b
  exact ⟨W, (Category.id_comp _).symm⟩
end

-- Semilinear normalization from sweeper-2079/Scratch.lean
section Normalized

open scoped Simplicial
open RelativeTotal HomologicalComplex
variable {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}

private theorem normalized_semilinear
    (X : CosimplicialObject (ModuleCat.{0} A)) (Y : CosimplicialObject (ModuleCat.{0} B))
    (u : ∀ a, X.obj a →ₛₗ[f] Y.obj a)
    (hu : ∀ {a b} (g : a ⟶ b) z, Y.map g (u a z) = u b (X.map g z)) :
    ∃ q : normalized X ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℕ)).obj
        (normalized Y), ∀ n z, ((inclusion B).app Y).f n (q.f n z) =
          u ⦋n⦌ (((inclusion A).app X).f n z) := by
  have mem (n : ℕ) (z : term X n) : u ⦋n⦌ z.val ∈ term Y n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      apply (mem_term Y n _).mpr
      intro i
      exact (hu (SimplexCategory.σ i) z.val).trans
        ((congrArg (u ⦋n⦌) ((mem_term X n z.val).mp z.property i)).trans (map_zero _))
  let v (n : ℕ) : term X n →ₛₗ[f] term Y n :=
    ((u ⦋n⦌).comp (term X n).subtype).codRestrict _ (mem n)
  have d (n : ℕ) (z : term X n) : v (n+1) (step X n z) = step Y n (v n z) := by
    apply Subtype.ext
    refine Eq.trans (congrArg (u ⦋n+1⦌) (step_val X n z)) ?_
    rw [step_val, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    exact congrArg ((-1 : ℤ)^i.val • ·) (hu (SimplexCategory.δ i) z.val).symm
  let m (n : ℕ) : (normalized X).X n ⟶ (ModuleCat.restrictScalars f).obj ((normalized Y).X n) :=
    ModuleCat.ofHom (X := (normalized X).X n)
      (Y := (ModuleCat.restrictScalars f).obj ((normalized Y).X n))
      { toFun := v n
        map_add' := map_add (v n)
        map_smul' := fun r z => (v n).map_smulₛₗ r z }
  refine ⟨CochainComplex.ofHom m (fun n => ?_), fun n z => ?_⟩
  · rw [Functor.mapHomologicalComplex_obj_d, normalized_d, normalized_d]
    exact ModuleCat.hom_ext (LinearMap.ext (d n))
  · exact (inclusion_val Y n (v n z)).trans
      (congrArg (u ⦋n⦌) (inclusion_val X n z).symm)

/-- A termwise semilinear cosimplicial map induces a normalized map and its derived adjoint. -/
public theorem prism_map_exists (R : SimplexCategory ⥤ CommAlgCat.{0} A)
    (T : SimplexCategory ⥤ CommAlgCat.{0} B)
    (u : ∀ a, R.obj a →+* T.obj a)
    (base : ∀ a d, u a (algebraMap A _ d) = algebraMap B _ (f d))
    (nat : ∀ {a b} (g : a ⟶ b) z, T.map g (u a z) = u b (R.map g z)) :
    Nonempty (NormalizedMap f R T u) := by
  let v (a) : R.obj a →ₛₗ[f] T.obj a :=
    { toFun := u a
      map_add' := map_add (u a)
      map_smul' := fun r z => by
        simp only [Algebra.smul_def, map_mul, base] }
  obtain ⟨q, hq⟩ := normalized_semilinear ((RelativeAlgebra.modules A).obj R)
    ((RelativeAlgebra.modules B).obj T) (f := f) v (fun g z => nat g z)
  let L := ModuleCat.restrictScalars.{0} f
  let Y := (RelativeAlgebra.cochains B).obj T
  let c : prismCochains R ⟶ (L.mapHomologicalComplex (.up ℤ)).obj (prismCochains T) :=
    extendMap q ComplexShape.embeddingUpNat ≫
      (mapHomologicalComplexExtendIso L Y ComplexShape.embeddingUpNat).hom
  let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
    f).adjunction
  let e := L.mapDerivedCategoryFactors.app (prismCochains T)
  refine ⟨⟨c, ?_, (adj.homEquiv _ _).symm (DerivedCategory.Q.map c ≫ e.inv), ?_⟩⟩
  · intro n s t i j z
    have hc : c.f (n : ℤ) = s.hom ≫ q.f n ≫ L.map t.inv :=
      extendMap_mapHomologicalComplexExtendIso_f L Y q _ (ComplexShape.embeddingUpNat_f n)
    have hw : c.f (n : ℤ) (s.inv z) = t.inv (q.f n z) :=
      (ConcreteCategory.congr_hom hc (s.inv z)).trans
        (congrArg (fun w => t.inv (q.f n w)) (ModuleCat.hom_inv_apply s z))
    exact (congrArg (fun w => j (t.hom w)) hw).trans
      ((congrArg (fun w => j w) (ModuleCat.hom_inv_apply t (q.f n z))).trans (hq n z))
  · intro
    exact (congrArg (· ≫ e.hom) ((adj.homEquiv _ _).apply_symm_apply _)).trans
      (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end Normalized

section
variable {R B : Type} [CommRing R] [CommRing B]
variable {X : SimplexCategory ⥤ CommAlgCat.{0} R} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
variable {f : R →+* B} {σ : R →+* R} {τ : B →+* B}
variable {u : ∀ a, X.obj a →+* Y.obj a} {s : ∀ a, X.obj a →+* X.obj a}
    {t : ∀ a, Y.obj a →+* Y.obj a}

private theorem normalized_square (U : NormalizedMap f X Y u) (V : NormalizedMap σ X X s)
    (W : NormalizedMap τ Y Y t) (h : ∀ a z, t a (u a z) = u a (s a z))
    (hf : f.comp σ = τ.comp f)
    (hu : ∀ a d, u a (algebraMap R _ d) = algebraMap B _ (f d))
    (hs : ∀ a d, s a (algebraMap R _ d) = algebraMap R _ (σ d))
    (hnu : ∀ {a b} (g : a ⟶ b) z, Y.map g (u a z) = u b (X.map g z))
    (hns : ∀ {a b} (g : a ⟶ b) z, X.map g (s a z) = s b (X.map g z)) :
    let P := Q.obj (prismCochains X)
    let change := eqToHom (congrArg (fun a : R →+* B => (bc a).obj P) hf)
    (bc f).map V.derived ≫ U.derived =
      (baseChangeComp σ f).hom.app P ≫ change ≫ (baseChangeComp f τ).inv.app P ≫
      (bc τ).map U.derived ≫ W.derived := by
  intro P change
  obtain ⟨T⟩ := prism_map_exists X Y (f := f.comp σ) (fun a => (u a).comp (s a))
    (fun a d => by simp only [RingHom.comp_apply, hs, hu])
    (fun g z => by simp only [RingHom.comp_apply, hnu, hns])
  obtain ⟨T',e⟩ := transport hf T
  rw [comp_rule_normalized V U T (fun _ _ => rfl), e,
    comp_rule_normalized U W T' (fun a z => (h a z).symm), Iso.inv_hom_id_app_assoc]

private theorem change_nat {K L : DerivedCategory (ModuleCat.{0} R)} (p : K ⟶ L)
    {a b : R →+* B} (e : a = b) :
    (bc a).map p ≫ eqToHom (congrArg (fun x : R →+* B => (bc x).obj L) e) =
      eqToHom (congrArg (fun x : R →+* B => (bc x).obj K) e) ≫ (bc b).map p := by
  subst b
  simp

private theorem transport_square {K L : DerivedCategory (ModuleCat.{0} R)}
    {M : DerivedCategory (ModuleCat.{0} B)}
    (e : K ≅ L) (V : (bc σ).obj L ⟶ L) (U : (bc f).obj L ⟶ M) (W : (bc τ).obj M ⟶ M)
    (hf : f.comp σ = τ.comp f)
    (h : (bc f).map V ≫ U =
      (baseChangeComp σ f).hom.app L ≫
        eqToHom (congrArg (fun a : R →+* B => (bc a).obj L) hf) ≫
        (baseChangeComp f τ).inv.app L ≫ (bc τ).map U ≫ W) :
    (bc f).map ((bc σ).map e.hom ≫ V ≫ e.inv) ≫ (bc f).map e.hom ≫ U =
      (baseChangeComp σ f).hom.app K ≫
        eqToHom (congrArg (fun a : R →+* B => (bc a).obj K) hf) ≫
        (baseChangeComp f τ).inv.app K ≫ (bc τ).map ((bc f).map e.hom ≫ U) ≫ W := by
  have h₁ := (baseChangeComp σ f).hom.naturality e.hom
  have h₂ := (baseChangeComp f τ).inv.naturality e.hom
  dsimp only [Functor.comp_map] at h₁ h₂
  rw [(bc f).map_comp, (bc f).map_comp, Category.assoc, Category.assoc,
    ← Category.assoc ((bc f).map e.inv), ← (bc f).map_comp, e.inv_hom_id, (bc f).map_id,
    Category.id_comp, h, ← Category.assoc, h₁, Category.assoc,
    ← Category.assoc ((bc (f.comp σ)).map _), change_nat e.hom hf, Category.assoc,
    ← Category.assoc ((bc (τ.comp f)).map _), h₂, (bc τ).map_comp]
  simp only [Category.assoc]

end

section Quotient
variable {V : Type} [CommRing V]
local notation "D" => PowerSeries V

private theorem scalars (φ : D →+* D) (h : PowerSeries.X ∣ φ PowerSeries.X) :
    let o := PowerSeries.constantCoeff (R := V)
    o.comp φ = ((o.comp φ).comp PowerSeries.C).comp o := by
  intro o
  ext r
  change PowerSeries.constantCoeff (φ r) =
    PowerSeries.constantCoeff (φ (PowerSeries.C (PowerSeries.constantCoeff r)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← PowerSeries.X_dvd_iff]
  refine h.trans (map_dvd φ ?_)
  rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]

structure Fibre (X : SimplexCategory ⥤ CommAlgCat.{0} D)
    (φ : D →+* D) (s : ∀ a, X.obj a →+* X.obj a) where
  Y : SimplexCategory ⥤ CommAlgCat.{0} V
  q : ∀ a, X.obj a →+* Y.obj a
  surj (a) : Function.Surjective (q a)
  ker (a) : RingHom.ker (q a) = Ideal.span {algebraMap D _ PowerSeries.X}
  base (a) (r : D) : q a (algebraMap D _ r) = algebraMap V _ (PowerSeries.constantCoeff r)
  nat {a b} (f : a ⟶ b) (z) : Y.map f (q a z) = q b (X.map f z)
  F : ∀ a, Y.obj a →+* Y.obj a
  red (a) (z) : F a (q a z) = q a (s a z)
  act : NormalizedMap ((PowerSeries.constantCoeff.comp φ).comp PowerSeries.C) Y Y F

private theorem fibre (X : SimplexCategory ⥤ CommAlgCat.{0} D)
    (φ : D →+* D) (s : ∀ a, X.obj a →+* X.obj a)
    (hφ : PowerSeries.X ∣ φ PowerSeries.X)
    (hs : ∀ a r, s a (algebraMap D _ r) = algebraMap D _ (φ r))
    (hn : ∀ {a b} (f : a ⟶ b) z, X.map f (s a z) = s b (X.map f z)) :
    Nonempty (Fibre X φ s) := by
  let I (a) := Ideal.span {algebraMap D (X.obj a) PowerSeries.X}
  let q (a) := Ideal.Quotient.mk (I a)
  let b (a) : V →+* X.obj a ⧸ I a :=
    (q a).comp ((algebraMap D _).comp PowerSeries.C)
  let (a : SimplexCategory) : Algebra V (X.obj a ⧸ I a) := (b a).toAlgebra
  have hb (a) (r : D) : q a (algebraMap D _ r) =
      algebraMap V (X.obj a ⧸ I a) (PowerSeries.constantCoeff r) := by
    change q a _ = q a (algebraMap D _ (PowerSeries.C (PowerSeries.constantCoeff r)))
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    apply Ideal.mem_span_singleton.mpr
    apply map_dvd
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hf {a c} (f : a ⟶ c) : I a ≤ (I c).comap (X.map f).hom.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _
  let m {a c} (f : a ⟶ c) : (X.obj a ⧸ I a) →ₐ[V] (X.obj c ⧸ I c) :=
    { Ideal.quotientMap (I c) (X.map f).hom.toRingHom (hf f) with
      commutes' := fun z => congrArg (q c) ((X.map f).hom.commutes (PowerSeries.C z)) }
  have hm {a c} (f : a ⟶ c) (z) : m f (q a z) = q c (X.map f z) := rfl
  let Y : SimplexCategory ⥤ CommAlgCat.{0} V :=
    { obj := fun a => CommAlgCat.of V (X.obj a ⧸ I a)
      map := fun f => CommAlgCat.ofHom (m f)
      map_id := fun a => by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro z
        obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := I a) z
        change m (𝟙 a) (q a z) = q a z
        rw [hm, X.map_id, CommAlgCat.id_apply]
      map_comp := fun {a c d} f g => by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro z
        obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := I a) z
        change m (f ≫ g) (q a z) = m g (m f (q a z))
        rw [hm, hm, hm, X.map_comp, CommAlgCat.comp_apply] }
  have hF (a) : I a ≤ (I a).comap (s a) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hs]
    exact Ideal.mem_span_singleton.mpr (map_dvd _ hφ)
  let F (a) : Y.obj a →+* Y.obj a := Ideal.quotientMap (I a) (s a) (hF a)
  have red (a) (z) : F a (q a z) = q a (s a z) := rfl
  let σ := (PowerSeries.constantCoeff.comp φ).comp PowerSeries.C
  have base (a) (r : V) : F a (algebraMap V _ r) = algebraMap V _ (σ r) := by
    change F a (q a (algebraMap D _ (PowerSeries.C r))) = _
    rw [red, hs, hb]
    rfl
  have nat {a c} (f : a ⟶ c) (z : Y.obj a) : Y.map f (F a z) = F c (Y.map f z) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := I a) z
    change m f (F a (q a z)) = F c (m f (q a z))
    rw [red, hm, hm, red, hn]
  obtain ⟨act⟩ := prism_map_exists Y Y F base nat
  exact ⟨⟨Y, q, fun _ => Ideal.Quotient.mk_surjective, fun a => Ideal.mk_ker,
    hb, hm, F, red, act⟩⟩

end Quotient

section
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))

/-- Paper: Complete IV.2.5.2 (2), p. 424. Compute the origin by reducing the
chosen resolution, including the Frobenius square, from the two section comparisons. -/
public theorem prism_comparison (X : Sm) (x : PlaceIndex F H)
    (M : DerivedCategory (ModuleCat.{0} S)) (R : RelativePrismModel G X x)
    (V : NormalizedMap φ[x] R.rings R.rings R.frob)
    (e : localCompletion (g := g) x M ≅ Q.obj (prismCochains R.rings))
    (e₀ : (moduleCatLift (x.w.adicCompletionIntegers H)).mapDerivedCategory.obj
      ((bc PowerSeries.constantCoeff).obj (localCompletion (g := g) x M)) ≅ completedCrisSections G x X) :
    ∃ L : PrismaticComparison G X x M, L.resolution = R ∧
      HEq (L.compare.hom ≫ L.total.hom) e.hom ∧
      L.linear G = (bc φ[x]).map e.hom ≫ V.derived ≫ e.inv := by
  let o := PowerSeries.constantCoeff (R := x.w.adicCompletionIntegers H)
  have hφ : PowerSeries.X ∣ φ[x] PowerSeries.X := by
    refine ⟨G.localDivisionFactor x.v x.w 1, ?_⟩
    rw [← G.localFrobenius_divisionFactor_zero (canonicalLocalGround g x.liesOver),
      IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
  obtain ⟨T⟩ := fibre R.rings φ[x] R.frob hφ R.overBase R.natural
  obtain ⟨U⟩ := prism_map_exists R.rings T.Y (f := o) T.q T.base T.nat
  have ho : RingHom.ker o = Ideal.span {PowerSeries.X} := by
    ext r
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hU := normalized_iso PowerSeries.constantCoeff_surj PowerSeries.X ho
    PowerSeries.X_ne_zero U T.base T.nat R.flat T.ker T.surj
  let k := (bc o).mapIso e ≪≫ asIso U.derived
  let W := moduleCatLift (x.w.adicCompletionIntegers H)
  let D : CrystallineReduction G R :=
    { rings := T.Y
      modH := T.q
      surj := T.surj
      ker := fun a => (T.ker a).trans (R.charts.ker a).symm
      scalar := T.base
      natural := T.nat
      reduction := U
      frob := T.F
      canonical := T.red
      action := T.act
      computes := W.mapDerivedCategory.mapIso k.symm ≪≫ e₀ }
  have hf := scalars φ[x] hφ
  have hW := normalized_square U V T.act T.red hf T.base R.overBase T.nat R.natural
  let L : PrismaticComparison G X x M :=
    { prism := Q.obj (prismCochains R.rings)
      compare := e
      linearization := V.derived
      resolution := R
      total := Iso.refl _
      chainAction := V
      induces := by simp
      origin := D
      origin_scalars := hf
      crystallineComparison := k
      compare_mod_h := by
        change (bc o).map (e.hom ≫ 𝟙 _) ≫ U.derived = (bc o).map e.hom ≫ U.derived
        rw [Category.comp_id]
      frob_mod_h := transport_square e V.derived U.derived T.act.derived hf hW }
  exact ⟨L, rfl, heq_of_eq (Category.comp_id _), rfl⟩

end
end Masullo.PartIV.Shtukas.DirectImage.Reduction
