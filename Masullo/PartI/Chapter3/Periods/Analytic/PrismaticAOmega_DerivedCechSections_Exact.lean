module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Category
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Čech exactness of injective presheaves on the powers of an object

Paper: BMS §5. Let `P` be the simplicial object of the powers of an object `Y`, with `n + 1` factors in
degree `n`. For an injective presheaf of modules `G` the alternating complex of the sections
`G(P₀) ⟶ G(P₁) ⟶ ⋯` is exact in positive degrees. In degree zero we use the sheaf condition for a
covering `Y ⟶ U` of an object `U` which receives at most one map from every object.

* `IsPowerNerve`: the universal property of the powers with all simplicial operators.
* `cosections`: the cosimplicial module of sections over a simplicial object.
* `faceSum`, `cosections_d`: the differential.
* `faceSum_exact`, `cosections_exact`: exactness in positive degrees.
* `cosections_separated`, `cosections_glue`: degree zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology

variable {C : Type 1} [Category.{0} C] {A : Type 1} [CommRing A]

/-- The simplicial object `P` consists of the powers of `Y`, with the projections `pr`. The
simplicial operators select factors. -/
structure IsPowerNerve {Y : C} (P : SimplicialObject C)
    (pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)) : Prop where
  /-- The object in degree `n` is the power with `n + 1` factors. -/
  power : ∀ n, IsPower (pr n)
  /-- The simplicial operators are given by selection of factors. -/
  map : ∀ {n m : ℕ} (σ : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (m + 1)),
    P.map σ.op ≫ pr m t = pr n (σ.toOrderHom t)

/-- The cosimplicial object of the sections of a presheaf over a simplicial object. -/
@[expose] def cosections (P : SimplicialObject C) (G : Cᵒᵖ ⥤ ModuleCat.{1} A) :
    CosimplicialObject (ModuleCat.{1} A) where
  obj n := G.obj (op (P.obj (op n)))
  map σ := G.map (P.map σ.op).op
  map_id n := by rw [op_id, P.map_id, op_id, G.map_id]
  map_comp σ τ := by rw [op_comp, P.map_comp, op_comp, G.map_comp]

section Free

variable (A) in
/-- The free presheaf of modules on an object. -/
private def freeObj : C ⥤ Cᵒᵖ ⥤ ModuleCat.{1} A :=
  yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ Type (ModuleCat.{1} A)).obj
    (uliftFunctor.{1} ⋙ ModuleCat.free.{1} A)

private def gen {X : C} {V : Cᵒᵖ} (u : V.unop ⟶ X) : ((freeObj A).obj X).obj V :=
  ModuleCat.freeMk (R := A) (ULift.up u)

private theorem map_gen {X X' : C} (f : X ⟶ X') {V : Cᵒᵖ} (u : V.unop ⟶ X) :
    ((freeObj A).map f).app V (gen u) = gen (u ≫ f) :=
  ModuleCat.free_map_apply (R := A) _ _

private theorem gen_restrict {X : C} {V W : Cᵒᵖ} (i : V ⟶ W) (u : V.unop ⟶ X) :
    ((freeObj A).obj X).map i (gen u) = gen (i.unop ≫ u) :=
  ModuleCat.free_map_apply (R := A) _ _

private theorem free_ext {X : C} {V : Cᵒᵖ} {M : ModuleCat.{1} A}
    {f g : ((freeObj A).obj X).obj V ⟶ M} (h : ∀ u : V.unop ⟶ X, f (gen u) = g (gen u)) : f = g :=
  ModuleCat.free_hom_ext (R := A) fun u => h u.down

private def homOf {X : C} {G : Cᵒᵖ ⥤ ModuleCat.{1} A} (x : G.obj (op X)) :
    (freeObj A).obj X ⟶ G where
  app V := ModuleCat.freeDesc (R := A) (↾fun u : ULift.{1} (V.unop ⟶ X) => G.map u.down.op x)
  naturality V W i := by
    refine free_ext fun u => ?_
    change ModuleCat.freeDesc _ (((freeObj A).obj X).map i (gen u)) =
      G.map i (ModuleCat.freeDesc _ (ModuleCat.freeMk _))
    rw [gen_restrict, gen, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact ConcreteCategory.congr_hom (G.map_comp u.op i) x

private theorem homOf_gen {X : C} {G : Cᵒᵖ ⥤ ModuleCat.{1} A} (x : G.obj (op X)) {V : Cᵒᵖ}
    (u : V.unop ⟶ X) : (homOf x).app V (gen u) = G.map u.op x :=
  ModuleCat.freeDesc_apply (R := A) _ _

private theorem hom_gen {X : C} {G : Cᵒᵖ ⥤ ModuleCat.{1} A} (φ : (freeObj A).obj X ⟶ G) {V : Cᵒᵖ}
    (u : V.unop ⟶ X) : φ.app V (gen u) = G.map u.op (φ.app (op X) (gen (𝟙 X))) := by
  have h := ConcreteCategory.congr_hom (φ.naturality u.op) (gen (𝟙 X))
  have e : ((freeObj A).obj X).map u.op (gen (𝟙 X)) = gen u :=
    (gen_restrict u.op (𝟙 X)).trans (congrArg gen (Category.comp_id _))
  exact (congrArg (φ.app V) e).symm.trans h

/-- The differential of the free presheaves on the powers. -/
private def bd (P : SimplicialObject C) (n : ℕ) :
    (freeObj A).obj (P.obj (op ⦋n + 1⦌)) ⟶ (freeObj A).obj (P.obj (op ⦋n⦌)) :=
  AlternatingFaceMapComplex.objD (P ⋙ freeObj A : SimplicialObject (Cᵒᵖ ⥤ ModuleCat.{1} A)) n

private theorem bd_bd (P : SimplicialObject C) (n : ℕ) : bd (A := A) P (n + 1) ≫ bd P n = 0 :=
  AlternatingFaceMapComplex.d_squared _ n

private theorem bd_gen (P : SimplicialObject C) (n : ℕ) {V : Cᵒᵖ}
    (u : V.unop ⟶ P.obj (op ⦋n + 1⦌)) : (bd (A := A) P n).app V (gen u) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • gen (u ≫ P.δ i) := by
  let ev : (((freeObj A).obj (P.obj (op ⦋n + 1⦌)) ⟶ (freeObj A).obj (P.obj (op ⦋n⦌)))) →+
      ((freeObj A).obj (P.obj (op ⦋n⦌))).obj V :=
    { toFun := fun φ => φ.app V (gen u)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (bd P n) = _
  rw [bd, AlternatingFaceMapComplex.objD, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (map_gen (P.δ i) u)

end Free

section Contraction

variable {Y : C} {P : SimplicialObject C} {pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)}
  {V : Cᵒᵖ} (s : V.unop ⟶ Y)

private def extend (h : IsPowerNerve P pr) (n : ℕ) (u : V.unop ⟶ P.obj (op ⦋n⦌)) :
    V.unop ⟶ P.obj (op ⦋n + 1⦌) :=
  PrincipalCech.powerLift (h.power (n + 1)) (Fin.cons s fun t => u ≫ pr n t)

private theorem extend_proj (h : IsPowerNerve P pr) (n : ℕ) (u : V.unop ⟶ P.obj (op ⦋n⦌))
    (t : Fin (n + 2)) : extend s h n u ≫ pr (n + 1) t =
      (Fin.cons s fun t => u ≫ pr n t : Fin (n + 2) → (V.unop ⟶ Y)) t :=
  PrincipalCech.powerLift_proj _ _ t

private theorem extend_first (h : IsPowerNerve P pr) (n : ℕ) (u : V.unop ⟶ P.obj (op ⦋n⦌)) :
    extend s h n u ≫ P.δ 0 = u :=
  (h.power n).ext fun t => by
    have e : P.δ 0 ≫ pr n t = pr (n + 1) t.succ := h.map (SimplexCategory.δ 0) t
    rw [Category.assoc, e, extend_proj, Fin.cons_succ]

private theorem extend_face (h : IsPowerNerve P pr) (n : ℕ) (u : V.unop ⟶ P.obj (op ⦋n + 1⦌))
    (i : Fin (n + 2)) : extend s h (n + 1) u ≫ P.δ i.succ = extend s h n (u ≫ P.δ i) :=
  (h.power (n + 1)).ext fun t => by
    have e : P.δ i.succ ≫ pr (n + 1) t = pr (n + 2) (i.succ.succAbove t) :=
      h.map (SimplexCategory.δ i.succ) t
    rw [Category.assoc, e, extend_proj, extend_proj]
    refine Fin.cases ?_ (fun r => ?_) t
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
    · have e' : P.δ i ≫ pr n r = pr (n + 1) (i.succAbove r) := h.map (SimplexCategory.δ i) r
      rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ, Category.assoc, e']

private def cone (h : IsPowerNerve P pr) (n : ℕ) :
    ((freeObj A).obj (P.obj (op ⦋n⦌))).obj V ⟶ ((freeObj A).obj (P.obj (op ⦋n + 1⦌))).obj V :=
  ModuleCat.freeDesc (R := A) (↾fun u : ULift.{1} (V.unop ⟶ P.obj (op ⦋n⦌)) =>
    gen (extend s h n u.down))

private theorem cone_gen (h : IsPowerNerve P pr) (n : ℕ) (u : V.unop ⟶ P.obj (op ⦋n⦌)) :
    cone (A := A) s h n (gen u) = gen (extend s h n u) :=
  ModuleCat.freeDesc_apply (R := A) _ _

private theorem cone_bd (h : IsPowerNerve P pr) (n : ℕ) :
    cone (A := A) s h (n + 1) ≫ (bd P (n + 1)).app V + (bd P n).app V ≫ cone s h n = 𝟙 _ := by
  refine free_ext fun u => ?_
  change (bd P (n + 1)).app V (cone s h (n + 1) (gen u)) +
    cone s h n ((bd P n).app V (gen u)) = gen u
  rw [cone_gen, bd_gen, bd_gen, Fin.sum_univ_succ, map_sum, add_assoc, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero, add_zero, extend_first]
  · exact one_zsmul _
  · intro i _
    rw [extend_face, map_zsmul, cone_gen, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]

end Contraction

private theorem bd_exact {Y : C} {P : SimplicialObject C}
    {pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)} (h : IsPowerNerve P pr) (n : ℕ) :
    (ShortComplex.mk (bd (A := A) P (n + 1)) (bd P n) (bd_bd P n)).Exact := by
  let S := ShortComplex.mk (bd (A := A) P (n + 1)) (bd P n) (bd_bd P n)
  rw [ShortComplex.exact_iff_isZero_homology]
  refine (Functor.isZero_iff _).mpr fun V => ?_
  let ev := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj V
  refine IsZero.of_iso ?_ (S.mapHomologyIso ev).symm
  refine (ShortComplex.exact_iff_isZero_homology _).mp ?_
  refine (ShortComplex.moduleCat_exact_iff _).mpr fun z hz => ?_
  by_cases hV : Nonempty (V.unop ⟶ Y)
  · obtain ⟨s⟩ := hV
    refine ⟨cone s h (n + 1) z, ?_⟩
    have e := ConcreteCategory.congr_hom (cone_bd (A := A) s h n) z
    have hz' : (bd P n).app V z = 0 := hz
    change (bd P (n + 1)).app V (cone s h (n + 1) z) + cone s h n ((bd P n).app V z) = z at e
    rw [hz', map_zero, add_zero] at e
    exact e
  · have hid : 𝟙 (((freeObj A).obj (P.obj (op ⦋n + 1⦌))).obj V) = 0 :=
      free_ext fun u => (hV ⟨u ≫ pr (n + 1) 0⟩).elim
    have hz0 : z = 0 := ConcreteCategory.congr_hom hid z
    exact ⟨0, (map_zero _).trans hz0.symm⟩

section Positive

variable (P : SimplicialObject C) (G : Cᵒᵖ ⥤ ModuleCat.{1} A)

/-- The alternating sum of the restrictions along the face maps. -/
@[expose] def faceSum (n : ℕ) :
    G.obj (op (P.obj (op ⦋n⦌))) ⟶ G.obj (op (P.obj (op ⦋n + 1⦌))) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • G.map (P.δ i).op

/-- The differential of the complex of sections is the alternating sum of the restrictions. -/
theorem cosections_d (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj (cosections P G)).d n (n + 1) = faceSum P G n :=
  CochainComplex.of_d (fun n : ℕ => (cosections P G).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (cosections P G)) n

theorem faceSum_apply (n : ℕ) (x : G.obj (op (P.obj (op ⦋n⦌)))) :
    faceSum P G n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • G.map (P.δ i).op x := by
  let ev : (G.obj (op (P.obj (op ⦋n⦌))) ⟶ G.obj (op (P.obj (op ⦋n + 1⦌)))) →+
      G.obj (op (P.obj (op ⦋n + 1⦌))) :=
    { toFun := fun φ => φ x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev _ = _
  rw [faceSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

private theorem bd_homOf (n : ℕ) (x : G.obj (op (P.obj (op ⦋n⦌)))) :
    bd P n ≫ homOf x = homOf (faceSum P G n x) := by
  refine NatTrans.ext (funext fun V => free_ext fun u => ?_)
  change (homOf x).app V ((bd P n).app V (gen u)) = _
  rw [homOf_gen, bd_gen, faceSum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, homOf_gen]
  exact congrArg _ (ConcreteCategory.congr_hom (G.map_comp (P.δ i).op u.op) x)

variable {P} in
/-- Paper: BMS §5. The sections of an injective presheaf of modules on the powers of an object form
an exact complex in positive degrees. No covering condition is needed here. -/
theorem faceSum_exact [Injective G] {Y : C}
    {pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)} (h : IsPowerNerve P pr) (n : ℕ)
    (x : G.obj (op (P.obj (op ⦋n + 1⦌)))) (hx : faceSum P G (n + 1) x = 0) :
    ∃ y, faceSum P G n y = x := by
  have hφ : bd P (n + 1) ≫ homOf x = 0 := by
    rw [bd_homOf, hx]
    exact NatTrans.ext (funext fun V => free_ext fun u => (homOf_gen _ u).trans (map_zero _))
  let ψ := (bd_exact (A := A) h n).descToInjective (homOf x) hφ
  have hψ : bd P n ≫ ψ = homOf x := (bd_exact (A := A) h n).comp_descToInjective _ hφ
  refine ⟨ψ.app _ (gen (𝟙 _)), ?_⟩
  have e : ψ = homOf (ψ.app _ (gen (𝟙 _))) :=
    NatTrans.ext (funext fun V => free_ext fun u => (hom_gen ψ u).trans (homOf_gen _ u).symm)
  have e' := congrArg (fun φ => φ.app _ (gen (𝟙 (P.obj (op ⦋n + 1⦌)))))
    ((bd_homOf P G n _).symm.trans ((congrArg (bd P n ≫ ·) e.symm).trans hψ))
  have hg : ∀ y : G.obj (op (P.obj (op ⦋n + 1⦌))), (homOf y).app _ (gen (𝟙 _)) = y := fun y =>
    (homOf_gen y (𝟙 _)).trans (ConcreteCategory.congr_hom (G.map_id _) y)
  exact (hg _).symm.trans (e'.trans (hg x))

/-- The statement of `faceSum_exact` for the alternating coface complex. -/
theorem cosections_exact [Injective G] {Y : C}
    {pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)} (h : IsPowerNerve P pr) (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj (cosections P G)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  refine (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := faceSum_exact G h n x
    ((ConcreteCategory.congr_hom (cosections_d P G (n + 1)) x).symm.trans hx)
  exact ⟨y, (ConcreteCategory.congr_hom (cosections_d P G n) y).trans hy⟩

end Positive

section Zero

variable {J : GrothendieckTopology C} (G : Sheaf J (ModuleCat.{1} A)) {U Y : C} (f : Y ⟶ U)

private theorem glue (hf : Sieve.generate (Presieve.singleton f) ∈ J U) (x : G.obj.obj (op Y))
    (hx : ∀ (T : C) (a b : T ⟶ Y), a ≫ f = b ≫ f → G.obj.map a.op x = G.obj.map b.op x) :
    ∃! y : G.obj.obj (op U), G.obj.map f.op y = x := by
  have h := (isSheaf_iff_isSheaf_of_type J _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget J G.obj (forget (ModuleCat.{1} A))).mp G.property)
  exact (Presieve.isSheafFor_singleton.mp ((Presieve.isSheafFor_iff_generate _).mpr (h _ hf))) x
    fun {T} a b e => hx T a b e

variable {P : SimplicialObject C} {pr : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)}

private theorem zero_iso (h : IsPowerNerve P pr) : IsIso (pr 0 0) := by
  obtain ⟨v, hv, -⟩ := h.power 0 Y fun _ => 𝟙 Y
  refine ⟨v, (h.power 0).ext fun t => ?_, hv 0⟩
  rw [Fin.fin_one_eq_zero t, Category.assoc, hv 0, Category.comp_id, Category.id_comp]

/-- Sections over an object are determined by their restriction to the power of degree zero of a
covering. -/
theorem cosections_separated (hU : ∀ (T : C) (a b : T ⟶ U), a = b)
    (e : P.obj (op ⦋0⦌) ⟶ U) (h : IsPowerNerve P pr)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J U) :
    Function.Injective (G.obj.map e.op) := by
  have := zero_iso h
  intro x y hxy
  have he : e = pr 0 0 ≫ f := hU _ _ _
  have hk : G.obj.map f.op x = G.obj.map f.op y := by
    have hm : ∀ z, G.obj.map e.op z = G.obj.map (pr 0 0).op (G.obj.map f.op z) := fun z =>
      (congrArg (fun a => G.obj.map (Quiver.Hom.op a) z) he).trans
        (ConcreteCategory.congr_hom (G.obj.map_comp f.op (pr 0 0).op) z)
    rw [hm, hm] at hxy
    exact ((ConcreteCategory.isIso_iff_bijective (G.obj.map (pr 0 0).op)).mp inferInstance).1 hxy
  exact (glue G f hf (G.obj.map f.op y) fun T a b _ => by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.obj.map_comp,
      ← G.obj.map_comp, ← op_comp, ← op_comp, hU T (a ≫ f) (b ≫ f)]).unique hk rfl

/-- A section over the power of degree zero with vanishing differential extends to the covered
object. -/
theorem cosections_glue (hU : ∀ (T : C) (a b : T ⟶ U), a = b)
    (e : P.obj (op ⦋0⦌) ⟶ U) (h : IsPowerNerve P pr)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J U) (x : G.obj.obj (op (P.obj (op ⦋0⦌))))
    (hx : faceSum P G.obj 0 x = 0) :
    ∃ y : G.obj.obj (op U), G.obj.map e.op y = x := by
  have := zero_iso h
  have hd : G.obj.map (P.δ (0 : Fin 2)).op x = G.obj.map (P.δ (1 : Fin 2)).op x := by
    rw [faceSum_apply, Fin.sum_univ_two] at hx
    simpa [sub_eq_zero, ← sub_eq_add_neg] using hx
  let i := inv (pr 0 0)
  obtain ⟨y, hy, -⟩ := glue G f hf (G.obj.map i.op x) fun T a b _ => by
    obtain ⟨v, hv, -⟩ := h.power 1 T ![b, a]
    have h₀ : v ≫ P.δ (0 : Fin 2) ≫ pr 0 0 = a :=
      (congrArg (v ≫ ·) (h.map (SimplexCategory.δ (0 : Fin 2)) 0)).trans (hv 1)
    have h₁ : v ≫ P.δ (1 : Fin 2) ≫ pr 0 0 = b :=
      (congrArg (v ≫ ·) (h.map (SimplexCategory.δ (1 : Fin 2)) 0)).trans (hv 0)
    have k₀ : a ≫ i = v ≫ P.δ (0 : Fin 2) := by rw [← h₀]; simp [i]
    have k₁ : b ≫ i = v ≫ P.δ (1 : Fin 2) := by rw [← h₁]; simp [i]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.obj.map_comp,
      ← G.obj.map_comp, ← op_comp, ← op_comp, k₀, k₁, op_comp, op_comp, G.obj.map_comp,
      G.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hd]
  refine ⟨y, ?_⟩
  have he : e = pr 0 0 ≫ f := hU _ _ _
  rw [he, op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply,
    ← G.obj.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, G.obj.map_id]
  rfl

end Zero

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
