module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Schemes
public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Continuous relative differential forms on the formal étale site

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385), left side of (2:eq:p-ht-forms).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9 and Theorem 6.3.

Let `P` be a bounded prism with residue ring `C = A/I` and `Y` a formal scheme over `C`, given by
its reductions `Y_n`. The sheaf `omegaLevel Y j n` consists of the relative `j`-forms on the
reductions `V_n` of the étale charts `V`, and `omegaHat Y j` is the inverse limit over `n`, as a
sheaf of `C`-modules on `JEt Y`. No chart is assumed to be affine or to come from a scheme.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

section Levels

/-- The structure map of a reduction to the residue base. -/
@[expose] def levelBase (X : PadicFormalTarget P) (n : ℕ) :
    X.level n ⟶ Spec (CommRingCat.of C) :=
  X.proj n ≫ baseMap P n

theorem step_levelBase (X : PadicFormalTarget P) (n : ℕ) :
    X.step n ≫ levelBase X (n + 1) = levelBase X n := by
  rw [levelBase, ← Category.assoc, (X.cartesian n).w, Category.assoc, baseStep_comp, levelBase]

theorem app_levelBase {X Y : PadicFormalTarget P} (f : X ⟶ Y) (n : ℕ) :
    f.app n ≫ levelBase Y n = levelBase X n := by
  rw [levelBase, ← Category.assoc, f.over, levelBase]

/-- Relative `j`-forms on the reduction of precision `p^(n+1)`. -/
@[expose] def levelForms (X : PadicFormalTarget P) (j n : ℕ) :
    Submodule C (∀ x : AffinePoint (levelBase X n), ⋀[x.ring]^j (KaehlerDifferential C x.ring)) :=
  schemeForms (levelBase X n) j

/-- Reduction of forms from precision `p^(n+2)` to `p^(n+1)`. -/
@[expose] def levelStep (X : PadicFormalTarget P) (j n : ℕ) :
    levelForms X j (n + 1) →ₗ[C] levelForms X j n :=
  schemePull j (X.step n) (step_levelBase X n)

/-- Pullback of forms at one precision. -/
@[expose] def levelPull {X Y : PadicFormalTarget P} (f : X ⟶ Y) (j n : ℕ) :
    levelForms Y j n →ₗ[C] levelForms X j n :=
  schemePull j (f.app n) (app_levelBase f n)

theorem levelPull_id (X : PadicFormalTarget P) (j n : ℕ) :
    levelPull (𝟙 X) j n = LinearMap.id := schemePull_id

theorem levelPull_comp {X Y Z : PadicFormalTarget P} (f : X ⟶ Y) (g : Y ⟶ Z) (j n : ℕ) :
    levelPull (f ≫ g) j n = (levelPull f j n).comp (levelPull g j n) :=
  schemePull_comp _ _ _ _ _

theorem levelStep_pull {X Y : PadicFormalTarget P} (f : X ⟶ Y) (j n : ℕ) :
    (levelStep X j n).comp (levelPull f j (n + 1)) = (levelPull f j n).comp (levelStep Y j n) := by
  have w : (X.step n ≫ f.app (n + 1)) ≫ levelBase Y (n + 1) = levelBase X n := by
    rw [Category.assoc, app_levelBase, step_levelBase]
  have w' : (f.app n ≫ Y.step n) ≫ levelBase Y (n + 1) = levelBase X n := by
    rw [Category.assoc, step_levelBase, app_levelBase]
  exact (schemePull_comp _ _ _ _ w).symm.trans
    ((schemePull_congr (f.naturality n) w w').trans (schemePull_comp _ _ _ _ w'))

/-- Compatible systems of relative `j`-forms on the reductions. -/
@[expose] def continuousForms (X : PadicFormalTarget P) (j : ℕ) :
    Submodule C (∀ n, levelForms X j n) where
  carrier := {s | ∀ n, levelStep X j n (s (n + 1)) = s n}
  add_mem' hs ht n := by rw [Pi.add_apply, map_add, hs n, ht n, Pi.add_apply]
  zero_mem' n := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' c s hs n := by rw [Pi.smul_apply, map_smul, hs n, Pi.smul_apply]

theorem continuousForms_step {X : PadicFormalTarget P} {j : ℕ} (s : continuousForms X j) (n : ℕ) :
    levelStep X j n (s.val (n + 1)) = s.val n := s.property n

/-- Pullback of continuous forms along a map of formal schemes. -/
@[expose] def continuousPull {X Y : PadicFormalTarget P} (f : X ⟶ Y) (j : ℕ) :
    continuousForms Y j →ₗ[C] continuousForms X j where
  toFun s := ⟨fun n => levelPull f j n (s.val n), fun n =>
    (LinearMap.congr_fun (levelStep_pull f j n) _).trans
      (congrArg (levelPull f j n) (continuousForms_step s n))⟩
  map_add' s t := Subtype.ext (funext fun n => map_add (levelPull f j n) (s.val n) (t.val n))
  map_smul' c s := Subtype.ext (funext fun n => map_smul (levelPull f j n) c (s.val n))

theorem continuousPull_val {X Y : PadicFormalTarget P} (f : X ⟶ Y) (j : ℕ)
    (s : continuousForms Y j) (n : ℕ) :
    (continuousPull f j s).val n = levelPull f j n (s.val n) := by rfl

variable (P) in
/-- Forms at one precision, contravariant in the formal scheme. -/
@[expose] def levelFunctor (j n : ℕ) : (PadicFormalTarget P)ᵒᵖ ⥤ ModuleCat.{u + 1} C where
  obj X := ModuleCat.of C (levelForms X.unop j n)
  map f := ModuleCat.ofHom (levelPull f.unop j n)
  map_id X := congrArg ModuleCat.ofHom (levelPull_id X.unop j n)
  map_comp f g := congrArg ModuleCat.ofHom (levelPull_comp g.unop f.unop j n)

variable (P) in
/-- Continuous forms, contravariant in the formal scheme. -/
@[expose] def continuousFunctor (j : ℕ) : (PadicFormalTarget P)ᵒᵖ ⥤ ModuleCat.{u + 1} C where
  obj X := ModuleCat.of C (continuousForms X.unop j)
  map f := ModuleCat.ofHom (continuousPull f.unop j)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (funext fun n => LinearMap.congr_fun (levelPull_id X.unop j n) (s.val n))
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (funext fun n =>
      LinearMap.congr_fun (levelPull_comp g.unop f.unop j n) (s.val n))

end Levels

section Geometry

private theorem baseStep_surjective (n : ℕ) (x : baseLevel P (n + 1)) :
    ∃ y, baseStep P n y = x := by
  let f : (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1 + 1)) →+* (C ⧸ (Ideal.span {(p : C)}) ^ (n + 1)) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have hr := range_comap_of_surjective _ f hf
  have hx : (x : PrimeSpectrum _) ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [hr]
    intro z hz
    apply x.isPrime.mem_of_pow_mem 2
    have : z ^ 2 = 0 := by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hc : c ∈ (Ideal.span {(p : C)}) ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.pow_le_pow_right (show n + 1 + 1 ≤ (n + 1) * 2 by omega) ?_
      rw [pow_mul]
      exact Ideal.pow_mem_pow hc 2
    rw [this]
    exact Ideal.zero_mem _
  exact hx

/-- The reductions of a formal scheme have the same points. -/
theorem step_surjective (X : PadicFormalTarget P) (n : ℕ) (x : X.level (n + 1)) :
    ∃ y, X.step n y = x := by
  obtain ⟨b, hb⟩ := baseStep_surjective n (X.proj (n + 1) x)
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x b hb.symm
  refine ⟨(X.cartesian n).isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  exact hz

variable {Y : PadicFormalTarget P}

/-- A covering sieve is jointly surjective at every precision. -/
theorem cover_level {V : FormalEt Y} {S : Sieve V} (hS : S ∈ JEt Y V) (n : ℕ) (x : V.obj.level n) :
    ∃ (U : FormalEt Y) (f : U ⟶ V), S f ∧ ∃ y, f.left.app n y = x := by
  induction n with
  | zero => exact hS x
  | succ n ih =>
    obtain ⟨y, rfl⟩ := step_surjective V.obj n x
    obtain ⟨U, f, hf, z, rfl⟩ := ih y
    refine ⟨U, f, hf, U.obj.step n z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, f.left.naturality]

variable {U V W : FormalEt Y} (f : U ⟶ V) (g : W ⟶ V)

private theorem target_square {X Z : PadicFormalTarget P} (h : X ⟶ Z) (n : ℕ) :
    IsPullback (X.step n) (h.app n) (h.app (n + 1)) (Z.step n) := by
  apply IsPullback.of_bot _ (h.naturality n) (Z.cartesian n)
  rw [h.over, h.over]
  exact X.cartesian n

private def productStep (n : ℕ) : pullback (f.left.app n) (g.left.app n) ⟶
    pullback (f.left.app (n + 1)) (g.left.app (n + 1)) :=
  pullback.lift (pullback.fst _ _ ≫ U.obj.step n) (pullback.snd _ _ ≫ W.obj.step n)
    (by rw [Category.assoc, f.left.naturality, ← Category.assoc, pullback.condition,
      Category.assoc, ← g.left.naturality, Category.assoc])

private theorem productStep_cartesian (n : ℕ) :
    IsPullback (productStep f g n) (pullback.snd _ _) (pullback.snd _ _) (W.obj.step n) := by
  apply IsPullback.of_right _ (show productStep f g n ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ W.obj.step n from pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [productStep, pullback.lift_fst, g.left.naturality]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (target_square f.left n)

private def productTarget : PadicFormalTarget P where
  level n := pullback (f.left.app n) (g.left.app n)
  proj n := pullback.snd _ _ ≫ W.obj.proj n
  step := productStep f g
  cartesian n := (productStep_cartesian f g n).paste_vert (W.obj.cartesian n)

private def productSnd : productTarget f g ⟶ W.obj where
  app _ := pullback.snd _ _
  over _ := rfl
  naturality n := (productStep_cartesian f g n).w

private def productFst : productTarget f g ⟶ U.obj where
  app n := pullback.fst _ _
  over n := by
    change pullback.fst _ _ ≫ U.obj.proj n = pullback.snd _ _ ≫ W.obj.proj n
    rw [← f.left.over, ← Category.assoc, pullback.condition, Category.assoc, g.left.over]
  naturality _ := pullback.lift_fst _ _ _

/-- The fibre product of two charts is a chart, with the scheme fibre products as reductions. -/
private theorem exists_product :
    ∃ (Z : FormalEt Y) (a : Z ⟶ U) (b : Z ⟶ W), a ≫ f = b ≫ g ∧
      ∀ n, IsPullback (a.left.app n) (b.left.app n) (f.left.app n) (g.left.app n) := by
  have comm : productFst f g ≫ f.left = productSnd f g ≫ g.left :=
    PadicFormalTarget.Hom.ext (funext fun _ => pullback.condition)
  let Z : FormalEt Y :=
    { obj := productTarget f g
      hom := productSnd f g ≫ W.hom
      etale n := by
        have := FormalEt.etale_map f n
        have := W.etale n
        exact inferInstanceAs (Etale (pullback.snd (f.left.app n) (g.left.app n) ≫ W.hom.app n)) }
  let a : Z ⟶ U := ⟨productFst f g, by
    change productFst f g ≫ U.hom = productSnd f g ≫ W.hom
    rw [← f.w, ← Category.assoc, comm, Category.assoc, g.w]⟩
  let b : Z ⟶ W := ⟨productSnd f g, rfl⟩
  exact ⟨Z, a, b, FormalEt.Hom.ext comm, fun n => IsPullback.of_hasPullback _ _⟩

end Geometry

section Sheaves

private theorem isSheaf_of_forget {R : Type u} [CommRing R] {Y : PadicFormalTarget P}
    {F : (FormalEt Y)ᵒᵖ ⥤ ModuleCat.{u + 1} R}
    (h : ∀ (V : FormalEt Y) (S : Sieve V), S ∈ JEt Y V →
      Presieve.IsSheafFor (F ⋙ forget (ModuleCat.{u + 1} R)) S.arrows) :
    Presheaf.IsSheaf (JEt Y) F := by
  have : HasLimitsOfSize.{u + 1, u + 1} (ModuleCat.{u + 1} R) :=
    ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1}
  have : PreservesLimitsOfSize.{u + 1, u + 1} (forget (ModuleCat.{u + 1} R)) :=
    ModuleCat.forget_preservesLimitsOfSize.{u + 1, u + 1, u + 1}
  refine (Presheaf.isSheaf_iff_isSheaf_comp (JEt Y) F (forget (ModuleCat.{u + 1} R))).mpr ?_
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun V S hS => h V S hS

variable (Y : PadicFormalTarget P) (j : ℕ)

private theorem level_isSheafFor (n : ℕ) {V : FormalEt Y} {S : Sieve V} (hS : S ∈ JEt Y V) :
    Presieve.IsSheafFor ((((forgetEt Y).op ⋙ levelFunctor P j n)) ⋙ forget _) S.arrows := by
  intro s hs
  let κ := Σ U : FormalEt Y, {f : U ⟶ V // S f}
  let U (i : κ) : Scheme.{u} := i.1.obj.level n
  let h (i : κ) : U i ⟶ V.obj.level n := i.2.val.left.app n
  let t (i : κ) : schemeForms (levelBase i.1.obj n) j := s i.2.val i.2.property
  have hc : ∀ (i i' : κ) (T : CommAlgCat.{u} C) (a : Spec (CommRingCat.of T) ⟶ U i)
      (b : Spec (CommRingCat.of T) ⟶ U i') (ha : a ≫ levelBase i.1.obj n = specBase T)
      (hb : b ≫ levelBase i'.1.obj n = specBase T), a ≫ h i = b ≫ h i' →
        (t i).val ⟨T, a, ha⟩ = (t i').val ⟨T, b, hb⟩ := by
    intro i i' T a b ha hb e
    obtain ⟨Z, q, r, comm, hZ⟩ := exists_product i.2.val i'.2.val
    let c := (hZ n).lift a b e
    have ca : c ≫ q.left.app n = a := (hZ n).lift_fst _ _ _
    have cb : c ≫ r.left.app n = b := (hZ n).lift_snd _ _ _
    have hcZ : c ≫ levelBase Z.obj n = specBase T := by
      rw [← app_levelBase q.left n, ← Category.assoc, ca, ha]
    have key : levelPull q.left j n (t i) = levelPull r.left j n (t i') :=
      hs q r i.2.property i'.2.property comm
    have k := congrArg (fun z : schemeForms (levelBase Z.obj n) j => z.val ⟨T, c, hcZ⟩) key
    exact (schemeForms_congr (t i) ca.symm ha _).trans
      (k.trans (schemeForms_congr (t i') cb _ hb))
  obtain ⟨z, hz, hu⟩ := schemeForms_glue h (fun i => app_levelBase i.2.val.left n)
    (fun i => FormalEt.etale_map i.2.val n) (fun x => by
      obtain ⟨T, f, hf, y, hy⟩ := cover_level hS n x
      exact ⟨⟨T, f, hf⟩, y, hy⟩) t hc
  exact ⟨z, fun T f hf => hz ⟨T, f, hf⟩, fun z' hz' => hu z' fun i => hz' i.2.val i.2.property⟩

private theorem hat_isSheafFor {V : FormalEt Y} {S : Sieve V} (hS : S ∈ JEt Y V) :
    Presieve.IsSheafFor (((forgetEt Y).op ⋙ continuousFunctor P j) ⋙ forget _) S.arrows := by
  intro s hs
  let s' (U : FormalEt Y) (f : U ⟶ V) (hf : S f) : continuousForms U.obj j := s f hf
  have ex (n : ℕ) := level_isSheafFor Y j n hS (fun U f hf => (s' U f hf).val n)
    (fun U U' Z a b f f' hf hf' e =>
      congrArg (fun z : continuousForms Z.obj j => z.val n) (hs a b hf hf' e))
  choose z hz hu using ex
  have hz' (n : ℕ) {U : FormalEt Y} (f : U ⟶ V) (hf : S f) :
      levelPull f.left j n (z n) = (s' U f hf).val n := hz n f hf
  let t : ∀ n, levelForms V.obj j n := z
  refine ⟨(⟨t, fun n => ?_⟩ : continuousForms V.obj j), fun U f hf => ?_, fun t' ht' => ?_⟩
  · refine hu n _ fun U f hf => ?_
    change levelPull f.left j n (levelStep V.obj j n (z (n + 1))) = (s' U f hf).val n
    exact (LinearMap.congr_fun (levelStep_pull f.left j n) (z (n + 1))).symm.trans
      ((congrArg (levelStep U.obj j n) (hz' (n + 1) f hf)).trans
        (continuousForms_step (s' U f hf) n))
  · exact Subtype.ext (funext fun n => hz' n f hf)
  · refine Subtype.ext (funext fun n => ?_)
    exact hu n _ fun U f hf =>
      congrArg (fun z : continuousForms U.obj j => z.val n) (ht' f hf)

/-- Forms at one precision satisfy étale descent. -/
theorem levelFunctor_isSheaf (n : ℕ) :
    Presheaf.IsSheaf (JEt Y) ((forgetEt Y).op ⋙ levelFunctor P j n) :=
  isSheaf_of_forget fun _ _ hS => level_isSheafFor Y j n hS

/-- Continuous forms satisfy étale descent. -/
theorem continuousFunctor_isSheaf :
    Presheaf.IsSheaf (JEt Y) ((forgetEt Y).op ⋙ continuousFunctor P j) :=
  isSheaf_of_forget fun _ _ hS => hat_isSheafFor Y j hS

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sheaf on the formal étale site of `Y`
of relative `j`-forms on the reductions modulo `p^(n+1)`. -/
@[expose] def omegaLevel (n : ℕ) : Sheaf (JEt Y) (ModuleCat.{u + 1} C) :=
  ⟨(forgetEt Y).op ⋙ levelFunctor P j n, levelFunctor_isSheaf Y j n⟩

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212, the sheaf `Ω̂^j` of (2:eq:p-ht-forms). The
sheaf of continuous relative `j`-forms over the residue ring `C = A/I` on the formal étale site
of `Y`: compatible systems of relative forms on the reductions of the charts. -/
@[expose] def omegaHat : Sheaf (JEt Y) (ModuleCat.{u + 1} C) :=
  ⟨(forgetEt Y).op ⋙ continuousFunctor P j, continuousFunctor_isSheaf Y j⟩

/-- The sections of `omegaHat` on any chart are the compatible systems of forms. -/
theorem omegaHat_obj (V : FormalEt Y) :
    (omegaHat Y j).obj.obj (op V) = ModuleCat.of C (continuousForms V.obj j) := by rfl

/-- The restriction maps of `omegaHat` are pullbacks of forms at every precision. -/
theorem omegaHat_map {V W : FormalEt Y} (f : V ⟶ W) :
    (omegaHat Y j).obj.map f.op = ModuleCat.ofHom (continuousPull f.left j) := by rfl

/-- Reduction from precision `p^(n+2)` to `p^(n+1)`, as a map of sheaves. -/
@[expose] def omegaStep (n : ℕ) : omegaLevel Y j (n + 1) ⟶ omegaLevel Y j n :=
  ⟨{ app V := ModuleCat.ofHom (levelStep V.unop.obj j n)
     naturality _ _ f := congrArg ModuleCat.ofHom (levelStep_pull f.unop.left j n) }⟩

/-- Reduction of continuous forms to precision `p^(n+1)`. -/
@[expose] def omegaReduce (n : ℕ) : omegaHat Y j ⟶ omegaLevel Y j n :=
  ⟨{ app V := ModuleCat.ofHom ((LinearMap.proj n).comp (continuousForms V.unop.obj j).subtype)
     naturality _ _ _ := rfl }⟩

theorem omegaReduce_step (n : ℕ) :
    omegaReduce Y j (n + 1) ≫ omegaStep Y j n = omegaReduce Y j n := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact continuousForms_step (X := V.unop.obj) s n

/-- The inverse system of the finite-level sheaves of forms. -/
@[expose] def omegaTower : ℕᵒᵖ ⥤ Sheaf (JEt Y) (ModuleCat.{u + 1} C) :=
  Functor.ofOpSequence (omegaStep Y j)

/-- The cone of reductions of continuous forms. -/
@[expose] def omegaCone : Cone (omegaTower Y j) where
  pt := omegaHat Y j
  π := NatTrans.ofOpSequence (omegaReduce Y j) (fun n => by
    refine (Category.id_comp _).trans ((omegaReduce_step Y j n).symm.trans ?_)
    exact congrArg (omegaReduce Y j (n + 1) ≫ ·)
      (Functor.ofOpSequence_map_homOfLE_succ (omegaStep Y j) n).symm)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The sheaf of continuous forms is the inverse
limit of the sheaves of relative forms on the reductions. -/
def omegaHatIsLimit : IsLimit (omegaCone Y j) := by
  have hs (s : Cone (omegaTower Y j)) (n : ℕ) :
      s.π.app (op (n + 1)) ≫ omegaStep Y j n = s.π.app (op n) :=
    (congrArg (s.π.app (op (n + 1)) ≫ ·)
      (Functor.ofOpSequence_map_homOfLE_succ (omegaStep Y j) n).symm).trans
        (s.w (homOfLE (Nat.le_succ n)).op)
  have hv (s : Cone (omegaTower Y j)) (n : ℕ) (V : (FormalEt Y)ᵒᵖ) (x : s.pt.obj.obj V) :
      levelStep V.unop.obj j n ((s.π.app (op (n + 1))).hom.app V x) =
        (s.π.app (op n)).hom.app V x :=
    congrArg (fun f : s.pt ⟶ omegaLevel Y j n => f.hom.app V x) (hs s n)
  exact
    { lift s := ⟨{
        app V := ModuleCat.ofHom
          { toFun := fun x => ⟨fun n => (s.π.app (op n)).hom.app V x, fun n => hv s n V x⟩
            map_add' := fun x y => Subtype.ext (funext fun n =>
              map_add ((s.π.app (op n)).hom.app V).hom x y)
            map_smul' := fun c x => Subtype.ext (funext fun n =>
              map_smul ((s.π.app (op n)).hom.app V).hom c x) }
        naturality V W f := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact Subtype.ext (funext fun n =>
            ConcreteCategory.congr_hom ((s.π.app (op n)).hom.naturality f) x) }⟩
      fac s n := rfl
      uniq s m h := by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subtype.ext (funext fun n =>
          congrArg (fun f : s.pt ⟶ omegaLevel Y j n => f.hom.app V x) (h (op n))) }

end Sheaves

section Differential

variable (j : ℕ)

/-- The exterior differential of relative forms on a scheme over an affine base. -/
@[expose] def schemeDifferential {k : Type u} [CommRing k] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of k)) : schemeForms g j →ₗ[k] schemeForms g (j + 1) where
  toFun s := ⟨fun x => KaehlerDifferential.deRhamDifferential j (s.val x), fun x _ φ e =>
    (pullForms_differential φ j (s.val x)).trans
      (congrArg (KaehlerDifferential.deRhamDifferential j) (schemeForms_map s φ e))⟩
  map_add' s t := Subtype.ext (funext fun x => map_add (KaehlerDifferential.deRhamDifferential j)
    (s.val x) (t.val x))
  map_smul' c s := Subtype.ext (funext fun x =>
    map_smul (KaehlerDifferential.deRhamDifferential j) c (s.val x))

theorem schemeDifferential_val {k : Type u} [CommRing k] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of k)) (s : schemeForms g j) (x : AffinePoint g) :
    (schemeDifferential j g s).val x = KaehlerDifferential.deRhamDifferential j (s.val x) := by
  rfl

/-- The differential of continuous forms on a formal scheme, computed at every precision. -/
@[expose] def continuousDifferential (X : PadicFormalTarget P) :
    continuousForms X j →ₗ[C] continuousForms X (j + 1) where
  toFun s := ⟨fun n => schemeDifferential j (levelBase X n) (s.val n), fun n =>
    congrArg (schemeDifferential j (levelBase X n)) (continuousForms_step s n)⟩
  map_add' s t := Subtype.ext (funext fun n =>
    map_add (schemeDifferential j (levelBase X n)) (s.val n) (t.val n))
  map_smul' c s := Subtype.ext (funext fun n =>
    map_smul (schemeDifferential j (levelBase X n)) c (s.val n))

theorem continuousDifferential_val (X : PadicFormalTarget P) (s : continuousForms X j) (n : ℕ) :
    (continuousDifferential j X s).val n = schemeDifferential j (levelBase X n) (s.val n) := by
  rfl

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The exterior differential on the sheaves of
continuous forms, in every degree. In degree zero it is `f ↦ df`. -/
@[expose] def omegaD (Y : PadicFormalTarget P) : omegaHat Y j ⟶ omegaHat Y (j + 1) :=
  ⟨{ app V := ModuleCat.ofHom (continuousDifferential j V.unop.obj)
     naturality _ _ _ := rfl }⟩

/-- Consecutive differentials compose to zero. -/
theorem omegaD_comp (Y : PadicFormalTarget P) : omegaD j Y ≫ omegaD (j + 1) Y = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact Subtype.ext (funext fun n => Subtype.ext (funext fun x =>
    KaehlerDifferential.deRhamDifferential_comp_self j _))

end Differential

end Masullo.Foundations.PrismaticSite.ContinuousForms
