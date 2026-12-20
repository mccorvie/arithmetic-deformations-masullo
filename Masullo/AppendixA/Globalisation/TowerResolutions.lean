module

public import Masullo.AppendixA.Globalisation.CosimplicialRings
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.Abelian
import Masullo.AppendixA.Globalisation.TowerResolutions_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 71–72 (TeX lines 4812–4905): local sequences and their towers.
Definition 5.8.2 (`def:i46-resolution-words`, TeX 4812–4835), Definition 5.8.3
(`def:i46-alternating-words`, TeX 4840–4853), Lemma 5.8.4 (`lem:i46-tower-comparison`, TeX
4856–4878), Definition 5.8.5 (`def:i46-tower-roof`, TeX 4880–4887) and Lemma 5.8.6
(`lem:i46-tower-roof`, TeX 4888–4905).

Conventions (whole file).
* `X` is smooth over `S` throughout §5.8 (TeX 4813); the constructions are stated for an arbitrary
  `S`-scheme `f : X → Spec S` (helpers; no paper claim at that level) and every paper claim binds
  `(_hf : Smooth f)`. `𝒦_X` is a model `M : GlobalModel f` of Proposition 5.6.2 (`Sec5i`), a complex
  of sheaves of small `Ŝ`-modules on `(X₀)_ét`, lifted to sheaves of `ShU`-modules (`hatCx`,
  `Sec5n`), `ShU = ULift.{1} Ŝ`.
* As in `Sec5j`–`Sec5m`, the geometric parameter over a chart `U` is an *affine* étale `V → U₀`
  (the affine étale site is a dense subsite of `(U₀)_ét`, Mathlib `Scheme.AffineEtale.sheafEquiv`),
  the chart `U` with its family of presentations is a `FlagChart` (Definition 5.7.9), and
  `M_{−;m,N}` is the restriction of the structure sheaf `𝒪_{q;m,N}` to the flag product `𝓕_{U,I}`.
* Coefficients are `A`-modules, `A = Ŝ`, in the universe of the large sites (`ModuleCat.{1} ShU`).
  The structure sheaves `𝒪_{q;m,N}` of `Sec5l` are formed `S`-linearly; at precision `(m, N)` they
  are killed by `hᵐ` and hence carry a unique compatible `A`-module structure
  (`A/(hᵐ) = S/(hᵐ)`). We quantify over every `A`-linear lift `H` (`IsHatLift`), as in
  `towerHat` (`Sec5n`), extended to all precisions.
* Towers live in the varying-coefficient category: a tower `T` is *killed* when `hᵐ` (`m = n + 1`)
  acts by zero on every term of `T_n` (`IsKilledTower`), i.e. `T_n` is a complex of
  `A_m`-modules. Equivalences of towers are isomorphisms in the localization of the killed towers at
  the objectwise quasi-isomorphisms (`killedQis`), so they remain linear over the varying
  coefficients (localizing among arbitrary `A`-towers would lose this: already at level one
  `0 → A₁ →^h A₂ → A₁ → 0` is nonsplit over `A`, whereas `Ext¹_{A₁}(A₁, A₁) = 0`).
* The tower `{K ⊗^L_A A_m}_m` is represented through compatible quotients of a termwise
  `h`-torsion-free replacement `P → K` (`RepresentsRed`): the quotients `P/hᵐ` form a killed tower
  computing `K ⊗^L_A A_m` (the ordinary mapping cone of `hᵐ` need not be killed termwise). The tower
  index `n` corresponds to `m = n + 1`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.8.2: local sequences and their structure modules -/

section LocalSequences

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.8.2, p. 550, `def:i46-resolution-words`, ADI TeX lines 4819–4826. An étale
covering of `X` by affine charts `U → X` with étale coordinates, in a fixed universe, each with a
chosen family of presentations with chosen equations of `R` (indexed by labels `I_U`) containing the
distinguished polynomial presentation `∗` and the auxiliary étale coordinates and lifts of
Proposition 5.5.7 (`FlagChart`, Definition 5.7.9); the charts are jointly surjective. -/
structure ResolutionCover where
  /-- The index set of the selected charts. -/
  κ : Type 1
  /-- The labels of the presentations chosen on each chart. -/
  I : κ → Type 1
  /-- The selected charts with their families of presentations. -/
  chart : ∀ u, FlagChart f (I u)
  /-- The charts cover `X`. -/
  covers : ∀ x : X, ∃ (u : κ) (y : Spec (CommRingCat.of (chart u).R)), (chart u).chart.base y = x

variable {f} {I : Type 1}

/-- Paper: Complete Definition A.5.8.2, p. 550, display (A.5.8.2). The inclusion `ι_U : Δ_inj → W_U` of the
constant-index sequences, `[n] ↦ (∗, …, ∗)` (`n + 1` entries). -/
@[expose] def constWords (i : I) : DeltaInj ⥤ Word I where
  obj w := ⟨Word.len w, fun _ ↦ i⟩
  map e := ⟨@Word.Hom.emb Unit _ _ e, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.2, p. 550. Currying a presheaf on `A × 𝒫_I` (`𝒫_I = W_Iᵒᵖ`) into a
covariant diagram, indexed by the sequences, of presheaves on `A`. -/
@[expose] def curryWords (A : Type*) [Category* A] (W : Type*) [Category* W] (E : Type*) [Category* E] :
    ((A × Wᵒᵖ)ᵒᵖ ⥤ E) ⥤ (W ⥤ Aᵒᵖ ⥤ E) :=
  (Functor.whiskeringLeft _ _ E).obj (CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv A Wᵒᵖ).inverse) ⋙
    Functor.curry ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp W)

/-- Paper: Complete Definition A.5.8.2, p. 550, display (A.5.8.3). The sequence sheaves `M_{w;m,N}` of a chart,
for all precisions: the presheaf `(V, w) ↦ 𝒪_{q;m,N}(U, T_w, V)` on `𝓕_{U,I}`, lifted to the universe
of the large sites. -/
@[expose] def seqSystem (c : FlagChart f I) :
    Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} SU) :=
  structureSystem f ⋙ (Functor.whiskeringLeft _ _ _).obj c.toSite.op ⋙
    (Functor.whiskeringRight _ _ _).obj liftSU

/-- Paper: Complete Definition A.5.8.2, p. 550, ADI TeX lines 4843–4847 ("on `V → U₀` its sections are
`𝒪_{q;m,N}(U, T_w, V)`"). The value of `M_{w;m,N}` on `V`. -/
theorem seqSystem_obj (c : FlagChart f I) (p : Precision) (V : (fibreSpec c.R).AffineEtale)
    (w : Word I) :
    ((seqSystem c).obj (op p)).obj (op (V, op w)) =
      liftSU.obj (((structureSystem f).obj (op p)).obj (op (c.triple V w))) :=
  rfl

/-- Paper: Complete Definition A.5.8.2, p. 550 (the module (A.5.8.3) is killed by `hᵐ`, so it is an
`A_m`-module, `A_m = A/(hᵐ) = S/(hᵐ)`). An `A`-linear structure `H` on the sequence sheaves of all
precisions: a system of presheaves of `ShU`-modules whose restriction of scalars along `S → Ŝ` is
the system `seqSystem c`. -/
@[expose] def IsHatLift (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) : Prop :=
  Nonempty (H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)

section Sec5qCompletion

open scoped TensorProduct

/-- The finite-precision tensor description transports annihilation by `h ^ m`. -/
private theorem sec5q_structure_torsion (hf : Smooth f) (p : Precision) (T : SiteTriple f)
    (x : ((structureSystem f).obj (op p)).obj (op T)) : (h ^ p.m : S) • x = 0 := by
  obtain ⟨-, hkill, e, hlinear, -, -⟩ := structureSystem_spec f hf
  obtain ⟨s, hs, hM⟩ := hkill p T
  obtain ⟨Cs, _, π, hπ⟩ := exists_etaleLift T.T hs T.V
  have ht (t : Cs ⊗[T.A] structureModule T.T p.m p.N) :
      algebraMap S T.A (h ^ p.m) • t = 0 := by
    refine TensorProduct.inductionOn t (fun c y ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [← TensorProduct.tmul_smul, algebraMap_smul,
        structureModule_torsion (R := T.R) ⟨T.A, T.T⟩ p.m p.N y, TensorProduct.tmul_zero]
    · rw [smul_add, ha, hb, add_zero]
  apply (e (op p) T s Cs π hs hπ hM).injective
  rw [hlinear, ht, map_zero]

/-- The completion map is bijective on a module annihilated by a power of `h`. -/
private theorem sec5q_completion_bijective (M : ModuleCat.{0} S) (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) :
    Function.Bijective (AdicCompletion.of (Ideal.span {h}) M) := by
  let J : Ideal S := Ideal.span {h}
  have hzero : (J ^ m • ⊤ : Submodule S M) = ⊥ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    apply le_bot_iff.mp
    rintro _ ⟨y, -, rfl⟩
    exact (Submodule.mem_bot _).2 (hm y)
  refine AdicCompletion.of_bijective_iff.2 { haus' := ?_, prec' := ?_ }
  · intro x hx
    have hxm := hx m
    rw [hzero] at hxm
    exact SModEq.bot.1 hxm
  · intro g hg
    refine ⟨g m, fun n ↦ ?_⟩
    rcases le_total n m with hn | hn
    · exact hg hn
    · have hgm := hg hn
      rw [hzero] at hgm
      rw [SModEq.bot.1 hgm]
      exact SModEq.refl (g n)

private def sec5q_completion : ModuleCat.{0} S ⥤ ModuleCat.{0} Sh where
  obj M := ModuleCat.of Sh (AdicCompletion (Ideal.span {h}) M)
  map g := ModuleCat.ofHom (AdicCompletion.map (Ideal.span {h}) g.hom)
  map_id M := by
    rw [ModuleCat.hom_id, AdicCompletion.map_id]
    rfl
  map_comp g g' := by
    rw [ModuleCat.hom_comp, ← AdicCompletion.map_comp]
    rfl

private def sec5q_completionMap (M : ModuleCat.{0} S) :
    liftSU.obj M →ₗ[SU] ((sec5q_completion ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn).obj M where
  toFun x := ULift.up (AdicCompletion.of (Ideal.span {h}) M (ULift.down x))
  map_add' x y := ULift.ext (map_add (AdicCompletion.of (Ideal.span {h}) M) (ULift.down x) (ULift.down y))
  map_smul' s x := ULift.ext
    (((AdicCompletion.of (Ideal.span {h}) M).map_smul (downSU s) (ULift.down x)).trans
      (algebraMap_smul Sh (downSU s) _).symm)

private def sec5q_completionUnit :
    liftSU ⟶ (sec5q_completion ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn where
  app M := ConcreteCategory.ofHom (C := ModuleCat.{1} SU) (sec5q_completionMap M)
  naturality M N g := by
    ext x
    exact ULift.ext ((AdicCompletion.map_of (Ideal.span {h}) g.hom (ULift.down x)).symm)

private theorem sec5q_completionUnit_isIso (M : ModuleCat.{0} S) (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) : IsIso (sec5q_completionUnit.app M) := by
  have hb := sec5q_completion_bijective M m hm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y hxy
    exact ULift.ext (hb.1 (congrArg ULift.down hxy))
  · intro y
    obtain ⟨z, hz⟩ := hb.2 (ULift.down y)
    exact ⟨ULift.up z, ULift.ext hz⟩

end Sec5qCompletion

/-- Paper: Complete Definition A.5.8.2, p. 550. For `X` smooth over `S` the sequence sheaves carry an
`A`-linear structure (the values at precision `(m, N)` are `S/(hᵐ)`-modules). -/
theorem exists_hatLift (_hf : Smooth f) (c : FlagChart f I) : ∃ H, IsHatLift c H := by
  let G := structureSystem f ⋙ (Functor.whiskeringLeft _ _ _).obj c.toSite.op
  let H := G ⋙ (Functor.whiskeringRight _ _ _).obj (sec5q_completion ⋙ liftHat)
  let η : seqSystem c ⟶ H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) :=
    { app := fun p ↦ Functor.whiskerLeft (G.obj p) sec5q_completionUnit
      naturality := fun p q u ↦ by
        ext Y : 2
        exact sec5q_completionUnit.naturality ((G.map u).app Y) }
  have (p : Precisionᵒᵖ) : IsIso (η.app p) := by
    have (Y : _) : IsIso ((η.app p).app Y) :=
      sec5q_completionUnit_isIso _ p.unop.m
        (sec5q_structure_torsion _hf p.unop (c.toSite.obj Y.unop))
    exact NatIso.isIso_of_isIso_app _
  have : IsIso η := NatIso.isIso_of_isIso_app _
  exact ⟨H, ⟨(asIso η).symm⟩⟩

section Sec5qUniqueness

/-- Each completed scalar has a polynomial representative modulo `h ^ m`. -/
private theorem sec5q_scalar_approx (m : ℕ) (a : ShU) :
    ∃ (b : SU) (d : ShU), a = hatIn b + hatIn (ULift.up (h ^ m)) * d := by
  let J : Ideal S := Ideal.span {h}
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (J ^ m • ⊤ : Submodule S S)
    (AdicCompletion.eval J S m (ULift.down a))
  have hker : ULift.down a - algebraMap S Sh b ∈ (AdicCompletion.eval J S m).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hb.symm
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (I := J) (M := S) (Submodule.fg_span_singleton h),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hker
  obtain ⟨d, -, hd⟩ := hker
  refine ⟨ULift.up b, ULift.up d, ULift.ext ?_⟩
  exact eq_add_of_sub_eq' (hd.symm.trans (algebraMap_smul Sh (h ^ m) d).symm)

/-- A lifted finite-precision structure module is still annihilated by `h ^ m`. -/
private theorem sec5q_lift_killed (hf : Smooth f) (p : Precision) (T : SiteTriple f)
    (M : ModuleCat.{1} ShU) (e : (ModuleCat.restrictScalars hatIn).obj M ≅
      liftSU.obj (((structureSystem f).obj (op p)).obj (op T))) (x : M) :
    hatIn (ULift.up (h ^ p.m)) • x = 0 := by
  let s : SU := ULift.up (h ^ p.m)
  have hx : s • e.hom x = 0 :=
    ULift.ext (sec5q_structure_torsion hf p T (ULift.down (e.hom x)))
  have he : e.hom (s • (show (ModuleCat.restrictScalars hatIn).obj M from x)) = e.hom 0 :=
    (e.hom.hom.map_smul s x).trans (hx.trans e.hom.hom.map_zero.symm)
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 he

/-- Restricting scalars is full on maps between modules annihilated by the same power of `h`. -/
private theorem sec5q_lift_hom {M N : ModuleCat.{1} ShU} (m : ℕ)
    (hM : ∀ x : M, hatIn (ULift.up (h ^ m)) • x = 0)
    (hN : ∀ y : N, hatIn (ULift.up (h ^ m)) • y = 0)
    (g : (ModuleCat.restrictScalars hatIn).obj M ⟶ (ModuleCat.restrictScalars hatIn).obj N) :
    ∃ g' : M ⟶ N, (ModuleCat.restrictScalars hatIn).map g' = g := by
  let g' : M →ₗ[ShU] N :=
    { toFun := g
      map_add' := g.hom.map_add
      map_smul' := fun a x ↦ by
        let y : N := g x
        obtain ⟨b, d, ha⟩ := sec5q_scalar_approx m a
        show g (a • x) = a • y
        have hx : a • x = hatIn b • x := by rw [ha, add_smul, mul_smul, hM, add_zero]
        have hy : a • y = hatIn b • y := by rw [ha, add_smul, mul_smul, hN, add_zero]
        rw [hx, hy]
        exact g.hom.map_smul b x }
  exact ⟨ModuleCat.ofHom g', by ext x; rfl⟩

/-- Component lifts through a faithful functor satisfy naturality. -/
private theorem sec5q_lift_natTrans {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : B ⥤ D) [F.Faithful] {P Q : A ⥤ B} (g : P ⋙ F ⟶ Q ⋙ F)
    (h : ∀ a, ∃ f : P.obj a ⟶ Q.obj a, F.map f = g.app a) :
    ∃ g' : P ⟶ Q, ((Functor.whiskeringRight _ _ _).obj F).map g' = g := by
  choose app happ using h
  refine ⟨⟨app, fun a b u ↦ F.map_injective ?_⟩, ?_⟩
  · simp only [Functor.map_comp, happ]
    exact g.naturality u
  · exact NatTrans.ext (funext happ)

end Sec5qUniqueness

/-- Paper: Complete Definition A.5.8.2, p. 550. The `A`-linear structure is unique: for any two lifts with
identifications `α, β` of their underlying `S`-linear systems with `seqSystem c`, there is a unique
isomorphism `H ≅ H'` compatible with `α` and `β` over the fixed underlying system (an `S`-module
killed by `hᵐ` has a unique compatible `Ŝ`-module structure). -/
theorem hatLift_unique (_hf : Smooth f) (c : FlagChart f I)
    (H H' : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (α : H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)
    (β : H' ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c) :
    ∃! e : H ≅ H',
      Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ _).obj
        (ModuleCat.restrictScalars hatIn)) ≪≫ β = α := by
  let F := ModuleCat.restrictScalars.{1} hatIn
  let G := (Functor.whiskeringRight (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ) _ _).obj F
  let G' := (Functor.whiskeringRight Precisionᵒᵖ _ _).obj G
  let δ := α ≪≫ β.symm
  obtain ⟨g, hg⟩ := sec5q_lift_natTrans G δ.hom (fun p ↦
    sec5q_lift_natTrans F (δ.hom.app p) (fun Y ↦ by
      let T := c.toSite.obj Y.unop
      have ha : F.obj ((H.obj p).obj Y) ≅
          liftSU.obj (((structureSystem f).obj p).obj (op T)) := (α.app p).app Y
      have hb : F.obj ((H'.obj p).obj Y) ≅
          liftSU.obj (((structureSystem f).obj p).obj (op T)) := (β.app p).app Y
      exact sec5q_lift_hom p.unop.m (sec5q_lift_killed _hf p.unop T _ ha)
        (sec5q_lift_killed _hf p.unop T _ hb) _))
  have : IsIso (G'.map g) := by
    rw [show G'.map g = δ.hom from hg]
    infer_instance
  have : IsIso g := isIso_of_reflects_iso g G'
  have he : Functor.isoWhiskerRight (asIso g) G ≪≫ β = α := by
    apply Iso.ext
    exact (congrArg (· ≫ β.hom) hg).trans (by simp only [δ, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  refine ⟨asIso g, he, fun e he' ↦ ?_⟩
  apply Iso.ext
  apply G'.map_injective
  apply (cancel_mono β.hom).1
  exact (congrArg Iso.hom he').trans (congrArg Iso.hom he).symm

end LocalSequences

/-! ### Definition 5.8.3: the alternating complex of the constant-index sequences -/

section Alternating

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Definition A.5.8.3, p. 550. The precision poset as a product of the two indices `m` and `N`
(both positive). -/
@[expose] def precPair : ℕ+ᵒᵖ × ℕ+ᵒᵖ ⥤ Precisionᵒᵖ where
  obj x := op (Precision.mk x.1.unop x.2.unop)
  map g := (homOfLE (show Precision.mk _ _ ≤ Precision.mk _ _ from
    Prod.mk_le_mk.2 ⟨leOfHom g.1.unop, leOfHom g.2.unop⟩)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.3, p. 550. The tower index `n ↦ m = n + 1`. -/
@[expose] def shiftPos : ℕᵒᵖ ⥤ ℕ+ᵒᵖ :=
  (Monotone.functor (f := fun n : ℕ ↦ (⟨n + 1, n.succ_pos⟩ : ℕ+))
    (fun _ _ hab ↦ Nat.succ_le_succ hab)).op

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4), `V_{U,m} = lim_N V_{U,m,N}`, for all sequences:
the limit over the factorial precision `N` of an `A`-linear structure `H`, as a tower in
`m ≥ 1`. -/
@[expose] def limTower {A : Type 1} [Category.{0} A] {W : Type 1} [Category.{0} W]
    (H : Precisionᵒᵖ ⥤ ((A × Wᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ ((A × Wᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU) :=
  Functor.curry.obj (precPair ⋙ H) ⋙ lim

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4), `V_{U,m} = ι_U^* M_{−;m,N}` and its limit over
`N`. The tower in `m` of semicosimplicial presheaves `[n] ↦ (V ↦ V_{U,m}(V)([n]))` on the affine
étale site of `U₀`. -/
@[expose] def towerPresheaf (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ DeltaInj ⥤ (fibreSpec c.R).AffineEtaleᵒᵖ ⥤ ModuleCat.{1} ShU :=
  limTower H ⋙ curryWords _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (constWords c.D.star)

section Sec5qTowerSheaves

private theorem sec5q_flagSlice_continuous (R : CommAlgCat.{0} S) (w : Word I) :
    (flagSlice R I w).IsContinuous (Scheme.AffineEtale.topology (fibreSpec R))
      (flagProdTopology R I) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ ⟨?_⟩
  · intro P V T x hx Y₁ Y₂ Z f₁ f₂ g₁ g₂ h₁ h₂ he
    let a₁ : Z.1 ⟶ Y₁ := f₁.1
    let a₂ : Z.1 ⟶ Y₂ := f₂.1
    have he₁ : a₁ ≫ g₁ = a₂ ≫ g₂ := congrArg Prod.fst he
    have he₂ : f₁.2 = f₂.2 := by
      have e : f₁.2 ≫ 𝟙 (op w) = f₂.2 ≫ 𝟙 (op w) := congrArg Prod.snd he
      exact (Category.comp_id f₁.2).symm.trans (e.trans (Category.comp_id f₂.2))
    let j : Z ⟶ (flagSlice R I w).obj Z.1 := (𝟙 Z.1, f₁.2)
    have hj₁ : j ≫ (flagSlice R I w).map a₁ = f₁ :=
      Prod.ext (Category.id_comp _) (Category.comp_id _)
    have hj₂ : j ≫ (flagSlice R I w).map a₂ = f₂ :=
      Prod.ext (Category.id_comp _) ((Category.comp_id _).trans he₂)
    rw [← hj₁, ← hj₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (P.obj.map j.op) (hx a₁ a₂ h₁ h₂ he₁)
  · intro V T hT
    rw [flagProdTopology, GrothendieckTopology.mem_sInf]
    exact fun J hJ ↦ hJ V w T hT

end Sec5qTowerSheaves

/-- Paper: Complete Definition A.5.8.3, p. 550 (the terms of (A.5.8.4) are sheaves on `(U₀)_ét`). For `X` smooth
over `S` and an `A`-linear structure `H`, every `V_{U,m}([n])` is a sheaf on the affine étale site of
`U₀` (a limit of the sheaves `M_{ι[n];m,N}`). -/
theorem towerPresheaf_isSheaf (_hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H) (m : ℕ+ᵒᵖ) (k : DeltaInj) :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology (fibreSpec c.R))
      (((towerPresheaf c H).obj m).obj k) := by
  obtain ⟨α⟩ := _hH
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let K := flagProdTopology c.R I
  let w := (constWords c.D.star).obj k
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{1} ShU)).obj (flagSlice c.R I w).op
  let D := (Functor.curry.obj (precPair ⋙ H)).obj m
  have hH (p : Precisionᵒᵖ) : Presheaf.IsSheaf K (H.obj p) := by
    have : c.toSite.IsContinuous K (siteTopology f) := c.toSite_isContinuous
    have hs : Presheaf.IsSheaf K ((seqSystem c).obj p) :=
      c.toSite.op_comp_isSheaf_of_isSheaf _ _ _ (structureSystem_isSheaf f p)
    have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
    have : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) :=
      (ModuleCat.extendRestrictScalarsAdj.{0, 1, 1} hatIn).rightAdjoint_preservesLimits
    have : ReflectsLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) :=
      reflectsLimits_of_reflectsIsomorphisms
    exact Presheaf.isSheaf_of_isSheaf_comp K _ (ModuleCat.restrictScalars hatIn)
      ((Presheaf.isSheaf_of_iso_iff (J := K) (α.app p)).2 hs)
  have : (flagSlice c.R I w).IsContinuous J K := sec5q_flagSlice_continuous c.R w
  have hD (N : ℕ+ᵒᵖ) : Presheaf.IsSheaf J ((D ⋙ F).obj N) :=
    (flagSlice c.R I w).op_comp_isSheaf_of_isSheaf J K _ (hH (precPair.obj (m, N)))
  have hlim := isLimitOfPreserves F (limit.isLimit D)
  exact ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J (A := ModuleCat.{1} ShU)) hlim hD

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4). The semicosimplicial sheaves `V_{U,m}` on the
affine étale site of `U₀`, as a tower in `m`. The terms of `towerPresheaf` are sheaves
(`towerPresheaf_isSheaf`); they are placed in the sheaf category by sheafification, which is the
identity on sheaves. -/
@[expose] def towerSheaf (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ DeltaInj ⥤ Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU) :=
  towerPresheaf c H ⋙ (Functor.whiskeringRight _ _ _).obj
    (presheafToSheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))

/-- Paper: Complete Definition A.5.8.3, p. 550, `def:i46-alternating-words`, display (A.5.8.4), TeX lines
4853–4869. The tower `m ↦ L_{U,m} = Alt(V_{U,m})` of nonnegative complexes of sheaves on the affine
étale site of `U₀`, with `Lⁿ_{U,m} = V_{U,m}([n])` and `d = Σ_{a=0}^{n+1} (−1)ᵃ ∂ᵃ` (tower index
`n ↔ m = n + 1`), the alternating complex of the semicosimplicial sheaf `towerSheaf`. -/
@[expose] def locTowerNat (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℕ :=
  shiftPos ⋙ towerSheaf c H ⋙ semiAltFunctor

/-- Paper: Complete Definition A.5.8.3, p. 550. The tower `L_{U,m}` as complexes indexed by `ℤ` (extension by
zero to negative degrees). -/
@[expose] def locTower (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℤ :=
  locTowerNat c H ⋙ ComplexShape.embeddingUpNat.extendFunctor _

end Alternating

/-! ### Derived reduction towers and restriction to a chart -/

section Reduction

/-- Paper: Complete Lemma A.5.8.4, p. 550. The element `h` of `ShU`. -/
@[expose] def hShU : ShU := (ULift.up hSh : ULift.{1} Sh)

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

/-- Paper: Complete Lemma A.5.8.4 and Definition A.5.8.5, p. 550 ("`C_m` a complex of sheaves of
`A_m`-modules"). A tower `T` of complexes of sheaves of `A`-modules lies in the varying-coefficient
category: `hᵐ` (`m = n + 1`) acts by zero on every term of `T_n`. -/
@[expose] def IsKilledTower : ObjectProperty (ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ) :=
  fun T ↦ ∀ (n : ℕ) (i : ℤ), (hShU ^ (n + 1)) • 𝟙 ((T.obj (op n)).X i) = 0

/-- Paper: Complete Lemmas A.5.8.4 and A.5.8.6, pp. 550, 551. The objectwise quasi-isomorphisms of killed towers,
at which the killed towers are localized (equivalences of towers over the varying coefficients). -/
@[expose] def killedQis : MorphismProperty (IsKilledTower J).FullSubcategory :=
  fun _ _ g ↦ ∀ n, QuasiIso (g.hom.app n)

/-- Paper: Complete Lemma A.5.8.4, display (A.5.8.5), and Definition A.5.8.5, p. 550 ("representing the tower
`𝒦_X ⊗^L_A A_m`"). A tower `C` of nonnegative cochain complexes represents the tower
`{K ⊗^L_A A_m}_m` of derived reductions: `C` is killed (`hᵐ` acts by zero on `C_m`), and there are
a quasi-isomorphism `p : P → K` from a termwise `h`-torsion-free complex `P` and a killed tower `D`
of compatible quotients `π_n : P → D_n` (each `π_n` a cokernel of `hⁿ⁺¹` on `P`), with `C`
isomorphic to `D` in the localization of killed towers at objectwise quasi-isomorphisms. -/
@[expose] def RepresentsRed (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (C : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ) : Prop :=
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  ∃ (hc : IsKilledTower J (C ⋙ E)) (P : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (p : P ⟶ K) (D : (IsKilledTower J).FullSubcategory) (π : (Functor.const ℕᵒᵖ).obj P ⟶ D.obj),
    QuasiIso p ∧ (∀ i, Mono (hShU • 𝟙 (P.X i))) ∧
    (∀ n : ℕ, ∃ w : ((hShU ^ (n + 1)) • 𝟙 P) ≫ π.app (op n) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (π.app (op n)) w))) ∧
    Nonempty ((killedQis J).Q.obj ⟨C ⋙ E, hc⟩ ≅ (killedQis J).Q.obj D)

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Lemma A.5.8.4, p. 550 ("`(𝒦_X ⊗ A_m)|_{U₀}`"). The functor from the affine étale site of
`U₀` to `(X₀)_ét`, `V ↦ (V → U₀ → X₀)`, is continuous. -/
theorem chartRestrict_isContinuous (c : FlagChart f I) :
    (Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice).IsContinuous
      (Scheme.AffineEtale.topology (fibreSpec c.R)) (EtaleSite.thickening f 0).smallEtaleTopology := by
  let w : Word I := ⟨0, fun _ ↦ c.D.star⟩
  let Q := flagSlice c.R I w ⋙ c.toSite
  have := sec5q_flagSlice_continuous c.R w
  have := c.toSite_isContinuous
  have := siteProj_isContinuous (f := f)
  have : Q.IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R)) (siteTopology f) :=
    Functor.isContinuous_comp _ _ _ (flagProdTopology c.R I) _
  have : (Q ⋙ siteProj f).IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R))
      (EtaleSite.thickening f 0).smallEtaleTopology :=
    Functor.isContinuous_comp Q (siteProj f) _ (siteTopology f) _
  let e : Q ⋙ siteProj f ≅ Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun u ↦ by
      exact (Category.comp_id _).trans ((MorphismProperty.Over.Hom.ext rfl).trans
        (Category.id_comp _).symm))
  exact Functor.isContinuous_of_iso e _ _

/-- Paper: Complete Lemma A.5.8.4, p. 550. Restriction `G ↦ G|_{U₀}` of sheaves of `A`-modules from `(X₀)_ét`
to the affine étale site of `U₀`. -/
@[expose] def chartRestrict (c : FlagChart f I) :
    Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) ⥤
      Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU) :=
  letI := chartRestrict_isContinuous c
  (Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice).sheafPushforwardContinuous
    (ModuleCat.{1} ShU) (Scheme.AffineEtale.topology (fibreSpec c.R))
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Lemma A.5.8.4, p. 550. Restriction to `U₀` is additive (it is exact). -/
theorem chartRestrict_additive (c : FlagChart f I) : (chartRestrict c).Additive := by
  refine ⟨fun {P Q φ ψ} ↦ ?_⟩
  apply Sheaf.hom_ext
  rfl

/-- Paper: Complete Lemma A.5.8.4, p. 550. The complex `𝒦_X|_{U₀}` of sheaves of `A`-modules on the affine
étale site of `U₀`, for a model `M` of `𝒦_X`. -/
@[expose] def restrictedK (M : GlobalModel f) (c : FlagChart f I) :
    CochainComplex (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℤ :=
  letI := chartRestrict_additive c
  ((chartRestrict c).mapHomologicalComplex _).obj ((hatCx _).obj M.I)

end Reduction

/-! ### Lemma 5.8.4: the tower on the distinguished sequences -/

section TowerComparison

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Lemma A.5.8.4, p. 550, `lem:i46-tower-comparison`, display (A.5.8.5), ADI TeX lines 4856–4878.
For `X` smooth over `S`, a model `M` of `𝒦_X`, a selected chart `c` and the `A`-linear structure `H`
of its sequence sheaves, the complexes `L_{U,m}` form a tower with a natural equivalence
`{L_{U,m}}_m ≃ {(𝒦_X ⊗^L_A A_m)|_{U₀}}_m` over the varying coefficients: the tower `L_{U,m}` is
killed and represents the derived reductions of `𝒦_X|_{U₀}` (`RepresentsRed`: it is equivalent, in
the localization of killed towers, to the compatible quotients of an `h`-torsion-free replacement
of `𝒦_X|_{U₀}`). -/
theorem towerComparison (_hf : Smooth f) (M : GlobalModel f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H) :
    RepresentsRed (Scheme.AffineEtale.topology (fibreSpec c.R)) (restrictedK M c)
      (locTowerNat c H) := by
  sorry

end TowerComparison

/-! ### Definition 5.8.5 and Lemma 5.8.6: a common resolution of the two towers -/

section Roof

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

section ReductionModels

open CochainComplex

section
variable {A : Type 1} [CommRing A]

/-- The free module on the nonzero elements of a module, pointed at zero. -/
private def tr338_generator (M : ModuleCat.{1} A) (x : M) :
    (ModuleCat.free A).obj {y : M // y ≠ 0} := by
  classical
  exact if h : x ≠ 0 then ModuleCat.freeMk ⟨x, h⟩ else 0

private theorem tr338_generator_zero (M : ModuleCat.{1} A) : tr338_generator M 0 = 0 := by
  classical
  simp only [tr338_generator, ne_self_iff_false, dite_false]

private theorem tr338_generator_ne_zero (M : ModuleCat.{1} A) {x : M} (hx : x ≠ 0) :
    tr338_generator M x = ModuleCat.freeMk ⟨x, hx⟩ := by
  classical
  simp only [tr338_generator, dite_eq_left hx]

private def tr338_freeMap {M N : ModuleCat.{1} A} (g : M ⟶ N) :
    (ModuleCat.free A).obj {y : M // y ≠ 0} ⟶ (ModuleCat.free A).obj {y : N // y ≠ 0} :=
  ModuleCat.freeDesc (↾fun x ↦ tr338_generator N (g x.val))

private theorem tr338_freeMap_generator {M N : ModuleCat.{1} A} (g : M ⟶ N) (x : M) :
    tr338_freeMap g (tr338_generator M x) = tr338_generator N (g x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [tr338_generator_zero, map_zero]
  · rw [tr338_generator_ne_zero M hx]
    exact ModuleCat.freeDesc_apply (↾fun y : {y : M // y ≠ 0} ↦ tr338_generator N (g y.val)) ⟨x, hx⟩

private def tr338_free : ModuleCat.{1} A ⥤ ModuleCat.{1} A where
  obj M := (ModuleCat.free A).obj {y : M // y ≠ 0}
  map := tr338_freeMap
  map_id M := ModuleCat.free_hom_ext fun x ↦ by
    rw [← tr338_generator_ne_zero M x.property, tr338_freeMap_generator]
    rfl
  map_comp {M N P} g k := ModuleCat.free_hom_ext fun x ↦ by
    rw [← tr338_generator_ne_zero M x.property]
    simp only [ModuleCat.comp_apply, tr338_freeMap_generator]

private theorem tr338_freePreservesZero :
    (tr338_free (A := A)).PreservesZeroMorphisms where
  map_zero M N := ModuleCat.free_hom_ext fun x ↦ by
    rw [← tr338_generator_ne_zero M x.property]
    change tr338_freeMap (0 : M ⟶ N) _ = 0
    rw [tr338_freeMap_generator]
    change tr338_generator N 0 = 0
    exact tr338_generator_zero N

private def tr338_freeAug : tr338_free (A := A) ⟶ 𝟭 _ where
  app M := ModuleCat.freeDesc (↾Subtype.val)
  naturality M N g := ModuleCat.free_hom_ext fun x ↦ by
    rw [← tr338_generator_ne_zero M x.property]
    change (ModuleCat.freeDesc (↾Subtype.val)) (tr338_freeMap g (tr338_generator M x.val)) =
      g ((ModuleCat.freeDesc (↾Subtype.val)) (tr338_generator M x.val))
    rw [tr338_freeMap_generator, tr338_generator_ne_zero M x.property, ModuleCat.freeDesc_apply]
    change (ModuleCat.freeDesc (↾Subtype.val)) (tr338_generator N (g x.val)) = g x.val
    rcases eq_or_ne (g x.val) 0 with hx | hx
    · rw [hx, tr338_generator_zero, map_zero]
    · rw [tr338_generator_ne_zero N hx, ModuleCat.freeDesc_apply]
      rfl

private theorem tr338_freeAug_epi (M : ModuleCat.{1} A) : Epi (tr338_freeAug.app M) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, map_zero _⟩
  · let y : {y : M // y ≠ 0} := ⟨x, hx⟩
    exact ⟨ModuleCat.freeMk y, ModuleCat.freeDesc_apply (↾Subtype.val) y⟩

private theorem tr338_free_regular {r : A} (hr : IsRegular r) (M : ModuleCat.{1} A) :
    Mono (r • 𝟙 (tr338_free.obj M)) := by
  refine (ModuleCat.mono_iff_injective _).2 ?_
  intro x y hxy
  apply Finsupp.ext
  intro i
  exact hr.left (congrArg (fun v : {x : M // x ≠ 0} →₀ A ↦ v i) hxy)

end

section
variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

private theorem tr338_sheafify_scalar (r : ShU) (P : Bᵒᵖ ⥤ ModuleCat.{1} ShU) :
    (presheafToSheaf J (ModuleCat.{1} ShU)).map (r • 𝟙 P) = r • 𝟙 ((presheafToSheaf J (ModuleCat.{1} ShU)).obj P) := by
  let F := presheafToSheaf J (ModuleCat.{1} ShU)
  apply ((sheafificationAdjunction J (ModuleCat.{1} ShU)).homEquiv P (F.obj P)).injective
  simp only [Adjunction.homEquiv_unit]
  change toSheafify J P ≫ (F.map (r • 𝟙 P)).hom = toSheafify J P ≫ (r • 𝟙 (F.obj P)).hom
  rw [← toSheafify_naturality J (r • 𝟙 P)]
  change (r • 𝟙 P) ≫ toSheafify J P = toSheafify J P ≫ (r • 𝟙 (F.obj P).obj)
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  exact (Category.comp_id _).symm


/-- Resolve a complex by the cone of the kernel of its pointed free cover. -/
private theorem tr338_regular_replacement {r : ShU} (hr : IsRegular r)
    (M : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ) :
    ∃ (P : (CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)) (p : P ⟶ M), QuasiIso p ∧ ∀ i, Mono (r • 𝟙 (P.X i)) := by
  let F := presheafToSheaf J (ModuleCat.{1} ShU)
  let U := sheafToPresheaf J (ModuleCat.{1} ShU)
  let G := (Functor.whiskeringRight Bᵒᵖ _ _).obj (tr338_free (A := ShU))
  let := tr338_freePreservesZero (A := ShU)
  have : G.PreservesZeroMorphisms := ⟨fun P Q ↦ NatTrans.ext (funext fun V ↦ by
    exact (tr338_free (A := ShU)).map_zero (P.obj V) (Q.obj V))⟩
  let a : G ⟶ 𝟭 _ :=
    (Functor.whiskeringRight Bᵒᵖ _ _).map tr338_freeAug
  let L := ((U ⋙ G ⋙ F).mapHomologicalComplex (.up ℤ)).obj M
  let g : L ⟶ M := (NatTrans.mapHomologicalComplex
    (Functor.whiskerLeft U (Functor.whiskerRight a F) ≫
      (sheafificationAdjunction J (ModuleCat.{1} ShU)).counit) (.up ℤ)).app M
  have hg (i : ℤ) : Epi (g.f i) := by
    let e := a.app (M.X i).obj
    have h (V : Bᵒᵖ) : Epi (e.app V) := tr338_freeAug_epi _
    have : Epi e := NatTrans.epi_of_epi_app e
    change Epi (F.map e ≫ (sheafificationAdjunction J _).counit.app (M.X i))
    have : F.PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (sheafificationAdjunction J (ModuleCat.{1} ShU))
    have : IsIso ((sheafificationAdjunction J (ModuleCat.{1} ShU)).counit.app (M.X i)) :=
      NatIso.isIso_app_of_isIso _ _
    have : Epi (F.map e) := F.map_epi e
    infer_instance
  have : Epi g := HomologicalComplex.epi_of_epi_f g hg
  have hL (i : ℤ) : Mono (r • 𝟙 (L.X i)) := by
    let Q := G.obj (M.X i).obj
    have h (V : Bᵒᵖ) : Mono ((r • 𝟙 Q).app V) := tr338_free_regular hr _
    have : Mono (r • 𝟙 Q) := NatTrans.mono_of_mono_app _
    change Mono (r • 𝟙 (F.obj Q))
    rw [← tr338_sheafify_scalar J]
    infer_instance
  let k := kernel.ι g
  let T := ShortComplex.mk k g (kernel.condition g)
  have hT : T.ShortExact :=
    ⟨T.exact_of_f_is_kernel (kernelIsKernel g)⟩
  refine ⟨mappingCone k, mappingCone.descShortComplex T,
    mappingCone.quasiIso_descShortComplex hT, ?_⟩
  have hk (i : ℤ) : Mono (r • 𝟙 ((kernel g).X i)) := by
    have : Mono (k.f i) := (HomologicalComplex.eval (Sheaf J (ModuleCat.{1} ShU)) (.up ℤ) i).map_mono k
    have := hL i
    have he : (r • 𝟙 ((kernel g).X i)) ≫ k.f i = k.f i ≫ (r • 𝟙 (L.X i)) := by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    have : Mono ((r • 𝟙 ((kernel g).X i)) ≫ k.f i) := he ▸ inferInstance
    exact mono_of_mono _ (k.f i)
  intro i
  refine ⟨fun {Z} x y hxy ↦ mappingCone.ext_to k i (i + 1) rfl ?_ ?_⟩
  · let f := (mappingCone.fst k).val.v i (i + 1) rfl
    have := hk (i + 1)
    apply (cancel_mono (r • 𝟙 ((kernel g).X (i + 1)))).1
    simpa only [Category.assoc, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp] using congrArg (fun z ↦ z ≫ f) hxy
  · let f := (mappingCone.snd k).v i i (add_zero i)
    have := hL i
    apply (cancel_mono (r • 𝟙 (L.X i))).1
    simpa only [Category.assoc, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp] using congrArg (fun z ↦ z ≫ f) hxy

end

section
variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

private theorem tr338_liftHat_exact [HasSheafify J (ModuleCat.{0} Sh)]
    [J.WEqualsLocallyBijective (ModuleCat.{0} Sh)]
    [J.HasSheafCompose (forget (ModuleCat.{0} Sh))] :
    letI := hatCompose J
    letI := hatAdditive J
    (sheafCompose J liftHat).PreservesHomology := by
  let := hatCompose J
  let := hatAdditive J
  let F := sheafCompose J liftHat
  have : PreservesFiniteLimits liftHat := by
    let e : ShU ≃+* Sh := ULift.ringEquiv
    have : (ModuleCat.restrictScalars.{1} e.toRingHom).IsEquivalence :=
      ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
    exact inferInstanceAs (PreservesFiniteLimits
      (ModuleCat.uliftFunctor.{1,0} Sh ⋙ ModuleCat.restrictScalars.{1} e.toRingHom))
  have : PreservesFiniteLimits F := by
    constructor
    intro D _ _
    let U := sheafToPresheaf J (ModuleCat.{1} ShU)
    have : PreservesLimitsOfShape D (F ⋙ U) :=
      inferInstanceAs (PreservesLimitsOfShape D (sheafToPresheaf J (ModuleCat.{0} Sh) ⋙
        (Functor.whiskeringRight Bᵒᵖ _ _).obj liftHat))
    exact preservesLimitsOfShape_of_reflects_of_preserves F U
  have : PreservesFiniteColimits F := by
    apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2
    intro T hT
    refine ⟨(T.map F).exact_of_f_is_kernel (KernelFork.mapIsLimit _ hT.fIsKernel F), ?_⟩
    have : Epi T.g := hT.epi_g
    have hl := (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{0} Sh) T.g).2 inferInstance
    have hs : Sheaf.IsLocallySurjective (F.map T.g) := by
      constructor
      intro U x
      refine J.superset_covering ?_ (hl.imageSieve_mem (ULift.down x))
      intro V u hu
      obtain ⟨y, hy⟩ := hu
      exact ⟨ULift.up y, congrArg ULift.up hy⟩
    exact Sheaf.epi_of_isLocallySurjective _
  exact Functor.preservesHomologyOfExact F

end

section
variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

private theorem tr338_h_regular : IsRegular hShU := by
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  let e' : ShU ≃+* PowerSeries ℤ := (ULift.ringEquiv (R := Sh)).trans e
  have h : e' hShU = PowerSeries.X := he
  have hi : Function.Injective (fun x : ShU ↦ hShU * x) := by
    intro x y hxy
    apply e'.injective
    have hxy' := congrArg e' hxy
    rw [map_mul, map_mul, h] at hxy'
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hxy'
  exact ⟨hi, fun x y hxy ↦ hi (by simpa only [mul_comm] using hxy)⟩

private theorem tr338_lift_fibre_connective (M : GlobalModel f) :
    (mappingCone (hShU • 𝟙 ((hatCx _).obj M.I))).IsGE 0 := by
  let J₀ := (Masullo.ADI.EtaleSite.thickening f 0).smallEtaleTopology
  obtain ⟨Ω, t, ht, ⟨e⟩⟩ := M.fibre
  let := hatCompose J₀
  let := hatAdditive J₀
  let F := sheafCompose J₀ liftHat
  have : F.PreservesHomology := tr338_liftHat_exact J₀
  have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  have : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  let G := F.mapHomologicalComplex (.up ℤ)
  have eq : G.map t = hShU • 𝟙 (G.obj M.I) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.up (ht i V.unop x.down)
  let eF := (F.mapDerivedCategoryFactors.app (mappingCone t)).symm ≪≫
    F.mapDerivedCategory.mapIso e ≪≫
    F.mapDerivedCategoryFactors.app (Ω.complex.extend ComplexShape.embeddingUpNat)
  let eCone := mappingCone.mapHomologicalComplexIso t F
  let A := Ω.complex.extend ComplexShape.embeddingUpNat
  have hg : CochainComplex.IsStrictlyGE (G.obj A) 0 :=
    (CochainComplex.isStrictlyGE_iff (G.obj A) 0).2
      (fun i hi ↦ F.map_isZero (CochainComplex.isZero_of_isStrictlyGE A 0 i hi))
  have : (DerivedCategory.Q.obj (G.obj A)).IsGE 0 := inferInstance
  let eC : DerivedCategory.Q.obj (G.obj A) ≅ DerivedCategory.Q.obj (mappingCone (G.map t)) :=
    eF.symm ≪≫ DerivedCategory.Q.mapIso eCone
  have hC : (DerivedCategory.Q.obj (mappingCone (G.map t))).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso eC 0
  have hd := (DerivedCategory.isGE_Q_obj_iff _ _).1 hC
  rw [eq] at hd
  exact hd

end

section
variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}

private theorem tr338_cone_powers_connective (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (hK : (mappingCone (hShU • 𝟙 K)).IsGE 0) (n : ℕ) :
    (mappingCone (hShU ^ (n + 1) • 𝟙 K)).IsGE 0 := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using hK
  | succ n ih =>
    let v := hShU • 𝟙 K
    let u := hShU ^ (n + 1) • 𝟙 K
    let w := hShU ^ (n + 1 + 1) • 𝟙 K
    have h : u ≫ v = w := by
      simp only [u, v, w, Linear.smul_comp, Category.id_comp, smul_smul, pow_succ hShU (n + 1)]
    let Q := DerivedCategory.Q (C := Sheaf J (ModuleCat.{1} ShU))
    have hcomp : Q.map u ≫ Q.map v = Q.map w :=
      (Q.map_comp u v).symm.trans (congrArg Q.map h)
    let H := Triangulated.someOctahedron hcomp
      (DerivedCategory.mappingCone_triangle_distinguished u)
      (DerivedCategory.mappingCone_triangle_distinguished v)
      (DerivedCategory.mappingCone_triangle_distinguished w)
    apply (DerivedCategory.isGE_Q_obj_iff _ _).1
    exact DerivedCategory.TStructure.t.isGE₂ _ H.mem 0
      ((DerivedCategory.isGE_Q_obj_iff _ _).2 ih) ((DerivedCategory.isGE_Q_obj_iff _ _).2 hK)

private theorem tr338_cone_quasiIso_connective
    {P K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ}
    (p : P ⟶ K) [QuasiIso p] {r : ShU}
    (hK : (mappingCone (r • 𝟙 K)).IsGE 0) :
    (mappingCone (r • 𝟙 P)).IsGE 0 := by
  let Q := DerivedCategory.Q (C := Sheaf J (ModuleCat.{1} ShU))
  have h : (r • 𝟙 P) ≫ p = p ≫ (r • 𝟙 K) := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let ep := asIso (Q.map p)
  let e : Q.obj (mappingCone (r • 𝟙 P)) ≅ Q.obj (mappingCone (r • 𝟙 K)) :=
    Pretriangulated.Triangle.π₃.mapIso (Pretriangulated.isoTriangleOfIso₁₂ _ _
    (DerivedCategory.mappingCone_triangle_distinguished (r • 𝟙 P))
    (DerivedCategory.mappingCone_triangle_distinguished (r • 𝟙 K)) ep ep
    ((Q.map_comp _ _).symm.trans ((congrArg Q.map h).trans (Q.map_comp _ _))))
  have : (Q.obj (mappingCone (r • 𝟙 K))).IsGE 0 := (DerivedCategory.isGE_Q_obj_iff _ _).2 hK
  exact (DerivedCategory.isGE_Q_obj_iff _ _).1 (DerivedCategory.TStructure.t.isGE_of_iso e.symm 0)

end

section
variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}

private theorem tr338_mono_pow {V : Type*} [Category* V] [Preadditive V]
    [Linear ShU V] (X : V) (n : ℕ) [Mono (hShU • 𝟙 X)] :
    Mono (hShU ^ n • 𝟙 X) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; infer_instance
  | succ n ih =>
    rw [show hShU ^ (n + 1) • 𝟙 X = (hShU ^ n • 𝟙 X) ≫ (hShU • 𝟙 X) by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ]]
    infer_instance

private theorem tr338_cokernel_killed {V : Type*} [Category* V] [Preadditive V]
    [Linear ShU V] (X : V) (r : ShU) [HasCokernel (r • 𝟙 X)] :
    r • 𝟙 (cokernel (r • 𝟙 X)) = 0 := by
  let p := cokernel.π (r • 𝟙 X)
  apply (cancel_epi p).1
  calc
    p ≫ (r • 𝟙 _) = (r • 𝟙 X) ≫ p := by
      simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
    _ = p ≫ 0 := (cokernel.condition _).trans comp_zero.symm

private theorem tr338_pow_quotients (P : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (hp : ∀ i, Mono (hShU • 𝟙 (P.X i)))
    (hconn : ∀ n : ℕ, (mappingCone (hShU ^ (n + 1) • 𝟙 P)).IsGE 0)
    {K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ} (p : P ⟶ K) (hq : QuasiIso p) :
    ∃ C, RepresentsRed J K C := by
  let u (n : ℕ) : P ⟶ P := hShU ^ (n + 1) • 𝟙 P
  let t (n : ℕ) : P ⟶ cokernel (u n) := cokernel.π (u n)
  have hw (n : ℕ) : u n ≫ t n = 0 := cokernel.condition _
  let sq (n : ℕ) := ShortComplex.mk (u n) (t n) (hw n)
  have hs (n : ℕ) : (sq n).ShortExact := by
    have : Mono (u n) := HomologicalComplex.mono_of_mono_f _ fun i ↦
      have := hp i
      tr338_mono_pow (P.X i) (n + 1)
    have : Epi (t n) := inferInstanceAs (Epi (cokernel.π (u n)))
    exact ⟨(sq n).exact_of_g_is_cokernel (cokernelIsCokernel _)⟩
  have hD (n : ℕ) : (cokernel (u n)).IsGE 0 := by
    have := mappingCone.quasiIso_descShortComplex (hs n)
    exact (DerivedCategory.isGE_Q_obj_iff _ _).1
      (DerivedCategory.TStructure.t.isGE_of_iso
        (asIso (DerivedCategory.Q.map (mappingCone.descShortComplex (sq n)))) 0)
  have hdvd {m n : ℕ} (hmn : m ≤ n) : u n ≫ t m = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    rw [hd]
    change (hShU ^ (m + d + 1) • 𝟙 P) ≫ t m = 0
    rw [show m + d + 1 = d + (m + 1) by omega, pow_add, mul_smul, Linear.smul_comp, hw, smul_zero]
  let D : ℕᵒᵖ ⥤ (CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ) :=
    { obj n := cokernel (u n.unop)
      map g := cokernel.desc _ _ (hdvd (leOfHom g.unop))
      map_id n := by
        apply (cancel_epi (cokernel.π _)).1
        rw [cokernel.π_desc, Category.comp_id]
      map_comp g g' := by
        apply (cancel_epi (cokernel.π _)).1
        simp only [t, cokernel.π_desc, cokernel.π_desc_assoc] }
  let π : (Functor.const ℕᵒᵖ).obj P ⟶ D :=
    { app n := t n.unop
      naturality _ _ g := (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm }
  have hk (n : ℕ) : hShU ^ (n + 1) • 𝟙 (D.obj (op n)) = 0 := tr338_cokernel_killed P _
  have hkill : IsKilledTower J D := fun n i ↦ congrArg (fun g ↦ g.f i) (hk n)
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  let C := D ⋙ ComplexShape.embeddingUpNat.truncGE'Functor (Sheaf J (ModuleCat.{1} ShU))
  let τ : D ⟶ C ⋙ E :=
    (D.leftUnitor.inv ≫ Functor.whiskerLeft D
      (ComplexShape.embeddingUpNat.πTruncGENatTrans (Sheaf J (ModuleCat.{1} ShU)))) ≫
        (Functor.associator D (ComplexShape.embeddingUpNat.truncGE'Functor (Sheaf J (ModuleCat.{1} ShU))) E).inv
  have hτ (n : ℕᵒᵖ) : QuasiIso (τ.app n) := by
    change QuasiIso (HomologicalComplex.πTruncGE (D.obj n) ComplexShape.embeddingUpNat)
    rw [HomologicalComplex.quasiIso_πTruncGE_iff_isSupported]
    rw [← ComplexShape.embeddingUpIntGE_zero]
    exact hD n.unop
  have hτepi (n : ℕᵒᵖ) : Epi (τ.app n) := by
    change Epi (HomologicalComplex.πTruncGE (D.obj n) ComplexShape.embeddingUpNat)
    infer_instance
  have hc : IsKilledTower J (C ⋙ E) := by
    intro n i
    have := hτepi (op n)
    have hz : hShU ^ (n + 1) • 𝟙 ((C ⋙ E).obj (op n)) = 0 := by
      apply (cancel_epi (τ.app (op n))).1
      rw [Linear.comp_smul, Category.comp_id, comp_zero,
        ← Category.id_comp (τ.app (op n)), ← Linear.smul_comp, hk, zero_comp]
    exact congrArg (fun g ↦ g.f i) hz
  let e : (⟨D, hkill⟩ : (IsKilledTower J).FullSubcategory) ⟶ ⟨C ⋙ E, hc⟩ :=
    ObjectProperty.homMk τ
  have hi : (killedQis J) e := hτ
  have := Localization.inverts (killedQis J).Q (killedQis J) e hi
  exact ⟨C, hc, P, p, ⟨D, hkill⟩, π, hq, hp,
    fun n ↦ ⟨hw n, ⟨cokernelIsCokernel _⟩⟩, ⟨(asIso ((killedQis J).Q.map e)).symm⟩⟩

end

end ReductionModels

/-- Paper: Complete Definition A.5.8.5, p. 550, `def:i46-tower-roof`, ADI TeX lines 4880–4887 ("Choose a tower of
nonnegative cochain complexes `C_m` of sheaves of `A_m`-modules on `(X₀)_ét`, whose transition maps
commute on cochains and which represents the tower `𝒦_X ⊗^L_A A_m`. For example, tensor a K-flat
resolution of `𝒦_X` with the quotient maps `A_{m+1} → A_m` and apply the good truncation `τ_{≥0}`
at each level."). For `X` smooth over `S` such a tower exists: a killed tower `C` representing the
derived reductions of `𝒦_X` (`RepresentsRed`). -/
theorem exists_reductionTower (_hf : Smooth f) (M : GlobalModel f) :
    ∃ C, RepresentsRed (EtaleSite.thickening f 0).smallEtaleTopology ((hatCx _).obj M.I) C := by
  let J := (EtaleSite.thickening f 0).smallEtaleTopology
  let K := (hatCx J).obj M.I
  obtain ⟨P, p, hp, hP⟩ := tr338_regular_replacement J tr338_h_regular K
  have hK := tr338_lift_fibre_connective M
  exact tr338_pow_quotients P hP
    (fun n ↦ tr338_cone_quasiIso_connective p (tr338_cone_powers_connective K hK n)) p hp

/-- Paper: Complete Definition A.5.8.5, p. 550, display (ADI 5.8.6), ADI TeX lines 4880–4887. A roof
`C_m|_{U₀} → I_{U,m} ← L_{U,m}` of towers of nonnegative cochain complexes of sheaves of
`A_m`-modules on `U₀`: the middle tower is killed (`hᵐ` acts by zero on `I_{U,m}`), both arrows are
maps of towers (cochain maps commuting with the transitions) and objectwise quasi-isomorphisms. -/
structure TowerRoof (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ) where
  /-- The middle tower `I_{U,m}`. -/
  I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℕ
  /-- The arrow `C_m|_{U₀} → I_{U,m}`. -/
  a : C ⋙ (letI := chartRestrict_additive c; (chartRestrict c).mapHomologicalComplex _) ⟶ I
  /-- The arrow `L_{U,m} → I_{U,m}`. -/
  b : locTowerNat c H ⟶ I
  /-- `a` is an objectwise quasi-isomorphism. -/
  qa : ∀ n, QuasiIso (a.app n)
  /-- `b` is an objectwise quasi-isomorphism. -/
  qb : ∀ n, QuasiIso (b.app n)
  /-- `I_{U,m}` is a complex of `A_m`-modules: `hᵐ` (`m = n + 1`) acts by zero on every term. -/
  kill : ∀ n i : ℕ, (hShU ^ (n + 1)) • 𝟙 ((I.obj (op n)).X i) = 0

/-- Paper: Complete Lemma A.5.8.6, p. 551, `lem:i46-tower-roof`, ADI TeX lines 4888–4905. The claim of Lemma
5.8.6 for a chart `c`, the `A`-linear structure `H` and a tower `C` as in Definition 5.8.5: the towers
`L_{U,m}` and `C_m|_{U₀}` are killed and equivalent in the localization of killed towers at
objectwise quasi-isomorphisms, and every such equivalence `e` is represented by a roof of strict
killed towers (5.8.6): `Q(b) = e ≫ Q(a)`. -/
@[expose] def RoofClaim (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ) : Prop :=
  letI := chartRestrict_additive c
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  let Q := (killedQis J).Q
  let A := (C ⋙ (chartRestrict c).mapHomologicalComplex _) ⋙ E
  ∃ (hl : IsKilledTower J (locTower c H)) (ha : IsKilledTower J A),
    Nonempty (Q.obj ⟨locTower c H, hl⟩ ≅ Q.obj ⟨A, ha⟩) ∧
    ∀ e : Q.obj ⟨locTower c H, hl⟩ ≅ Q.obj ⟨A, ha⟩,
      ∃ (R : TowerRoof c H C) (hi : IsKilledTower J (R.I ⋙ E)),
        Q.map (Y := ⟨R.I ⋙ E, hi⟩) (ObjectProperty.homMk (Functor.whiskerRight R.b E)) =
          e.hom ≫ Q.map (ObjectProperty.homMk (Functor.whiskerRight R.a E))

section ChartRestrictionForRoofs

open CategoryTheory.Category

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (Polynomial ℤ))} {I : Type 1}

private theorem w356_11_smallEtale_cover {Y : Scheme.{0}} (W : Y.Etale) (R : Sieve W) :
    R ∈ Y.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Z : Y.Etale) (g : Z ⟶ W) (z : Z.left),
        R g ∧ Etale g.left ∧ g.left z = x := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have e : Y.smallEtaleTopology = Y.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  rw [e]
  exact Scheme.mem_toGrothendieck_smallPretopology W R

private theorem w356_11_slice_cocontinuous (c : FlagChart f I) :
    c.slice.IsCocontinuous (fibreSpec c.R).smallEtaleTopology
      (Masullo.ADI.EtaleSite.thickening f 0).smallEtaleTopology := by
  constructor
  intro W R hR
  rw [w356_11_smallEtale_cover] at hR ⊢
  intro x
  obtain ⟨Z, g, z, hg, hge, hz⟩ := hR x
  let gl : Z.left ⟶ W.left := g.left
  have : Etale gl := hge
  have : Etale W.hom := W.prop
  have : Etale (gl ≫ W.hom) := inferInstance
  let Z' : (fibreSpec c.R).Etale := Scheme.Etale.mk (gl ≫ W.hom)
  let g' : Z' ⟶ W := MorphismProperty.Over.homMk gl rfl trivial
  have hw : g.left ≫ (W.hom ≫ c.toSpecial) = Z.hom := CategoryTheory.Over.w g.hom
  let e : c.slice.obj Z' ⟶ Z :=
    MorphismProperty.Over.homMk (𝟙 _)
      ((id_comp _).trans (hw.symm.trans (assoc _ _ _).symm)) trivial
  have he : c.slice.map g' = e ≫ g := MorphismProperty.Over.Hom.ext (id_comp _).symm
  refine ⟨Z', g', z, ?_, hge, hz⟩
  show R (c.slice.map g')
  rw [he]
  exact R.downward_closed hg e

private theorem w356_11_chartRestrict_exact (c : FlagChart f I) :
    letI := chartRestrict_additive c
    (chartRestrict c).PreservesHomology := by
  let U := fibreSpec c.R
  let Y := Masullo.ADI.EtaleSite.thickening f 0
  let F := Scheme.AffineEtale.Spec U ⋙ c.slice
  let J := Scheme.AffineEtale.topology U
  let K := Y.smallEtaleTopology
  have := chartRestrict_additive c
  have : F.IsContinuous J K := chartRestrict_isContinuous c
  have : (Scheme.AffineEtale.Spec U).IsCocontinuous J U.smallEtaleTopology := inferInstance
  have := w356_11_slice_cocontinuous c
  have : F.IsCocontinuous J K := isCocontinuous_comp _ _ _ U.smallEtaleTopology
  have : ∀ G : U.AffineEtaleᵒᵖ ⥤ ModuleCat.{1} ShU, F.op.HasPointwiseRightKanExtension G := by
    intro G
    have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
    infer_instance
  have : (chartRestrict c).IsLeftAdjoint :=
    (F.sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) J K).isLeftAdjoint
  have : (chartRestrict c).IsRightAdjoint :=
    inferInstanceAs ((F.sheafPushforwardContinuous (ModuleCat.{1} ShU) J K).IsRightAdjoint)
  infer_instance

end ChartRestrictionForRoofs

section ReductionTowerMaps

open CategoryTheory.Category

variable {V : Type*} [Category* V] [Abelian V] [Linear ShU V]

private theorem w356_11_quotientShortExact
    {X : CochainComplex V ℤ} (r : ShU) (hor : ∀ i, Mono (r • 𝟙 (X.X i)))
    {Y : CochainComplex V ℤ} (g : X ⟶ Y) (w : (r • 𝟙 X) ≫ g = 0)
    (hg : IsColimit (CokernelCofork.ofπ g w)) :
    (ShortComplex.mk (r • 𝟙 X) g w).ShortExact := by
  have : Mono (r • 𝟙 X) := HomologicalComplex.mono_of_mono_f _ hor
  have : Epi g := Cofork.IsColimit.epi hg
  exact ⟨ShortComplex.exact_of_g_is_cokernel _ hg⟩

/-- A quasi-isomorphism between complexes regular for a scalar induces a
quasi-isomorphism between their termwise quotients by that scalar. -/
private theorem w356_11_quotientQuasiIso
    {X Y D E : CochainComplex V ℤ} (r : ShU)
    (hx : ∀ i, Mono (r • 𝟙 (X.X i))) (hy : ∀ i, Mono (r • 𝟙 (Y.X i)))
    (q : X ⟶ Y) (hq : QuasiIso q)
    (p : X ⟶ D) (p' : Y ⟶ E)
    (wp : (r • 𝟙 X) ≫ p = 0) (wp' : (r • 𝟙 Y) ≫ p' = 0)
    (hp : IsColimit (CokernelCofork.ofπ p wp)) (hp' : IsColimit (CokernelCofork.ofπ p' wp'))
    (f : D ⟶ E) (hf : p ≫ f = q ≫ p') :
    QuasiIso f := by
  let a : ShortComplex.mk (r • 𝟙 X) p wp ⟶ ShortComplex.mk (r • 𝟙 Y) p' wp' :=
    { τ₁ := q
      τ₂ := q
      τ₃ := f
      comm₁₂ := by
        change q ≫ _ = _ ≫ q
        rw [Linear.smul_comp, Linear.comp_smul, id_comp, comp_id]
      comm₂₃ := hf.symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ a
    (w356_11_quotientShortExact r hx p wp hp) (w356_11_quotientShortExact r hy p' wp' hp') hq hq

/-- A map between two parent complexes induces a single map on the inverse
systems of scalar quotients. -/
private theorem w356_11_quotientTowerMap
    {X Y : CochainComplex V ℤ} {D E : ℕᵒᵖ ⥤ CochainComplex V ℤ}
    (p : (Functor.const ℕᵒᵖ).obj X ⟶ D) (p' : (Functor.const ℕᵒᵖ).obj Y ⟶ E)
    (q : X ⟶ Y) (hq : QuasiIso q)
    (r : ℕᵒᵖ → ShU)
    (hx : ∀ n i, Mono (r n • 𝟙 (X.X i))) (hy : ∀ n i, Mono (r n • 𝟙 (Y.X i)))
    (wp : ∀ n, (r n • 𝟙 X) ≫ p.app n = 0) (wp' : ∀ n, (r n • 𝟙 Y) ≫ p'.app n = 0)
    (hp : ∀ n, IsColimit (CokernelCofork.ofπ (p.app n) (wp n)))
    (hp' : ∀ n, IsColimit (CokernelCofork.ofπ (p'.app n) (wp' n))) :
    ∃ f : D ⟶ E, ∀ n, QuasiIso (f.app n) := by
  have hw (n : ℕᵒᵖ) : (r n • 𝟙 X) ≫ (q ≫ p'.app n) = 0 := by
    have h : (r n • 𝟙 X) ≫ q = q ≫ (r n • 𝟙 Y) := by
      rw [Linear.smul_comp, Linear.comp_smul, id_comp, comp_id]
    rw [← assoc, h, assoc, wp', comp_zero]
  let f (n : ℕᵒᵖ) := CokernelCofork.IsColimit.desc' (hp n) (q ≫ p'.app n) (hw n)
  have hf (n : ℕᵒᵖ) : p.app n ≫ (f n).val = q ≫ p'.app n := (f n).property
  refine ⟨⟨fun n ↦ (f n).val, fun n m u ↦ ?_⟩, fun n ↦
    w356_11_quotientQuasiIso (r n) (hx n) (hy n) q hq _ _ (wp n) (wp' n) (hp n) (hp' n) _ (hf n)⟩
  have : Epi (p.app n) := Cofork.IsColimit.epi (hp n)
  have hn := p.naturality u
  have hn' := p'.naturality u
  change 𝟙 X ≫ p.app m = p.app n ≫ D.map u at hn
  change 𝟙 Y ≫ p'.app m = p'.app n ≫ E.map u at hn'
  rw [id_comp] at hn hn'
  apply (cancel_epi (p.app n)).1
  rw [← assoc, ← hn, hf, ← assoc, hf, assoc, hn']

end ReductionTowerMaps

section RestrictReductionModel

open CategoryTheory.Category

variable {B B' : Type 1} [Category.{0} B] [Category.{0} B']
  {J : GrothendieckTopology B} {J' : GrothendieckTopology B'}
  [HasSheafify J (ModuleCat.{1} ShU)] [HasSheafify J' (ModuleCat.{1} ShU)]


variable (F : (Sheaf J (ModuleCat.{1} ShU)) ⥤ (Sheaf J' (ModuleCat.{1} ShU))) [F.Additive] [F.Linear ShU] [F.PreservesHomology]

private theorem w356_11_mapKilled (D : (IsKilledTower J).FullSubcategory) :
    IsKilledTower J' (D.obj ⋙ F.mapHomologicalComplex (.up ℤ)) := by
  intro n i
  change hShU ^ (n + 1) • 𝟙 (F.obj ((D.obj.obj (op n)).X i)) = 0
  rw [← F.map_id, ← F.map_smul, D.property n i, F.map_zero]

private def w356_11_mapKilledFunctor : (IsKilledTower J).FullSubcategory ⥤
    (IsKilledTower J').FullSubcategory where
  obj D := ⟨D.obj ⋙ F.mapHomologicalComplex (.up ℤ), w356_11_mapKilled F D⟩
  map g := ObjectProperty.homMk (Functor.whiskerRight g.hom (F.mapHomologicalComplex (.up ℤ)))
  map_id D := ObjectProperty.hom_ext (IsKilledTower J')
    (((Functor.whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ))).map_id D.obj)
  map_comp g h := ObjectProperty.hom_ext (IsKilledTower J')
    (((Functor.whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ))).map_comp g.hom h.hom)

private theorem w356_11_killIso {D E : ℕᵒᵖ ⥤ CochainComplex (Sheaf J' (ModuleCat.{1} ShU)) ℤ}
    (e : D ≅ E) (hD : IsKilledTower J' D) : IsKilledTower J' E := by
  intro n i
  have he : IsIso ((e.app (op n)).hom.f i) := inferInstance
  apply (cancel_epi ((e.app (op n)).hom.f i)).1
  rw [Linear.comp_smul, comp_id, comp_zero, ← id_comp ((e.app (op n)).hom.f i),
    ← Linear.smul_comp, hD n i, zero_comp]

private theorem w356_11_mapRepresentsRed (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (C : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ) (hC : RepresentsRed J K C) :
    RepresentsRed J' ((F.mapHomologicalComplex (.up ℤ)).obj K)
      (C ⋙ F.mapHomologicalComplex (.up ℕ)) := by
  obtain ⟨hc, P, p, D, π, hp, hP, hquot, ⟨e⟩⟩ := hC
  have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  have : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  let G := F.mapHomologicalComplex (.up ℤ)
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  let E' := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J' (ModuleCat.{1} ShU))
  let R := w356_11_mapKilledFunctor F
  let A₀ := (⟨C ⋙ E, hc⟩ : (IsKilledTower J).FullSubcategory)
  let u : E ⋙ G ≅ F.mapHomologicalComplex (.up ℕ) ⋙ E' :=
    NatIso.ofComponents (fun L ↦ (HomologicalComplex.mapHomologicalComplexExtendIso F L
      ComplexShape.embeddingUpNat).symm) (fun g ↦
        HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality F _ g _)
  let η : (C ⋙ E) ⋙ G ≅ (C ⋙ F.mapHomologicalComplex (.up ℕ)) ⋙ E' :=
    Functor.associator C E G ≪≫
      Functor.isoWhiskerLeft C u ≪≫
      (Functor.associator C (F.mapHomologicalComplex (.up ℕ)) E').symm
  have hc' : IsKilledTower J' ((C ⋙ F.mapHomologicalComplex (.up ℕ)) ⋙ E') :=
    w356_11_killIso η (w356_11_mapKilled F A₀)
  let Q := (killedQis J).Q
  let Q' := (killedQis J').Q
  have hInv : (killedQis J).IsInvertedBy (R ⋙ Q') := by
    intro A B g hg
    apply Localization.inverts Q' (killedQis J')
    intro n
    have : QuasiIso (g.hom.app n) := hg n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology (g.hom.app n) F
  let L := Localization.lift (R ⋙ Q') hInv Q
  let α := Localization.fac (R ⋙ Q') hInv Q
  let e' : Q'.obj (R.obj A₀) ≅ Q'.obj (R.obj D) :=
    (α.app A₀).symm ≪≫ L.mapIso e ≪≫ α.app D
  let η' : R.obj A₀ ≅ (⟨_, hc'⟩ : (IsKilledTower J').FullSubcategory) :=
    ObjectProperty.isoMk (IsKilledTower J') η
  let π' : (Functor.const ℕᵒᵖ).obj (G.obj P) ⟶ (R.obj D).obj :=
    { app n := G.map (π.app n)
      naturality n m f := by
        change 𝟙 (G.obj P) ≫ G.map (π.app m) = G.map (π.app n) ≫ G.map (D.obj.map f)
        rw [id_comp, ← G.map_comp, ← π.naturality f]
        change G.map (π.app m) = G.map (𝟙 P ≫ π.app m)
        rw [id_comp] }
  have : QuasiIso (G.map p) := HomologicalComplex.quasiIso_map_of_preservesHomology p F
  refine ⟨hc', G.obj P, G.map p, R.obj D, π', this, ?_, ?_, ⟨(Q'.mapIso η').symm ≪≫ e'⟩⟩
  · intro i
    have hmono := hP i
    have hm : Mono (F.map (hShU • 𝟙 (P.X i))) := F.map_mono _
    change Mono (hShU • 𝟙 (F.obj (P.X i)))
    rw [← F.map_id, ← F.map_smul]
    exact hm
  · intro n
    obtain ⟨w, ⟨hw⟩⟩ := hquot n
    have heq : G.map (hShU ^ (n + 1) • 𝟙 P) = hShU ^ (n + 1) • 𝟙 (G.obj P) := by
      rw [G.map_smul, G.map_id]
    have hw' := CokernelCofork.mapIsColimit _ hw G
    have w' : (hShU ^ (n + 1) • 𝟙 (G.obj P)) ≫ G.map (π.app (op n)) = 0 := by
      rw [← heq, ← G.map_comp, w, G.map_zero]
    exact ⟨w', ⟨IsCokernel.ofIsoComp _ _ (Iso.refl _) ((id_comp _).trans heq.symm) hw'⟩⟩

end RestrictReductionModel

section CompareReductionModels

open CategoryTheory.Category

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

/-- Every parent complex has a compatible tower of scalar cokernels. -/
private theorem w356_11_cokernelTower
    (P : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ) :
    ∃ (D : (IsKilledTower J).FullSubcategory) (π : (Functor.const ℕᵒᵖ).obj P ⟶ D.obj),
      ∀ n : ℕᵒᵖ, ∃ w : (hShU ^ (n.unop + 1) • 𝟙 P) ≫ π.app n = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (π.app n) w)) := by
  let u (n : ℕ) : P ⟶ P := hShU ^ (n + 1) • 𝟙 P
  let t (n : ℕ) : P ⟶ cokernel (u n) := cokernel.π (u n)
  have hw (n : ℕ) : u n ≫ t n = 0 := cokernel.condition _
  have hdvd {m n : ℕ} (hmn : m ≤ n) : u n ≫ t m = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    rw [hd]
    change (hShU ^ (m + d + 1) • 𝟙 P) ≫ t m = 0
    rw [show m + d + 1 = d + (m + 1) by omega, pow_add, mul_smul, Linear.smul_comp, hw, smul_zero]
  let D : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ :=
    { obj n := cokernel (u n.unop)
      map g := cokernel.desc _ _ (hdvd (leOfHom g.unop))
      map_id n := by
        apply (cancel_epi (cokernel.π _)).1
        rw [cokernel.π_desc, Category.comp_id]
      map_comp g g' := by
        apply (cancel_epi (cokernel.π _)).1
        simp only [t, cokernel.π_desc, cokernel.π_desc_assoc] }
  let π : (Functor.const ℕᵒᵖ).obj P ⟶ D :=
    { app n := t n.unop
      naturality _ _ g := (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm }
  have hkill : IsKilledTower J D := fun n i ↦
    congrArg (fun g ↦ g.f i) (tr338_cokernel_killed P (hShU ^ (n + 1)))
  exact ⟨⟨D, hkill⟩, π, fun n ↦ ⟨hw n.unop, ⟨cokernelIsCokernel _⟩⟩⟩

/-- Regular representatives of the same derived object give isomorphic towers
of scalar cokernels in the varying-coefficient localization. -/
private theorem w356_11_reductionModelsIso
    (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (C C' : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ)
    (hC : RepresentsRed J K C) (hC' : RepresentsRed J K C') :
    let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
    let Q := (killedQis J).Q
    ∃ (hc : IsKilledTower J (C ⋙ E)) (hc' : IsKilledTower J (C' ⋙ E)),
      Nonempty (Q.obj ⟨C ⋙ E, hc⟩ ≅ Q.obj ⟨C' ⋙ E, hc'⟩) := by
  dsimp only
  obtain ⟨hc, P, p, D, π, hp, hP, hquot, ⟨e⟩⟩ := hC
  obtain ⟨hc', P', p', D', π', hp', hP', hquot', ⟨e'⟩⟩ := hC'
  let Q := DerivedCategory.Q (C := Sheaf J (ModuleCat.{1} ShU))
  let φ := asIso (Q.map p) ≪≫ (asIso (Q.map p')).symm
  obtain ⟨T, a, ha, b, hab⟩ := DerivedCategory.right_fac φ.hom
  have hb : IsIso (Q.map b) := by
    have eq : Q.map b = Q.map a ≫ φ.hom := by
      rw [hab, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [eq]
    infer_instance
  have ha' : QuasiIso a := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 ha
  have hb' : QuasiIso b := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hb
  obtain ⟨R, r, hr, hR⟩ := tr338_regular_replacement J tr338_h_regular T
  obtain ⟨D₀, π₀, hquot₀⟩ := w356_11_cokernelTower J R
  let s (n : ℕᵒᵖ) := hShU ^ (n.unop + 1)
  have hpow (X : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
      (hX : ∀ i, Mono (hShU • 𝟙 (X.X i))) (n : ℕᵒᵖ) (i : ℤ) : Mono (s n • 𝟙 (X.X i)) :=
    have := hX i
    tr338_mono_pow _ _
  choose w hw using hquot₀
  choose u hu using fun n : ℕᵒᵖ ↦ hquot n.unop
  choose u' hu' using fun n : ℕᵒᵖ ↦ hquot' n.unop
  have hqa : QuasiIso (r ≫ a) := inferInstance
  have hqb : QuasiIso (r ≫ b) := inferInstance
  obtain ⟨v, hv⟩ := w356_11_quotientTowerMap π₀ π (r ≫ a) hqa s
    (hpow R hR) (hpow P hP) w u (fun n ↦ (hw n).some) (fun n ↦ (hu n).some)
  obtain ⟨v', hv'⟩ := w356_11_quotientTowerMap π₀ π' (r ≫ b) hqb s
    (hpow R hR) (hpow P' hP') w u' (fun n ↦ (hw n).some) (fun n ↦ (hu' n).some)
  let Q' := (killedQis J).Q
  let f : D₀ ⟶ D := ObjectProperty.homMk v
  let f' : D₀ ⟶ D' := ObjectProperty.homMk v'
  have := Localization.inverts Q' (killedQis J) f hv
  have := Localization.inverts Q' (killedQis J) f' hv'
  exact ⟨hc, hc', ⟨e ≪≫ (asIso (Q'.map f)).symm ≪≫ asIso (Q'.map f') ≪≫ e'.symm⟩⟩

end CompareReductionModels

section StrictTowerRoofs

open CategoryTheory.Category

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

private def w356_11_killedTerm : ObjectProperty (ℕᵒᵖ ⥤ (Sheaf J (ModuleCat.{1} ShU))) :=
  fun K ↦ ∀ n : ℕᵒᵖ, (hShU ^ (n.unop + 1)) • 𝟙 (K.obj n) = 0


private theorem w356_11_scalar_natural {X Y : (Sheaf J (ModuleCat.{1} ShU))} (f : X ⟶ Y) (r : ShU) :
    (r • 𝟙 X) ≫ f = f ≫ (r • 𝟙 Y) := by
  rw [Linear.smul_comp, Linear.comp_smul, id_comp, comp_id]

private instance w356_11_killedTerm_subobjects : (w356_11_killedTerm J).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hy n := by
    let F := (evaluation ℕᵒᵖ (Sheaf J (ModuleCat.{1} ShU))).obj n
    have hm : Mono (F.map f) := F.map_mono f
    apply (cancel_mono (F.map f)).1
    change _ ≫ f.app n = _
    rw [w356_11_scalar_natural J (f.app n), hy n, comp_zero, zero_comp]

private instance w356_11_killedTerm_quotients : (w356_11_killedTerm J).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hx n := by
    let F := (evaluation ℕᵒᵖ (Sheaf J (ModuleCat.{1} ShU))).obj n
    have he : Epi (F.map f) := F.map_epi f
    apply (cancel_epi (F.map f)).1
    change f.app n ≫ _ = _
    rw [← w356_11_scalar_natural J (f.app n), hx n, comp_zero, zero_comp]

variable [HasSheafify J (ModuleCat.{1} ShU)]
local instance w356_11_ambientAbelian : Abelian (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} ShU)) :=
  Abelian.functorCategoryAbelian

open ZeroObject in
private instance w356_11_killedTerm_zero : (w356_11_killedTerm J).ContainsZero := by
  let z := (Functor.const ℕᵒᵖ).obj (0 : Sheaf J (ModuleCat.{1} ShU))
  have hz (n : ℕᵒᵖ) : IsZero (z.obj n) := by
    change IsZero (0 : Sheaf J (ModuleCat.{1} ShU))
    exact isZero_zero _
  exact ⟨⟨z, (Functor.isZero_iff z).2 hz, fun n ↦ (hz n).eq_of_src _ _⟩⟩

private instance w356_11_killedTerm_products : (w356_11_killedTerm J).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape K _ := ⟨by
    rintro Q ⟨p⟩ n
    let F := (evaluation ℕᵒᵖ (Sheaf J (ModuleCat.{1} ShU))).obj n
    apply (isLimitOfPreserves F p.isLimit).hom_ext
    intro j
    change (hShU ^ (n.unop + 1) • 𝟙 (Q.obj n)) ≫ F.map (p.π.app j) = 0 ≫ _
    have he := w356_11_scalar_natural J ((p.π.app j).app n) (hShU ^ (n.unop + 1))
    change _ = 0 ≫ F.map (p.π.app j)
    exact he.trans (by rw [p.prop_diag_obj j n, comp_zero, zero_comp])⟩


private def w356_11_curry : ((IsKilledTower J).FullSubcategory) ⥤ (CochainComplex (w356_11_killedTerm J).FullSubcategory ℤ) where
  obj K :=
    { X := fun i ↦ ⟨K.obj ⋙ HomologicalComplex.eval (Sheaf J (ModuleCat.{1} ShU)) (.up ℤ) i,
        fun n ↦ K.property n.unop i⟩
      d := fun i j ↦ ObjectProperty.homMk (Functor.whiskerLeft K.obj (HomologicalComplex.dNatTrans (Sheaf J (ModuleCat.{1} ShU)) (.up ℤ) i j))
      shape := fun i j h ↦ by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext n
        exact (K.obj.obj n).shape i j h
      d_comp_d' := fun i j k _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext n
        exact (K.obj.obj n).d_comp_d i j k }
  map f :=
    { f := fun i ↦ ObjectProperty.homMk (Functor.whiskerRight f.hom (HomologicalComplex.eval (Sheaf J (ModuleCat.{1} ShU)) (.up ℤ) i))
      comm' := fun i j _ ↦ by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext n
        exact (f.hom.app n).comm i j }
  map_id K := rfl
  map_comp f g := rfl

private def w356_11_uncurry :
    CochainComplex (w356_11_killedTerm J).FullSubcategory ℤ ⥤ (IsKilledTower J).FullSubcategory where
  obj K := ⟨(HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj
    (((w356_11_killedTerm J).ι.mapHomologicalComplex (.up ℤ)).obj K)),
    fun n i ↦ (K.X i).property (op n)⟩
  map f := ObjectProperty.homMk (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
    (((w356_11_killedTerm J).ι.mapHomologicalComplex (.up ℤ)).map f))
  map_id _ := rfl
  map_comp _ _ := rfl

private def w356_11_killedEquiv :
    CochainComplex (w356_11_killedTerm J).FullSubcategory ℤ ≌ (IsKilledTower J).FullSubcategory where
  functor := w356_11_uncurry J
  inverse := w356_11_curry J
  unitIso := NatIso.ofComponents (fun K ↦ Iso.refl _) (fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [id_comp, comp_id])
  counitIso := NatIso.ofComponents (fun K ↦ Iso.refl _) (fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [id_comp, comp_id])

private instance w356_11_killedTerm_abelian : Abelian (w356_11_killedTerm J).FullSubcategory :=
  inferInstance

private theorem w356_11_killedEquiv_quasiIso {K L : CochainComplex (w356_11_killedTerm J).FullSubcategory ℤ}
    (f : K ⟶ L) :
    killedQis J ((w356_11_killedEquiv J).functor.map f) ↔ QuasiIso f := by
  let P := w356_11_killedTerm J
  have : P.ι.PreservesHomology := ⟨fun _ _ f ↦ P.preservesKernels_ι f,
    fun _ _ f ↦ P.preservesCokernels_ι f⟩
  exact (HomologicalComplex.quasiIso_iff_evaluation
    ((P.ι.mapHomologicalComplex (.up ℤ)).map f)).symm.trans
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f P.ι)

attribute [local instance] HasDerivedCategory.standard

/-- The left fractions in the derived category of killed coefficient towers
give roofs of strict towers. -/
private theorem w356_11_roof_of_iso {K L : (IsKilledTower J).FullSubcategory}
    (e : (killedQis J).Q.obj K ≅ (killedQis J).Q.obj L) :
    ∃ (D : (IsKilledTower J).FullSubcategory) (a : L ⟶ D) (b : K ⟶ D),
      killedQis J a ∧ killedQis J b ∧
      (killedQis J).Q.map b = e.hom ≫ (killedQis J).Q.map a := by
  let P := w356_11_killedTerm J
  let F := w356_11_killedEquiv J
  let Q := DerivedCategory.Q (C := P.FullSubcategory)
  let W := killedQis J
  let Q' := F.inverse ⋙ Q
  have hInv : W.IsInvertedBy Q' := by
    intro X Y f hf
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    apply (w356_11_killedEquiv_quasiIso J (F.inverse.map f)).mp
    exact hf
  have hQ' : Q'.IsLocalization W := by
    apply Functor.IsLocalization.of_equivalence_source Q
      (HomologicalComplex.quasiIso P.FullSubcategory (.up ℤ)) Q' W F ?_ hInv
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.unitIso.symm Q ≪≫ Functor.leftUnitor Q)
    intro X Y f hf
    exact MorphismProperty.le_isoClosure _ _ ((w356_11_killedEquiv_quasiIso J f).mpr hf)
  let E (X Y : (IsKilledTower J).FullSubcategory) :=
    Localization.homEquiv W W.Q Q' (X := X) (Y := Y)
  let φ := E K L e.hom
  have hφ : IsIso φ :=
    ⟨⟨E L K e.inv, by
      change E K L e.hom ≫ E L K e.inv = _
      rw [← Localization.homEquiv_comp, e.hom_inv_id, Localization.homEquiv_id], by
      change E L K e.inv ≫ E K L e.hom = _
      rw [← Localization.homEquiv_comp, e.inv_hom_id, Localization.homEquiv_id]⟩⟩
  obtain ⟨D, b, a, ha, he⟩ := DerivedCategory.left_fac φ
  have he' : Q.map b = φ ≫ Q.map a :=
    ((congrArg (· ≫ Q.map a) he).trans (by rw [assoc, IsIso.inv_hom_id, comp_id])).symm
  have hb : IsIso (Q.map b) := by
    rw [he']
    infer_instance
  refine ⟨F.functor.obj D, F.functor.map a, F.functor.map b,
    (w356_11_killedEquiv_quasiIso J a).2 ((DerivedCategory.isIso_Q_map_iff_quasiIso _ a).1 ha),
    (w356_11_killedEquiv_quasiIso J b).2 ((DerivedCategory.isIso_Q_map_iff_quasiIso _ b).1 hb), ?_⟩
  apply (E K (F.functor.obj D)).injective
  have ea := Localization.homEquiv_map W W.Q Q' (F.functor.map a)
  have eb := Localization.homEquiv_map W W.Q Q' (F.functor.map b)
  exact eb.trans (he'.trans ((congrArg (φ ≫ ·) ea.symm).trans
    (Localization.homEquiv_comp W W.Q Q' e.hom (W.Q.map (F.functor.map a))).symm))

private theorem w356_11_connectiveRoof
    (K L : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ) :
    let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
    let Q := (killedQis J).Q
    ∀ (hk : IsKilledTower J (K ⋙ E)) (hl : IsKilledTower J (L ⋙ E))
      (e : Q.obj ⟨K ⋙ E, hk⟩ ≅ Q.obj ⟨L ⋙ E, hl⟩),
      ∃ (N : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ)
        (hn : IsKilledTower J (N ⋙ E)) (a : L ⟶ N) (b : K ⟶ N),
        (∀ n, QuasiIso (a.app n)) ∧ (∀ n, QuasiIso (b.app n)) ∧
          Q.map (Y := ⟨N ⋙ E, hn⟩) (ObjectProperty.homMk (Functor.whiskerRight b E)) =
            e.hom ≫ Q.map (ObjectProperty.homMk (Functor.whiskerRight a E)) := by
  dsimp only
  intro hk hl e
  obtain ⟨D, a, b, ha, hb, he⟩ := w356_11_roof_of_iso J e
  let M := Sheaf J (ModuleCat.{1} ShU)
  let ι := ComplexShape.embeddingUpNat
  let E := ι.extendFunctor M
  let Q := (killedQis J).Q
  let N := D.obj ⋙ ι.truncGE'Functor M
  let τ : D.obj ⟶ N ⋙ E :=
    D.obj.leftUnitor.inv ≫ Functor.whiskerLeft D.obj (ι.πTruncGENatTrans M) ≫
      (Functor.associator D.obj (ι.truncGE'Functor M) E).inv
  have hτ (n : ℕᵒᵖ) : QuasiIso (τ.app n) := by
    have := ha n
    let QD := DerivedCategory.Q (C := M)
    have hge : (QD.obj ((L ⋙ E).obj n)).IsGE 0 :=
      (DerivedCategory.isGE_Q_obj_iff _ _).2 (by
        change ((L.obj n).extend ComplexShape.embeddingUpNat).IsSupported
          (ComplexShape.embeddingUpIntGE 0)
        rw [ComplexShape.embeddingUpIntGE_zero]
        infer_instance)
    have hD : (D.obj.obj n).IsGE 0 := (DerivedCategory.isGE_Q_obj_iff _ _).1
      (DerivedCategory.TStructure.t.isGE_of_iso (asIso (QD.map (a.hom.app n))) 0)
    change QuasiIso (HomologicalComplex.πTruncGE (D.obj.obj n) ι)
    rw [HomologicalComplex.quasiIso_πTruncGE_iff_isSupported]
    change (D.obj.obj n).IsSupported ComplexShape.embeddingUpNat
    rw [← ComplexShape.embeddingUpIntGE_zero]
    exact hD
  have hn : IsKilledTower J (N ⋙ E) := by
    intro n i
    have hepi : Epi (τ.app (op n)) := by
      change Epi (HomologicalComplex.πTruncGE (D.obj.obj (op n)) ι)
      infer_instance
    have hz : hShU ^ (n + 1) • 𝟙 ((D.obj.obj (op n))) = 0 :=
      HomologicalComplex.Hom.ext (funext (D.property n))
    have hzero : hShU ^ (n + 1) • 𝟙 ((N ⋙ E).obj (op n)) = 0 := by
      apply (cancel_epi (τ.app (op n))).1
      rw [Linear.comp_smul, comp_id, comp_zero,
        ← id_comp (τ.app (op n)), ← Linear.smul_comp, hz, zero_comp]
    exact congrArg (fun g ↦ g.f i) hzero
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj E
  let a' := W.preimage (a.hom ≫ τ)
  let b' := W.preimage (b.hom ≫ τ)
  have ha' : Functor.whiskerRight a' E = a.hom ≫ τ := W.map_preimage _
  have hb' : Functor.whiskerRight b' E = b.hom ≫ τ := W.map_preimage _
  refine ⟨N, hn, a', b', fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · apply (HomologicalComplex.quasiIso_extendMap_iff (a'.app n) ι).mp
    have := ha n
    have := hτ n
    change QuasiIso (E.map (a'.app n))
    rw [show E.map (a'.app n) = a.hom.app n ≫ τ.app n from congrArg (fun z ↦ z.app n) ha']
    infer_instance
  · apply (HomologicalComplex.quasiIso_extendMap_iff (b'.app n) ι).mp
    have := hb n
    have := hτ n
    change QuasiIso (E.map (b'.app n))
    rw [show E.map (b'.app n) = b.hom.app n ≫ τ.app n from congrArg (fun z ↦ z.app n) hb']
    infer_instance
  · let t : D ⟶ (⟨N ⋙ E, hn⟩ : (IsKilledTower J).FullSubcategory) := ObjectProperty.homMk τ
    have ea : ObjectProperty.homMk (Functor.whiskerRight a' E) = a ≫ t :=
      ObjectProperty.hom_ext (IsKilledTower J) ha'
    have eb : ObjectProperty.homMk (Functor.whiskerRight b' E) = b ≫ t :=
      ObjectProperty.hom_ext (IsKilledTower J) hb'
    change Q.map _ = e.hom ≫ Q.map _
    rw [ea, eb, Q.map_comp, Q.map_comp, he, assoc]

end StrictTowerRoofs

/-- Paper: Complete Lemma A.5.8.6, p. 551, `lem:i46-tower-roof`, ADI TeX lines 4888–4905 ("The roof (ADI 5.8.6) may be
chosen at the level of towers ... the resulting morphism from `L_U` is represented by a cochain
map"). For `X` smooth over `S`, a model `M`, a chart `c` with `A`-linear structure `H` and a tower
`C` representing `𝒦_X ⊗^L_A A_m`, the roof claim holds (`RoofClaim`). -/
theorem simultaneousRoof (_hf : Smooth f) (M : GlobalModel f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H)
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ)
    (_hC : RepresentsRed _ ((hatCx _).obj M.I) C) : RoofClaim c H C := by
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let F := chartRestrict c
  let := chartRestrict_additive c
  have : F.PreservesHomology := w356_11_chartRestrict_exact c
  have : F.Linear ShU := ⟨fun g r ↦ by apply Sheaf.hom_ext; rfl⟩
  let A := C ⋙ F.mapHomologicalComplex (.up ℕ)
  have ha : RepresentsRed J (restrictedK M c) A :=
    w356_11_mapRepresentsRed F _ C _hC
  have hl := towerComparison _hf M c H _hH
  obtain ⟨hk, ha', ⟨e₀⟩⟩ := w356_11_reductionModelsIso J _ (locTowerNat c H) A hl ha
  refine ⟨hk, ha', ⟨e₀⟩, fun e ↦ ?_⟩
  obtain ⟨N, hn, a, b, qa, qb, eq⟩ := w356_11_connectiveRoof J (locTowerNat c H) A hk ha' e
  have hkill (n i : ℕ) : hShU ^ (n + 1) • 𝟙 ((N.obj (op n)).X i) = 0 := by
    let E := ComplexShape.embeddingUpNat
    let iso := (N.obj (op n)).extendXIso E (rfl : E.f i = (i : ℤ))
    apply (cancel_epi iso.hom).1
    have hz : hShU ^ (n + 1) • 𝟙 (((N.obj (op n)).extend E).X (E.f i)) = 0 := hn n (i : ℤ)
    rw [Linear.comp_smul, Category.comp_id, comp_zero, ← Category.id_comp iso.hom,
      ← Linear.smul_comp, hz, zero_comp]
  exact ⟨⟨N, a, b, qa, qb, hkill⟩, hn, eq⟩

section Sec5qLocalWitness

open scoped TensorProduct

private theorem sec5q_structure_transition_surjective (hf : Smooth f) (T : SiteTriple f)
    {p q : Precisionᵒᵖ} (u : p ⟶ q) :
    Function.Surjective (((structureSystem f).map u).app (op T)) := by
  obtain ⟨-, hkill, e, -, -, htransition⟩ := structureSystem_spec f hf
  obtain ⟨a, ha, hap⟩ := hkill p.unop T
  obtain ⟨b, -, hbq⟩ := hkill q.unop T
  let s := max a b
  have hs : 1 ≤ s := ha.trans (le_max_left _ _)
  have hp : ∀ x ∈ bIdeal T.T ^ s, ∀ y : structureModule T.T p.unop.m p.unop.N, x • y = 0 :=
    fun x hx ↦ hap x (Ideal.pow_le_pow_right (le_max_left a b) hx)
  have hq : ∀ x ∈ bIdeal T.T ^ s, ∀ y : structureModule T.T q.unop.m q.unop.N, x • y = 0 :=
    fun x hx ↦ hbq x (Ideal.pow_le_pow_right (le_max_right a b) hx)
  obtain ⟨Cs, _, π, hπ⟩ := exists_etaleLift T.T hs T.V
  let ep := e p T s Cs π hs hπ hp
  let eq := e q T s Cs π hs hπ hq
  let g := ((structureSystem f).map u).app (op T)
  let t := transition T.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨z, rfl⟩ := structureMk_surjective T.T q.unop.m q.unop.N y
    exact ⟨structureMk T.T p.unop.m p.unop.N z, transition_mk T.T _ _ z⟩
  have hmap (y : Cs ⊗[T.A] structureModule T.T p.unop.m p.unop.N) :
      eq (g (ep.symm y)) = LinearMap.lTensor Cs t y := by
    induction y using TensorProduct.inductionOn with
    | tmul c y => exact htransition u T s Cs π hs hπ hq hp c y
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  intro x
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective Cs ht (eq x)
  exact ⟨ep.symm y, eq.injective ((hmap y).trans hy)⟩

private theorem sec5q_hat_transition_surjective (hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (α : H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)
    (Y : ((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ) {p q : Precisionᵒᵖ} (u : p ⟶ q) :
    Function.Surjective ((H.map u).app Y) := by
  let T := c.toSite.obj Y.unop
  have hp := ConcreteCategory.bijective_of_isIso ((α.app p).app Y).hom
  have hq := ConcreteCategory.bijective_of_isIso ((α.app q).app Y).hom
  intro y
  obtain ⟨a, ha⟩ := sec5q_structure_transition_surjective hf T u
    (ULift.down (((α.app q).app Y).hom y))
  obtain ⟨x, hx⟩ := hp.2 (ULift.up a)
  refine ⟨x, hq.1 ?_⟩
  have hn := ConcreteCategory.congr_hom (α.hom.naturality_app Y u) x
  exact hn.trans (congrArg (((seqSystem c).map u).app Y : _ → _) hx |>.trans (ULift.ext ha))

private theorem sec5q_limit_projection_surjective (D : ℕ+ᵒᵖ ⥤ ModuleCat.{1} ShU)
    (c : Cone D) (hc : IsLimit c) (hD : ∀ {p q} (u : p ⟶ q), Function.Surjective (D.map u)) :
    Function.Surjective (c.π.app (op 2)) := by
  let s (n : ℕ) : ℕ+ := ⟨n + 2, by omega⟩
  have hs : Monotone s := fun _ _ hle ↦ Nat.add_le_add_right hle 2
  have : hs.functor.Final := (Monotone.final_functor_iff hs).2 (fun n ↦
    ⟨n, (PNat.coe_le_coe _ _).1 (Nat.le_add_right _ _)⟩)
  have : hs.functor.op.Initial := Functor.initial_op_of_final _
  exact Concrete.surjective_π_app_zero_of_surjective_map
    ((Functor.Initial.isLimitWhiskerEquiv hs.functor.op c).symm hc) (fun _ ↦ hD _)

private theorem sec5q_localTower_nonzero (hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (hH : IsHatLift c H) (V : (fibreSpec c.R).AffineEtale)
    (hn : Nontrivial ((c.wordsAt V (Precision.mk 1 2)).obj ⟨0, fun _ ↦ c.D.star⟩)) :
    ¬ IsZero (((locTowerNat c H).obj (op 0)).X 0) := by
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let w := (constWords c.D.star).obj (DeltaInj.mk 0)
  let Y := op (V, op w)
  let D := (Functor.curry.obj (precPair ⋙ H)).obj (op 1)
  let E := (evaluation _ (ModuleCat.{1} ShU)).obj Y
  let K := E.mapCone (limit.cone D)
  let P := ((towerPresheaf c H).obj (op 1)).obj (DeltaInj.mk 0)
  let P' : Sheaf J (ModuleCat.{1} ShU) := ⟨P, towerPresheaf_isSheaf hf c H hH _ _⟩
  obtain ⟨α⟩ := hH
  have hD {p q : ℕ+ᵒᵖ} (u : p ⟶ q) : Function.Surjective ((D ⋙ E).map u) :=
    sec5q_hat_transition_surjective hf c H α Y (precPair.map (𝟙 (op (1 : ℕ+)), u))
  have hs := sec5q_limit_projection_surjective (D ⋙ E) K (isLimitOfPreserves E (limit.isLimit D)) hD
  let U := ((α.app (op (Precision.mk 1 2))).app Y).hom
  have hU := ConcreteCategory.bijective_of_isIso U
  intro hz
  have hz' : IsZero P' := hz.of_iso (sheafificationIso P')
  have h0 : IsZero K.pt := Functor.map_isZero
    ((sheafToPresheaf J (ModuleCat.{1} ShU)) ⋙ (evaluation _ _).obj (op V)) hz'
  have hsub : Subsingleton K.pt := ModuleCat.isZero_iff_subsingleton.1 h0
  have hsurj : Function.Surjective (fun x : K.pt ↦ ULift.down (U (K.π.app (op 2) x))) :=
    ULift.down_surjective.comp (hU.2.comp hs)
  exact @not_subsingleton _ hn hsurj.subsingleton

end Sec5qLocalWitness

/-- Paper: Complete §A.5.8 (joint non-vacuity of Definitions 5.8.2–5.8.5). For the affine line
`X = Spec S[x]` (smooth over `S`) there are a model `M` of `𝒦_X`, a flag chart `c` with two labels,
an `A`-linear structure `H` of its sequence sheaves, a tower `C` as in Definition 5.8.5
(`RepresentsRed`), a killed roof as in (5.8.6), and the first complex `L_{U,1}` is nonzero in degree
zero. -/
theorem localTower_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    ∃ (M : GlobalModel f) (c : FlagChart f (ULift.{1} Bool))
      (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word (ULift.{1} Bool))ᵒᵖ)ᵒᵖ ⥤
        ModuleCat.{1} ShU))
      (C : ℕᵒᵖ ⥤ CochainComplex
        (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ),
      Smooth f ∧ IsHatLift c H ∧
        RepresentsRed (EtaleSite.thickening f 0).smallEtaleTopology ((hatCx _).obj M.I) C ∧
        Nonempty (TowerRoof c H C) ∧
        ¬ IsZero (((locTowerNat c H).obj (op 0)).X 0) := by
  intro f
  obtain ⟨c, -, V, -, -, -, hf, -, -, -, -, -, -, hn⟩ := flag_joint
  obtain ⟨M⟩ := globalEtale hf
  obtain ⟨H, hH⟩ := exists_hatLift hf c
  obtain ⟨C, hC⟩ := exists_reductionTower hf M
  obtain ⟨_, _, ⟨e⟩, he⟩ := simultaneousRoof hf M c H hH C hC
  obtain ⟨R, _, _⟩ := he e
  exact ⟨M, c, H, C, hf, hH, hC, ⟨R⟩, sec5q_localTower_nonzero hf c H hH V hn⟩

end Roof

end Masullo.ADI.Globalization
