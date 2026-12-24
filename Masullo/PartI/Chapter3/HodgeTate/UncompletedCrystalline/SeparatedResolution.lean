module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SeparatedResolution_Imports

/-! # A separated injective resolution on thickenings

We need one resolution over the category of all thickenings, before
taking points of any particular scheme. The private stalk construction
of `Crystalline_Descent` is specialized here to retain separation of the
terms. The localizations are those of `Crystalline`, without a base chart.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite
local notation "ModOne" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

section
variable {B : Type 1} [Category.{0} B]
  {K : Type 1} (P : K → Bᵒᵖ ⥤ Type 1) (M : K → ModOne)

/-- At `b`, the skyscraper for a point has one factor for each element of
that point above `b`. We take the product over the whole family of points. -/
private def skyscrapers : B ⥤ ModOne where
  obj b := ModuleCat.of ℤ (∀ k, (P k).obj (op b) → M k)
  map f := ModuleCat.ofHom
    { toFun := fun x k p => x k ((P k).map f.op p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id b := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun p => ?_)
    exact congrArg (x k) (ConcreteCategory.congr_hom ((P k).map_id _) p)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => funext fun p => ?_)
    exact congrArg (x k) (ConcreteCategory.congr_hom ((P k).map_comp g.op f.op) p)

private def germs (p : Bᵒᵖ ⥤ Type 1) : p.Elementsᵒᵖ ⥤ B :=
  (Functor.Elements.π p).leftOp

private def germ (p : Bᵒᵖ ⥤ Type 1) (F : B ⥤ ModOne) (b : B) (x : p.obj (op b)) :
    F.obj b ⟶ colimit (germs p ⋙ F) :=
  colimit.ι (germs p ⋙ F) (op (p.elementsMk (op b) x))

attribute [-instance] AddCommGroup.toIntModule in
private def intModuleHom {A B : ModOne} (f : A →+ B) : A ⟶ B := ModuleCat.ofHom
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x }

private def toSky {F : B ⥤ ModOne}
    (u : ∀ k, colimit (germs (P k) ⋙ F) ⟶ M k) : F ⟶ skyscrapers P M where
  app b := intModuleHom
    { toFun := fun z k x => (germ (P k) F b x ≫ u k) z
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _ }
  naturality b c f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun k => funext fun x => ?_)
    let a : (P k).elementsMk (op c) x ⟶ (P k).elementsMk (op b) ((P k).map f.op x) :=
      ⟨f.op, rfl⟩
    exact ConcreteCategory.congr_hom (colimit.w_assoc (germs (P k) ⋙ F) a.op (u k)) z

private def skyCone {F : B ⥤ ModOne} (t : F ⟶ skyscrapers P M) (k : K) :
    Cocone (germs (P k) ⋙ F) where
  pt := M k
  ι :=
    { app := fun x => intModuleHom
        { toFun := fun z => t.app x.unop.obj.unop z k x.unop.val
          map_add' := fun a b => congrArg (fun v => v k x.unop.val) (map_add (t.app x.unop.obj.unop).hom a b)
          map_zero' := congrArg (fun v => v k x.unop.val) (map_zero (t.app x.unop.obj.unop).hom) }
      naturality := by
        intro x y f
        refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
        exact (congrFun (congrFun (t.naturality_apply f.unop.hom.unop z) k) y.unop.val).trans
          (congrArg (t.app _ z k) f.unop.map_val) }

private theorem ab5Int : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ =>
  HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩

/-- The stalk functor preserves monomorphisms by exactness of filtered colimits.
Extend a map out of the stalk to obtain the lift into each skyscraper. -/
private theorem skyInjective (hp : ∀ k, IsCofiltered (P k).Elements)
    (hm : ∀ k, Injective (M k)) : Injective (skyscrapers P M) where
  factors {F G} t f hf := by
    let g (k : K) := Functor.whiskerLeft (germs (P k)) f
    have mon (k : K) : Mono (colim.map (g k)) := by
      have : IsCofiltered (P k).Elements := hp k
      have : AB5 (ModuleCat.{1} ℤ) := ab5Int
      have : FinallySmall.{1} (P k).Elementsᵒᵖ :=
        finallySmall_of_essentiallySmall _
      have : HasExactColimitsOfShape (P k).Elementsᵒᵖ ModOne :=
        hasExactColimitsOfShape_of_final ModOne (FinallySmall.fromFilteredFinalModel.{1} (P k).Elementsᵒᵖ)
      have : Mono (g k) := (NatTrans.mono_iff_mono_app _).mpr fun j =>
        (NatTrans.mono_iff_mono_app f).mp hf _
      infer_instance
    let u (k : K) : colimit (germs (P k) ⋙ F) ⟶ M k := colimit.desc _ (skyCone P M t k)
    refine ⟨toSky P M (fun k => Injective.factorThru (u k) (colim.map (g k))), ?_⟩
    refine NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun z =>
      funext fun k => funext fun x => ?_))
    let j := op ((P k).elementsMk (op b) x)
    have e := ((colimit.ι_map_assoc (g k) j (Injective.factorThru (u k) (colim.map (g k)))).symm)
    rw [Injective.comp_factorThru] at e
    exact ConcreteCategory.congr_hom (e.trans (colimit.ι_desc (skyCone P M t k) j)) z

end

section
variable {C : Type*} [Category* C] [Abelian C]

private theorem exactStep {A X Y Z : C} (p : A ⟶ X) [Epi p] (f : X ⟶ Y)
    (g : cokernel f ⟶ Z) [Mono g] (w : (p ≫ f) ≫ cokernel.π f ≫ g = 0) :
    (ShortComplex.mk _ _ w).Exact := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition _)
  let T := ShortComplex.mk (p ≫ f) (cokernel.π f) (by rw [Category.assoc, cokernel.condition, comp_zero])
  let a : T ⟶ S := { τ₁ := p, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  let b : T ⟶ ShortComplex.mk _ _ w := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := g }
  have : Epi a.τ₁ := inferInstanceAs (Epi p)
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel f)))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono b.τ₃ := inferInstanceAs (Mono g)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr
      (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f)))

/-- Iterate embeddings into injectives while retaining the condition on cokernels. -/
private theorem resolutionWith (Good Q : C → Prop)
    (step : ∀ X, Good X → ∃ r : InjectivePresentation X, Q r.J ∧ Good (cokernel r.f))
    (X : C) (hX : Good X) :
    ∃ I : InjectiveResolution X, ∀ n, Q (I.cocomplex.X n) := by
  let r (z : Subtype Good) := (step z.val z.property).choose
  let z : ℕ → Subtype Good := Nat.rec ⟨X, hX⟩ (fun _ y =>
    ⟨cokernel (r y).f, (step y.val y.property).choose_spec.2⟩)
  let J (n : ℕ) := r (z n)
  let d (n : ℕ) : (J n).J ⟶ (J (n+1)).J := cokernel.π (J n).f ≫ (J (n+1)).f
  let I := CochainComplex.of (fun n => (J n).J) d
    (fun n => by
      dsimp only [d]
      rw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])
  have hd (n : ℕ) : I.d n (n+1) = d n := CochainComplex.of_d (fun n => (J n).J) d n
  let j : (CochainComplex.single₀ C).obj X ⟶ I :=
    (CochainComplex.fromSingle₀Equiv I X).symm ⟨(J 0).f, by
      rw [hd]; exact (cokernel.condition_assoc (J 0).f (J 1).f).trans zero_comp⟩
  have hj : j.f 0 = (J 0).f := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have q : QuasiIso j := by
    constructor
    rintro (_|n)
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have he := exactStep (𝟙 _) (J 0).f (J 1).f
          (by rw [Category.id_comp, cokernel.condition_assoc, zero_comp])
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨he, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [hj]) (by simp [hd, d])
        · change Mono (𝟙 _ ≫ (J 0).f); rw [Category.id_comp]; exact (J 0).mono
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
      rw [HomologicalComplex.exactAt_iff' I n (n+1) (n+2) (by simp) (by simp)]
      simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', hd]
      exact exactStep (cokernel.π (J n).f) (J (n+1)).f (J (n+2)).f _
  exact ⟨{ cocomplex := I, ι := j, injective := fun n => (J n).injective },
    fun n => (step (z n).val (z n).property).choose_spec.1⟩
end

section
variable {B : Type 1} [Category.{0} B]
  {K : Type 1} (P : K → Bᵒᵖ ⥤ Type 1) (M : K → ModOne)

/-- The augmented two-open Čech complex is exact. -/
private structure Patch (F : B ⥤ ModOne) (d : Square B) : Prop where
  sep (z : F.obj d.X₁) : F.map d.f₁₂ z = 0 → F.map d.f₁₃ z = 0 → z = 0
  glue (x : F.obj d.X₂) (y : F.obj d.X₃) : F.map d.f₂₄ x = F.map d.f₃₄ y →
    ∃ z, F.map d.f₁₂ z = x ∧ F.map d.f₁₃ z = y
  diff (z : F.obj d.X₄) : ∃ x y, F.map d.f₂₄ x - F.map d.f₃₄ y = z

/-- At the given point the two opens are subsets that cover, and their
intersection is represented by the fourth vertex. -/
private structure Covers (p : Bᵒᵖ ⥤ Type 1) (d : Square B) : Prop where
  cover (z : p.obj (op d.X₁)) :
    (∃ x, p.map d.f₁₂.op x = z) ∨ ∃ y, p.map d.f₁₃.op y = z
  inter (x : p.obj (op d.X₂)) (y : p.obj (op d.X₃)) :
    p.map d.f₁₂.op x = p.map d.f₁₃.op y →
      ∃ z, p.map d.f₂₄.op z = x ∧ p.map d.f₃₄.op z = y
  left : Function.Injective (p.map d.f₁₂.op)
  right : Function.Injective (p.map d.f₁₃.op)
  overlap : Function.Injective (p.map d.f₂₄.op)

private theorem skyPatch (d : Square B) (h : ∀ k, Covers (P k) d) :
    Patch (skyscrapers P M) d where
  sep z hx hy := by
    funext k p
    rcases (h k).cover p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrFun (congrFun hx k) x
    · exact congrFun (congrFun hy k) y
  glue x y hxy := by
    have g (k : K) (p : (P k).obj (op d.X₁)) : ∃ v : M k,
        (∀ a, (P k).map d.f₁₂.op a = p → v = x k a) ∧
        (∀ b, (P k).map d.f₁₃.op b = p → v = y k b) := by
      have compat (a b) (e : (P k).map d.f₁₂.op a = (P k).map d.f₁₃.op b) :
          x k a = y k b := by
        obtain ⟨z, rfl, rfl⟩ := (h k).inter a b e
        exact congrFun (congrFun hxy k) z
      rcases (h k).cover p with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨x k a, fun c e => congrArg _ ((h k).left e.symm), fun b e => compat _ _ e.symm⟩
      · exact ⟨y k b, fun a e => (compat _ _ e).symm, fun c e => congrArg _ ((h k).right e.symm)⟩
    exact ⟨fun k p => (g k p).choose, funext fun k => funext fun a =>
      (g k _).choose_spec.1 a rfl, funext fun k => funext fun b => (g k _).choose_spec.2 b rfl⟩
  diff z := by
    classical
    refine ⟨fun k => Function.extend ((P k).map d.f₂₄.op) (z k) 0, 0, ?_⟩
    rw [map_zero, sub_zero]
    exact funext fun k => funext fun a => (h k).overlap.extend_apply _ _ _

/-- Lift sections individually. The obstruction to gluing the lifts on the
intersection is a difference of two sections of the subobject. -/
private theorem cokernelPatch {F G : B ⥤ ModOne} (t : F ⟶ G) [Mono t]
    (d : Square B) (hf : Patch F d) (hg : Patch G d) : Patch (cokernel t) d := by
  let q := cokernel.π t
  have epi (b : B) := (ModuleCat.epi_iff_surjective (q.app b)).mp
    ((NatTrans.epi_iff_epi_app q).mp inferInstance b)
  have mono (b : B) := (ModuleCat.mono_iff_injective (t.app b)).mp
    ((NatTrans.mono_iff_mono_app t).mp inferInstance b)
  have zero (b : B) (x : F.obj b) : q.app b (t.app b x) = 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cokernel.condition t) b) x
  have ker (b : B) (x : G.obj b) (hx : q.app b x = 0) : ∃ y, t.app b y = x := by
    let L := ShortComplex.mk t q (cokernel.condition t)
    have he := (ShortComplex.exact_of_g_is_cokernel L (cokernelIsCokernel t)).map
      ((evaluation B ModOne).obj b)
    exact (ShortComplex.moduleCat_exact_iff _).mp he x hx
  refine ⟨?_, ?_, ?_⟩
  · intro z hx hy
    obtain ⟨v, rfl⟩ := epi _ z
    obtain ⟨x, hx⟩ := ker _ _ ((q.naturality_apply d.f₁₂ v).trans hx)
    obtain ⟨y, hy⟩ := ker _ _ ((q.naturality_apply d.f₁₃ v).trans hy)
    have he : F.map d.f₂₄ x = F.map d.f₃₄ y := by
      apply mono
      rw [t.naturality_apply, t.naturality_apply, hx, hy, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← G.map_comp, ← G.map_comp, d.fac]
    obtain ⟨a, ha, hb⟩ := hf.glue _ _ he
    have hv : v - t.app d.X₁ a = 0 := hg.sep _
      (by rw [map_sub, ← t.naturality_apply, ha, hx, sub_self])
      (by rw [map_sub, ← t.naturality_apply, hb, hy, sub_self])
    rw [sub_eq_zero.mp hv]
    exact zero _ _
  · intro x y h
    obtain ⟨v, rfl⟩ := epi _ x
    obtain ⟨w, rfl⟩ := epi _ y
    obtain ⟨z, hz⟩ := ker d.X₄ (G.map d.f₂₄ v - G.map d.f₃₄ w)
      (by rw [map_sub, q.naturality_apply, q.naturality_apply, h, sub_self])
    obtain ⟨a, b, hab⟩ := hf.diff z
    have he : G.map d.f₂₄ (v - t.app _ a) = G.map d.f₃₄ (w - t.app _ b) := by
      have hd := congrArg (t.app d.X₄) hab
      rw [map_sub, t.naturality_apply, t.naturality_apply, hz] at hd
      rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at hd
      exact (add_comm _ _).trans hd |>.symm
    obtain ⟨u, hu, hu'⟩ := hg.glue _ _ he
    exact ⟨q.app _ u, by rw [← q.naturality_apply, hu, map_sub, zero, sub_zero],
      by rw [← q.naturality_apply, hu', map_sub, zero, sub_zero]⟩
  · intro z
    obtain ⟨v, rfl⟩ := epi _ z
    obtain ⟨x, y, h⟩ := hg.diff v
    exact ⟨q.app _ x, q.app _ y, by rw [← q.naturality_apply, ← q.naturality_apply,
      ← map_sub, h]⟩
end

section
variable {B : Type 1} [Category.{0} B]
  {K : Type 1} (P : K → Bᵒᵖ ⥤ Type 1)

private def Patches (U : B → Prop) (D : Square B → Prop) (F : B ⥤ ModOne) : Prop :=
  (∀ b, U b → ∀ x : F.obj b, x = 0) ∧ ∀ d, D d → Patch F d

/-- Embed each stalk in an injective module. Detection gives a monic map
into the product of the resulting skyscrapers. The patching condition on
the cokernel allows the construction to be iterated. -/
private theorem patchResolution (U : B → Prop) (D : Square B → Prop)
    (hp : ∀ k, IsCofiltered (P k).Elements)
    (hu : ∀ b, U b → ∀ k, IsEmpty ((P k).obj (op b)))
    (hd : ∀ d, D d → ∀ k, Covers (P k) d)
    (detect : ∀ (F : B ⥤ ModOne), Patches U D F → ∀ (b : B) (x : F.obj b),
      (∀ k y, germ (P k) F b y x = 0) → x = 0)
    (F : B ⥤ ModOne) (hf : Patches U D F) :
    ∃ I : InjectiveResolution F, ∀ n, Patches U D (I.cocomplex.X n) := by
  refine resolutionWith (Patches U D) (Patches U D) ?_ F hf
  intro A ha
  let L (k : K) := colimit (germs (P k) ⋙ A)
  let M (k : K) := Injective.under (L k)
  have hm (k : K) : Injective (M k) := Injective.injective_under _
  let t : A ⟶ skyscrapers P M := toSky P M (fun k => Injective.ι (L k))
  have mt : Mono t := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro b
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply detect A ha b x
    intro k y
    apply (ModuleCat.mono_iff_injective (Injective.ι (L k))).mp inferInstance
    rw [map_zero]
    exact congrFun (congrFun hx k) y

  refine ⟨⟨_, skyInjective P M hp hm, t, mt⟩, ⟨?_, fun d h => skyPatch P M d (hd d h)⟩,
    ?_, fun d h => cokernelPatch t d (ha.2 d h) (skyPatch P M d (hd d h))⟩
  · exact fun b h x => funext fun k => funext fun y => (hu b h k).false y |>.elim
  intro b h z
  let q := (cokernel.π t).app b
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective q).mp
    ((NatTrans.epi_iff_epi_app (cokernel.π t)).mp inferInstance b) z
  have hx : x = 0 := funext fun k => funext fun y => (hu b h k).false y |>.elim
  exact (congrArg q hx).trans (map_zero q.hom)

end

/-! ### Germs on principal opens -/

section
variable {B : Type 1} [Category.{0} B] (A : B ⥤ CommRingCat.{0})

variable {A} (L : PrincipalOpens A)

private theorem PrincipalOpens.unit (b : B) (a : A.obj b) : IsUnit (A.map (L.res b a) a) := by
  let := (A.map (L.res b a)).hom.toAlgebra
  have := L.away b a
  exact IsLocalization.Away.algebraMap_isUnit a

private def PrincipalOpens.refine {b : B} {a c : A.obj b} (h : a ∣ c) : L.obj b a ⟶ L.obj b c :=
  (L.factor (L.res b c) a (isUnit_of_dvd_unit (map_dvd (A.map (L.res b c)).hom h)
    (L.unit b c))).choose

@[reassoc] private theorem PrincipalOpens.fac {b : B} {a c : A.obj b} (h : a ∣ c) :
    L.res b a ≫ L.refine h = L.res b c :=
  (L.factor (L.res b c) a (isUnit_of_dvd_unit (map_dvd (A.map (L.res b c)).hom h)
    (L.unit b c))).choose_spec

private def PrincipalOpens.pair (b : B) (a c : A.obj b) : Square B :=
  ⟨L.res b a, L.res b c, L.refine (dvd_mul_right a c), L.refine (dvd_mul_left c a),
    (L.fac _).trans (L.fac _).symm⟩

private def PrincipalOpens.pairs (d : Square B) : Prop :=
  ∃ (b : B) (a c : A.obj b), IsCoprime a c ∧ L.pair b a c = d

/-- Neighbourhoods of a prime are ordered by reverse divisibility, so the
product of two denominators gives a common refinement. -/
private structure Neigh {R : CommRingCat.{0}} (p : PrimeSpectrum R) where
  val : R
  ok : val ∉ p.asIdeal

variable {R : CommRingCat.{0}} {p : PrimeSpectrum R}
private instance neighOrder : Preorder (Neigh p) where
  le x y := y.val ∣ x.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ h h' := dvd_trans h' h

private instance neighFiltered : IsCofiltered (Neigh p) where
  nonempty := ⟨⟨1, p.isPrime.one_notMem⟩⟩
  cone_objs x y := ⟨⟨x.val * y.val, p.isPrime.mul_notMem x.ok y.ok⟩,
    homOfLE (dvd_mul_right _ _), homOfLE (dvd_mul_left _ _), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

private instance neighSmall : InitiallySmall.{1} (Neigh p) := initiallySmall_of_essentiallySmall _

private def PrincipalOpens.neigh (b : B) (q : PrimeSpectrum (A.obj b)) : Neigh q ⥤ Bᵒᵖ where
  obj a := op (L.obj b a.val)
  map f := (L.refine (leOfHom f)).op
  map_id a := by
    have := L.epi b a.val
    apply Quiver.Hom.unop_inj
    apply (cancel_epi (L.res b a.val)).mp
    exact (L.fac (b := b) (dvd_refl a.val)).trans (Category.comp_id _).symm
  map_comp {a c d} f g := by
    have := L.epi b d.val
    apply Quiver.Hom.unop_inj
    apply (cancel_epi (L.res b d.val)).mp
    exact (L.fac (b := b) (leOfHom (f ≫ g) : d.val ∣ a.val)).trans
      ((L.fac (b := b) (leOfHom f : c.val ∣ a.val)).symm.trans
        (L.fac_assoc (b := b) (leOfHom g : d.val ∣ c.val) (L.refine (leOfHom f))).symm)

open GrothendieckTopology.Point.ofIsCofiltered

private def PrincipalOpens.point (b : B) (q : PrimeSpectrum (A.obj b)) : Bᵒᵖ ⥤ Type 1 :=
  fiber.{1} (L.neigh b q)

private theorem PrincipalOpens.flat (b : B) (q : PrimeSpectrum (A.obj b)) :
    IsCofiltered (L.point b q).Elements :=
  inferInstanceAs (IsCofiltered (fiber.{1} (L.neigh b q)).Elements)

private theorem PrincipalOpens.comapPoint (b : B) (q : PrimeSpectrum (A.obj b)) (a : Neigh q) :
    ∃ r, PrimeSpectrum.comap (A.map (L.res b a.val)).hom r = q := by
  let := (A.map (L.res b a.val)).hom.toAlgebra
  have := L.away b a.val
  change q ∈ Set.range (PrimeSpectrum.comap (algebraMap (A.obj b) (A.obj (L.obj b a.val))))
  rw [PrimeSpectrum.localization_away_comap_range _ a.val]
  exact a.ok

private theorem PrincipalOpens.further {b : B} {q : PrimeSpectrum (A.obj b)} (a : Neigh q)
    (r : PrimeSpectrum (A.obj (L.obj b a.val)))
    (hr : PrimeSpectrum.comap (A.map (L.res b a.val)).hom r = q)
    (u : A.obj (L.obj b a.val)) (hu : u ∉ r.asIdeal) :
    ∃ c : Neigh q, ∃ f : c ⟶ a, IsUnit (A.map ((L.neigh b q).map f).unop u) := by
  let := (A.map (L.res b a.val)).hom.toAlgebra
  have := L.away b a.val
  obtain ⟨n, d, hd⟩ := IsLocalization.Away.surj a.val u
  have hd' : d ∉ q.asIdeal := by
    rw [← hr]
    change algebraMap _ _ d ∉ r.asIdeal
    rw [← hd]
    apply r.isPrime.mul_notMem hu
    intro e
    have mem : a.val ∈ (PrimeSpectrum.comap (A.map (L.res b a.val)).hom r).asIdeal :=
      r.isPrime.mem_of_pow_mem n e
    rw [hr] at mem
    exact a.ok mem
  let c : Neigh q := ⟨a.val * d, q.isPrime.mul_notMem a.ok hd'⟩
  let f : c ⟶ a := homOfLE (dvd_mul_right _ _)
  let g : L.obj b a.val ⟶ L.obj b c.val := ((L.neigh b q).map f).unop
  refine ⟨c, f, ?_⟩
  have hg : L.res b a.val ≫ g = L.res b c.val := L.fac (dvd_mul_right _ _)
  have hd'' : IsUnit (A.map g (algebraMap _ _ d)) := by
    have e := (A.map_comp (L.res b a.val) g).symm.trans (congrArg A.map hg)
    rw [show A.map g (algebraMap _ _ d) = A.map (L.res b c.val) d from
      ConcreteCategory.congr_hom e d]
    exact isUnit_of_dvd_unit (map_dvd (A.map (L.res b c.val)).hom (dvd_mul_left d a.val))
      (L.unit b c.val)
  rw [← hd, map_mul] at hd''
  exact (IsUnit.mul_iff.mp hd'').1

/-- Every element above `t` lifts to all principal neighbourhoods of some
prime of the ring at `t`. -/
private def Local (p : Bᵒᵖ ⥤ Type 1) : Prop :=
  ∀ (t : B) (x : p.obj (op t)), ∃ r : PrimeSpectrum (A.obj t),
    ∀ u, u ∉ r.asIdeal → ∃ y, p.map (L.res t u).op y = x

private theorem PrincipalOpens.localPoint (b : B) (q : PrimeSpectrum (A.obj b)) :
    Local L (L.point b q) := by
  intro t x
  obtain ⟨a, f, rfl⟩ := fiberMk_jointly_surjective.{1} (p := L.neigh b q) x
  obtain ⟨r, hr⟩ := L.comapPoint b q a
  refine ⟨PrimeSpectrum.comap (A.map f.unop).hom r, ?_⟩
  intro u hu
  obtain ⟨c, g, hg⟩ := L.further a r hr (A.map f.unop u) hu
  have e : IsUnit (A.map ((L.neigh b q).map g ≫ f).unop u) := by
    rw [unop_comp, A.map_comp]
    exact hg
  obtain ⟨h, hh⟩ := L.factor _ _ e
  refine ⟨fiberMk.{1} (p := L.neigh b q) (U := c) h.op, ?_⟩
  exact (fiber_map_fiberMk.{1} (p := L.neigh b q) (U := c) h.op (L.res t u).op).trans
    ((congrArg (fiberMk.{1} (p := L.neigh b q) (U := c)) (congrArg Quiver.Hom.op hh)).trans
      (fiberMk_map_comp.{1} (L.neigh b q) g f))
end

section
variable {B : Type 1} [Category.{0} B] (p : Bᵒᵖ ⥤ Type 1) [IsCofiltered p.Elements]

private theorem together {b c : B} (x : p.obj (op b)) (y : p.obj (op c)) :
    ∃ (t : B) (z : p.obj (op t)) (f : b ⟶ t) (g : c ⟶ t),
      p.map f.op z = x ∧ p.map g.op z = y := by
  obtain ⟨t, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs (p.elementsMk (op b) x)
    (p.elementsMk (op c) y)
  exact ⟨_, t.val, f.hom.unop, g.hom.unop, f.map_val, g.map_val⟩

private theorem equalize {b c : B} (x : p.obj (op b)) (f g : c ⟶ b)
    (h : p.map f.op x = p.map g.op x) :
    ∃ (t : B) (z : p.obj (op t)) (l : b ⟶ t), p.map l.op z = x ∧ f ≫ l = g ≫ l := by
  let A := p.elementsMk (op b) x
  let D := p.elementsMk (op c) (p.map g.op x)
  obtain ⟨t, l, hl⟩ := IsCofilteredOrEmpty.cone_maps (show A ⟶ D from ⟨f.op, h⟩)
    (show A ⟶ D from ⟨g.op, rfl⟩)
  exact ⟨_, t.val, l.hom.unop, l.map_val,
    congrArg (fun v : t ⟶ D => v.hom.unop) hl⟩

private theorem pull {b c : B} (f : b ⟶ c) {d : B} (g : c ⟶ d) (x : p.obj (op d)) :
    p.map (f ≫ g).op x = p.map f.op (p.map g.op x) :=
  ConcreteCategory.congr_hom (p.map_comp g.op f.op) x

private theorem common {b c d : B} (f : b ⟶ c) (g : b ⟶ d)
    (x : p.obj (op c)) (y : p.obj (op d)) (h : p.map f.op x = p.map g.op y) :
    ∃ (t : B) (z : p.obj (op t)) (k : c ⟶ t) (l : d ⟶ t),
      p.map k.op z = x ∧ p.map l.op z = y ∧ f ≫ k = g ≫ l := by
  obtain ⟨s, w, a, b, rfl, rfl⟩ := together p x y
  obtain ⟨t, z, j, rfl, hj⟩ := equalize p w (f ≫ a) (g ≫ b)
    ((pull p f a w).trans (h.trans (pull p g b w).symm))
  exact ⟨_, z, a ≫ j, b ≫ j, pull p a j z, pull p b j z,
    (Category.assoc _ _ _).symm.trans (hj.trans (Category.assoc _ _ _))⟩

private theorem point_injective {b c : B} (f : b ⟶ c) (hf : Epi f) :
    Function.Injective (p.map f.op) := by
  intro x y h
  obtain ⟨t, z, a, b, rfl, rfl, e⟩ := common p f f x y h
  rw [(cancel_epi f).mp e]

variable {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A)

private theorem covers_pair (hp : Local L p) (b : B) (a c : A.obj b) (h : IsCoprime a c) :
    Covers p (L.pair b a c) := by
  have ep : Epi (L.refine (b := b) (dvd_mul_right a c)) := by
    have : Epi (L.res b a ≫ L.refine (dvd_mul_right a c)) := by rw [L.fac]; exact L.epi _ _
    exact epi_of_epi (L.res b a) _
  refine ⟨?_, ?_, point_injective p _ (L.epi _ _), point_injective p _ (L.epi _ _),
    point_injective p _ ep⟩
  · intro z
    obtain ⟨r, hr⟩ := hp b z
    by_cases ha : a ∈ r.asIdeal
    · right
      apply hr c
      intro hc
      obtain ⟨x, y, e⟩ := h
      exact r.isPrime.one_notMem (e ▸ r.asIdeal.add_mem (r.asIdeal.mul_mem_left x ha)
        (r.asIdeal.mul_mem_left y hc))
    · exact Or.inl (hr a ha)
  · intro x y e
    obtain ⟨t, z, f, g, rfl, rfl, he⟩ := common p (L.res b a) (L.res b c) x y e
    have m : IsUnit (A.map (L.res b a ≫ f) (a * c)) := by
      rw [map_mul]
      apply IsUnit.mul
      · rw [A.map_comp]; exact (L.unit _ _).map (A.map f).hom
      · rw [he, A.map_comp]; exact (L.unit _ _).map (A.map g).hom
    obtain ⟨u, hu⟩ := L.factor _ _ m
    have := L.epi b a
    have := L.epi b c
    have ea : L.refine (b := b) (dvd_mul_right a c) ≫ u = f :=
      (cancel_epi (L.res b a)).mp (by rw [L.fac_assoc, hu])
    have ec : L.refine (b := b) (dvd_mul_left c a) ≫ u = g :=
      (cancel_epi (L.res b c)).mp (by rw [L.fac_assoc, hu, he])
    refine ⟨p.map u.op z, (pull p _ u z).symm.trans ?_, (pull p _ u z).symm.trans ?_⟩
    · exact congrArg (fun v => p.map (Quiver.Hom.op v) z) ea
    · exact congrArg (fun v => p.map (Quiver.Hom.op v) z) ec
end

section
open GrothendieckTopology.Point.ofIsCofiltered
variable {B : Type 1} [Category.{0} B] {A : B ⥤ CommRingCat.{0}} (L : PrincipalOpens A)

/-- Vanishing of a germ gives vanishing on a principal neighbourhood. -/
private theorem PrincipalOpens.zero_local {b : B} (q : PrimeSpectrum (A.obj b)) (F : B ⥤ ModOne)
    (x : F.obj b) (h : ∀ y, germ (L.point b q) F b y x = 0) :
    ∃ a : Neigh q, F.map (L.res b a.val) x = 0 := by
  let P := L.point b q
  have : IsCofiltered P.Elements := L.flat b q
  have : PreservesColimitsOfShape P.Elementsᵒᵖ (forget ModOne) :=
    have : FinallySmall.{1} P.Elementsᵒᵖ := finallySmall_of_essentiallySmall _
    have : PreservesColimitsOfShape (FinallySmall.FilteredFinalModel.{1} P.Elementsᵒᵖ) (forget ModOne) :=
      comp_preservesColimitsOfShape (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})
    Functor.Final.preservesColimitsOfShape_of_final
      (FinallySmall.fromFilteredFinalModel.{1} P.Elementsᵒᵖ) (forget ModOne)
  let a : Neigh q := ⟨1, q.isPrime.one_notMem⟩
  let N := L.neigh b q
  let y := fiberMk.{1} (p := N) (U := a) (L.res b a.val).op
  let j := op (P.elementsMk (op b) y)
  obtain ⟨k, f, hf⟩ := (IsColimit.eq_iff' (i := j) (colimit.isColimit (germs P ⋙ F)) x 0).mp
    ((h y).trans (map_zero (germ P F b y).hom).symm)
  let g : b ⟶ k.unop.obj.unop := f.unop.hom.unop
  have hg : F.map g x = 0 := hf.trans (map_zero (F.map g).hom)
  obtain ⟨c, v, hv⟩ := fiberMk_jointly_surjective.{1} (p := N) k.unop.val
  let i : c ⟶ a := homOfLE (one_dvd _)
  have he : fiberMk.{1} (p := N) (U := c) (v ≫ g.op) =
      fiberMk.{1} (p := N) (U := c) (N.map i ≫ (L.res b a.val).op) := by
    erw [fiberMk_map_comp.{1} N i, ← fiber_map_fiberMk.{1} N v, hv]
    exact f.unop.map_val
  obtain ⟨d, u, hu⟩ := exists_of_fiberMk_eq_fiberMk.{1} he
  have he' : g ≫ v.unop ≫ (N.map u).unop = L.res b d.val := by
    have e : g ≫ v.unop ≫ (N.map u).unop =
        (L.res b a.val ≫ (N.map i).unop) ≫ (N.map u).unop := by
      rw [← Category.assoc]
      exact congrArg Quiver.Hom.unop hu
    exact e.trans ((congrArg (· ≫ (N.map u).unop)
      (L.fac (b := b) (one_dvd c.val))).trans (L.fac (leOfHom u)))
  exact ⟨d, by erw [← he', F.map_comp g, ConcreteCategory.comp_apply, hg, map_zero]⟩

private def emptyRing (A : B ⥤ CommRingCat.{0}) (b : B) : Prop := Subsingleton (A.obj b)

/-- The elements on whose principal opens the section vanishes form the unit ideal. -/
private theorem PrincipalOpens.vanish (F : B ⥤ ModOne) (hf : Patches (emptyRing A) L.pairs F)
    (b : B) (x : F.obj b)
    (h : ∀ q : PrimeSpectrum (A.obj b), ∃ a : Neigh q, F.map (L.res b a.val) x = 0) :
    x = 0 := by
  let good (a : A.obj b) := ∀ (t : B) (g : b ⟶ t), IsUnit (A.map g a) → F.map g x = 0
  let I : Ideal (A.obj b) :=
    { carrier := {a | good a}
      zero_mem' := by
        intro t g e
        rw [map_zero, isUnit_zero_iff] at e
        exact hf.1 t (subsingleton_of_zero_eq_one e) _
      add_mem' := by
        intro a c ha hc t g e
        rw [map_add] at e
        have hcop : IsCoprime (A.map g a) (A.map g c) := by
          obtain ⟨u, hu⟩ := e
          exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu, u.inv_mul]⟩
        apply (hf.2 _ ⟨t, _, _, hcop, rfl⟩).sep
        · exact (ConcreteCategory.congr_hom (F.map_comp g (L.res t (A.map g a))) x).symm.trans
            (ha _ _ (by rw [A.map_comp]; exact L.unit _ _))
        · exact (ConcreteCategory.congr_hom (F.map_comp g (L.res t (A.map g c))) x).symm.trans
            (hc _ _ (by rw [A.map_comp]; exact L.unit _ _))
      smul_mem' := by
        intro c a ha t g e
        rw [smul_eq_mul, map_mul] at e
        exact ha t g (IsUnit.mul_iff.mp e).2 }
  have ht : I = ⊤ := by
    by_contra hi
    obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I hi
    let q : PrimeSpectrum (A.obj b) := ⟨m, hm.isPrime⟩
    obtain ⟨a, ha⟩ := h q
    apply a.ok
    apply him
    intro t g e
    obtain ⟨j, rfl⟩ := L.factor g a.val e
    rw [F.map_comp, ConcreteCategory.comp_apply, ha, map_zero]
  have hone : (1 : A.obj b) ∈ I := ht ▸ Submodule.mem_top
  have hx := hone b (𝟙 _) (by rw [map_one]; exact isUnit_one)
  rw [F.map_id] at hx
  exact hx

/-- The Mayer–Vietoris sequence for two coprime localizations supplies the
initial patching condition on the structure modules. -/
private theorem ringPatches (F : B ⥤ ModOne)
    (e : ∀ b, F.obj b ≃+ A.obj b)
    (he : ∀ {b c : B} (f : b ⟶ c) x, e c (F.map f x) = A.map f (e b x)) :
    Patches (emptyRing A) L.pairs F := by
  refine ⟨fun b h x => (e b).injective (h.elim _ _), ?_⟩
  rintro _ ⟨b, a, c, h, rfl⟩
  let := (A.map (L.res b a)).hom.toAlgebra
  let := (A.map (L.res b c)).hom.toAlgebra
  let := (A.map (L.res b (a*c))).hom.toAlgebra
  have := L.away b a
  have := L.away b c
  have := L.away b (a*c)
  let f := L.refine (dvd_mul_right a c)
  let g := L.refine (dvd_mul_left c a)
  have hf (x : A.obj b) : (A.map f).hom (A.map (L.res b a) x) = A.map (L.res b (a*c)) x :=
    ConcreteCategory.congr_hom ((A.map_comp _ _).symm.trans (congrArg A.map (L.fac _))) x
  have hg (x : A.obj b) : (A.map g).hom (A.map (L.res b c) x) = A.map (L.res b (a*c)) x :=
    ConcreteCategory.congr_hom ((A.map_comp _ _).symm.trans (congrArg A.map (L.fac _))) x
  constructor
  · intro z hx hy
    apply (e b).injective
    apply IsLocalization.Away.mayerVietoris_injective h
      (Bu := A.obj (L.obj b a)) (Bv := A.obj (L.obj b c))
    dsimp only [PrincipalOpens.pair] at hx hy
    exact Prod.ext ((he _ _).symm.trans (by dsimp only; erw [hx, map_zero, map_zero, map_zero]))
      ((he _ _).symm.trans (by dsimp only; erw [hy, map_zero, map_zero, map_zero]))
  · intro x y hxy
    have hh : (A.map f).hom (e _ x) - (A.map g).hom (e _ y) = 0 :=
      sub_eq_zero.mpr ((he f x).symm.trans ((congrArg (e _) hxy).trans (he g y)))
    obtain ⟨z, hz⟩ := (IsLocalization.Away.mayerVietoris_exact h hf hg (e _ x, e _ y)).mp hh
    refine ⟨(e b).symm z, (e _).injective ?_, (e _).injective ?_⟩
    · erw [he, AddEquiv.apply_symm_apply]
      exact congrArg Prod.fst hz
    · erw [he, AddEquiv.apply_symm_apply]
      exact congrArg Prod.snd hz
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.Away.mayerVietoris_surjective h hf hg (e _ z)
    refine ⟨(e _).symm x, (e _).symm y, (e _).injective ?_⟩
    erw [map_sub, he, he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact hxy

private theorem resolve (F : B ⥤ ModOne)
    (e : ∀ b, F.obj b ≃+ A.obj b)
    (he : ∀ {b c : B} (f : b ⟶ c) x, e c (F.map f x) = A.map f (e b x)) :
    ∃ I : InjectiveResolution F, ∀ n, Patches (emptyRing A) L.pairs (I.cocomplex.X n) := by
  let P (k : Σ b, PrimeSpectrum (A.obj b)) := L.point k.1 k.2
  have hp (k) : IsCofiltered (P k).Elements := L.flat _ _
  have hl (k) : Local L (P k) := L.localPoint _ _
  have hu (b : B) (h : emptyRing A b) (k) : IsEmpty ((P k).obj (op b)) := by
    constructor
    intro x
    obtain ⟨q, _⟩ := hl k b x
    exact q.isPrime.one_notMem ((h.elim (0 : A.obj b) 1) ▸ q.asIdeal.zero_mem)
  have hd (d : Square B) (h : L.pairs d) (k) : Covers (P k) d := by
    obtain ⟨b, a, c, hc, rfl⟩ := h
    exact covers_pair _ _ (hl k) b a c hc

  exact patchResolution P _ _ hp hu hd
    (fun G hG b x h => L.vanish G hG b x (fun q => L.zero_local q G x (h ⟨b, q⟩)))
    F (ringPatches L F e he)

end

namespace SeparatedResolution
open AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

open scoped Pointwise
local notation "Zpd" => Crystalline.botDPRing ℤ

section
private theorem botCompatible {A B : DividedPowerRing.{0}} (f : A →+* B) (h : A.ideal = ⊥) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by rw [h, Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold Crystalline.DividedPowerRing.IsCompatible
  generalize hx : B.ideal + A.ideal.map f = I at he ⊢
  clear hx
  subst I
  exact ⟨B.dividedPowers, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm)
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim),
    (DividedPowers.DPMorphism.id B.dividedPowers).isDPMorphism⟩

end

section
private def zalg {R S : Type} [CommRing R] [CommRing S] [Algebra Zpd R] [Algebra Zpd S]
    (f : R →+* S) : R →ₐ[Zpd] S where
  __ := f
  commutes' n := by
    have hh : f.comp (algebraMap Zpd R) = algebraMap Zpd S :=
      @Subsingleton.elim (ℤ →+* S) _ _ _
    exact RingHom.congr_fun hh n

/-- Localize the ambient ring at `b` and the closed ring at its augmentation.
The localized divided powers retain the same filtration bound. -/
private def loc (T : Thickening) (b : T.D.B) : Thickening := by
  let B := T.D.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := T.D.augmentation
  let aL : L →ₐ[Zpd] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine ⟨CommRingCat.of (Localization.Away (a b)), {
    B := .of L _ δ
    alg := inferInstanceAs (Algebra Zpd (Localization.Away b))
    compatible := botCompatible _ rfl
    augmentation := @zalg L _ _ _ (inferInstanceAs (Algebra Zpd (Localization.Away b)))
      (integralCrisBase (CommRingCat.of (Localization.Away (a b)))).alg aL.toRingHom
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }⟩
  · have hh : Function.Surjective aL := IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b T.D.surjective
    exact hh
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) T.D.ker_eq)
  · obtain ⟨m, n, hb⟩ := T.D.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def locMap (T : Thickening) (b : T.D.B) : Thickening.Hom T (loc T b) where
  base := CommRingCat.ofHom (algebraMap (integralCrisBase T.R).R (Localization.Away (T.D.augmentation b)))
  ring := zalg (algebraMap T.D.B (Localization.Away b))
  pd := T.D.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  aug x := by
    let a := T.D.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x

private theorem thickExt {T U : Thickening} {f g : Thickening.Hom T U}
    (e : ∀ x, f.ring x = g.ring x) : f = g := by
  refine Thickening.Hom.ext ?_ (AlgHom.ext e)
  ext y
  obtain ⟨x, rfl⟩ := T.D.surjective y
  exact (f.aug x).symm.trans ((congrArg U.D.augmentation (e x)).trans (g.aug x))

private theorem locEpi (T : Thickening) (b : T.D.B) : Epi (show T ⟶ loc T b from locMap T b) where
  left_cancellation {U} f g h := by
    apply thickExt
    have he : (Thickening.Hom.ring f).toRingHom = (Thickening.Hom.ring g).toRingHom := by
      apply IsLocalization.ringHom_ext (.powers b) (S := Localization.Away b)
      exact congrArg (fun k : Thickening.Hom T U => k.ring.toRingHom) h
    exact RingHom.congr_fun he

private theorem locFactor {T U : Thickening} (f : Thickening.Hom T U)
    (b : T.D.B) (h : IsUnit (f.ring b)) : ∃ g : loc T b ⟶ U, (show T ⟶ _ from locMap T b) ≫ g = f := by
  let a := T.D.augmentation
  let l := algebraMap T.D.B (Localization.Away b)
  let r : Localization.Away b →+* U.D.B :=
    IsLocalization.Away.lift b (g := f.ring.toRingHom) h
  have hr : r.comp l = f.ring.toRingHom :=
    RingHom.ext (IsLocalization.Away.lift_eq b (g := f.ring.toRingHom) h)
  have hu : IsUnit (f.base.hom (a b)) := f.aug b ▸ h.map U.D.augmentation
  let v : Localization.Away (a b) →+* U.R :=
    IsLocalization.Away.lift (a b) (g := f.base.hom) hu
  have hd : (loc T b).D.B.dividedPowers.IsDPMorphism U.D.B.dividedPowers r := by
    apply (DividedPowers.isDPMorphism_mapOfIsLocalization_iff T.D.B.dividedPowers
      (.powers b) (Localization.Away b) _ r).mpr
    exact hr.symm ▸ f.pd
  have hc : U.D.augmentation.toRingHom.comp r =
      v.comp (loc T b).D.augmentation.toRingHom := by
    apply IsLocalization.ringHom_ext (.powers b)
    ext x
    exact (congrArg U.D.augmentation (RingHom.congr_fun hr x)).trans ((f.aug x).trans
      ((IsLocalization.Away.lift_eq (S := Localization.Away (a b)) (g := f.base.hom)
        (a b) hu (a x)).symm.trans (congrArg v ((locMap T b).aug x).symm)))
  exact ⟨(show Thickening.Hom (loc T b) U from ⟨CommRingCat.ofHom v, zalg r, hd,
    RingHom.congr_fun hc⟩), thickExt (RingHom.congr_fun hr)⟩

private theorem closedSurjective (T : Thickening) :
    Function.Surjective (PrimeSpectrum.comap T.D.augmentation.toRingHom) := by
  intro q
  change q ∈ Set.range _
  rw [range_comap_of_surjective _ _ T.D.surjective]
  intro x hx
  have hx' : x ∈ T.D.B.ideal := T.D.ker_eq ▸ hx
  obtain ⟨m, n, h⟩ := T.D.bounded
  let r := max (m : ℕ) (n : ℕ)
  have hd : T.D.B.dividedPowers.dpow r x ∈ T.D.B.dividedPowers.pdFiltration n :=
    T.D.B.dividedPowers.pdFiltration_antitone (show n.val ≤ r from le_max_right _ _)
      (T.D.B.dividedPowers.dpow_mem_pdFiltration hx')
  obtain ⟨d, he⟩ := Nat.dvd_factorial m.pos (show (m : ℕ) ≤ r from le_max_left _ _)
  have hz : ((m : ℕ) : T.D.B) * T.D.B.dividedPowers.dpow r x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← h]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hd, rfl⟩
  apply q.isPrime.mem_of_pow_mem r
  rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx', he, Nat.cast_mul,
    mul_comm _ (d : T.D.B), mul_assoc, hz, mul_zero]
  exact q.asIdeal.zero_mem

private def rings : Thickening ⥤ CommRingCat.{0} where
  obj t := CommRingCat.of t.D.B
  map f := CommRingCat.ofHom f.ring.toRingHom

private def principal : PrincipalOpens rings where
  obj := loc
  res := locMap
  away t a := by
    let b : t.D.B := a
    change @IsLocalization.Away t.D.B _ b (Localization.Away b) _
      (algebraMap t.D.B (Localization.Away b)).toAlgebra
    rw [toAlgebra_algebraMap]
    infer_instance
  epi := locEpi
  factor := fun f a h => locFactor f a h

/-- Detection on test thickenings whose closed point map lifts into an open cover. -/
@[expose] public def Detects (I : Thickening ⥤ ModOne) : Prop :=
  ∀ (T : Thickening) (X : SmSch) (g : Spec T.R ⟶ X.obj) (x : I.obj T),
    (∀ p : X.obj, ∃ (Y : SmSch) (u : Y ⟶ X), IsOpenImmersion u.hom ∧ p ∈ Set.range u.hom ∧
      ∀ (U : Thickening) (f : T ⟶ U) (r : Spec U.R ⟶ Y.obj),
        r ≫ u.hom = Spec.map f.base ≫ g → I.map f x = 0) → x = 0

private theorem detects {I : Thickening ⥤ ModOne}
    (hi : Patches (emptyRing rings) principal.pairs I) : Detects I := by
  intro T X g x h
  apply principal.vanish _ hi T x
  intro q
  obtain ⟨p,rfl⟩ := closedSurjective T q
  obtain ⟨Y,u,hu,hp,hz⟩ := h (g p)
  let W := g ⁻¹ᵁ u.hom.opensRange
  have hv : p ∈ (W : Set (Spec T.R)) := hp
  obtain ⟨_, ⟨_, ⟨r,rfl⟩,rfl⟩,hr,hrW⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := T.R)).exists_subset_of_mem_open hv W.isOpen
  obtain ⟨a,rfl⟩ := T.D.surjective r
  let f : T ⟶ loc T a := locMap T a
  have hh : Set.range (Spec.map f.base ≫ g) ⊆ Set.range u.hom := by
    rintro _ ⟨y,rfl⟩
    apply hrW
    let w := T.D.augmentation a
    change PrimeSpectrum.comap (algebraMap _ (Localization.Away w)) y ∈
      (PrimeSpectrum.basicOpen w : Set (PrimeSpectrum (integralCrisBase T.R).R))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away w) w]
    exact Set.mem_range_self _
  exact ⟨⟨a,hr⟩,hz _ f (IsOpenImmersion.lift u.hom _ hh) (IsOpenImmersion.lift_fac _ _ _)⟩

/-- The structure modules admit a single injective resolution on all thickenings
whose terms detect sections on arbitrary Zariski covers of the target scheme. -/
public theorem exists_resolution :
    ∃ I : InjectiveResolution (Thickening.structureModules ⋙ liftModules),
      ∀ n, Detects (I.cocomplex.X n) := by
  obtain ⟨I,hI⟩ := resolve principal (Thickening.structureModules ⋙ liftModules)
    (fun _ => AddEquiv.ulift) (fun _ _ => rfl)
  exact ⟨I,fun n => detects (hI n)⟩

end
end Masullo.Complete.UncompletedCrystalline.SeparatedResolution
