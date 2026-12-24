module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiSite
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointwiseKan
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Flabby_Imports

/-! # Affine descent for complexes of flabby sheaves

We work with the large module universe needed for crystalline cochains.
For each degree we require extension of compatible sections from arbitrary
families of open immersions and separation for open covers.

For a locally acyclic bounded below complex, patching lifts by Zorn's lemma
gives exactness on sections and extension of cycles, inductively in the
degree. Apply this to the cone of a sheafified injective replacement. The
replacement restricts to an injective diagram on smooth affines by density.
Over each scheme its cone of restrictions is limiting degree by degree.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.Flabby

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "M" => (ModuleCat ℤ : Type 2)
local notation "PSh" => (SmSchᵒᵖ ⥤ M)
local notation "upZ" => ComplexShape.up ℤ
local notation "ι" => Descent.smoothSchemes.ι
local notation "Zar" => (Functor.restrictedTopology ι Scheme.zariskiTopology)
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- An open immersion between smooth schemes, with fixed target. -/
public structure OpenMap (X : SmSch) where
  src : SmSch
  map : src ⟶ X
  isOpen : IsOpenImmersion map.hom

variable {X : SmSch}

/-- Restriction along an open immersion. -/
@[expose] public def restrict (F : PSh) (u : OpenMap X) :
    F.obj (op X) ⟶ F.obj (op u.src) := F.map u.map.op

private theorem res_nat {F G : PSh} (f : F ⟶ G) (u : OpenMap X) (x : F.obj (op X)) :
    f.app (op u.src) (restrict F u x) = restrict G u (f.app (op X) x) :=
  ConcreteCategory.congr_hom (f.naturality u.map.op) x

private theorem res_restrict (F : PSh) {V : SmSch} (u : OpenMap X) (a : V ⟶ u.src)
    (x : F.obj (op X)) :
    F.map a.op (restrict F u x) = F.map (a ≫ u.map).op x :=
  ConcreteCategory.congr_hom (F.map_comp u.map.op a.op).symm x

/-- Agreement upon further open restriction. -/
@[expose] public def Match (F : PSh) {J : Type 1} (u : J → OpenMap X)
    (x : ∀ j, F.obj (op (u j).src)) : Prop :=
  ∀ i j (V : SmSch) (a : V ⟶ (u i).src) (b : V ⟶ (u j).src),
    IsOpenImmersion a.hom → IsOpenImmersion b.hom → a ≫ (u i).map = b ≫ (u j).map →
    F.map a.op (x i) = F.map b.op (x j)

/-- Extension of sections from arbitrary open families and detection by open covers. -/
public structure Good (F : PSh) : Prop where
  extend {X : SmSch} {J : Type 1} (u : J → OpenMap X) (x : ∀ j, F.obj (op (u j).src)) :
    Match F u x → ∃ z : F.obj (op X), ∀ j, restrict F (u j) z = x j
  sep {X : SmSch} (x y : F.obj (op X)) :
    (∀ p : X.obj, ∃ u : OpenMap X, p ∈ Set.range u.map.hom ∧ restrict F u x = restrict F u y) → x = y

private def Cycles {A B : PSh} (f : A ⟶ B) : Prop :=
  ∀ {X : SmSch} {J : Type 1} (u : J → OpenMap X) (x : ∀ j, A.obj (op (u j).src)),
    Match A u x → (∀ j, f.app _ (x j) = 0) →
    ∃ z : A.obj (op X), f.app _ z = 0 ∧ ∀ j, restrict A (u j) z = x j

section Patching
variable {A B : PSh} (f : A ⟶ B) {J : Type 1}
    (u : J → OpenMap X) (x : ∀ j, B.obj (op (u j).src))

private def Agrees (s : Set J) (z : A.obj (op X)) : Prop :=
  ∀ i ∈ s, f.app _ (restrict A (u i) z) = x i

private def Extends (v w : {p : Set J × A.obj (op X) // Agrees f u x p.1 p.2}) : Prop :=
  v.val.1 ⊆ w.val.1 ∧ ∀ i ∈ v.val.1, restrict A (u i) w.val.2 = restrict A (u i) v.val.2

private theorem maximal (ha : Good A) :
    ∃ v, ∀ w, Extends f u x v w → Extends f u x w v := by
  apply exists_maximal_of_chains_bounded
  · intro c hc
    let K := Σ v : c, v.val.val.1
    let g (k : K) := u k.2.val
    let y (k : K) := restrict A (g k) k.1.val.val.2
    have comp (i j : K) : restrict A (g i) j.1.val.val.2 = y i ∨
        restrict A (g j) i.1.val.val.2 = y j := by
      by_cases h : i.1.val = j.1.val
      · left
        dsimp only [y]
        rw [h]
      exact (hc i.1.property j.1.property h).imp (fun e => e.2 _ i.2.property)
        (fun e => e.2 _ j.2.property)
    have hm : Match A g y := by
      intro i j V a b _ _ e
      rcases comp i j with h|h
      · rw [← h, res_restrict, e, ← res_restrict]
      · rw [← h, res_restrict, e, ← res_restrict]
    obtain ⟨z, hz⟩ := ha.extend g y hm
    refine ⟨⟨(Set.range (fun k : K => k.2.val), z), ?_⟩, ?_⟩
    · rintro _ ⟨k,rfl⟩
      exact (congrArg (f.app _) (hz k)).trans (k.1.val.property _ k.2.property)
    · intro v hv
      exact ⟨fun i hi => ⟨⟨⟨v,hv⟩,i,hi⟩, rfl⟩, fun i hi => hz ⟨⟨v,hv⟩,i,hi⟩⟩
  · intro v w t h k
    exact ⟨h.1.trans k.1, fun i hi => (k.2 i (h.1 hi)).trans (h.2 i hi)⟩

private theorem adjust (h : Cycles f) (hm : Match B u x)
    (s : Set J) (z : A.obj (op X)) (hz : Agrees f u x s z)
    (j : J) (y : A.obj (op (u j).src)) (hy : f.app _ y = x j) :
    ∃ t : A.obj (op (u j).src), f.app _ t = x j ∧
      ∀ i ∈ s, ∀ (V : SmSch) (a : V ⟶ (u j).src) (b : V ⟶ (u i).src),
        IsOpenImmersion a.hom → IsOpenImmersion b.hom → a ≫ (u j).map = b ≫ (u i).map →
        A.map a.op t = A.map b.op (restrict A (u i) z) := by
  let K := {a : OpenMap (u j).src // ∃ i ∈ s, ∃ b : a.src ⟶ (u i).src,
    IsOpenImmersion b.hom ∧ a.map ≫ (u j).map = b ≫ (u i).map}
  let p (k : K) := k.val
  let r := y - restrict A (u j) z
  have hm' : Match A p (fun k => restrict A (p k) r) := by
    intro k l V a b _ _ e
    rw [res_restrict, res_restrict, e]
  have he (k : K) : f.app _ (restrict A (p k) r) = 0 := by
    obtain ⟨i, hi, b, hb, e⟩ := k.property
    dsimp only [r]
    rw [res_nat, map_sub, hy, res_nat, map_sub, sub_eq_zero]
    change B.map k.val.map.op (x j) = _
    rw [hm j i _ _ b k.val.isOpen hb e, ← hz i hi, res_nat, res_restrict,
      ← e, ← res_restrict]
    rfl
  obtain ⟨w,hw,hw'⟩ := h p _ hm' he
  refine ⟨y - w, by rw [map_sub, hw, sub_zero, hy], ?_⟩
  intro i hi V a b ha hb e
  let k : K := ⟨⟨V,a,ha⟩,i,hi,b,hb,e⟩
  have eq : A.map a.op w = A.map a.op (y - restrict A (u j) z) := hw' k
  rw [map_sub, eq, map_sub, sub_sub_cancel, res_restrict, res_restrict, e]

/-- Extend local lifts over the whole family. The correction on each new open
is a cycle extending the differences with the lifts already chosen. -/
private theorem patch (ha : Good A) (h : Cycles f) (hm : Match B u x)
    (hl : ∀ j, ∃ y, f.app _ y = x j) :
    ∃ z : A.obj (op X), ∀ j, f.app _ (restrict A (u j) z) = x j := by
  obtain ⟨⟨⟨s,z⟩,hz⟩, hmax⟩ := maximal f u x ha
  change Agrees f u x s z at hz
  refine ⟨z, fun j => hz j ?_⟩
  obtain ⟨y,hy⟩ := hl j
  obtain ⟨t,ht,ht'⟩ := adjust f u x h hm s z hz j y hy
  let g : Option s → OpenMap X := fun o => Option.casesOn o (u j) (fun i => u i)
  let w : ∀ k, A.obj (op (g k).src) := fun o => Option.casesOn o t
    (fun i => restrict A (u i) z)
  have hw : Match A g w := by
    rintro (_|i) (_|k) V a b ha hb e
    · have : Mono (u j).map.hom := by have := (u j).isOpen; infer_instance
      have he : a = b := ObjectProperty.hom_ext _ ((cancel_mono (u j).map.hom).mp
        (congrArg (fun m : V ⟶ X => m.hom) e))
      rw [he]
    · exact ht' _ k.property V a b ha hb e
    · exact (ht' _ i.property V b a hb ha e.symm).symm
    · dsimp only [w, g]
      rw [res_restrict, res_restrict, e]
  obtain ⟨r,hr⟩ := ha.extend g w hw
  have he : ∀ i ∈ s, restrict A (u i) r = restrict A (u i) z :=
    fun i hi => hr (some ⟨i,hi⟩)
  have hc : Agrees f u x (insert j s) r := by
    rintro i (rfl|hi)
    · exact (congrArg (f.app _) (hr none)).trans ht
    · rw [he i hi, hz i hi]
  exact (hmax ⟨(insert j s, r), hc⟩ ⟨Set.subset_insert _ _, he⟩).1 (Set.mem_insert _ _)

end Patching
private theorem locallyDense : (ι).LocallyCoverDense Scheme.zariskiTopology := by
  constructor
  intro Z T
  obtain ⟨U, hU⟩ := (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mp T.property
  refine (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mpr ⟨U, ?_⟩
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (U.f j) := U.map_prop j
  let g : (⟨U.X j, SmoothSite.smooth_source Z (U.f j) inferInstance⟩ : SmSch) ⟶ Z :=
    ObjectProperty.homMk (U.f j)
  exact Sieve.image_mem_functorPushforward ι _ (f := g) (hU _ _ ⟨j⟩)

attribute [local instance] locallyDense

section Local
attribute [local instance] ModuleCat.hasLimitsOfShape

private theorem forget_colim {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (U : C) :
    PreservesColimitsOfShape (J.Cover U)ᵒᵖ (forget M) :=
  comp_preservesColimitsOfShape (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
    (forget AddCommGrpCat.{1})

attribute [local instance] forget_colim

private theorem sheafify : HasSheafify Zar M := HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
private theorem small_sheafify {C : Type 1} [Category.{1} C] (J : GrothendieckTopology C) :
    HasSheafify J M := by
  have : ∀ U, PreservesColimitsOfShape (J.Cover U)ᵒᵖ (forget M) := fun _ =>
    comp_preservesColimitsOfShape (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
attribute [local instance] sheafify
private theorem groth : IsGrothendieckAbelian.{1} (Sheaf Zar M) := by
  have : AB5 (ModuleCat.{1} ℤ) := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})⟩
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) := {}
  have : HasSheafify ((equivSmallModel.{1} SmSch).inverse.inducedTopology Zar) M := small_sheafify _
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} _ _

local notation "L" => presheafToSheaf Zar M

private theorem epi_lifts {A B : PSh} (f : A ⟶ B) (h : Epi ((L).map f))
    (x : B.obj (op X)) (p : X.obj) :
    ∃ u : OpenMap X, p ∈ Set.range u.map.hom ∧ ∃ y, f.app _ y = restrict B u x := by
  have : Presheaf.IsLocallySurjective Zar f :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff Zar f).mp
      ((Sheaf.isLocallySurjective_iff_epi' M _).mpr h)
  have hs := Presheaf.imageSieve_mem Zar f x
  rw [Functor.mem_restrictedTopology_iff] at hs
  obtain ⟨C,hC⟩ := (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mp hs
  obtain ⟨j, y, hy⟩ := C.exists_eq p
  have : IsOpenImmersion (C.f j) := C.map_prop j
  let U : SmSch := ⟨C.X j, SmoothSite.smooth_source X (C.f j) inferInstance⟩
  let g : U ⟶ X := ObjectProperty.homMk (C.f j)
  refine ⟨⟨U,g,this⟩,⟨y,hy⟩,?_⟩
  exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful ι
    (Presheaf.imageSieve f x) g).mp (hC _ _ ⟨j⟩)

private theorem epi_of_local_lifts {A B : PSh} (f : A ⟶ B) (h : Epi ((L).map f))
    (ha : Good A) (hc : Cycles f) {D : PSh} (i : B ⟶ D) [Mono i] (hb : Good D) : Epi f := by
  apply (NatTrans.epi_iff_epi_app f).mpr
  intro Z
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let Y := Z.unop
  choose g hg hl using epi_lifts f h x
  let u (j : ULift.{1} Y.obj) := g j.down
  have hm : Match _ u (fun j => restrict B (u j) x) := by
    intro j k V a b _ _ e
    rw [res_restrict, res_restrict, e]
  obtain ⟨z,hz⟩ := patch f u _ ha hc hm (fun j => hl j.down)
  refine ⟨z, ?_⟩
  apply (ModuleCat.mono_iff_injective (i.app Z)).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance Z)
  apply hb.sep
  intro p
  refine ⟨g p, hg p, ?_⟩
  erw [← res_nat i, ← res_nat i, ← res_nat f, hz ⟨p⟩]

private theorem mono_inj {A B : PSh} (i : A ⟶ B) [Mono i] (X : SmSchᵒᵖ) :
    Function.Injective (i.app X) :=
  (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp inferInstance X)

/-- Local exactness gives exactness on sections once the preceding cycles
admit extension. This also proves extension for the next cycles. -/
private theorem step (S : ShortComplex PSh)
    (ha : Good S.X₁) (hb : Good S.X₂) (hc : Cycles S.f)
    (hs : (S.map L).Exact) : S.Exact ∧ Cycles S.g := by
  have he : Epi ((L).map S.toCycles) := by
    have hm : (S.map L).toCycles ≫ (S.mapCyclesIso L).hom = (L).map S.toCycles := by
      rw [← cancel_mono ((L).map S.iCycles), Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles,
        ShortComplex.toCycles_i, ← Functor.map_comp, ShortComplex.toCycles_i]
      rfl
    have := hs.epi_toCycles
    rw [← hm]
    infer_instance
  have hf (X : SmSchᵒᵖ) (x : S.X₁.obj X) :
      S.iCycles.app X (S.toCycles.app X x) = S.f.app X x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app S.toCycles_i X) x
  have hc' : Cycles S.toCycles := by
    intro X J u x hm hx
    obtain ⟨z,hz,h⟩ := hc u x hm (fun j => by rw [← hf, hx, map_zero])
    exact ⟨z, mono_inj S.iCycles _ (by rw [hf, hz, map_zero]), h⟩
  have ex := S.exact_iff_epi_toCycles.mpr (epi_of_local_lifts S.toCycles he ha hc' S.iCycles hb)
  refine ⟨ex, ?_⟩
  intro X J u x hm hx
  have hl (j : J) : ∃ y, S.f.app _ y = x j := by
    let E := (evaluation _ M).obj (op (u j).src)
    exact (ShortComplex.moduleCat_exact_iff_ker_sub_range (S.map E)).mp (ex.map E) (hx j)
  obtain ⟨z,hz⟩ := patch S.f u _ ha hc hm hl
  refine ⟨S.f.app _ z, ConcreteCategory.congr_hom (NatTrans.congr_app S.zero _) z, fun j => ?_⟩
  exact (res_nat S.f _ z).symm.trans (hz j)

private theorem cycles_zero {A B : PSh} (f : A ⟶ B) (hz : IsZero A) : Cycles f := by
  intro X J u x _ _
  refine ⟨0, map_zero _, fun j => ?_⟩
  have := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp hz (op (u j).src))
  exact Subsingleton.elim _ _

open CochainComplex

private theorem acyclic (K : CochainComplex PSh ℤ) (n : ℤ) (hn : K.IsStrictlyGE n)
    (hg : ∀ i, Good (K.X i))
    (hl : (((L).mapHomologicalComplex upZ).obj K).Acyclic) : K.Acyclic := by
  have h (j : ℤ) (hc : Cycles (K.d (j-1) j)) :
      K.ExactAt j ∧ Cycles (K.d j (j+1)) := by
    rw [HomologicalComplex.exactAt_iff' _ (j-1) j (j+1) (by simp) (by simp)]
    exact step _ (hg _) (hg _) hc
      ((HomologicalComplex.exactAt_iff' _ (j-1) j (j+1) (by simp) (by simp)).mp (hl j))
  have g (r : ℕ) : Cycles (K.d (n+r-1) (n+r)) := by
    induction r with
    | zero => exact cycles_zero _ (K.isZero_of_isStrictlyGE n _ (by lia))
    | succ r ih =>
      rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
      exact (h _ ih).2
  intro j
  by_cases hj : j < n
  · exact (K.sc j).exact_of_isZero_X₂ (K.isZero_of_isStrictlyGE n j hj)
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, j = n + r := ⟨(j-n).toNat, by lia⟩
  exact (h _ (g r)).1

private theorem match_map {F G : PSh} (f : F ⟶ G) {J : Type 1} (u : J → OpenMap X)
    (x : ∀ j, F.obj (op (u j).src)) (hm : Match F u x) :
    Match G u (fun j => f.app _ (x j)) := by
  intro i j V a b ha hb e
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← f.naturality,
    ← f.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm i j V a b ha hb e]

private theorem decomp {F G H : PSh} (a : F ⟶ G) (b : G ⟶ F) (c : F ⟶ H) (d : H ⟶ F)
    (h : a ≫ b + c ≫ d = 𝟙 F) (hg : Good G) (hh : Good H) : Good F := by
  have hd (Y : SmSchᵒᵖ) (z : F.obj Y) :
      b.app Y (a.app Y z) + d.app Y (c.app Y z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h Y) z
  constructor
  · intro Y J u x hm
    obtain ⟨y,hy⟩ := hg.extend _ _ (match_map a u x hm)
    obtain ⟨z,hz⟩ := hh.extend _ _ (match_map c u x hm)
    refine ⟨b.app _ y + d.app _ z, fun j => ?_⟩
    rw [map_add, ← res_nat, ← res_nat, hy, hz, hd]
  · intro Y x y he
    have aux {A : PSh} (f : F ⟶ A) (ha : Good A) : f.app _ x = f.app _ y := by
      apply ha.sep
      intro p
      obtain ⟨u,hu,e⟩ := he p
      exact ⟨u, hu, by rw [← res_nat, ← res_nat, e]⟩
    exact (hd _ x).symm.trans (by rw [aux a hg, aux c hh, hd])

/-- Extension and separation are invariant under isomorphism of presheaves. -/
public theorem Good.of_iso {F G : PSh} (e : F ≅ G) (h : Good G) : Good F :=
  decomp e.hom e.inv (0 : F ⟶ G) 0 (by rw [e.hom_inv_id, zero_comp, add_zero]) h h

/-- The zero presheaf has unique sections over all opens. -/
public theorem Good.zero (F : PSh) (h : ∀ X, IsZero (F.obj X)) : Good F where
  extend _ _ _ := ⟨0, fun _ => (ModuleCat.isZero_iff_subsingleton.mp (h _)).elim _ _⟩
  sep _ _ _ := (ModuleCat.isZero_iff_subsingleton.mp (h _)).elim _ _

private theorem detect {F G : CochainComplex PSh ℤ} [F.IsStrictlyGE 0] [G.IsStrictlyGE 0]
    (f : F ⟶ G) (hf : ∀ n, Good (F.X n)) (hg : ∀ n, Good (G.X n))
    (h : QuasiIso (((L).mapHomologicalComplex upZ).map f)) : QuasiIso f := by
  rw [Masullo.Roos.quasiIso_iff_acyclic_mappingCone] at h ⊢
  apply acyclic _ (-1) (isStrictlyGE_mappingCone f 0 0 _)
  · intro p
    exact decomp ((mappingCone.fst f).1.v p (p+1) rfl)
      ((mappingCone.inl f).v (p+1) p (by lia)) ((mappingCone.snd f).v p p (add_zero p))
      ((mappingCone.inr f).f p) (mappingCone.id_X f p (p+1) rfl) (hf _) (hg _)
  · exact fun n => (h n).of_iso (mappingCone.mapHomologicalComplexIso f L).symm
end Local

section Extension
variable {T : Type 1} [Category.{0} T]

private def free (K : T ⥤ Type) : T ⥤ M where
  obj t := ModuleCat.of ℤ (ULift.{1} (K.obj t) →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (ULift.map (K.map f)))
  map_id t := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a b
    change Finsupp.mapDomain (ULift.map (K.map _)) (Finsupp.single a b) = Finsupp.single a b
    rw [Finsupp.mapDomain_single, K.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a b
    change Finsupp.mapDomain (ULift.map (K.map _)) (Finsupp.single a b) =
      Finsupp.mapDomain (ULift.map (K.map g))
        (Finsupp.mapDomain (ULift.map (K.map f)) (Finsupp.single a b))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single, K.map_comp]
    rfl

private def gen {K : T ⥤ Type} {t : T} (p : K.obj t) : (free K).obj t :=
  Finsupp.single (ULift.up p) 1

private theorem free_ext {D : Type} {N : M}
    (f g : ModuleCat.of ℤ (ULift.{1} D →₀ ℤ) ⟶ N)
    (h : ∀ p : D, f (Finsupp.single (ULift.up p) 1) = g (Finsupp.single (ULift.up p) 1)) :
    f = g := by
  apply ModuleCat.hom_ext
  apply (Finsupp.lift _ ℤ _).symm.injective
  exact funext fun p => h p.down

private theorem map_gen (K : T ⥤ Type) {t s : T} (f : t ⟶ s) (p : K.obj t) :
    (free K).map f (gen p) = gen (K.map f p) :=
  Finsupp.mapDomain_single (f := ULift.map (K.map f))

private theorem extend_aux {D K : T ⥤ Type} (v : D ⟶ K)
    (hv : ∀ t, Function.Injective (v.app t))
    (I : T ⥤ M) (hi : Injective I)
    (x : ∀ t, D.obj t → I.obj t)
    (hx : ∀ {t s : T} (f : t ⟶ s) p, I.map f (x t p) = x s (D.map f p)) :
    ∃ z : ∀ t, K.obj t → I.obj t,
      (∀ {t s : T} (f : t ⟶ s) p, I.map f (z t p) = z s (K.map f p)) ∧
      ∀ t p, z t (v.app t p) = x t p := by
  let u : free D ⟶ free K := {
    app t := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (ULift.map (v.app t)))
    naturality t s f := by
      apply free_ext
      intro p
      symm
      change Finsupp.mapDomain (ULift.map (K.map f)) (Finsupp.mapDomain (ULift.map (v.app t)) (gen p)) =
        Finsupp.mapDomain (ULift.map (v.app s)) ((free D).map f (gen p))
      rw [map_gen]
      dsimp only [gen]
      erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact congrArg (fun a => Finsupp.single (ULift.up a) (1 : ℤ))
        (ConcreteCategory.congr_hom (v.naturality f).symm p) }
  have : Mono u := (NatTrans.mono_iff_mono_app _).mpr fun t =>
    (ModuleCat.mono_iff_injective _).mpr
      (Finsupp.mapDomain_injective (f := ULift.map (v.app t)) (fun a b h =>
        ULift.ext (hv t (congrArg ULift.down h))))
  let l (t : T) : (free D).obj t ⟶ I.obj t := ModuleCat.ofHom
    (Finsupp.lift _ ℤ _ (fun p => x t p.down))
  have hl (t) (p : D.obj t) : l t (gen p) = x t p :=
    congrFun ((Finsupp.lift _ ℤ _).symm_apply_apply (fun p : ULift.{1} (D.obj t) => x t p.down)) (ULift.up p)
  let b : free D ⟶ I := {
    app := l
    naturality t s f := by
      apply free_ext
      intro p
      change l s ((free D).map f (gen p)) = I.map f (l t (gen p))
      rw [map_gen, hl, hl, hx] }
  let a := Injective.factorThru b u
  refine ⟨fun t p => a.app t (gen p), ?_, ?_⟩
  · intro t s f p
    dsimp only
    rw [← map_gen]
    exact ConcreteCategory.congr_hom (a.naturality f).symm _
  · intro t p
    have hu : u.app t (gen p) = gen (v.app t p) := Finsupp.mapDomain_single
      (f := ULift.map (v.app t))
    dsimp only
    rw [← hu, ← hl]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Injective.comp_factorThru b u) t) _

/-- Extend a compatible family of functions on test points to the ambient family
by injectivity on diagrams of free modules. -/
public theorem extend_family {J : Type 1} {K : T ⥤ Type} (U : J → T ⥤ Type)
    (v : ∀ j, U j ⟶ K) (I : T ⥤ M) (hi : Injective I)
    (x : ∀ j t, (U j).obj t → I.obj t)
    (hx : ∀ j {t s : T} (f : t ⟶ s) p, I.map f (x j t p) = x j s ((U j).map f p))
    (he : ∀ i j t p q, (v i).app t p = (v j).app t q → x i t p = x j t q) :
    ∃ z : ∀ t, K.obj t → I.obj t,
      (∀ {t s : T} (f : t ⟶ s) p, I.map f (z t p) = z s (K.map f p)) ∧
      ∀ j t p, z t ((v j).app t p) = x j t p := by
  let S : Subfunctor K := {
    obj t := {a | ∃ j p, (v j).app t p = a}
    map f := by
      rintro _ ⟨j,p,rfl⟩
      exact ⟨j, _, ConcreteCategory.congr_hom ((v j).naturality f) p⟩ }
  have hv (t) (a : S.toFunctor.obj t) : ∃ j p, (v j).app t p = a.val := a.property
  choose j p hp using hv
  let y t (a : S.toFunctor.obj t) := x (j t a) t (p t a)
  have hy (t) (a : S.toFunctor.obj t) i b (e : (v i).app t b = a.val) : y t a = x i t b :=
    he _ _ _ _ _ ((hp t a).trans e.symm)
  have hn {t s} (f : t ⟶ s) (a : S.toFunctor.obj t) :
      I.map f (y t a) = y s (S.toFunctor.map f a) := by
    dsimp only [y]
    rw [hx]
    exact (hy s _ _ _ ((ConcreteCategory.congr_hom ((v _).naturality f) _).trans
      (congrArg (K.map f) (hp t a)))).symm
  obtain ⟨z,hz,ht⟩ := extend_aux S.ι (fun _ => Subtype.val_injective) I hi y hn
  exact ⟨z,hz, fun i t b =>
    (ht t ⟨_,i,b,rfl⟩).trans (hy t _ i b rfl)⟩
end Extension

/-- Open overlaps remain smooth, even for test schemes which need not be smooth. -/
public theorem common (u v : OpenMap X) {T : Scheme.{0}} (p : T ⟶ u.src.obj)
    (q : T ⟶ v.src.obj) (e : p ≫ u.map.hom = q ≫ v.map.hom) :
    ∃ (V : SmSch) (a : V ⟶ u.src) (b : V ⟶ v.src) (r : T ⟶ V.obj),
      IsOpenImmersion a.hom ∧ IsOpenImmersion b.hom ∧ a ≫ u.map = b ≫ v.map ∧
        r ≫ a.hom = p ∧ r ≫ b.hom = q := by
  have := u.isOpen
  have := v.isOpen
  let a := pullback.fst u.map.hom v.map.hom
  let b := pullback.snd u.map.hom v.map.hom
  let V : SmSch := ⟨_, SmoothSite.smooth_source u.src a inferInstance⟩
  exact ⟨V, ObjectProperty.homMk a, ObjectProperty.homMk b, pullback.lift p q e,
    inferInstanceAs (IsOpenImmersion a), inferInstanceAs (IsOpenImmersion b),
    ObjectProperty.hom_ext _ pullback.condition, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

private theorem sheaf_sep {F : PSh} (hF : Presheaf.IsSheaf Zar F)
    (x y : F.obj (op X)) (he : ∀ p : X.obj, ∃ u : OpenMap X,
      p ∈ Set.range u.map.hom ∧ restrict F u x = restrict F u y) : x = y := by
  choose u hu h using he
  let S : Sieve X := {
    arrows _ f := F.map f.op x = F.map f.op y
    downward_closed := by
      intro Y Z f hf g
      change F.map f.op x = F.map f.op y at hf
      rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hf] }
  apply hF.isSeparated X S _ x y (fun _ _ e => e)
  rw [Functor.mem_restrictedTopology_iff]
  let C : X.obj.OpenCover := {
    I₀ := X.obj
    X p := (u p).src.obj
    f p := (u p).map.hom
    mem₀ := Scheme.presieve₀_mem_precoverage_iff _ |>.mpr
      ⟨fun p => ⟨p, hu p⟩, fun p => (u p).isOpen⟩ }
  refine (Scheme.mem_grothendieckTopology_iff (P := @IsOpenImmersion)).mpr ⟨C, ?_⟩
  rintro _ _ ⟨j⟩
  exact Sieve.image_mem_functorPushforward ι S (f := (u j).map) (h j)

private theorem good_injective (I : Sheaf Zar M) (hi : Injective I) : Good I.obj := by
  have := sheafify
  have hI := (sheafificationAdjunction Zar M).map_injective _ hi
  refine ⟨?_, fun x y => sheaf_sep I.property x y⟩
  intro Y J u x hm
  let U (j : J) := yoneda.obj (u j).src
  let v (j : J) : U j ⟶ yoneda.obj Y := yoneda.map (u j).map
  let s (j : J) (t : SmSchᵒᵖ) (p : t.unop ⟶ (u j).src) := I.obj.map p.op (x j)
  have hs (j) {t r : SmSchᵒᵖ} (f : t ⟶ r) (p : (U j).obj t) :
      I.obj.map f (s j t p) = s j r ((U j).map f p) :=
    ConcreteCategory.congr_hom (I.obj.map_comp (Quiver.Hom.op p) f).symm _
  have he (i j : J) (t : SmSchᵒᵖ) (p : t.unop ⟶ (u i).src) (q : t.unop ⟶ (u j).src)
      (e : p ≫ (u i).map = q ≫ (u j).map) : s i t p = s j t q := by
    obtain ⟨V,a,b,r,ha,hb,h,hp,hq⟩ := common (u i) (u j) p.hom q.hom
      (congrArg (fun m : t.unop ⟶ Y => m.hom) e)
    let w : t.unop ⟶ V := ObjectProperty.homMk r
    have ep : w ≫ a = p := ObjectProperty.hom_ext _ hp
    have eq : w ≫ b = q := ObjectProperty.hom_ext _ hq
    dsimp only [s]
    rw [← ep, ← eq, op_comp, op_comp, I.obj.map_comp, I.obj.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm i j V a b ha hb h]
  obtain ⟨z,hz,ht⟩ := extend_family U v I.obj hI s hs he
  refine ⟨z (op Y) (𝟙 Y), fun j => ?_⟩
  have h := hz (u j).map.op (𝟙 Y)
  change restrict I.obj (u j) _ = z _ ((u j).map ≫ 𝟙 Y) at h
  refine h.trans ?_
  rw [Category.comp_id, ← Category.id_comp (u j).map]
  exact (ht j (op (u j).src) (𝟙 (u j).src)).trans (by dsimp only [s]; rw [op_id, I.obj.map_id]; rfl)

/-! ### The dense basis of smooth affines -/

private def ff : smoothSpec.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
    (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)

private theorem full : smoothSpec.Full := ff.full
private theorem faithful : smoothSpec.Faithful := ff.faithful

attribute [local instance] full faithful

/-- Smooth affine schemes form a cover-dense subcategory for the Zariski topology. -/
public theorem dense : smoothSpec.IsCoverDense Zar := by
  constructor
  intro Z
  rw [Functor.mem_restrictedTopology_iff]
  refine Scheme.zariskiTopology.superset_covering ?_ Z.obj.affineCover.mem_grothendieckTopology
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (Z.obj.affineCover.f j) := Z.obj.affineCover.map_prop j
  have he : Etale (Z.obj.affineCover.f j) := inferInstance
  let U : Z.obj.AffineEtale := @Scheme.AffineEtale.mk _ _ (Z.obj.affineCover.f j) he
  let A := (Descent.chartRings Z).obj (op U)
  let g : smoothSpec.obj (op A) ⟶ Z := ObjectProperty.homMk U.hom
  exact Sieve.image_mem_functorPushforward ι (Sieve.coverByImage smoothSpec Z)
    (f := g) (Presieve.in_coverByImage smoothSpec g)

attribute [local instance] dense

/-- A map into a Zariski sheaf extends uniquely from smooth affines. -/
public theorem affine_maps {V : Type*} [Category* V] (I : SmSchᵒᵖ ⥤ V) (hi : Presheaf.IsSheaf Zar I)
    (G : SmSchᵒᵖ ⥤ V) :
    Function.Bijective (Functor.whiskerLeft Sp : (G ⟶ I) → _) := by
  let r := Functor.whiskerLeft_obj_map_bijective_of_isCoverDense Zar smoothSpec G I hi
  constructor
  · intro a b h
    exact r.injective (NatTrans.ext (funext fun X => NatTrans.congr_app h X.unop.unop))
  · intro a
    obtain ⟨b,h⟩ := r.surjective (Functor.whiskerLeft (opOpEquivalence Sm).functor a)
    exact ⟨b, NatTrans.ext (funext fun X => NatTrans.congr_app h (op (op X)))⟩

open AffineRestriction
local notation "Cx" => CochainComplex M ℤ
private theorem local_inj (I : Sheaf Zar M) (hi : Injective I) : LocalTerm Sp I.obj := by
  constructor
  · exact affine_maps _ I.property
  · let J := smoothSpec.inducedTopology Zar
    let U := smoothSpec.sheafPushforwardContinuous M J Zar
    have : ∀ X, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget M) := forget_colim J
    have : HasSheafify J M := HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
    have : U.IsEquivalence := inferInstanceAs
      (smoothSpec.sheafPushforwardContinuous M J Zar).IsEquivalence
    have hi' := (sheafificationAdjunction J M).map_injective _ (U.injective_obj_of_injective hi)
    exact (opOpEquivalence Sm).congrLeft.functor.injective_obj_of_injective hi'

private theorem replacement (F : SmSchᵒᵖ ⥤ Cx)
    (hd : ∀ X, (F.obj X).IsStrictlyGE 0)
    (hg : ∀ n, Good (F ⋙ HomologicalComplex.eval M upZ n)) :
    ∃ (G : SmSchᵒᵖ ⥤ Cx) (t : F ⟶ G), (∀ X, QuasiIso (t.app X)) ∧
      (∀ n, LocalTerm Sp (G ⋙ HomologicalComplex.eval M upZ n)) ∧
      ∀ n < (0 : ℤ), IsZero (G ⋙ HomologicalComplex.eval M upZ n) := by
  have := sheafify
  have := groth
  let K := (collectTerms _ M).obj F
  let L := (presheafToSheaf Zar M).mapHomologicalComplex upZ
  let R := (sheafToPresheaf Zar M).mapHomologicalComplex upZ
  let A : L ⊣ R := (sheafificationAdjunction Zar M).mapHomologicalComplexAdjunction upZ
  have : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun X => (F.obj X).isZero_of_isStrictlyGE 0 _ hn
  have : CochainComplex.IsStrictlyGE (L.obj K) 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (presheafToSheaf Zar M).map_isZero (K.isZero_of_isStrictlyGE 0 _ hn)
  obtain ⟨I,i,hi,hI,hb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (L.obj K) 0
  let f := A.homEquiv K I i
  have hz (n : ℤ) (hn : n < 0) : IsZero ((R.obj I).X n) :=
    (sheafToPresheaf Zar M).map_isZero (I.isZero_of_isStrictlyGE 0 _ hn)
  have : CochainComplex.IsStrictlyGE (R.obj I) 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr hz
  have hc : IsIso (A.counit.app I) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
    change IsIso ((sheafificationAdjunction Zar M).counit.app (I.X n))
    infer_instance
  have he : L.map f ≫ A.counit.app I = i :=
    (A.homEquiv_counit K I f).symm.trans ((A.homEquiv K I).symm_apply_apply _)
  have hw : QuasiIso (L.map f) := by rw [← quasiIso_iff_comp_right _ (A.counit.app I), he]; exact hi
  have hf := detect f hg (fun n => good_injective _ (hI n)) hw
  exact ⟨(R.obj I).asFunctor, HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f,
    (HomologicalComplex.quasiIso_iff_evaluation _).mp hf,
    fun n => local_inj _ (hI n), hz⟩

section Kan
variable {A B : Type 1} [Category.{0} A] [Category.{0} B] (i : A ⥤ B) (j : B)
local notation "π" => StructuredArrow.proj j i

/-- In each component, postcomposition with the structure arrow gives a
terminal object. This makes restriction to the points preserve injectives. -/
private theorem fibre (a : A) : ExactIndex (CostructuredArrow π a) := by
  let D := CostructuredArrow π a
  let top (p : j ⟶ i.obj a) : D := CostructuredArrow.mk (Y := StructuredArrow.mk p) (𝟙 a)
  let pt (x : D) := x.left.hom ≫ i.map x.hom
  have hp {x y : D} (f : x ⟶ y) : pt x = pt y := by
    dsimp only [pt]
    rw [← CostructuredArrow.w f]
    change x.left.hom ≫ i.map (f.left.right ≫ y.hom) = _
    rw [i.map_comp, ← Category.assoc, StructuredArrow.w f.left]
  let lift (x : D) (p : j ⟶ i.obj a) (h : pt x = p) : x ⟶ top p :=
    CostructuredArrow.homMk (StructuredArrow.homMk x.hom h) (Category.comp_id _)
  constructor
  · intro x y z f g
    exact ⟨top (pt x), lift y _ (hp f).symm, lift z _ (hp g).symm,
      CostructuredArrow.hom_ext _ _ (StructuredArrow.hom_ext _ _
        ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm))⟩
  · intro x y f g
    exact ⟨top (pt y), lift y _ rfl, CostructuredArrow.hom_ext _ _
      (StructuredArrow.hom_ext _ _ ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm))⟩

private theorem kan {H : B ⥤ M} (h : LocalTerm i H) :
    H.IsRightKanExtension (𝟙 (i ⋙ H) : i ⋙ H ⟶ i ⋙ H) := by
  refine ⟨⟨IsTerminal.ofUniqueHom (fun G => ?_) ?_⟩⟩
  · let p := (h.restrict G.left).surjective G.hom
    exact CostructuredArrow.homMk p.choose ((Category.comp_id _).trans p.choose_spec)
  · intro G f
    apply CostructuredArrow.hom_ext
    apply (h.restrict G.left).injective
    exact ((Category.comp_id _).symm.trans (CostructuredArrow.w f)).trans
      ((h.restrict G.left).surjective G.hom).choose_spec.symm

private theorem term_iso (G : B ⥤ Cx) (hg : ∀ n, LocalTerm i (G ⋙ HomologicalComplex.eval _ _ n)) :
    IsIso (limit.lift (π ⋙ i ⋙ G) (restrictionCone i G j (𝟙 _))) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let E := HomologicalComplex.eval M upZ n
  let H := G ⋙ E
  have := kan i (hg n)
  have : i.HasPointwiseRightKanExtension (i ⋙ H) := fun _ => inferInstance
  let p := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension H
    (L := i) (F := i ⋙ H) (𝟙 _) j
  let q := isLimitOfPreserves E (limit.isLimit (π ⋙ i ⋙ G))
  let d := p.conePointUniqueUpToIso q
  let a := limit.lift (π ⋙ i ⋙ G) (restrictionCone i G j (𝟙 _))
  have e : E.map a = d.hom := by
    apply q.hom_ext
    intro x
    refine Eq.trans ?_ (IsLimit.conePointUniqueUpToIso_hom_comp p q x).symm
    change E.map a ≫ E.map (limit.π _ x) = E.map (G.map x.hom) ≫ 𝟙 _
    dsimp only [a]
    rw [← E.map_comp, limit.lift_π]
    change E.map (G.map x.hom ≫ 𝟙 _) = _
    rw [Category.comp_id,Category.comp_id]
  change IsIso (E.map a)
  rw [e]
  exact d.isIso_hom

private theorem sections {F G : B ⥤ Cx} (t : F ⟶ G) (ht : ∀ x, QuasiIso (t.app x))
    (hg : ∀ n, LocalTerm i (G ⋙ HomologicalComplex.eval _ _ n))
    (hz : ∀ n < (0 : ℤ), IsZero (G ⋙ HomologicalComplex.eval M upZ n)) :
    ComputesSections i F j := by
  let I := π ⋙ i ⋙ G
  let a := Functor.whiskerLeft (π ⋙ i) t
  refine ⟨I, a, fun _ => ht _, ?_, ?_⟩
  · let K := (collectTerms _ M).obj I
    have : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (Functor.isZero_iff _).mpr fun x => (Functor.isZero_iff _).mp (hz n hn) _
    have (n : ℤ) : Injective (K.X n) :=
      restrict_injective π (fibre i j) _ (hg n).injective
    exact CochainComplex.isKInjective_of_injective K 0
  · have e : limit.lift I (restrictionCone i F j a) =
        t.app j ≫ limit.lift I (restrictionCone i G j (𝟙 _)) := by
      apply limit.hom_ext
      intro x
      erw [Category.assoc, limit.lift_π, limit.lift_π]
      change F.map x.hom ≫ t.app _ = t.app j ≫ G.map x.hom ≫ 𝟙 _
      rw [Category.comp_id, t.naturality]
    rw [e]
    dsimp only [I]
    have hu : QuasiIso (limit.lift (π ⋙ i ⋙ G) (restrictionCone i G j (𝟙 _))) := by
      apply +allowSynthFailures quasiIso_of_isIso
      exact term_iso i j G hg
    exact quasiIso_comp _ _ (hφ := ht j) (hφ' := hu)
end Kan

/-- Derived affine descent follows from an objectwise resolution by flabby
Zariski sheaves. The identification uses the actual cone of restrictions. -/
public theorem computes {F G : SmSchᵒᵖ ⥤ Cx} (t : F ⟶ G)
    (ht : ∀ x, QuasiIso (t.app x)) (hd : ∀ X, (G.obj X).IsStrictlyGE 0)
    (hg : ∀ n, Good (G ⋙ HomologicalComplex.eval M upZ n)) (X : SmSch) :
    ComputesSections Sp F (op X) := by
  obtain ⟨I,a,ha,hi,hz⟩ := replacement G hd hg
  exact sections Sp (op X) (t ≫ a)
    (fun x => quasiIso_comp _ _ (hφ := ht x) (hφ' := ha x)) hi hz

end Masullo.Complete.UncompletedCrystalline.Flabby
