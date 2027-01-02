module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Compare
public import Mathlib.Topology.Connected.Basic

/-!
# Global sections of constant sheaves on a connected object

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `P` be a functor of points on a site with a
terminal object `t`. Suppose that coverings are the jointly surjective families, that images in
`P t` are open, and that two points with the same image come from a common object. If `P t` is
connected then the cohomology in degree zero of a constant sheaf is the coefficient group.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
universe w
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {t : C}

private theorem multiples_one {G : Ab₁} (g : ℤ₁ ⟶ G) :
    AddCommGrpCat.uliftZMultiplesAddEquiv G g = g (ULift.up 1) := by
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply]
  rfl

/-- A functor of points which detects the coverings of a site, with open images in the points of
the object `t`. -/
public structure PointSpace (J : GrothendieckTopology C) (P : C ⥤ Type) (t : C)
    [TopologicalSpace (P.obj t)] : Prop where
  covers {U : C} (R : Sieve U) (hR : R ∈ J U) (x : P.obj U) :
    ∃ (V : C) (f : V ⟶ U), R f ∧ x ∈ Set.range (P.map f)
  covering (R : Sieve t)
    (h : ∀ x : P.obj t, ∃ (V : C) (f : V ⟶ t), R f ∧ x ∈ Set.range (P.map f)) : R ∈ J t
  isOpen {U : C} (f : U ⟶ t) : IsOpen (Set.range (P.map f))
  common {U V : C} (f : U ⟶ t) (g : V ⟶ t) (x : P.obj U) (y : P.obj V)
    (h : P.map f x = P.map g y) :
    ∃ (W : C) (a : W ⟶ U) (b : W ⟶ V), a ≫ f = b ≫ g ∧ Nonempty (P.obj W)

variable {P : C ⥤ Type} [TopologicalSpace (P.obj t)]

private theorem section_injective (hP : PointSpace J P t) (A : Ab₁) {U : C}
    (hU : Nonempty (P.obj U)) : Function.Injective (constantSheafSection J _ A U) := by
  intro x y h
  let Q := (Functor.const Cᵒᵖ).obj A
  have hw : Presheaf.IsLocallyInjective J (toSheafify _ Q) :=
    ((GrothendieckTopology.W_iff_isLocallyBijective _ _).mp
      (GrothendieckTopology.W_toSheafify _ Q)).1
  obtain ⟨z⟩ := hU
  obtain ⟨V, a, ha, _⟩ := hP.covers _ (hw.equalizerSieve_mem (X := op U) x y h) z
  exact ha

private theorem section_surjective (hP : PointSpace J P t) (hc : ConnectedSpace (P.obj t))
    (A : Ab₁) : Function.Surjective (constantSheafSection J _ A t) := by
  intro s
  let F := ((constantSheaf J AddCommGrpCat.{1}).obj A)
  let Q := (Functor.const Cᵒᵖ).obj A
  have hw : Presheaf.IsLocallySurjective J (toSheafify _ Q) :=
    ((GrothendieckTopology.W_iff_isLocallyBijective _ _).mp
      (GrothendieckTopology.W_toSheafify _ Q)).2
  have loc (x : P.obj t) : ∃ (m : A) (V : C) (f : V ⟶ t),
      constantSheafSection J _ A V m = F.obj.map f.op s ∧ x ∈ Set.range (P.map f) := by
    obtain ⟨V, f, ⟨m, hm⟩, hx⟩ := hP.covers _ (hw.imageSieve_mem s) x
    exact ⟨m, V, f, hm, hx⟩
  let W (m : A) : Set (P.obj t) := {x | ∃ (V : C) (f : V ⟶ t),
    constantSheafSection J _ A V m = F.obj.map f.op s ∧ x ∈ Set.range (P.map f)}
  have ho (m : A) : IsOpen (W m) := by
    have e : W m = ⋃ (V : C) (f : V ⟶ t)
        (_ : constantSheafSection J _ A V m = F.obj.map f.op s), Set.range (P.map f) := by
      ext x
      simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [e]
    exact isOpen_iUnion fun V ↦ isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦ hP.isOpen f
  have res (m : A) {V V' : C} (a : V' ⟶ V) (f : V ⟶ t)
      (h : constantSheafSection J _ A V m = F.obj.map f.op s) :
      constantSheafSection J _ A V' m = F.obj.map (a ≫ f).op s := by
    have e := ConcreteCategory.congr_hom (constantSheafSection_restrict J _ A a) m
    rw [← e, op_comp, F.obj.map_comp]
    exact congrArg (F.obj.map a.op) h
  have hd (m n : A) (x : P.obj t) (hm : x ∈ W m) (hn : x ∈ W n) : m = n := by
    obtain ⟨V, f, h, y, rfl⟩ := hm
    obtain ⟨V', f', h', y', e⟩ := hn
    obtain ⟨V'', a, b, hab, hV⟩ := hP.common f f' y y' e.symm
    apply section_injective hP A hV
    rw [res m a f h, res n b f' h', hab]
  obtain ⟨x₀⟩ := hc.toNonempty
  obtain ⟨m, hm⟩ := loc x₀
  have hcl : IsClopen (W m) := by
    refine ⟨⟨?_⟩, ho m⟩
    have e : (W m)ᶜ = ⋃ (n : A) (_ : n ≠ m), W n := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := loc x
        exact ⟨n, fun e ↦ hx (e ▸ hn), hn⟩
      · rintro ⟨n, hn, hx⟩ hx'
        exact hn (hd n m x hx hx')
    rw [e]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ ho n
  have hu : W m = Set.univ := hcl.eq_univ ⟨x₀, hm⟩
  refine ⟨m, ?_⟩
  have hs : Presheaf.IsSheaf J (F.obj ⋙ forget Ab₁) :=
    GrothendieckTopology.HasSheafCompose.isSheaf _ F.property
  refine ((isSheaf_iff_isSheaf_of_type _ _).mp hs).isSeparated
    (Presheaf.equalizerSieve (F := F.obj) (X := op t) (constantSheafSection J _ A t m) s)
    (hP.covering _ fun x ↦ ?_) |>.ext fun V f hf ↦ hf
  obtain ⟨V, f, h, hx⟩ : x ∈ W m := hu ▸ Set.mem_univ x
  exact ⟨V, f, (ConcreteCategory.congr_hom (constantSheafSection_restrict J _ A f) m).trans h, hx⟩

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On a connected object the cohomology in degree
zero of a constant sheaf is the coefficient group. -/
public theorem constantClass_bijective (ht : IsTerminal t) (hP : PointSpace J P t)
    (hc : ConnectedSpace (P.obj t))
    (A : Ab₁) : Function.Bijective (constantClass.{w} J A) := by
  let F := ((constantSheaf J AddCommGrpCat.{1}).obj A)
  let e := (constantSheafAdj J AddCommGrpCat.{1} ht).homEquiv ℤ₁ F
  let q := AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op t))
  have h (x : A) : q (e ((constantSheaf J _).map
      ((AddCommGrpCat.uliftZMultiplesAddEquiv A).symm x))) = constantSheafSection J _ A t x := by
    let m := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm x
    have hm : m (ULift.up 1) = x := by
      exact (multiples_one m).symm.trans (AddEquiv.apply_symm_apply _ _)
    have hn : constantSheafSection J _ ℤ₁ t ≫ ((constantSheaf J _).map m).hom.app (op t) =
        m ≫ constantSheafSection J _ A t :=
      (NatTrans.congr_app (toSheafify_naturality J ((Functor.const Cᵒᵖ).map m)) (op t)).symm
    refine (multiples_one _).trans ?_
    refine (ConcreteCategory.congr_hom ((constantSheafAdj_homEquiv_apply_eq J _ ht _ _ _).trans hn)
      (ULift.up 1)).trans ?_
    exact congrArg (constantSheafSection J _ A t) hm
  have hs : Function.Bijective (constantSheafSection J _ A t) :=
    ⟨section_injective hP A hc.toNonempty, section_surjective hP hc A⟩
  have he : constantClass.{w} J A = Ext.mk₀ ∘ e.symm ∘ q.symm ∘ constantSheafSection J _ A t := by
    funext x
    refine congrArg Ext.mk₀ (e.eq_symm_apply.mpr (q.injective ?_))
    exact (h x).trans (q.apply_symm_apply _).symm
  rw [he]
  exact (Ext.mk₀_bijective _ _).comp (e.symm.bijective.comp (q.symm.bijective.comp hs))

end Masullo.Complete.BettiLattices.FormalGluing
