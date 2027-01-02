module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.ZariskiSite
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.Square
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# Mayer–Vietoris for the comparison of two sites

Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison of cohomology induced by
inverse image along a functor of sites is bijective over `X` in all degrees if it is
bijective over two pieces of a cover and over their intersection. The two long exact
sequences come from one exact sequence of free abelian sheaves.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' v v' u u'

section Five
variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  [HasExt.{w} A] [HasExt.{w'} B] (E : A ⥤ B) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E]

/-- An exact functor induces bijections on all extension groups from `P` to `Y`. -/
private def Compares (P Y : A) : Prop :=
  ∀ n : ℕ, Function.Bijective (fun x : Ext.{w} P Y n ↦ (Ext.mapExactFunctor.{w, w'} E x))

variable {E}

private theorem compares_iso {P Q : A} (e : P ≅ Q) {Y : A} (h : Compares.{w, w'} E P Y) :
    Compares.{w, w'} E Q Y := by
  intro n
  have key (x : Ext.{w} Q Y n) : ((Ext.mk₀ (E.map e.hom)).comp (x.mapExactFunctor E)
      (zero_add n) : Ext.{w'} _ _ n) = ((Ext.mk₀ e.hom).comp x (zero_add n)).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  constructor
  · intro x y hxy
    have := (h n).1 ((key x).symm.trans ((congrArg (fun z ↦ (Ext.mk₀ (E.map e.hom)).comp z
      (zero_add n)) hxy).trans (key y)))
    have := congrArg (fun z ↦ (Ext.mk₀ e.inv).comp z (zero_add n)) this
    simpa using this
  · intro y
    obtain ⟨x, hx⟩ := (h n).2 ((Ext.mk₀ (E.map e.hom)).comp y (zero_add n))
    refine ⟨(Ext.mk₀ e.inv).comp x (zero_add n), ?_⟩
    dsimp only at hx ⊢
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hx, Ext.mk₀_comp_mk₀_assoc,
      ← E.map_comp, e.inv_hom_id, E.map_id, Ext.mk₀_id_comp]

private theorem compares_biprod {P Q Y : A} (h : Compares.{w, w'} E P Y)
    (k : Compares.{w, w'} E Q Y) : Compares.{w, w'} E (P ⊞ Q) Y := by
  intro n
  have hl (x : Ext.{w} (P ⊞ Q) Y n) :
      (Ext.mk₀ (E.map (biprod.inl : P ⟶ P ⊞ Q))).comp (x.mapExactFunctor E) (zero_add n) =
        ((Ext.mk₀ biprod.inl).comp x (zero_add n)).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hr (x : Ext.{w} (P ⊞ Q) Y n) :
      (Ext.mk₀ (E.map (biprod.inr : Q ⟶ P ⊞ Q))).comp (x.mapExactFunctor E) (zero_add n) =
        ((Ext.mk₀ biprod.inr).comp x (zero_add n)).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have split (y : Ext.{w'} (E.obj (P ⊞ Q)) (E.obj Y) n) :
      y = (Ext.mk₀ (E.map biprod.fst)).comp ((Ext.mk₀ (E.map biprod.inl)).comp y (zero_add n))
        (zero_add n) + (Ext.mk₀ (E.map biprod.snd)).comp
        ((Ext.mk₀ (E.map biprod.inr)).comp y (zero_add n)) (zero_add n) := by
    rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, ← Ext.add_comp, ← Ext.mk₀_add,
      ← E.map_comp, ← E.map_comp, ← E.map_add, biprod.total, E.map_id, Ext.mk₀_id_comp]
  constructor
  · intro x y hxy
    dsimp only at hxy
    apply Ext.biprod_ext
    · exact (h n).1 (by dsimp only; rw [← hl, ← hl, hxy])
    · exact (k n).1 (by dsimp only; rw [← hr, ← hr, hxy])
  · intro y
    obtain ⟨a, ha⟩ := (h n).2 ((Ext.mk₀ (E.map biprod.inl)).comp y (zero_add n))
    obtain ⟨b, hb⟩ := (k n).2 ((Ext.mk₀ (E.map biprod.inr)).comp y (zero_add n))
    refine ⟨(Ext.mk₀ biprod.fst).comp a (zero_add n) + (Ext.mk₀ biprod.snd).comp b (zero_add n), ?_⟩
    dsimp only at ha hb ⊢
    rw [Ext.mapExactFunctor_add, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ha, hb, ← split]

private theorem compares_third {S : ShortComplex A} (hS : S.ShortExact) {Y : A}
    (h₁ : Compares.{w, w'} E S.X₁ Y) (h₂ : Compares.{w, w'} E S.X₂ Y) :
    Compares.{w, w'} E S.X₃ Y := by
  have hS' := hS.map_of_exact E
  have hg {n : ℕ} (x : Ext.{w} S.X₃ Y n) :
      (Ext.mk₀ (S.map E).g).comp (x.mapExactFunctor E) (zero_add n) =
        ((Ext.mk₀ S.g).comp x (zero_add n)).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl
  have hf {n : ℕ} (x : Ext.{w} S.X₂ Y n) :
      (Ext.mk₀ (S.map E).f).comp (x.mapExactFunctor E) (zero_add n) =
        ((Ext.mk₀ S.f).comp x (zero_add n)).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl
  have hd {n k : ℕ} (e : 1 + n = k) (x : Ext.{w} S.X₁ Y n) :
      hS'.extClass.comp (x.mapExactFunctor E) e = (hS.extClass.comp x e).mapExactFunctor E := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  have z {P : A} {n : ℕ} (hP : Compares.{w, w'} E P Y) (x : Ext.{w} P Y n)
      (hx : x.mapExactFunctor E = (0 : Ext.{w'} _ _ n)) : x = 0 :=
    (hP n).1 (hx.trans (Ext.mapExactFunctor_zero (F := E) (X := P) (Y := Y) (n := n)).symm)
  intro n
  constructor
  · refine (injective_iff_map_eq_zero (E.mapExtAddHom S.X₃ Y n)).mpr fun x hx ↦ ?_
    change x.mapExactFunctor E = (0 : Ext.{w'} _ _ n) at hx
    have h := z h₂ ((Ext.mk₀ S.g).comp x (zero_add n)) (by rw [← hg, hx, Ext.comp_zero])
    cases n with
    | zero =>
      have := hS.epi_g
      exact Ext.precomp_mk₀_injective_of_epi Y S.g
        (h.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
    | succ n =>
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS _ x h (add_comm 1 n)
      have h' : hS'.extClass.comp (y.mapExactFunctor E) (add_comm 1 n) = 0 := by rw [hd, hy, hx]
      obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₁ hS' _ _ _ h'
      obtain ⟨t, rfl⟩ := (h₂ n).2 t
      dsimp only at ht
      rw [hf] at ht
      rw [← hy, ← (h₁ n).1 ht, ShortComplex.ShortExact.extClass_comp_assoc]
  · intro y
    obtain ⟨t, ht⟩ := (h₂ n).2 ((Ext.mk₀ (S.map E).g).comp y (zero_add n))
    dsimp only at ht
    have h := z h₁ ((Ext.mk₀ S.f).comp t (zero_add n)) (by
      rw [← hf, ht, Ext.mk₀_comp_mk₀_assoc, (S.map E).zero, Ext.mk₀_zero, Ext.zero_comp])
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ hS _ t h
    have h' : (Ext.mk₀ (S.map E).g).comp (y - x.mapExactFunctor E) (zero_add n) = 0 := by
      change (Ext.mk₀ (S.map E).g).precomp _ (zero_add n) (y - x.mapExactFunctor E) = 0
      rw [map_sub]
      change (Ext.mk₀ (S.map E).g).comp y (zero_add n) -
        (Ext.mk₀ (S.map E).g).comp (x.mapExactFunctor E) (zero_add n) = 0
      rw [hg, hx, ht, sub_self]
    cases n with
    | zero =>
      have := hS'.epi_g
      have : y - x.mapExactFunctor E = 0 := Ext.precomp_mk₀_injective_of_epi _ (S.map E).g
        (h'.trans (Ext.comp_zero (Ext.mk₀ (S.map E).g) (E.obj Y) 0 0 (zero_add 0)).symm)
      exact ⟨x, (sub_eq_zero.mp this).symm⟩
    | succ n =>
      obtain ⟨r, hr⟩ := Ext.contravariant_sequence_exact₃ hS' _ _ h' (add_comm 1 n)
      obtain ⟨r, rfl⟩ := (h₁ n).2 r
      refine ⟨x + hS.extClass.comp r (add_comm 1 n), ?_⟩
      dsimp only at hr ⊢
      rw [Ext.mapExactFunctor_add, ← hd, hr, add_sub_cancel]

end Five

section Free
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
local notation "Ab₁" => (AddCommGrpCat : Type 2)
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The free abelian sheaf on a presheaf of sets, with
coefficients in `Type 1`. -/
@[expose] public def freeAb : (Cᵒᵖ ⥤ Type 1) ⥤ Sheaf J Ab₁ :=
  (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{1} ⋙ presheafToSheaf J Ab₁

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The underlying presheaf of sets. -/
@[expose] public def underlying : Sheaf J Ab₁ ⥤ Cᵒᵖ ⥤ Type 1 :=
  sheafToPresheaf J Ab₁ ⋙ (Functor.whiskeringRight _ _ _).obj (forget Ab₁)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The free abelian sheaf is left adjoint to the
underlying presheaf. -/
public def freeAdj : freeAb J ⊣ underlying J :=
  (AddCommGrpCat.adj.{1}.whiskerRight Cᵒᵖ).comp (sheafificationAdjunction J Ab₁)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The free abelian sheaf on an object. -/
@[expose] public def freeSheaf : C ⥤ Sheaf J Ab₁ := uliftYoneda.{1} ⋙ freeAb J

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Maps out of the free sheaf are sections. -/
public def freeEquiv (X : C) (F : Sheaf J Ab₁) :
    ((freeSheaf J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((freeAdj J).homEquiv (uliftYoneda.{1}.obj X) F).trans uliftYonedaEquiv.{1}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of sections is composition on the
left. -/
public theorem freeEquiv_left {X Y : C} (f : X ⟶ Y) {F : Sheaf J Ab₁}
    (t : (freeSheaf J).obj Y ⟶ F) :
    freeEquiv J X F ((freeSheaf J).map f ≫ t) = F.obj.map f.op (freeEquiv J Y F t) :=
  (congrArg uliftYonedaEquiv.{1} ((freeAdj J).homEquiv_naturality_left _ t)).trans
    (uliftYonedaEquiv_naturality.{1} (F := (underlying J).obj F) _ f.op).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Maps of sheaves act by composition on the right.
-/
public theorem freeEquiv_right (X : C) {F G : Sheaf J Ab₁}
    (t : (freeSheaf J).obj X ⟶ F) (g : F ⟶ G) :
    freeEquiv J X G (t ≫ g) = g.hom.app (op X) (freeEquiv J X F t) :=
  (congrArg uliftYonedaEquiv.{1} ((freeAdj J).homEquiv_naturality_right t g)).trans
    (uliftYonedaEquiv_comp _ _)

instance freeMono {X Y : C} (f : X ⟶ Y) [Mono f] : Mono ((freeSheaf J).map f) := by
  have : Mono (uliftYoneda.{1}.map f) := inferInstance
  have : Mono (((Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.free.{1}).map
    (uliftYoneda.{1}.map f)) := inferInstance
  exact inferInstanceAs (Mono ((presheafToSheaf J Ab₁).map _))


variable {W U V X : C} {a : W ⟶ U} {b : W ⟶ V} {i : U ⟶ X} {j : V ⟶ X}

/-- Free sheaves turn a cover by two subobjects into a pushout. -/
private theorem free_pushout (h : ∀ F : Sheaf J Ab₁, IsPullback (F.obj.map i.op) (F.obj.map j.op)
      (F.obj.map a.op) (F.obj.map b.op)) :
    IsPushout ((freeSheaf J).map a) ((freeSheaf J).map b) ((freeSheaf J).map i)
      ((freeSheaf J).map j) := by
  have tp (F : Sheaf J Ab₁) := (Types.isPullback_iff _ _ _ _).mp ((h F).map (forget Ab₁))
  have w : (freeSheaf J).map a ≫ (freeSheaf J).map i =
      (freeSheaf J).map b ≫ (freeSheaf J).map j := by
    apply (freeEquiv J W _).injective
    rw [freeEquiv_left, freeEquiv_left, ← Category.comp_id ((freeSheaf J).map i),
      ← Category.comp_id ((freeSheaf J).map j), freeEquiv_left, freeEquiv_left]
    exact ConcreteCategory.congr_hom (h _).w _
  have ex (s : PushoutCocone ((freeSheaf J).map a) ((freeSheaf J).map b)) :
      ∃ l : (freeSheaf J).obj X ⟶ s.pt, (freeSheaf J).map i ≫ l = s.inl ∧
        (freeSheaf J).map j ≫ l = s.inr := by
    have e := congrArg (freeEquiv J W s.pt) s.condition
    rw [freeEquiv_left, freeEquiv_left] at e
    obtain ⟨x, hx, hy⟩ := (tp s.pt).2.2 _ _ e
    refine ⟨(freeEquiv J X s.pt).symm x, (freeEquiv J U s.pt).injective ?_,
      (freeEquiv J V s.pt).injective ?_⟩
    · rw [freeEquiv_left, Equiv.apply_symm_apply]; exact hx
    · rw [freeEquiv_left, Equiv.apply_symm_apply]; exact hy
  choose l h₁ h₂ using ex
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ l h₁ h₂ fun s m hl hr ↦ ?_⟩⟩
  apply (freeEquiv J X s.pt).injective
  apply (tp s.pt).2.1
  constructor
  · change s.pt.obj.map i.op _ = s.pt.obj.map i.op _
    rw [← freeEquiv_left, ← freeEquiv_left, hl, h₁]
  · change s.pt.obj.map j.op _ = s.pt.obj.map j.op _
    rw [← freeEquiv_left, ← freeEquiv_left, hr, h₂]

/-- The short exact sequence of free sheaves attached to a cover by two pieces. -/
private theorem free_exact [Mono a] (h : ∀ F : Sheaf J Ab₁,
      IsPullback (F.obj.map i.op) (F.obj.map j.op) (F.obj.map a.op) (F.obj.map b.op)) :
    ∃ S : ShortComplex (Sheaf J Ab₁), S.ShortExact ∧ S.X₁ = (freeSheaf J).obj W ∧
      S.X₂ = ((freeSheaf J).obj U ⊞ (freeSheaf J).obj V) ∧ S.X₃ = (freeSheaf J).obj X := by
  let sq : Square (Sheaf J Ab₁) := Square.mk _ _ _ _ (free_pushout J h).w
  have hp : sq.IsPushout := free_pushout J h
  let S := ShortComplex.mk _ _ sq.cokernelCofork.condition
  have he := S.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨hp.isColimitCokernelCofork⟩
  have hm : Mono S.f := by
    have : Mono (S.f ≫ biprod.fst) := by
      change Mono (biprod.lift _ _ ≫ biprod.fst)
      rw [biprod.lift_fst]
      exact freeMono J a
    exact mono_of_mono _ biprod.fst
  have := he.2
  exact ⟨S, ⟨he.1⟩, rfl, rfl, rfl⟩

end Free

section Comparison
open ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive
local notation "Ab₁" => (AddCommGrpCat : Type 2)
/-- The coefficient group `ℤ` in the universe of the two sites. -/
private abbrev Zu : Ab₁ := AddCommGrpCat.of (ULift ℤ)

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  [G.IsContinuous J K] [PreservesFiniteLimits G] [HasFiniteLimits C]

private def corepresents (X : C) :
    ((sheafSections J Ab₁).obj (op X) ⋙ forget Ab₁).CorepresentableBy ((freeSheaf J).obj X) where
  homEquiv {F} := freeEquiv J X F
  homEquiv_comp g f := freeEquiv_right J X f g

private def inverseCorepresents (X : C) :
    ((sheafSections K Ab₁).obj (op (G.obj X)) ⋙ forget Ab₁).CorepresentableBy
      ((G.sheafPullback Ab₁ J K).obj ((freeSheaf J).obj X)) where
  homEquiv {F} := ((G.sheafAdjunctionContinuous Ab₁ J K).homEquiv _ F).trans
    (freeEquiv J X ((G.sheafPushforwardContinuous Ab₁ J K).obj F))
  homEquiv_comp g f := (congrArg (freeEquiv J X _)
    ((G.sheafAdjunctionContinuous Ab₁ J K).homEquiv_naturality_right f g)).trans
      (freeEquiv_right J X _ _)

private def constantCorepresents {T : C} (t : IsTerminal T) :
    ((sheafSections J Ab₁).obj (op T) ⋙ forget Ab₁).CorepresentableBy
      ((constantSheaf J Ab₁).obj Zu) where
  homEquiv {F} := ((constantSheafAdj J Ab₁ t).homEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
  homEquiv_comp g f := congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    ((constantSheafAdj J Ab₁ t).homEquiv_naturality_right f g)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Inverse image takes the free sheaf on `X` to the
free sheaf on `G X`. -/
public def inverseFree (X : C) :
    (G.sheafPullback Ab₁ J K).obj ((freeSheaf J).obj X) ≅ (freeSheaf K).obj (G.obj X) :=
  (inverseCorepresents J K G X).uniqueUpToIso (corepresents K (G.obj X))

/-- Over a terminal object the free sheaf is the constant sheaf `ℤ`. -/
private def terminalFree {T : C} (t : IsTerminal T) :
    (freeSheaf J).obj T ≅ (constantSheaf J Ab₁).obj Zu :=
  (corepresents J T).uniqueUpToIso (constantCorepresents J t)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cohomology over an object of the site, as
extensions of a sheaf by the free sheaf on the object. -/
@[expose] public def objectH (X : C) (n : ℕ) (F : Sheaf J Ab₁) : Type 2 :=
  Ext.{2} ((freeSheaf J).obj X) F n

variable {T : C} {S : D} (t : IsTerminal T) (u : IsTerminal S)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison over one object `X` of the source
site, with constant coefficients: apply inverse image to an extension, then identify both ends.
-/
@[expose] public def localMap (X : C) (n : ℕ) (A : Ab₁) :
    objectH J X n ((constantSheaf J Ab₁).obj A) →
      objectH K (G.obj X) n ((constantSheaf K Ab₁).obj A) :=
  fun x ↦ (Ext.mk₀.{2} (inverseFree J K G X).inv).comp
    ((Ext.mapExactFunctor.{2, 2} (G.sheafPullback Ab₁ J K) x).comp
      (Ext.mk₀.{2} ((constantIso J K G t u).hom.app A)) (add_zero n)) (zero_add n)

private theorem sandwich {B : Type*} [Category* B] [Abelian B] [HasExt.{2} B] {P Q M N : B}
    (e : P ≅ Q) (f : M ≅ N) (n : ℕ) : Function.Bijective (fun x : Ext.{2} Q M n ↦
      (Ext.mk₀.{2} e.hom).comp (x.comp (Ext.mk₀.{2} f.hom) (add_zero n)) (zero_add n)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ (Ext.mk₀.{2} e.inv).comp
    (y.comp (Ext.mk₀.{2} f.inv) (add_zero n)) (zero_add n), fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      f.hom_inv_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      f.inv_hom_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]

private theorem local_iff (X : C) (A : Ab₁) :
    (∀ n, Function.Bijective (localMap J K G t u X n A)) ↔
      Compares.{2, 2} (G.sheafPullback Ab₁ J K) ((freeSheaf J).obj X)
        ((constantSheaf J Ab₁).obj A) :=
  forall_congr' fun n ↦ Function.Bijective.of_comp_iff'
    (sandwich (inverseFree J K G X).symm ((constantIso J K G t u).app A) n) _

private theorem global_iff (A : Ab₁) :
    (∀ n, IsIso ((siteMap J K G t u n).app A)) ↔
      Compares.{2, 2} (G.sheafPullback Ab₁ J K) ((constantSheaf J Ab₁).obj Zu)
        ((constantSheaf J Ab₁).obj A) := by
  refine forall_congr' fun n ↦ (ConcreteCategory.isIso_iff_bijective _).trans ?_
  rw [show ⇑(ConcreteCategory.hom ((siteMap J K G t u n).app A)) = _ from
    funext fun x ↦ siteMap_apply J K G t u n A x]
  exact Function.Bijective.of_comp_iff'
    (sandwich ((constantIso J K G t u).symm.app Zu) ((constantIso J K G t u).app A) n)
    (fun x : Ext.{2} ((constantSheaf J Ab₁).obj Zu) ((constantSheaf J Ab₁).obj A) n ↦
      Ext.mapExactFunctor.{2, 2} (G.sheafPullback Ab₁ J K) x)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Over the terminal object this is the comparison of
global cohomology. -/
public theorem global_iff_local (A : Ab₁) :
    (∀ n, IsIso ((siteMap J K G t u n).app A)) ↔
      ∀ n, Function.Bijective (localMap J K G t u T n A) := by
  rw [global_iff, local_iff]
  exact ⟨compares_iso (terminalFree J t).symm, compares_iso (terminalFree J t)⟩

variable {W U V X : C} {a : W ⟶ U} {b : W ⟶ V} {i : U ⟶ X} {j : V ⟶ X}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If `U` and `V` cover `X` and meet in `W`,
bijectivity in all degrees over `U`, `V` and `W` implies bijectivity in all degrees over `X`. -/
public theorem localMap_of_cover [Mono i] [Mono a] (sq : IsPullback a b i j)
    (hc : Sieve.ofTwoArrows i j ∈ J X) (hd : LocallyEqualOff J i j) (A : Ab₁)
    (hU : ∀ n, Function.Bijective (localMap J K G t u U n A))
    (hV : ∀ n, Function.Bijective (localMap J K G t u V n A))
    (hW : ∀ n, Function.Bijective (localMap J K G t u W n A)) :
    ∀ n, Function.Bijective (localMap J K G t u X n A) := by
  rw [local_iff] at hU hV hW ⊢
  obtain ⟨S, hS, h₁, h₂, h₃⟩ := free_exact J (a := a) (b := b) (i := i) (j := j)
    (fun F ↦ site_square F.obj F.property sq hc hd)
  rw [← h₃]
  exact compares_third hS (h₁ ▸ hW) (h₂ ▸ compares_biprod hU hV)

end Comparison

end Masullo.Complete.BettiLattices.FormalGluing
