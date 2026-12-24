module

public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapterFinite
public import Mathlib.Algebra.Category.Ring.Basic
import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapter_Imports

/-!
# Normalization and the Barratt–Eccles operad

For the multiplicative comparisons of Complete, Theorems I.2.1.2.1 and
I.2.3.5.1 (pp. 55 and 68) and Proposition I.3.4.3.1 (p. 98), we construct
the operad used to express higher coherences. We use the normalized model
of RS Definition 2.11 and Remark 2.19 (pp. 8–9).

The alternating face complex has two splittings of the same projector.
The comparison transports the Moore shuffle to the nondegenerate quotient.
The free simplicial module uses coproducts so the underlying alternating
complex is definitionally the simplicial chain complex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory AlgebraicTopology DoldKan SimplicialShuffle
open scoped Simplicial DoldKan TensorProduct
open BarrattEccles Limits

section
universe u
variable (R : CommRingCat.{u})

local notation "M" => ModuleCat.of R R

/-- The free simplicial module, as the coproduct of copies of the coefficient
module indexed in each degree by the simplices. -/
@[expose] def FreeModule (X : SSet.{u}) : SimplicialObject (ModuleCat.{u} R) :=
  X ⋙ sigmaConst.obj M

/-- The nondegenerate quotient and Moore normalization split the same
Dold–Kan idempotent on the alternating face complex. -/
def normalizedChainIso (X : SSet.{u}) :
    X.normalizedChainComplex M ≅ N[FreeModule R X] where
  hom := X.fromNormalizedChainComplex M ≫ PInftyToNormalizedMooreComplex (FreeModule R X)
  inv := inclusionOfMooreComplexMap (FreeModule R X) ≫ X.toNormalizedChainComplex M
  hom_inv_id := by
    erw [Category.assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap_assoc]
    erw [SSet.PInfty_toNormalizedChainComplex, SSet.fromNormalizedChainComplex_toNormalizedChainComplex]
  inv_hom_id := by
    erw [Category.assoc, SSet.toNormalizedChainComplex_fromNormalizedChainComplex_assoc]
    erw [PInfty_comp_PInftyToNormalizedMooreComplex]
    apply (cancel_mono (inclusionOfMooreComplexMap (FreeModule R X))).mp
    erw [Category.assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
      inclusionOfMooreComplexMap_comp_PInfty, Category.id_comp]

/-- The comparison identifies the two projections from the alternating face complex. -/
@[reassoc]
theorem toNormalized_iso (X : SSet.{u}) :
    X.toNormalizedChainComplex M ≫ (normalizedChainIso R X).hom =
      PInftyToNormalizedMooreComplex (FreeModule R X) := by
  erw [normalizedChainIso, ← Category.assoc,
    SSet.toNormalizedChainComplex_fromNormalizedChainComplex]
  exact PInfty_comp_PInftyToNormalizedMooreComplex _

/-- Naturality for every simplicial map. -/
theorem normalizedChainIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.normalizedChainComplexMap f M ≫ (normalizedChainIso R Y).hom =
      (normalizedChainIso R X).hom ≫ (normalizedMooreComplex _).map
        (Functor.whiskerRight f (sigmaConst.obj M)) := by
  apply (cancel_epi (X.toNormalizedChainComplex M)).mp
  erw [SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc, toNormalized_iso,
    toNormalized_iso_assoc]
  exact PInftyToNormalizedMooreComplex_naturality (Functor.whiskerRight f (sigmaConst.obj M))

/-- The comparison as an isomorphism of functors on simplicial sets. -/
@[expose] def normalizedChainNatIso :
    SSet.normalizedChainComplexFunctorObj M ≅
      (Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) _).obj (sigmaConst.obj M) ⋙
        normalizedMooreComplex (ModuleCat.{u} R) :=
  NatIso.ofComponents (normalizedChainIso R) (fun f ↦ normalizedChainIso_naturality R f)

/-- Representatives project to Moore chains, in every degree. -/
theorem simplex_iso (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.ιNormalizedChainComplex x ≫ (normalizedChainIso R X).hom.f n =
      X.ιChainComplex x ≫ (PInftyToNormalizedMooreComplex (FreeModule R X)).f n := by
  erw [← toNormalized_iso R X, HomologicalComplex.comp_f,
    SSet.ιChainComplex_toNormalizedChainComplex_f_assoc]
  rfl

/-- The projection kills all degenerate representatives. -/
theorem degenerate_iso (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (hx : x ∈ X.degenerate n) :
    X.ιChainComplex (R := M) x ≫ (PInftyToNormalizedMooreComplex (FreeModule R X)).f n = 0 := by
  erw [← simplex_iso, X.ιNormalizedChainComplex_eq_zero x hx, zero_comp]

/-- The Moore differential on projected representatives has the alternating
face signs in every positive degree. -/
theorem simplex_iso_d (X : SSet.{u}) {n : ℕ} (x : X _⦋n+1⦌) :
    X.ιNormalizedChainComplex x ≫ (normalizedChainIso R X).hom.f (n+1) ≫
      N[FreeModule R X].d (n+1) n =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (X.ιNormalizedChainComplex (X.δ i x) ≫
      (normalizedChainIso R X).hom.f n) := by
  erw [HomologicalComplex.Hom.comm, SSet.ιNormalizedChainComplex_d_assoc,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp]

end

variable (R : CommRingCat.{0})
local notation "M" => ModuleCat.of R R

section
open Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Category* D] [MonoidalCategory D] [BraidedCategory D]
  {F G : C ⥤ D} [G.LaxBraided] (i : F ≅ G)

private def mult (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) :=
  (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y ≫ i.inv.app _

@[reassoc]
private theorem mult_hom (X Y : C) :
    mult i X Y ≫ i.hom.app _ = (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y := by
  rw [mult, Category.assoc, Category.assoc, i.inv_hom_id_app, Category.comp_id]

@[instance_reducible] private def transfer : F.LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom
    (Functor.LaxMonoidal.ε G ≫ i.inv.app _) (mult i)
    (fun f g => by
      rw [mult, mult, tensorHom_comp_tensorHom_assoc, i.hom.naturality, i.hom.naturality,
        ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, i.inv.naturality,
        Category.assoc, Category.assoc])
    (fun X Y Z => by
      apply (cancel_mono (i.hom.app _)).mp
      simp only [Category.assoc, i.hom.naturality, mult_hom_assoc, mult_hom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [← tensorHom_comp_whiskerRight_assoc,
        ← tensorHom_comp_whiskerLeft_assoc, Functor.LaxMonoidal.associativity,
        associator_naturality_assoc])
    (fun X => by
      apply (cancel_mono (i.hom.app _)).mp
      simp only [Category.assoc, i.hom.naturality, mult_hom_assoc,
        tensorHom_comp_tensorHom_assoc, i.inv_hom_id_app, Category.comp_id, Category.id_comp]
      rw [ε_tensorHom_comp_μ_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id,
        Category.comp_id, leftUnitor_naturality])
    (fun X => by
      apply (cancel_mono (i.hom.app _)).mp
      simp only [Category.assoc, i.hom.naturality, mult_hom_assoc,
        tensorHom_comp_tensorHom_assoc, i.inv_hom_id_app, Category.comp_id, Category.id_comp]
      rw [tensorHom_ε_comp_μ_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id,
        Category.comp_id, rightUnitor_naturality])
  braided X Y := by
    change mult i X Y ≫ _ = _ ≫ mult i Y X
    rw [mult, mult, Category.assoc, Category.assoc, ← i.inv.naturality,
      Functor.LaxBraided.braided_assoc, BraidedCategory.braiding_naturality_assoc]

end

section
open Functor.LaxMonoidal

private def nerveF : Type ⥤ SSet.{0} where
  obj := E
  map f := EMap f
  map_id _ := EMap_id
  map_comp _ _ := rfl

private def point : 𝟙_ SSet.{0} ⟶ nerveF.obj (𝟙_ (Type)) where
  app t := ↾fun _ ↦ (word _ t).symm (fun _ ↦ PUnit.unit)
  naturality _ _ _ := by ext x : 3; exact (word _ _).injective rfl

private def zip (A B : Type) : nerveF.obj A ⊗ nerveF.obj B ⟶ nerveF.obj (A ⊗ B) where
  app t := ↾fun x ↦ (word _ t).symm (fun i ↦ (word A t x.1 i, word B t x.2 i))
  naturality _ _ _ := by ext x : 3; exact (word _ _).injective rfl

private local instance nerveLax : nerveF.LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom point zip
    (fun _ _ => by ext t x : 4; exact (word _ _).injective rfl)
    (fun _ _ _ => by ext t x : 4; exact (word _ _).injective rfl)
    (fun _ => by ext t x : 4; exact (word _ _).injective rfl)
    (fun _ => by ext t x : 4; exact (word _ _).injective rfl)
  braided _ _ := by ext t x : 4; exact (word _ _).injective rfl

private def coeffIso (A : Type) : (sigmaConst.obj M).obj A ≅ (ModuleCat.free R).obj A :=
  (coproductIsCoproduct (fun _ : A ↦ M)).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit R R A)

private lemma coeffIso_ι (A : Type) (x : A) :
    Sigma.ι (fun _ : A ↦ M) x ≫ (coeffIso R A).hom =
      ModuleCat.ofHom (Finsupp.lsingle x) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct (fun _ : A ↦ M))
    (ModuleCat.finsuppCoconeIsColimit R R A) ⟨x⟩

private def linearize : sigmaConst.obj M ≅ ModuleCat.free R :=
  NatIso.ofComponents (coeffIso R) (by
    intro A B f
    apply Sigma.hom_ext
    intro x
    dsimp only [sigmaConst_obj_map]
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, coeffIso_ι,
      ← Category.assoc, coeffIso_ι]
    ext : 2
    exact (ModuleCat.free_map_apply (R := R) f x).symm)

private local instance freeLax : (ModuleCat.free R).LaxBraided where
  braided A B := by
    apply (cancel_epi (Functor.Monoidal.μIso (ModuleCat.free R) A B).inv).mp
    apply ModuleCat.free_hom_ext
    intro z
    simp only [Functor.Monoidal.μIso_inv, ModuleCat.comp_apply, ModuleCat.free_δ_freeMk,
      ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.free_map_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply]
    rfl

private local instance coeffLax : (sigmaConst.obj M).LaxBraided := transfer (linearize R)

private def simplicialFree : Type ⥤ SimplicialObject (ModuleCat R) :=
  nerveF ⋙ (Functor.whiskeringRight _ _ _).obj (sigmaConst.obj M)

private local instance pointwiseLax :
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (sigmaConst.obj M)).LaxBraided where
  braided X Y := by
    ext t : 1
    exact Functor.LaxBraided.braided (F := sigmaConst.obj M) (X.obj t) (Y.obj t)

private local instance simplicialFreeLax : (simplicialFree R).LaxBraided :=
  inferInstanceAs (nerveF ⋙ (Functor.whiskeringRight _ _ _).obj (sigmaConst.obj M)).LaxBraided

section
open HomologicalComplex
variable {S : Type} [CommRing S] {X Y Z T : ChainComplex (ModuleCat S) ℕ}

private lemma map_pair (f : X ⟶ Z) (g : Y ⟶ T) {p q : ℕ} (x : X.X p) (y : Y.X q) :
    (f ⊗ₘ g).f (p+q) (ιTensorObj X Y p q _ rfl (x ⊗ₜ[S] y)) =
      ιTensorObj Z T p q _ rfl (f.f p x ⊗ₜ[S] g.f q y) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_tensorHom f g p q _ rfl)) (x ⊗ₜ[S] y)

private lemma left_zero (X : ChainComplex (ModuleCat S) ℕ) (y : X.X 0) :
    (λ_ X).hom.f 0 (ιTensorObj (𝟙_ _) X 0 0 0 rfl ((1 : S) ⊗ₜ[S] y)) = y := by
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_leftUnitor_hom_f X 0))
    ((1 : S) ⊗ₜ[S] y)).trans (one_smul S y)

private lemma left_eval (u : 𝟙_ _ ⟶ X) (m : X ⊗ Y ⟶ Y)
    (hu : (λ_ Y).hom = (u ▷ Y) ≫ m) (y : Y.X 0) :
    m.f 0 (ιTensorObj X Y 0 0 0 rfl (u.f 0 (1 : S) ⊗ₜ[S] y)) = y := by
  have h := left_zero Y y
  rw [hu, ← tensorHom_id, comp_f, ModuleCat.comp_apply] at h
  erw [map_pair u (𝟙 Y) (p := 0) (q := 0)] at h
  exact h

end

open HomologicalComplex
local notation "U" => (𝟙_ (SimplicialObject (ModuleCat R)))
local notation "πₙ" => PInftyToNormalizedMooreComplex

-- In bidegree (0,0) the only shuffle is the empty path, with sign +1.
-- Evaluating the left unit law here determines the Moore unit on 1.
private lemma shuffle_point (v : N[U].X 0) :
    ((normShuffle U U ≫ (normalizedMooreComplex _).map (λ_ U).hom).f 0)
      (ιTensorObj N[U] N[U] 0 0 0 rfl (v ⊗ₜ[R] (πₙ U).f 0 (1 : R))) = v := by
  have h : inclusionOfMooreComplexMap U ≫ πₙ U = 𝟙 _ := by
    apply (cancel_mono (inclusionOfMooreComplexMap U)).mp
    erw [Category.assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
      inclusionOfMooreComplexMap_comp_PInfty, Category.id_comp]
  let x : R := (inclusionOfMooreComplexMap U).f 0 v
  have hx : (πₙ U).f 0 x = v := by
    exact congrArg (fun f : N[U] ⟶ N[U] => f.f 0 v) h
  have ht := normShuffle_tmul U U (p := 0) (q := 0) (n := 0) rfl x (1 : R)
  let _ : Unique (Path 0 0 0) := ⟨⟨.nil⟩, fun s => by cases s; rfl⟩
  rw [Fintype.sum_unique] at ht
  have hs : (default : Path 0 0 0).sign = 1 := by generalize (default : Path 0 0 0) = s; cases s; rfl
  rw [hs, one_smul] at ht
  change _ = (πₙ (U ⊗ U)).f 0 (x ⊗ₜ[R] (1 : R)) at ht
  rw [hx] at ht
  erw [comp_f, ModuleCat.comp_apply, ht, ← ModuleCat.comp_apply, ← comp_f,
    ← PInftyToNormalizedMooreComplex_naturality, comp_f, ModuleCat.comp_apply]
  exact (congrArg (fun z : R => (πₙ U).f 0 z) (mul_one x)).trans hx

private lemma normUnit_one : (normUnit (ModuleCat R)).f 0 (1 : R) = (πₙ U).f 0 (1 : R) := by
  exact (shuffle_point R ((normUnit (ModuleCat R)).f 0 (1 : R))).symm.trans
    (left_eval _ _ (normShuffle_left_unit U) _)

private def comparison : translationChains R ≅
    simplicialFree R ⋙ normalizedMooreComplex (ModuleCat R) :=
  NatIso.ofComponents (fun A => normalizedChainIso R (E A))
    (fun f => normalizedChainIso_naturality R (EMap f))

/-- Transport the binary symmetric shuffle from Moore normalization. -/
@[instance_reducible] def translationLax : (translationChains R).LaxBraided :=
  transfer (comparison R)

private lemma coeff_one (A : Type) (a : A) :
    (Functor.LaxMonoidal.ε (sigmaConst.obj M) ≫
      (sigmaConst.obj M).map (↾fun _ : PUnit ↦ a)) (1 : R) =
      Sigma.ι (fun _ : A ↦ M) a (1 : R) := by
  apply (coeffIso R A).toLinearEquiv.injective
  change (linearize R).hom.app A _ = (coeffIso R A).hom _
  erw [← ModuleCat.comp_apply, Category.assoc, NatTrans.naturality,
    ← Category.assoc, ← ModuleCat.comp_apply, coeffIso_ι]
  change (((Functor.LaxMonoidal.ε (ModuleCat.free R) ≫ (linearize R).inv.app _) ≫
    (linearize R).hom.app _) ≫ _) (1 : R) = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, ModuleCat.comp_apply,
    ModuleCat.free_ε_one, ModuleCat.free_map_apply]
  rfl

private lemma vertex_unit (A : Type) (a : A) :
    ((Functor.LaxMonoidal.ε (simplicialFree R) ≫
      (simplicialFree R).map (↾fun _ : PUnit ↦ a)).app (Opposite.op ⦋0⦌)) (1 : R) =
      (E A).ιChainComplex (R := M) ((word _ _).symm (fun _ ↦ a)) (1 : R) := by
  let G := sigmaConst.obj M
  change ((Functor.LaxMonoidal.ε G ≫ G.map (point.app _)) ≫
    G.map ((EMap (fun _ : PUnit ↦ a)).app _)) (1 : R) = _
  erw [Category.assoc, ← G.map_comp]
  exact coeff_one R _ ((word _ _).symm (fun _ ↦ a))

/-- The transported unit at a vertex is the inclusion of that vertex. -/
theorem translation_unit (A : Type) (a : A) :
    letI := translationLax R
    Functor.LaxMonoidal.ε (translationChains R) ≫
      (translationChains R).map (↾fun _ : PUnit ↦ a) = includeVertex R a := by
  let F := simplicialFree R
  let G := normalizedMooreComplex (ModuleCat R)
  let i := comparison R
  let f : 𝟙_ (Type) ⟶ A := ↾fun _ ↦ a
  change (Functor.LaxMonoidal.ε (F ⋙ G) ≫ i.inv.app _) ≫ (translationChains R).map f = _
  apply (cancel_mono (i.hom.app A)).mp
  erw [Category.assoc, i.hom.naturality, Category.assoc, i.inv_hom_id_app_assoc]
  change (normUnit (ModuleCat R) ≫ G.map (Functor.LaxMonoidal.ε F)) ≫ G.map (F.map f) =
    includeVertex R a ≫ (normalizedChainIso R (E A)).hom
  erw [Category.assoc, ← G.map_comp]
  apply (ChainComplex.fromSingle₀Equiv _ _).injective
  erw [ChainComplex.fromSingle₀Equiv_apply, ChainComplex.fromSingle₀Equiv_apply, comp_f, comp_f,
    includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, vertex, simplex_iso]
  ext : 2
  erw [ModuleCat.comp_apply, normUnit_one, ← ModuleCat.comp_apply, ← comp_f,
    ← PInftyToNormalizedMooreComplex_naturality, comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply]
  exact congrArg (fun z => (πₙ (FreeModule R (E A))).f 0 z) (vertex_unit R A a)

/-- Pair words vertex by vertex and extend bilinearly. -/
def pairWords (A B : Type) :
    FreeModule R (E A) ⊗ FreeModule R (E B) ⟶ FreeModule R (E (A × B)) :=
  Functor.LaxMonoidal.μ (simplicialFree R) A B

/-- The binary tensorator, computed on Moore chains by the signed
Eilenberg–Zilber shuffle and the simplicial pairing. -/
theorem translation_μ (A B : Type) :
    letI := translationLax R
    Functor.LaxMonoidal.μ (translationChains R) A B ≫ (normalizedChainIso R (E (A × B))).hom =
      ((normalizedChainIso R (E A)).hom ⊗ₘ (normalizedChainIso R (E B)).hom) ≫
        normShuffle (FreeModule R (E A)) (FreeModule R (E B)) ≫
          (normalizedMooreComplex _).map (pairWords R A B) :=
  mult_hom (comparison R) A B

private lemma linearize_ι {A : Type} (x : A) :
    (linearize R).hom.app A (Sigma.ι (fun _ : A ↦ M) x (1 : R)) = ModuleCat.freeMk x := by
  erw [← ModuleCat.comp_apply, coeffIso_ι]
  rfl

private lemma coeff_pair {A B C : Type} (f : A ⊗ B ⟶ C) (x : A) (y : B) :
    (Functor.LaxMonoidal.μ (sigmaConst.obj M) A B ≫ (sigmaConst.obj M).map f)
        (Sigma.ι (fun _ : A ↦ M) x (1 : R) ⊗ₜ[R] Sigma.ι (fun _ : B ↦ M) y (1 : R)) =
      Sigma.ι (fun _ : C ↦ M) (f (x,y)) (1 : R) := by
  apply (coeffIso R C).toLinearEquiv.injective
  change (linearize R).hom.app C _ = (coeffIso R C).hom _
  erw [← ModuleCat.comp_apply, Category.assoc, NatTrans.naturality, mult_hom_assoc,
    ← ModuleCat.comp_apply, coeffIso_ι, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, linearize_ι R x, linearize_ι R y]
  change (Functor.LaxMonoidal.μ (ModuleCat.free R) A B ≫ (ModuleCat.free R).map f)
    (ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y) = ModuleCat.freeMk (f (x,y))
  rw [ModuleCat.comp_apply, ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.free_map_apply]

/-- On the generators the simplicial pairing zips two words of equal length. -/
theorem pairWords_ι (A B : Type) {n : ℕ} (x : (E A) _⦋n⦌) (y : (E B) _⦋n⦌) :
    (pairWords R A B).app (Opposite.op ⦋n⦌)
      ((E A).ιChainComplex (R := M) x (1 : R) ⊗ₜ[R] (E B).ιChainComplex (R := M) y (1 : R)) =
    (E (A × B)).ιChainComplex (R := M)
      ((word _ _).symm (fun i ↦ (word A _ x i, word B _ y i))) (1 : R) :=
  coeff_pair R ((zip A B).app (Opposite.op ⦋n⦌)) x y

end

/-- Paper: RS Proposition 2.16 and Remark 2.19, p. 9. The finite symmetric
shuffle on normalized chains of translation nerves. -/
@[expose] def canonicalLaxSymmetricShuffle : LaxSymmetricShuffle R :=
  letI := translationLax R
  finiteShuffle R (translation_unit R)

/-- The finite map uses the transported binary shuffle at each step. -/
theorem canonicalLaxSymmetricShuffle_μ {r : ℕ} (A : Type) (B : Fin r → Type) :
    letI := translationLax R
    (canonicalLaxSymmetricShuffle R).μ A B =
      (𝟙 _ ⊗ₘ shuffleFamily (translationChains R) B) ≫
        Functor.LaxMonoidal.μ (translationChains R) A _ :=
  letI := translationLax R
  finiteShuffle_μ R (translation_unit R) A B

/-- Differential compatibility in all degrees, including the empty family. -/
theorem canonicalLaxSymmetricShuffle_comm {r : ℕ} (A : Type) (B : Fin r → Type) (i j : ℕ) :
    ((canonicalLaxSymmetricShuffle R).μ A B).f i ≫ (N R (A × (∀ a, B a))).d i j =
      (N R A ⊗ many (fun a ↦ N R (B a))).d i j ≫
        ((canonicalLaxSymmetricShuffle R).μ A B).f j :=
  ((canonicalLaxSymmetricShuffle R).μ A B).comm i j

/-- Paper: RS Definition 2.11, p. 8, and Remark 2.19, p. 9.
The normalized Barratt–Eccles operad with the Eilenberg–Zilber shuffle. -/
@[expose] def BE : DGOperad (canonicalLaxSymmetricShuffle R).toTensorSymmetry :=
  operad (canonicalLaxSymmetricShuffle R)

/-- Each arity consists of the normalized chains of the permutation nerve. -/
theorem BE_obj (r : ℕ) : (BE R).obj r = BarrattEccles.BE R r := rfl

/-- The right action is the free permutation action of the regular basis. -/
theorem BE_action {r : ℕ} (g : Equiv.Perm (Fin r)) : (BE R).action g = dgAct R g :=
  operad_action (canonicalLaxSymmetricShuffle R) g

/-- In the free right group ring coordinates, the action is right
multiplication by the corresponding group element, in every degree. -/
theorem BE_action_regular {r n : ℕ} (g : Equiv.Perm (Fin r)) (v : ((BE R).obj r).X n)
    (t : Reps r n) :
    coordinates R r n (((BE R).action g).f n v) t =
      coordinates R r n v t * MonoidAlgebra.single g 1 :=
  coordinates_act R v g t

/-- Substitution in consecutive slots is the shuffle followed by the nerve
of block substitution. Equivariance and associativity are fields of `BE R`. -/
theorem BE_sub_slots {r : ℕ} (k : Fin r → ℕ) :
    (BE R).sub (slots k) =
      (canonicalLaxSymmetricShuffle R).μ (Equiv.Perm (Fin r))
        (fun i ↦ Equiv.Perm (Fin (k i))) ≫ SSet.normalizedChainComplexMap (γ k) M :=
  dgGamma_slots (canonicalLaxSymmetricShuffle R) k

/-- Augmentation to the commutative operad as a map of dg operads. -/
@[expose] def BE_augmentation :
    DGOperad.Hom (BE R) (comOperad (canonicalLaxSymmetricShuffle R)) :=
  augmentation (canonicalLaxSymmetricShuffle R)

/-- The augmentation is an aritywise quasi-isomorphism. -/
theorem BE_augmentation_quasiIso (r : ℕ) : QuasiIso ((BE_augmentation R).app r) :=
  augmentation_quasiIso (canonicalLaxSymmetricShuffle R) r

/-- The contraction to the identity permutation gives a chain homotopy
equivalence to a single copy of the coefficient ring in degree zero. -/
def BE_componentEquiv (r : ℕ) :
    HomotopyEquiv ((BE R).obj r) ((ChainComplex.single₀ (ModuleCat R)).obj M) :=
  (augmentationEquiv R r).trans (HomotopyEquiv.ofIso (comIso R).symm)

/-- The forward map is the operadic augmentation in point coordinates. -/
theorem BE_componentEquiv_hom (r : ℕ) :
    (BE_componentEquiv R r).hom = (BE_augmentation R).app r ≫ (comIso R).inv := by
  change (augmentationEquiv R r).hom ≫ _ = _
  rw [augmentationEquiv_hom]
  rfl

/-- The inverse includes the vertex of the identity permutation. -/
theorem BE_componentEquiv_inv (r : ℕ) :
    (BE_componentEquiv R r).inv = includeVertex R (1 : Equiv.Perm (Fin r)) := by
  change (comIso R).hom ≫ (augmentationEquiv R r).inv = _
  erw [comIso_hom, augmentationEquiv_inv, includeVertex_push]

open HomologicalComplex

/-- The augmentation identifies zeroth homology in every arity with `R`. -/
def BE_homologyZero (r : ℕ) : ((BE R).obj r).homology 0 ≅ M :=
  letI := (BE_componentEquiv R r).quasiIso_hom
  isoOfQuasiIsoAt (BE_componentEquiv R r).hom 0 ≪≫
    singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M

/-- Higher homology vanishes, also in arity zero. -/
theorem BE_homology_succ (r n : ℕ) : IsZero (((BE R).obj r).homology (n+1)) :=
  letI := (BE_componentEquiv R r).quasiIso_hom
  (isZero_single_obj_homology (ComplexShape.down ℕ) 0 M (n+1) (Nat.succ_ne_zero _)).of_iso
    (isoOfQuasiIsoAt (BE_componentEquiv R r).hom (n+1))

end Masullo.Complete.EInfinity
