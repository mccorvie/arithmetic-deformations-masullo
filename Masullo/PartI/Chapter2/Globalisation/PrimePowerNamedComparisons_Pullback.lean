module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Crystals
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Lists

/-!
# Pullback on completed affine presentations

Compute substitution directly on the F diagram, then take its double
limit. Scalar extension carries the corresponding stratification and
the comparison is monoidal. The tensor calculation uses generators
twice, once for each extension.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
open Masullo.Complete.Crystals

section BaseTensor
open FrameChange ModuleCat MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Simplicial TensorProduct
local notation "v(" f ")" => CommRingCat.Hom.hom (NatTrans.app f ⦋0⦌)
variable {A B C : SimplexCategory ⥤ CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)

private theorem tensorGen_ext {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) {M N : ModuleCat.{0} R} {Z : ModuleCat.{0} T}
    {a b : (extendScalars g).obj ((extendScalars f).obj (M ⊗ N)) ⟶ Z}
    (w : ∀ (x : M) (y : N), a (gen g (gen f (x ⊗ₜ[R] y))) = b (gen g (gen f (x ⊗ₜ[R] y)))) :
    a = b := by
  apply ((extendRestrictScalarsAdj g).homEquiv _ _).injective
  apply ((extendRestrictScalarsAdj f).homEquiv _ _).injective
  exact ModuleCat.MonoidalCategory.tensor_ext w

private theorem compDelta (h : f ≫ g = k) (M N : Strat A) :
    (compIso f g k h).hom.app (M ⊗ N) ≫ δ (bc k) M N =
    δ (bc f ⋙ bc g) M N ≫ ((compIso f g k h).hom.app M ⊗ₘ (compIso f g k h).hom.app N) := by
  apply Strat.Hom.ext
  apply tensorGen_ext v(f) v(g) (M := M.M) (N := N.M)
  intro x y
  have e := compIso_gen f g k h (M ⊗ N) (x ⊗ₜ[A.obj ⦋0⦌] y)
  have a := compIso_gen f g k h M x
  have b := compIso_gen f g k h N y
  let D := (extendScalars v(f))
  let K := (extendScalars v(k))
  have p := Step.map_gen v(g) (δ D M.M N.M) (gen v(f) (x ⊗ₜ[A.obj ⦋0⦌] y))
  exact (congrArg (δ K M.M N.M) e).trans ((congrArg₂
    (fun (z : K.obj M.M) (w : K.obj N.M) => z ⊗ₜ[C.obj ⦋0⦌] w) a b).symm.trans (congrArg
      (fun z => ((compIso f g k h).hom.app M ⊗ₘ (compIso f g k h).hom.app N).hom
        (δ (extendScalars v(g)) (D.obj M.M) (D.obj N.M) z)) p.symm))

private theorem compUnit (h : f ≫ g = k) :
    ε (bc f ⋙ bc g) ≫ (compIso f g k h).hom.app (𝟙_ _) = ε (bc k) := by
  apply Strat.Hom.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let D := extendScalars v(f)
  have w := Step.map_gen v(g) (ε D) (1 : B.obj ⦋0⦌)
  exact (congrArg ((compIso f g k h).hom.app (𝟙_ _)).hom w).trans
    (compIso_gen f g k h (𝟙_ _) (1 : A.obj ⦋0⦌))

private theorem comp_monoidal (h : f ≫ g = k) : NatTrans.IsMonoidal (compIso f g k h).hom where
  unit := compUnit f g k h
  tensor X Y := by
    rw [← cancel_mono (δ (bc k) X Y), Category.assoc, compDelta, Functor.Monoidal.μ_δ_assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end BaseTensor
section ListPullbacks

open Presented FrameChange
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
variable {P Q T : Presented}

@[expose] def levelsF (P : Presented) : Shape ⥤ CommRingCat.{0} :=
  (chartLevelsF _).obj (listLabel P.ring P.list)

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Evaluate
the substitution in the two-object diagram of F chart rings. -/
@[expose] def substModF (f : P ⟶ Q) : levelsF P ⟶ levelsF Q where
  app t := ((chartLevelsF _).map (arrow f)).app t
  naturality _ _ g := ((chartLevelsF _).map (arrow f)).naturality g

@[expose] def atOrdersF (f : P ⟶ Q) : atListF P.ring P.list ⟶ atListF Q.ring Q.list :=
  (flipFunctor _ _ _).map (Functor.curry.map (substModF f))

theorem atOrdersF_change (f : P ⟶ Q) :
    atOrders f ≫ (atListChange Q.ring Q.list).hom =
      (atListChange P.ring P.list).hom ≫ atOrdersF f := by
  refine NatTrans.ext (funext fun sr => NatTrans.ext (funext fun a => ?_))
  exact NatTrans.congr_app ((chartLevelsChange _).hom.naturality (arrow f)) (a, sr)

/-- The substitution on the double limit of the F nerve. -/
@[expose] def substLimitF (f : P ⟶ Q) : listNerveF P.ring P.list ⟶ listNerveF Q.ring Q.list :=
  lim.map (atOrdersF f)

private theorem limit_grid {C : Type*} [Category* C] {X Y X' Y' A B A' B' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X ⟶ X') (j : Y ⟶ Y')
    (p : X ⟶ A) (q : Y ⟶ B) (p' : X' ⟶ A') (q' : Y' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (s : A ⟶ B) (t : A' ⟶ B')
    (hi : i ≫ p' = p ≫ a) (hj : j ≫ q' = q ≫ b) (hs : f ≫ q = p ≫ s)
    (ht : g ≫ q' = p' ≫ t) (h : s ≫ b = a ≫ t) :
    (f ≫ j) ≫ q' = (i ≫ g) ≫ q' := by
  rw [Category.assoc, hj, ← Category.assoc, hs, Category.assoc, h,
    Category.assoc i, ht, ← Category.assoc i, hi, Category.assoc]

theorem substLimitF_change (f : P ⟶ Q) :
    substLimit f ≫ (listNerveChange Q.ring Q.list).hom =
      (listNerveChange P.ring P.list).hom ≫ substLimitF f := by
  apply limit.hom_ext
  rintro ⟨⟨s⟩, ⟨r⟩⟩
  have w := NatTrans.congr_app (atOrdersF_change f) (op s, op r)
  rw [NatTrans.comp_app, NatTrans.comp_app] at w
  exact limit_grid (substLimit f) (substLimitF f) (listNerveChange P.ring P.list).hom
    (listNerveChange Q.ring Q.list).hom (listProjection P.ring P.list s r)
    (listProjection Q.ring Q.list s r) (limit.π (atListF P.ring P.list) (op s, op r))
    (limit.π (atListF Q.ring Q.list) (op s, op r))
    ((atListChange P.ring P.list).hom.app (op s, op r)) ((atListChange Q.ring Q.list).hom.app (op s, op r))
    ((atOrders f).app (op s, op r)) ((atOrdersF f).app (op s, op r))
    (listNerveChange_proj P.ring P.list s r) (listNerveChange_proj Q.ring Q.list s r)
    (substLimit_proj f s r) (limit.map_π (atOrdersF f) (op s, op r)) w

theorem substLimitF_id (P : Presented) : substLimitF (𝟙 P) = 𝟙 _ := by
  rw [← cancel_epi (listNerveChange P.ring P.list).hom, ← substLimitF_change, substLimit_id,
    Category.id_comp, Category.comp_id]

theorem substLimitF_comp (f : P ⟶ Q) (g : Q ⟶ T) :
    substLimitF (f ≫ g) = substLimitF f ≫ substLimitF g := by
  rw [← cancel_epi (listNerveChange P.ring P.list).hom, ← substLimitF_change, substLimit_comp,
    Category.assoc, substLimitF_change g, ← Category.assoc, substLimitF_change f, Category.assoc]

/-- Pullback of completed F stratifications uses the actual substitution
on the F coefficient rings. -/
@[expose] def pullStratF (f : P ⟶ Q) :
    Strat (listNerveF P.ring P.list) ⥤ Strat (listNerveF Q.ring Q.list) :=
  bc (substLimitF f)

local instance pullStratB_braided (f : P ⟶ Q) : (pullStrat f).Braided :=
  inferInstanceAs (bc (substLimit f)).Braided

instance pullStratF_braided (f : P ⟶ Q) : (pullStratF f).Braided :=
  inferInstanceAs (bc (substLimitF f)).Braided

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Compare the two
scalar extensions on the module and on the stratification edge. -/
def pullStratF_change (f : P ⟶ Q) :
    pullStrat f ⋙ bc (listNerveChange Q.ring Q.list).hom ≅
      bc (listNerveChange P.ring P.list).hom ⋙ pullStratF f :=
  compIso (substLimit f) _ _ (substLimitF_change f) ≪≫
    (compIso _ (substLimitF f) _ rfl).symm

private theorem bc_square_monoidal {A B C D : SimplexCategory ⥤ CommRingCat.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (i : A ⟶ C) (j : C ⟶ D) (h : f ≫ g = i ≫ j) :
    NatTrans.IsMonoidal ((compIso f g _ h).hom ≫ (compIso i j _ rfl).inv) := by
  have := comp_monoidal f g _ h
  have := comp_monoidal i j _ rfl
  infer_instance

/-- The comparison on completed stratifications intertwines the
tensor and unit constraints of pullback on both nerves. -/
theorem pullStratF_change_monoidal (f : P ⟶ Q) :
    NatTrans.IsMonoidal (pullStratF_change f).hom :=
  bc_square_monoidal (substLimit f) _ _ (substLimitF f) (substLimitF_change f)

end ListPullbacks

end Masullo.Complete.Globalisation
