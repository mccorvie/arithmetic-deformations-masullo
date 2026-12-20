module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Nerve
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Vertical

/-! # First-order maps from doubled simplices

Increase precision by one so that both copies lift into the first-order
thickening. The difference of the two evaluations defines a natural map
to the module of PD differentials.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory CategoryTheory.Limits Opposite Crystalline AlgebraicGeometry OrderDual
open FactorialTower TransportTests AffineEvaluation ADIV.ChartDescent ADIV.FibreConnection
open ADIV.AllOrders ADIV.CompletionBridge
open scoped TensorProduct Pointwise
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice)
local notation "S₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ
attribute [local instance] ft

variable (F : (IsFacCrystal f N k).FullSubcategory)

open Double

variable {i j : (Chart f × SimplexCategory) × ℕᵒᵈ}

@[expose] public def dbl : (Pairs) ⥤ (Pairs) := (𝟭 (Chart f)).prod Double.pair

@[expose] public def inc (s : WalkingPair) : 𝟭 (Pairs) ⟶ dbl f where
  app c := (𝟙 _,incl c.2 s)
  naturality _ _ g := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((side s).naturality g.2)

@[expose] public def up : ℕᵒᵈ ⥤ ℕᵒᵈ where
  obj n := toDual (ofDual n + 1)
  map g := homOfLE (Nat.succ_le_succ (leOfHom g))

@[expose] public def next : (Grid) ⥤ (Grid) := (𝟭 (Pairs)).prod up

@[expose] public def double : (Grid) ⥤ (Grid) := (dbl f).prod up

@[expose] public def down (i : Grid) : (next f).obj i ⟶ i :=
  (𝟙 _,homOfLE (Nat.le_succ _))

@[expose] public def insert (s : WalkingPair) (i : Grid) :
    (next f).obj i ⟶ (double f).obj i := ((inc f s).app i.1,𝟙 _)

public theorem insert_comm (s : WalkingPair) (g : i ⟶ j) :
    insert f s i ≫ (double f).map g = (next f).map g ≫ insert f s j :=
  Prod.ext ((inc f s).naturality g.1).symm (Subsingleton.elim _ _)

public theorem down_comm (g : i ⟶ j) :
    down f i ≫ g = (next f).map g ≫ down f j :=
  Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Subsingleton.elim _ _)

private theorem higher {R : DividedPowerRing.{u}} {S : CrisBase R} [Algebra.FiniteType R S.R]
    (Z : Cris S) (n : ℕ) (hz : Slot.Bound Z n) : Slot.Bound Z.firstOrder (n+1) := by
  let m : ℕ+ := ⟨(n+1).factorial,Nat.factorial_pos _⟩
  have h := Z.principalParts_bound m n.succPNat hz
  change ((n+1).factorial : Z.firstOrder.B) • Z.firstOrder.B.dividedPowers.pdFiltration (n+1+1) = ⊥ at h
  change ((n+1+1).factorial : Z.firstOrder.B) • Z.firstOrder.B.dividedPowers.pdFiltration (n+1+1) = ⊥
  rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, h, Submodule.smul_bot']

private def slots (i : Grid) (v : i.1.1.Variables (two i.1.2).len) :
    (T f i).firstOrder.B :=
  both i.1.2 (fun s j => (face (T f i) s).hom
    (var i.1.1 i.1.2 (ofDual i.2) (j,v.2))) v.1

private theorem slots_incl (i : Grid) (s : WalkingPair) (v : i.1.1.Variables i.1.2.len) :
    slots f i ((incl i.1.2 s).toOrderHom v.1, v.2) =
      (face (T f i) s).hom (var i.1.1 i.1.2 (ofDual i.2) v) :=
  both_incl i.1.2 (fun s j => (face (T f i) s).hom
    (var i.1.1 i.1.2 (ofDual i.2) (j,v.2))) s v.1

private theorem jet_exists (i : Grid) :
    ∃ a : T f ((double f).obj i) ⟶ (T f i).firstOrder, ∀ v,
      a.hom (var i.1.1 (two i.1.2) (ofDual i.2+1) v) = slots f i v := by
  apply lifts i.1.1 (two i.1.2) _ _ (higher _ _ (bound_obj i.1.1 i.1.2 (ofDual i.2))) (slots f i)
  rintro ⟨j,v⟩
  obtain ⟨s,k,rfl⟩ := cases_incl i.1.2 j
  exact (congrArg (T f i).firstOrder.augmentation (slots_incl f i s (k,v))).trans
    ((AlgHom.congr_fun (face (T f i) s).over _).trans (var_aug _ _ _ _))

public def jet (i : Grid) : T f ((double f).obj i) ⟶ (T f i).firstOrder :=
  (jet_exists f i).choose

public theorem jet_var (i : Grid) (s : WalkingPair) (v : i.1.1.Variables i.1.2.len) :
    (jet f i).hom (var i.1.1 (two i.1.2) (ofDual i.2+1) ((incl i.1.2 s).toOrderHom v.1,v.2)) =
      (face (T f i) s).hom (var i.1.1 i.1.2 (ofDual i.2) v) :=
  ((jet_exists f i).choose_spec _).trans (slots_incl f i s v)

public theorem jet_incl (i : Grid) (s : WalkingPair) :
    sub i.1.1 (incl i.1.2 s) (le_refl (ofDual i.2+1)) ≫ jet f i =
      sub i.1.1 (𝟙 i.1.2) (Nat.le_succ (ofDual i.2)) ≫ face (T f i) s := by
  apply ext_obj i.1.1 i.1.2
  intro v
  exact (congrArg (jet f i).hom (sub_var i.1.1 (incl i.1.2 s) (le_refl _) v)).trans
    ((jet_var f i s v).trans
      (congrArg (face (T f i) s).hom (sub_var i.1.1 (𝟙 i.1.2) (Nat.le_succ _) v)).symm)

public theorem jet_ring (i : Grid) (s : WalkingPair) (x) :
    (jet f i).hom (ring f (insert f s i) x) = (face (T f i) s).hom (ring f (down f i) x) := by
  have h := congrArg (fun u : T f ((next f).obj i) ⟶ (T f i).firstOrder => u.hom x) (jet_incl f i s)
  exact (congrArg (jet f i).hom (RingHom.congr_fun (fixed_ring f (C := i.1.1)
    (incl i.1.2 s) (le_refl (ofDual i.2+1))) x)).trans
      (h.trans (congrArg (face (T f i) s).hom (RingHom.congr_fun (fixed_ring f (C := i.1.1)
        (𝟙 i.1.2) (Nat.le_succ (ofDual i.2))) x)).symm)

@[expose] public def fold (i : Grid) : T f ((double f).obj i) ⟶ T f i := jet f i ≫ FactorialForms.diag _

public theorem fold_incl (i : Grid) (s : WalkingPair) :
    sub i.1.1 (incl i.1.2 s) (le_refl (ofDual i.2+1)) ≫ fold f i =
      sub i.1.1 (𝟙 i.1.2) (Nat.le_succ (ofDual i.2)) := by
  erw [fold, ← Category.assoc, jet_incl]
  have h : face (T f i) s ≫ FactorialForms.diag (T f i) = 𝟙 (T f i) := by
    apply Cris.Hom.ext
    refine AlgHom.ext fun x => ?_
    exact (FactorialForms.diag_eq (T f i) _).trans (congrArg Prod.fst (FactorialForms.coord _ s x))
  exact (congrArg (_ ≫ ·) h).trans (Category.comp_id _)

public theorem jet_natural (g : i ⟶ j)
    (p : (T f i).firstOrder.B →+* (T f j).firstOrder.B)
    (hp : (T f i).firstOrder.B.dividedPowers.IsDPMorphism (T f j).firstOrder.B.dividedPowers p)
    (he : ∀ s b, p ((face (T f i) s).hom b) = (face (T f j) s).hom (ring f g b)) (x) :
    p ((jet f i).hom x) = (jet f j).hom (ring f ((double f).map g) x) := by
  have h : p.comp (jet f i).hom.toRingHom =
      (jet f j).hom.toRingHom.comp (ring f ((double f).map g)) := by
    refine ext_q i.1.1 (two i.1.2) (n := ofDual i.2+1) (Z := (T f j).firstOrder.B)
      (hp.comp _ (jet f i).pd) ((jet f j).pd.comp _ (on_generators f ((double f).map g)).1) ?_ ?_
    · intro z
      refine (congrArg p ((jet f i).hom.commutes z)).trans (Eq.trans ?_
        ((congrArg (jet f j).hom ((on_generators f ((double f).map g)).2.1 z)).trans
          ((jet f j).hom.commutes z)).symm)
      exact (congrArg p ((face (T f i) .left).hom.commutes z).symm).trans
        ((he _ _).trans ((congrArg (face (T f j) .left).hom (alg f g |>.commutes z)).trans
          ((face (T f j) .left).hom.commutes z)))
    · rintro ⟨u,v⟩
      obtain ⟨s,k,rfl⟩ := cases_incl i.1.2 u
      refine (congrArg p (jet_var f i s (k,v))).trans ((he _ _).trans ?_)
      refine (congrArg (face (T f j) s).hom ((on_generators f g).2.2 (k,v))).trans ?_
      symm
      refine (congrArg (jet f j).hom ((on_generators f ((double f).map g)).2.2
        ((incl i.1.2 s).toOrderHom k,v))).trans ?_
      exact (congrArg (fun z => (jet f j).hom (var j.1.1 (two j.1.2) (ofDual j.2+1)
        (z,⟨g.1.1.base.left.unop v.val, g.1.1.labels _ v.property⟩))) (twice_incl g.1.2 s k)).trans
          (jet_var f j s (Chart.substitute g.1.1 g.1.2 (k,v)))
  exact RingHom.congr_fun h x

@[expose] public def component (i : Grid) (x : (T f ((double f).obj i)).B) :=
  ((T f i).exists_principalParts_coordinates.choose ((jet f i).hom x)).2

public theorem natural (g : i ⟶ j)
    (τ : (T f i).Omega →ₛₗ[ring f g] (T f j).Omega)
    (ht : ∀ x, τ ((T f i).d x) = (T f j).d (ring f g x)) (x) :
    ring f g ((fold f i).hom x) = (fold f j).hom (ring f ((double f).map g) x) ∧
    τ (component f i x) = component f j (ring f ((double f).map g) x) := by
  obtain ⟨p,hp,hc,he⟩ := FactorialForms.jet (X := T f i) (Y := T f j) (ring f g)
    (on_generators f g).1 τ ht
  have h := (hc ((jet f i).hom x)).symm.trans
    (congrArg (T f j).exists_principalParts_coordinates.choose (jet_natural f g p hp he x))
  exact ⟨(congrArg (ring f g) (FactorialForms.diag_eq (T f i) ((jet f i).hom x))).trans
    ((congrArg Prod.fst h).trans (FactorialForms.diag_eq _ _).symm),congrArg Prod.snd h⟩

end Masullo.PartII.Chapter2.PDNerve
