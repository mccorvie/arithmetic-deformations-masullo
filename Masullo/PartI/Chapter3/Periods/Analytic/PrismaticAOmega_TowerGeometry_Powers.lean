module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Functions
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Finite Čech powers commute with cofiltered limits

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6.
Compute the products in the site and verify their universal property
in the ambient slice. No closure under arbitrary fibre products is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

section Powers

variable {D : Type 1} [Category.{0} D] {I : Type} [SmallCategory I]
local notation "copies" X:max n:max => fun _ : Fin (n + 1) => X

/-- Transition map on the chosen nonempty power in a slice. -/
@[expose] def powerMap {X Y : D} (f : X ⟶ Y) (n : ℕ)
    [HasProduct (copies X n)] [HasProduct (copies Y n)] :
    ∏ᶜ (copies X n) ⟶ ∏ᶜ (copies Y n) :=
  Limits.Pi.map (fun _ => f)

theorem powerMap_proj {X Y : D} (f : X ⟶ Y) (n : ℕ)
    [HasProduct (copies X n)] [HasProduct (copies Y n)] (j : Fin (n+1)) :
    powerMap f n ≫ Pi.π (copies Y n) j = Pi.π (copies X n) j ≫ f :=
  Pi.map_π _ _

variable (F : I ⥤ D) (n : ℕ) [∀ i, HasProduct (copies (F.obj i) n)]

/-- Diagram of chosen powers, using the given products only. -/
@[expose] def powers : I ⥤ D where
  obj i := ∏ᶜ (copies (F.obj i) n)
  map f := powerMap (F.map f) n
  map_id i := by
    apply Pi.hom_ext
    intro j
    rw [powerMap_proj, F.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, powerMap_proj, powerMap_proj, ← Category.assoc, powerMap_proj,
      Category.assoc, F.map_comp]

variable (c : Cone F) [HasProduct (copies c.pt n)]

/-- The projections from the power of the limiting object. -/
@[expose] def powersCone : Cone (powers F n) where
  pt := ∏ᶜ (copies c.pt n)
  π := { app i := powerMap (X := c.pt) (c.π.app i) n
         naturality := by
           intro i k f
           erw [Functor.const_obj_map, Category.id_comp]
           apply Pi.hom_ext
           intro j
           change powerMap (X := c.pt) (c.π.app k) n ≫ _ =
             (powerMap (X := c.pt) (c.π.app i) n ≫ powerMap (F.map f) n) ≫ _
           rw [Category.assoc, powerMap_proj, powerMap_proj, ← Category.assoc, powerMap_proj,
             Category.assoc, c.w] }

variable {W : Type 1} [Category.{0} W] (H : D ⥤ W)

private theorem mapped_proj {X Y : D} (f : X ⟶ Y)
    [HasProduct (copies X n)] [HasProduct (copies Y n)] (j : Fin (n+1)) :
    H.map (powerMap f n) ≫ H.map (Pi.π (copies Y n) j) =
      H.map (Pi.π (copies X n) j) ≫ H.map f := by
  rw [← H.map_comp, powerMap_proj, H.map_comp]

private def coordCone (s : Cone (powers F n ⋙ H)) (j : Fin (n+1)) : Cone (F ⋙ H) where
  pt := s.pt
  π := { app i := s.π.app i ≫ H.map (Pi.π (copies (F.obj i) n) j)
         naturality := by
           intro i k f
           erw [Functor.const_obj_map, Category.id_comp, Category.assoc, ← mapped_proj,
             ← Category.assoc]
           exact congrArg (· ≫ H.map (Pi.π (copies (F.obj k) n) j)) (s.w f).symm }

private def limitPowers (hc : IsLimit (H.mapCone c))
    (h : ∀ i, IsLimit (Fan.mk _ fun j => H.map (Pi.π (copies (F.obj i) n) j)))
    (ht : IsLimit (Fan.mk _ fun j => H.map (Pi.π (copies c.pt n) j))) :
    IsLimit (H.mapCone (powersCone F n c)) := by
  apply IsLimit.ofExistsUnique
  intro s
  let a (j : Fin (n+1)) := hc.lift (coordCone F n H s j)
  refine ⟨Fan.IsLimit.lift ht a, ?_, ?_⟩
  · intro i
    apply Fan.IsLimit.hom_ext (h i)
    intro j
    erw [Category.assoc, mapped_proj, ← Category.assoc, Fan.IsLimit.fac ht a j]
    exact hc.fac (coordCone F n H s j) i
  · intro m hm
    apply Fan.IsLimit.hom_ext ht
    intro j
    erw [Fan.IsLimit.fac ht a j]
    apply hc.uniq (coordCone F n H s j)
    intro i
    erw [Category.assoc, ← mapped_proj, ← Category.assoc, hm i]
    rfl

end Powers

section Site

open MorphismProperty
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
attribute [local instance] finite_change

local notation "T" => FiniteEtaleTower S
local notation "copies" X:max n:max => fun _ : Fin (n + 1) => X

private theorem ambientFan {U : Pro C} (X : Over U) (hx : T X.hom) (n : ℕ) :
    ∃ t : Fan (copies X n), Nonempty (IsLimit t) ∧ T t.pt.hom := by
  induction n with
  | zero =>
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact ⟨_, ⟨(limitConeOfUnique (copies X 0)).isLimit⟩, hx⟩
  | succ n ih =>
    obtain ⟨t, ⟨ht⟩, hh⟩ := ih
    let sq := IsPullback.of_hasPullback X.hom t.pt.hom
    have he := (T).pullback_fst X.hom t.pt.hom hh
    refine ⟨_, ⟨extendFanIsLimit (copies X (n+1)) ht
      sq.isLimit.pullbackConeEquivBinaryFanFunctor⟩, ?_⟩
    exact (Tower.blocks (Tower.step S.transition.op)).comp_mem _ _ hx he

variable {U : (objects S).FullSubcategory}
local notation "H" => Over.post (X := U) (ObjectProperty.ι (objects S))

private def ambientProduct (X : Over U) (hx : T X.hom.hom) (n : ℕ)
    [HasProduct (copies X n)] (G : FibreProducts S) :
    IsLimit (Fan.mk _ fun j => (H).map (Pi.π (copies X n) j)) := by
  apply Classical.choice
  obtain ⟨t, ⟨ht⟩, hh⟩ := ambientFan S ((H).obj X) hx n
  let A : (objects S).FullSubcategory :=
    ⟨_, G.closure.mem S _ (finite_pro S hh) U.property⟩
  let B : Over U := Over.mk (ObjectProperty.homMk t.pt.hom : A ⟶ U)
  let K := Discrete.functor (copies X n)
  let e : K ⋙ H ≅ Discrete.functor (copies ((H).obj X) n) := Discrete.natIsoFunctor
  have hl := (IsLimit.postcomposeHomEquiv e.symm t).symm ht
  let : CreatesLimit K (H) := createsLimitOfFullyFaithfulOfIso' hl B (Iso.refl _)
  refine ⟨?_⟩
  exact Fan.isLimitMapConeEquiv (H) _ _ (isLimitOfPreserves (H) (productIsProduct _))

variable {I : Type} [SmallCategory I] [IsCofiltered I]
  {F : I ⥤ Over U} {c : Cone F}

/-- For arbitrary arrows over U it suffices that the chosen powers
at the stages and the limit are products in the ambient slice. -/
def powerIsColimitOfFans (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) [Fact p.Prime]
    (hc : IsLimit ((H).mapCone c)) (n : ℕ)
    [∀ i, HasProduct (copies (F.obj i) n)] [HasProduct (copies c.pt n)]
    (h : ∀ i, IsLimit (Fan.mk _ fun j => (H).map (Pi.π (copies (F.obj i) n) j)))
    (ht : IsLimit (Fan.mk _ fun j => (H).map (Pi.π (copies c.pt n) j))) :
    IsColimit ((modPresheaf S Γ p).mapCocone
      ((Over.forget U).mapCone (powersCone F n c)).op) :=
  have := IsCofiltered.isConnected I
  modIsColimit Γ S p (isLimitOfPreserves (Over.forget U.obj)
    (limitPowers F n c (H) hc h ht))

/-- The actual ring of residue functions on the Čech power is the colimit
along restriction to the limit, in every degree including zero. -/
def powerIsColimit (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) [Fact p.Prime]
    (G : FibreProducts S) (hc : IsLimit ((H).mapCone c))
    (h : ∀ i, T (F.obj i).hom.hom) (ht : T c.pt.hom.hom) (n : ℕ)
    [∀ i, HasProduct (copies (F.obj i) n)] [HasProduct (copies c.pt n)] :
    IsColimit ((modPresheaf S Γ p).mapCocone
      ((Over.forget U).mapCone (powersCone F n c)).op) :=
  powerIsColimitOfFans S Γ p hc n (fun i => ambientProduct S _ (h i) n G)
    (ambientProduct S _ ht n G)

end Site

section Singleton

variable {D : Type 1} [Category.{0} D] {U : D}
local notation "copies" X:max n:max => fun _ : Fin (n + 1) => X
local notation "A" X:max n:max => ∏ᶜ (copies X n)
local notation "k₀" => fun _ => PUnit.unit

local instance singleProducts (Z : Over U) [h : ∀ n : ℕ, HasProduct (copies Z n)]
    (n : ℕ) (i : Fin (n+1) → (PreZeroHypercover.singleton.{1} Z.hom).I₀) :
    HasProduct (fun j => Over.mk ((PreZeroHypercover.singleton.{1} Z.hom).f (i j))) :=
  h n

variable (P : Dᵒᵖ ⥤ AddCommGrpCat.{1})
  (X : Over U) [∀ n : ℕ, HasProduct (copies X n)]

/-- The unique component of a singleton cochain. -/
@[expose] def value (n : ℕ) :
    (cechComplex (PreZeroHypercover.singleton.{1} X.hom) P).X n ⟶ P.obj (op (A X n).left) :=
  Pi.π (cochainFactor (PreZeroHypercover.singleton.{1} X.hom) P n) (k₀)

theorem value_bijective (n : ℕ) : Function.Bijective (value P X n) := by
  constructor
  · intro x y h
    apply cochain_ext
    intro k
    have e : k = fun _ => PUnit.unit := funext fun _ => rfl
    subst k
    exact h
  · intro x
    obtain ⟨z, hz⟩ := cochain_exists (PreZeroHypercover.singleton.{1} X.hom) P n (fun _ => x)
    exact ⟨z, hz (k₀)⟩

variable {X} {Y : Over U} [∀ n : ℕ, HasProduct (copies Y n)]

/-- On a power, restriction respects multiplication by any section
on the base. In particular this applies to the mod-p presheaf. -/
theorem powerMap_scalar (R : Dᵒᵖ ⥤ CommRingCat.{1}) (f : X ⟶ Y) (n : ℕ)
    (a : R.obj (op U)) (z : R.obj (op (A Y n).left)) :
    R.map (powerMap f n).left.op (R.map (A Y n).hom.op a * z) =
      R.map (A X n).hom.op a * R.map (powerMap f n).left.op z := by
  rw [map_mul, ← R.map_comp_apply, ← op_comp, Over.w]

/-- Pull a cochain on Y back to X. -/
def pull (f : X ⟶ Y) (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} Y.hom) P).X n) :
    (cechComplex (PreZeroHypercover.singleton.{1} X.hom) P).X n :=
  ((value_bijective P X n).surjective
    (P.map (powerMap f n).left.op (value P Y n s))).choose

theorem value_pull (f : X ⟶ Y) (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} Y.hom) P).X n) :
    value P X n (pull P f n s) =
      P.map (powerMap f n).left.op (value P Y n s) :=
  ((value_bijective P X n).surjective _).choose_spec

private def omitAt (X : Over U) [∀ n : ℕ, HasProduct (copies X n)]
    (n : ℕ) (i : Fin (n+2)) : (A X (n+1)) ⟶ (A X n) :=
  Pi.lift (fun j => Pi.π (copies X (n+1)) (i.succAbove j))

theorem face_map (f : X ⟶ Y) (n : ℕ) (i : Fin (n+2)) :
    (powerMap f (n+1)).left ≫ Amitsur.omitFace (PreZeroHypercover.singleton.{1} Y.hom) (k₀) i =
      Amitsur.omitFace (PreZeroHypercover.singleton.{1} X.hom) (k₀) i ≫ (powerMap f n).left := by
  suffices he : powerMap f (n+1) ≫ omitAt Y n i = omitAt X n i ≫ powerMap f n from
    congrArg (fun t => Over.Hom.left t) he
  apply Pi.hom_ext
  intro j
  unfold omitAt
  rw [Category.assoc, Pi.lift_comp_π, powerMap_proj, Category.assoc, powerMap_proj,
    ← Category.assoc, Pi.lift_comp_π]

private theorem value_d (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} X.hom) P).X n) :
    value P X (n+1) ((cechComplex (PreZeroHypercover.singleton.{1} X.hom) P).d n (n+1) s) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
        P.map (Amitsur.omitFace (PreZeroHypercover.singleton.{1} X.hom) (k₀) i).op (value P X n s) :=
  Amitsur.differential_apply (PreZeroHypercover.singleton.{1} X.hom) P n (k₀) s

theorem pull_d (f : X ⟶ Y) (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} Y.hom) P).X n) :
    (cechComplex (PreZeroHypercover.singleton.{1} X.hom) P).d n (n+1) (pull P f n s) =
      pull P f (n+1) ((cechComplex (PreZeroHypercover.singleton.{1} Y.hom) P).d n (n+1) s) := by
  apply (value_bijective P X _).injective
  rw [value_d, value_pull, value_pull, value_d]
  let u := (P.map (powerMap f (n+1)).left.op).hom
  erw [map_sum u]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_zsmul u, ← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp, face_map]
  rfl

theorem pull_action (φ : P ⟶ P) (f : X ⟶ Y) (n : ℕ)
    (s : (cechComplex (PreZeroHypercover.singleton.{1} Y.hom) P).X n) :
    pull P f n (cochainMap (PreZeroHypercover.singleton.{1} Y.hom) φ n s) =
      cochainMap (PreZeroHypercover.singleton.{1} X.hom) φ n (pull P f n s) := by
  apply (value_bijective P X _).injective
  rw [value_pull, show value P Y n (cochainMap (PreZeroHypercover.singleton.{1} Y.hom) φ n s) =
    φ.app _ (value P Y n s) from cochainMap_apply (PreZeroHypercover.singleton.{1} Y.hom) φ n (k₀) s]
  refine Eq.trans ?_
    (cochainMap_apply (PreZeroHypercover.singleton.{1} X.hom) φ n (k₀) (pull P f n s)).symm
  exact (φ.naturality_apply _ _).symm.trans
    (congrArg (φ.app _) (value_pull P f n s).symm)

private theorem value_restrict (x : P.obj (op U)) :
    value P X 0 (restrictCochain (PreZeroHypercover.singleton.{1} X.hom) P x) = P.map (A X 0).hom.op x := by
  unfold value restrictCochain
  erw [familyToCochain_π]
  have h := P.map_comp X.hom.op
    (Amitsur.projection (PreZeroHypercover.singleton.{1} X.hom) (fun _ : Fin 1 => PUnit.unit) 0).op
  erw [← op_comp, Amitsur.projection_w] at h
  exact ConcreteCategory.congr_hom h.symm x

theorem pull_restrict (f : X ⟶ Y) (x : P.obj (op U)) :
    pull P f 0 (restrictCochain (PreZeroHypercover.singleton.{1} Y.hom) P x) =
      restrictCochain (PreZeroHypercover.singleton.{1} X.hom) P x := by
  apply (value_bijective P X _).injective
  rw [value_pull, value_restrict, value_restrict, ← P.map_comp_apply, ← op_comp, Over.w]

theorem pull_comp {Z : Over U} [∀ n : ℕ, HasProduct (copies Z n)]
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : (cechComplex (PreZeroHypercover.singleton.{1} Z.hom) P).X n) :
    pull P f n (pull P g n x) = pull P (f ≫ g) n x := by
  have he : powerMap (f ≫ g) n = powerMap f n ≫ powerMap g n := by
    apply Pi.hom_ext
    intro j
    rw [powerMap_proj, Category.assoc, powerMap_proj, ← Category.assoc (powerMap f n),
      powerMap_proj, Category.assoc]
  apply (value_bijective P X _).injective
  rw [value_pull, value_pull, value_pull, ← P.map_comp_apply, ← op_comp, he]
  rfl

end Singleton

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
