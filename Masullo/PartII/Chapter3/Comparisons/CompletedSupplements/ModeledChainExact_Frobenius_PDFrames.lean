module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Frobenius_Slots
public import StacksFrontier.RingTheory.DividedPowers.Ring.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Divided power presentations with a common closed fibre

The coefficient and closed-fibre maps fix the Frobenius scalar action. A family
of presentations with a universal lifting property for its variables gives
iterated coproducts in this category.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits DividedPowers
universe u

namespace Masullo.PartII.Chapter3.EtaleRestriction.Fractions.Relative

section
variable (B S : Type u) [CommRing B] [CommRing S] [Algebra B S] (p : ℕ) [Fact p.Prime]

/-- A divided power ring in characteristic p with a fixed map on the closed fibre
and its Frobenius scalar action. -/
public structure Thickening where
  ring : DividedPowerRing.{u}
  char : (p : ring) = 0
  coeff : B →+* ring
  closed : S →+* ring ⧸ ring.ideal
  coeff_closed : ∀ x : B, closed (algebraMap B S x) = Ideal.Quotient.mk ring.ideal (coeff x)
  scalar : S →+* ring
  scalar_power : ∀ (x : S) (y : ring), Ideal.Quotient.mk ring.ideal y = closed x → y ^ p = scalar x

namespace Thickening
variable {B S p}

/-- A divided power morphism over the coefficient ring and the specified closed fibre. -/
public structure Hom (P T : Thickening B S p) where
  hom : P.ring →+* T.ring
  dp : P.ring.dividedPowers.IsDPMorphism T.ring.dividedPowers hom
  coeff : ∀ x, hom (P.coeff x) = T.coeff x
  closed : ∀ x y, Ideal.Quotient.mk P.ring.ideal y = P.closed x →
    Ideal.Quotient.mk T.ring.ideal (hom y) = T.closed x

/-- A morphism is determined by its underlying ring homomorphism. -/
public theorem hom_ext {P T : Thickening B S p} (f g : Hom P T) (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity morphism preserves the coefficient ring and the closed fibre. -/
@[expose] public def id (P : Thickening B S p) : Hom P P :=
  ⟨RingHom.id _, (DPMorphism.id P.ring.dividedPowers).isDPMorphism, fun _ => rfl, fun _ _ h => h⟩

/-- Compose the underlying divided power morphisms. -/
@[expose] public def comp {P T U : Thickening B S p} (f : Hom P T) (g : Hom T U) : Hom P U :=
  ⟨g.hom.comp f.hom, g.dp.comp _ f.dp, fun x => (congrArg g.hom (f.coeff x)).trans (g.coeff x),
    fun x y h => g.closed x _ (f.closed x y h)⟩

public instance thickeningCategory : Category.{u} (Thickening B S p) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := by exact hom_ext _ _ rfl
  comp_id _ := by exact hom_ext _ _ rfl
  assoc _ _ _ := by exact hom_ext _ _ rfl

/-- Preserving the closed fibre and divided powers preserves the Frobenius scalar. -/
public theorem scalar_natural {P T : Thickening B S p} (f : P ⟶ T) (x : S) :
    f.hom (P.scalar x) = T.scalar x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (P.closed x)
  rw [← P.scalar_power x y hy, map_pow]
  exact T.scalar_power x _ (f.closed x y hy)

/-- Underlying modules over the fixed scalar ring. -/
@[expose] public def modFunctor : Thickening B S p ⥤ ModuleCat.{u} S where
  obj P := letI := P.scalar.toAlgebra; ModuleCat.of S P.ring
  map {P T} f :=
    letI := P.scalar.toAlgebra
    letI := T.scalar.toAlgebra
    ModuleCat.ofHom ({ f.hom with commutes' := scalar_natural f } : P.ring →ₐ[S] T.ring).toLinearMap
  map_id _ := by exact ModuleCat.hom_ext (DFunLike.ext _ _ fun _ => rfl)
  map_comp _ _ := by exact ModuleCat.hom_ext (DFunLike.ext _ _ fun _ => rfl)

end Thickening
end

section
variable {B S : Type u} [CommRing B] [CommRing S] [Algebra B S] {p : ℕ} [Fact p.Prime]

/-- Presentations of the same closed fibre by successive copies of a set of generators. -/
public structure Frame (σ : Type u) (label : σ → S) where
  obj : ℕ → Thickening B S p
  vars : ∀ n, Fin (n+1) × σ → (obj n).ring
  closed : ∀ n x, Ideal.Quotient.mk (obj n).ring.ideal (vars n x) = (obj n).closed (label x.2)
  lift : ∀ n (T : Thickening B S p) (v : Fin (n+1) × σ → T.ring),
    (∀ x, Ideal.Quotient.mk T.ring.ideal (v x) = T.closed (label x.2)) →
      ∃! h : obj n ⟶ T, ∀ x, h.hom (vars n x) = v x

namespace Frame
variable {σ : Type u} {label : σ → S}

private theorem hom_ext (F : Frame (B := B) (p := p) σ label) {n : ℕ} {T : Thickening B S p} (f g : F.obj n ⟶ T)
    (h : ∀ x, f.hom (F.vars n x) = g.hom (F.vars n x)) : f = g :=
  (F.lift n T (fun x => g.hom (F.vars n x)) (fun x => g.closed _ _ (F.closed n x))).unique
    h (fun _ => rfl)

/-- Include the degree-zero variables into the specified slot. -/
@[expose] public def slot (F : Frame (B := B) (p := p) σ label) (n : ℕ) (j : Fin (n+1)) : F.obj 0 ⟶ F.obj n :=
  (F.lift 0 (F.obj n) (fun x => F.vars n (j,x.2)) (fun x => F.closed n (j,x.2))).exists.choose

/-- The inclusion of one degree-zero presentation into its designated slot. -/
public theorem slot_vars (F : Frame (B := B) (p := p) σ label) (n : ℕ) (j : Fin (n+1)) (x : σ) :
    (slot F n j).hom (F.vars 0 (0,x)) = F.vars n (j,x) :=
  (F.lift 0 (F.obj n) (fun x => F.vars n (j,x.2)) (fun x => F.closed n (j,x.2))).exists.choose_spec (0,x)

/-- The universal property of the presentations gives the coproducts of the degree-zero object. -/
@[expose] public def toSlots (F : Frame (B := B) (p := p) σ label) : SlotSystem (Thickening B S p) where
  obj := F.obj
  slot := slot F
  universal n T s := by
    let v (x : Fin (n+1) × σ) := (s x.1).hom (F.vars 0 (0,x.2))
    have hv (x : Fin (n+1) × σ) : Ideal.Quotient.mk T.ring.ideal (v x) = T.closed (label x.2) :=
      (s x.1).closed _ _ (F.closed 0 (0,x.2))
    obtain ⟨h, hh, _⟩ := F.lift n T v hv
    refine ⟨h, ?_, ?_⟩
    · intro j
      apply hom_ext F
      rintro ⟨x,y⟩
      have ex : x = 0 := Fin.ext (by omega)
      subst x
      exact (congrArg h.hom (slot_vars F n j y)).trans (hh (j,y))
    · intro g hg
      apply hom_ext F
      rintro ⟨j,x⟩
      exact (congrArg g.hom (slot_vars F n j x).symm).trans
        ((congrArg (fun h : F.obj 0 ⟶ T => h.hom (F.vars 0 (0,x))) (hg j)).trans (hh (j,x)).symm)

/-- Evaluate a slotwise substitution on a chosen presentation variable. -/
public theorem slots_vars (F : Frame (B := B) (p := p) σ label) {τ : Type u} {lab : τ → S} (H : Frame (B := B) (p := p) τ lab)
    {m n : ℕ} (u : Fin (m+1) → Fin (n+1)) (s : Fin (m+1) → (F.obj 0 ⟶ H.obj 0))
    (x : Fin (m+1) × σ) :
    (SlotSystem.slots (F := F.toSlots) (G := H.toSlots) u s).hom (F.vars m x) =
      (H.slot n (u x.1)).hom ((s x.1).hom (F.vars 0 (0,x.2))) := by
  let h := SlotSystem.slots (F := F.toSlots) (G := H.toSlots) u s
  have he : F.slot m x.1 ≫ h = s x.1 ≫ H.slot n (u x.1) :=
    SlotSystem.slot_slots (F := F.toSlots) (G := H.toSlots) u s x.1
  exact (congrArg h.hom (slot_vars F m x.1 x.2).symm).trans
    (congrArg (fun h : F.obj 0 ⟶ H.obj n => h.hom (F.vars 0 (0,x.2))) he)


end Frame
end

end Masullo.PartII.Chapter3.EtaleRestriction.Fractions.Relative
