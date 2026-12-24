module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Pairs
public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory
namespace TestPull
open MonoidalCategory BraidedCategory Functor.LaxMonoidal

section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

/-- The inverse of a braided equivalence carries the canonical braided structure. -/
@[instance_reducible, expose] def backBraided (e : C ≌ D) [e.functor.Braided] :
    e.inverse.Braided := by
  letI := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  have : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  have : e.counitIso.symm.hom.IsMonoidal := inferInstanceAs e.counitIso.inv.IsMonoidal
  letI : (e.inverse ⋙ e.functor).LaxBraided := Functor.LaxBraided.ofNatIso e.counitIso.symm
  refine { toMonoidal := e.inverseMonoidal, braided := ?_ }
  intro X Y
  apply e.functor.map_injective
  apply (cancel_epi (μ e.functor (e.inverse.obj X) (e.inverse.obj Y))).mp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    Functor.LaxBraided.braided (F := e.functor), Category.assoc (β_ _ _).hom]
  exact Functor.LaxBraided.braided (F := e.inverse ⋙ e.functor) X Y


/-- Inverse functor, keeping the equivalence proof explicit. -/
def back (F : C ⥤ D) (h : F.IsEquivalence) : D ⥤ C :=
  F.inv

@[instance_reducible] def instBraidedBack (F : C ⥤ D) [F.Braided] (h : F.IsEquivalence) :
    (back F h).Braided :=
  letI : F.asEquivalence.functor.Braided := inferInstanceAs F.Braided
  backBraided F.asEquivalence

def backUnit (F : C ⥤ D) (h : F.IsEquivalence) : F ⋙ back F h ≅ 𝟭 _ :=
  F.asEquivalence.unitIso.symm

def backCounit (F : C ⥤ D) (h : F.IsEquivalence) : back F h ⋙ F ≅ 𝟭 _ :=
  F.asEquivalence.counitIso

theorem backUnit_left (F : C ⥤ D) (h : F.IsEquivalence) (X : C) :
    F.map ((backUnit F h).hom.app X) = (backCounit F h).hom.app (F.obj X) :=
  (F.asEquivalence.counit_app_functor X).symm

theorem backUnit_right (F : C ⥤ D) (h : F.IsEquivalence) (Y : D) :
    (backUnit F h).hom.app ((back F h).obj Y) = (back F h).map ((backCounit F h).hom.app Y) :=
  F.asEquivalence.unitInv_app_inverse Y

end

section
variable {A B C D E F : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* F]

/-- Restrict after pulling back the extended coefficients. -/
@[expose] def transport (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D) := u ⋙ p ⋙ v

@[expose] def transportId (u : A ⥤ B) (v : B ⥤ A) (e : u ⋙ v ≅ 𝟭 _) :
    transport u (𝟭 B) v ≅ 𝟭 A := e

@[expose] def transportComp (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D)
    (r : D ⥤ C) (q : C ⥤ E) (s : E ⥤ F) (e : v ⋙ r ≅ 𝟭 C) :
    transport u p v ⋙ transport r q s ≅ transport u (p ⋙ q) s :=
  Functor.isoWhiskerLeft (u ⋙ p) (Functor.isoWhiskerRight e (q ⋙ s))

def transportPair (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D) (r : B ⥤ A)
    (e : u ⋙ r ≅ 𝟭 A) (a : A ⥤ E) (b : D ⥤ E) (d : r ⋙ a ≅ (p ⋙ v) ⋙ b) :
    a ≅ transport u p v ⋙ b :=
  Functor.isoWhiskerRight e.symm a ≪≫ Functor.isoWhiskerLeft u d

end

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]

attribute [local instance] instBraidedBack

@[instance_reducible] def transportBraided (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence)
    (p : B ⥤ C) [p.Braided] (w : C ⥤ D) [w.Braided] :
    (transport (back v h) p w).Braided :=
  inferInstanceAs (back v h ⋙ p ⋙ w).Braided

@[instance_reducible] def backCompBraided (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence)
    (p : B ⥤ C) [p.Braided] : (back v h ⋙ p).Braided :=
  inferInstance
end


section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- The identity law on the scheme where the pullback takes values. -/
@[expose] def SourceLaw (F : A ⥤ B) (I : B ⥤ B) (L : A ⥤ B)
    (c : F ⋙ I ≅ L) (j : I ≅ 𝟭 B) (X : A) (a : L.obj X = F.obj X) : Prop :=
  c.hom.app X ≫ eqToHom a = j.hom.app (F.obj X)

/-- The identity law on the scheme from which coefficients are pulled back. -/
@[expose] def TargetLaw (F : A ⥤ B) (I : A ⥤ A) (L : A ⥤ B)
    (c : I ⋙ F ≅ L) (j : I ≅ 𝟭 A) (X : A) (a : L.obj X = F.obj X) : Prop :=
  c.hom.app X ≫ eqToHom a = F.map (j.hom.app X)

/-- Both successive comparisons of a triple give the same morphism. -/
@[expose] def AssocLaw (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) (P : A ⥤ C) (Q : B ⥤ D)
    (L R : A ⥤ D) (c : F ⋙ G ≅ P) (d : G ⋙ H ≅ Q) (l : P ⋙ H ≅ L) (r : F ⋙ Q ≅ R)
    (X : A) (a : R.obj X = L.obj X) : Prop :=
  H.map (c.hom.app X) ≫ l.hom.app X =
    d.hom.app (F.obj X) ≫ r.hom.app X ≫ eqToHom a
end


section
variable {A B C D E F G H : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* F] [Category* G] [Category* H]
  (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D) (r : D ⥤ C) (q : C ⥤ E) (s : E ⥤ F)
  (t : F ⥤ E) (k : E ⥤ G) (w : G ⥤ H)
  (e : v ⋙ r ≅ 𝟭 C) (d : s ⋙ t ≅ 𝟭 E)

theorem transportAssoc (X : A) :
    (transport t k w).map ((transportComp u p v r q s e).hom.app X) ≫
      (transportComp u (p ⋙ q) s t k w d).hom.app X =
    (transportComp r q s t k w d).hom.app ((transport u p v).obj X) ≫
      (transportComp u p v r (q ⋙ k) w e).hom.app X := by
  let a := q.map (e.hom.app (p.obj (u.obj X)))
  have h := congrArg (k ⋙ w).map (d.hom.naturality a)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

theorem transportSource (j : r ⋙ v ≅ 𝟭 D)
    (h : ∀ X, v.map (e.hom.app X) = j.hom.app (v.obj X)) (X : A) :
    (transportComp u p v r (𝟭 C) v e).hom.app X =
      (transportId r v j).hom.app ((transport u p v).obj X) :=
  h _

theorem transportTarget (j : r ⋙ v ≅ 𝟭 D)
    (h : ∀ Y, e.hom.app (r.obj Y) = r.map (j.hom.app Y)) (X : D) :
    (transportComp r (𝟭 C) v r q s e).hom.app X =
      (transport r q s).map ((transportId r v j).hom.app X) :=
  congrArg (q ⋙ s).map (h X)

/-- Transport the unit law along the equality for pullback of an identity. -/
def transportIdEq (r : D ⥤ C) (v : C ⥤ D) (j : r ⋙ v ≅ 𝟭 D)
    {l : C ⥤ C} (hl : l = 𝟭 C) : transport r l v ≅ 𝟭 D := by
  subst l
  exact transportId r v j

/-- Keep the specified composite as the target of the comparison. -/
def transportCompEq (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D) (r : D ⥤ C)
    (q : C ⥤ E) (s : E ⥤ F) (e : v ⋙ r ≅ 𝟭 C) {pq : B ⥤ E} (hpq : pq = p ⋙ q) :
    transport u p v ⋙ transport r q s ≅ transport u pq s := by
  subst pq
  exact transportComp u p v r q s e

theorem transportSourceEq (j : r ⋙ v ≅ 𝟭 D)
    (h : ∀ X, v.map (e.hom.app X) = j.hom.app (v.obj X)) (X : A)
    {l : C ⥤ C} (hl : l = 𝟭 C) {pl : B ⥤ C} (hpl : pl = p ⋙ l)
    (a : (transport u pl v).obj X = (transport u p v).obj X) :
    SourceLaw (transport u p v) (transport r l v) (transport u pl v)
      (transportCompEq u p v r l v e hpl) (transportIdEq r v j hl) X a := by
  unfold SourceLaw
  subst pl l
  exact (Category.comp_id _).trans (transportSource u p v r e j h X)

theorem transportTargetEq (j : r ⋙ v ≅ 𝟭 D)
    (h : ∀ Y, e.hom.app (r.obj Y) = r.map (j.hom.app Y)) (X : D)
    {l : C ⥤ C} (hl : l = 𝟭 C) {lq : C ⥤ E} (hlq : lq = l ⋙ q)
    (a : (transport r lq s).obj X = (transport r q s).obj X) :
    TargetLaw (transport r q s) (transport r l v) (transport r lq s)
      (transportCompEq r l v r q s e hlq) (transportIdEq r v j hl) X a := by
  unfold TargetLaw
  subst lq l
  exact (Category.comp_id _).trans (transportTarget v r q s e j h X)

theorem transportAssocEq (X : A)
    {pq : B ⥤ E} (hpq : pq = p ⋙ q) {qk : C ⥤ G} (hqk : qk = q ⋙ k)
    {h₁ h₂ : B ⥤ G} (hleft : h₁ = pq ⋙ k) (hright : h₂ = p ⋙ qk)
    (a : (transport u h₂ w).obj X = (transport u h₁ w).obj X) :
    AssocLaw (transport u p v) (transport r q s) (transport t k w)
      (transport u pq s) (transport r qk w) (transport u h₁ w) (transport u h₂ w)
      (transportCompEq u p v r q s e hpq) (transportCompEq r q s t k w d hqk)
      (transportCompEq u pq s t k w d hleft) (transportCompEq u p v r qk w e hright) X a := by
  unfold AssocLaw
  subst h₁ h₂ pq qk
  refine (transportAssoc u p v r q s t k w e d X).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

end

section
variable {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* F]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
  [BraidedCategory D] [BraidedCategory E] [BraidedCategory F]

attribute [local instance] instBraidedBack transportBraided

theorem backCounit_monoidal_iff (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence) :
    (backCounit v h).hom.IsMonoidal ↔
      letI : v.asEquivalence.functor.Braided := inferInstanceAs v.Braided
      letI := v.asEquivalence.inverseMonoidal
      v.asEquivalence.counit.IsMonoidal := by rfl

theorem backUnit_monoidal_iff (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence) :
    (backUnit v h).hom.IsMonoidal ↔
      letI : v.asEquivalence.functor.Braided := inferInstanceAs v.Braided
      letI := v.asEquivalence.inverseMonoidal
      v.asEquivalence.unitIso.inv.IsMonoidal := by rfl

theorem transportBraided_def (v : B ⥤ A) [v.Braided] (h : v.IsEquivalence)
    (p : B ⥤ C) [p.Braided] (w : C ⥤ D) [w.Braided] :
    transportBraided v h p w = inferInstanceAs (back v h ⋙ p ⋙ w).Braided := by rfl

theorem transportIdEq_rfl (r : A ⥤ B) (v : B ⥤ A) (j : r ⋙ v ≅ 𝟭 A) :
    transportIdEq r v j rfl = transportId r v j := by rfl

theorem transportCompEq_rfl (u : A ⥤ B) (p : B ⥤ C) (v : C ⥤ D) (r : D ⥤ C)
    (q : C ⥤ E) (s : E ⥤ F) (e : v ⋙ r ≅ 𝟭 C) :
    transportCompEq u p v r q s e rfl = transportComp u p v r q s e := by rfl

end
end TestPull
end Masullo.Complete.Crystals
