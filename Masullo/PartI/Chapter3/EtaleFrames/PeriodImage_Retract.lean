module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Boundary

/-!
# Restriction to a natural direct summand

Paper: Complete I.3.5.3.1, pp. 102–103. Use the splitting on the source and on both targets.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

variable {A B D A' B' D' : ModuleCat.{0} R}
  {f : A ⟶ B} {π : A ⟶ D} {g : A' ⟶ B'} {q : A' ⟶ D'}

theorem Detect.retract {r : R}
    (a : A ⟶ A') (b : B ⟶ B') (c : D ⟶ D')
    (a' : A' ⟶ A) (b' : B' ⟶ B) (c' : D' ⟶ D)
    (ha : a ≫ a' = 𝟙 _) (hc : c ≫ c' = 𝟙 _)
    (hf : a ≫ g = f ≫ b) (hp : a ≫ q = π ≫ c)
    (hg : a' ≫ f = g ≫ b') (h : Detect r g q) : Detect r f π := by
  intro x
  constructor
  · intro hx
    have hz : q.hom (a.hom x) = 0 :=
      (ConcreteCategory.congr_hom hp x).trans ((congrArg c.hom hx).trans (map_zero _))
    obtain ⟨y,hy⟩ := (h _).mp hz
    refine ⟨b'.hom y, ?_⟩
    rw [← map_smul, hy]
    exact (ConcreteCategory.congr_hom hg _).symm.trans
      (congrArg f.hom (ConcreteCategory.congr_hom ha x))
  · rintro ⟨y,hy⟩
    have hz : q.hom (a.hom x) = 0 := by
      refine (h _).mpr ⟨b.hom y, ?_⟩
      rw [← map_smul, hy]
      exact (ConcreteCategory.congr_hom hf x).symm
    have he : c.hom (π.hom x) = 0 := (ConcreteCategory.congr_hom hp x).symm.trans hz
    exact (ConcreteCategory.congr_hom hc (π.hom x)).symm.trans
      ((congrArg c'.hom he).trans (map_zero _))

theorem Detect.of_iso {r : R} (a : A ≅ A') (b : B ≅ B') (c : D ≅ D')
    (hf : a.hom ≫ g = f ≫ b.hom) (hp : a.hom ≫ q = π ≫ c.hom)
    (h : Detect r g q) : Detect r f π :=
  h.retract a.hom b.hom c.hom a.inv b.inv c.inv a.hom_inv_id c.hom_inv_id hf hp (by
    apply (cancel_epi a.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])

theorem lift_retract {T T' : ModuleCat.{0} R} {d : D ⟶ T} {e : D' ⟶ T'}
    (a : A' ⟶ A) (c : D ⟶ D') (c' : D' ⟶ D) (t : T' ⟶ T)
    (hc : c ≫ c' = 𝟙 _) (hp : a ≫ π = q ≫ c') (hd : e ≫ t = c' ≫ d)
    (h : LiftBoundaries q e) : LiftBoundaries π d := by
  intro x
  obtain ⟨y,hy⟩ := h (c.hom x)
  refine ⟨a.hom y, ?_⟩
  have w := congrArg t.hom hy
  exact (congrArg d.hom (ConcreteCategory.congr_hom hp y)).trans <|
    (ConcreteCategory.congr_hom hd _).symm.trans <| w.trans <|
    (ConcreteCategory.congr_hom hd _).trans (congrArg d.hom (ConcreteCategory.congr_hom hc x))

theorem onto_retract (a : A' ⟶ A) (c : D ⟶ D') (c' : D' ⟶ D)
    (hc : c ≫ c' = 𝟙 _) (hp : a ≫ π = q ≫ c') (h : Function.Surjective q.hom) :
    Function.Surjective π.hom := by
  intro x
  obtain ⟨y,hy⟩ := h (c.hom x)
  exact ⟨a.hom y, (ConcreteCategory.congr_hom hp y).trans
    ((congrArg c'.hom hy).trans (ConcreteCategory.congr_hom hc x))⟩

end Masullo.Complete.EInfinity.BEDecalage.Residue
