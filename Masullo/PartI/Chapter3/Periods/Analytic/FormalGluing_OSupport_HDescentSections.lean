module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTotalExact

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Torsion sections of an injective resolution are
compared with sections of an injective resolution for a finer topology. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic
open scoped Simplicial
universe v

section General
variable {C : Type (v+1)} [Category.{v} C] {T : GrothendieckTopology C}
  [HasSheafify T AddCommGrpCat.{v+1}] {K I F : CochainComplex (Sheaf T AddCommGrpCat.{v+1}) ℕ}

private abbrev atObject (U : Cᵒᵖ) : Sheaf T AddCommGrpCat.{v+1} ⥤ AddCommGrpCat.{v+1} :=
  sheafToPresheaf T AddCommGrpCat.{v+1} ⋙ (evaluation _ _).obj U

private def sectMap (f : K ⟶ F) : sect K ⟶ sect F where
  app U := (((atObject U).mapHomologicalComplex (.up ℕ)).map f :)
  naturality U V g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((sheafToPresheaf T AddCommGrpCat.{v+1}).map (f.f n)).naturality g

variable (m : ℕ) (k : K ⟶ F) (r : F ⟶ I) (e : HomotopyEquiv I F)

private theorem kr_zero
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    : k ≫ r = 0 :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (hs n).choose

private theorem kr_app
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    (U : Cᵒᵖ) : (sectMap k).app U ≫ (sectMap r).app U = 0 := by
  change ((atObject U).mapHomologicalComplex (.up ℕ)).map k ≫
    ((atObject U).mapHomologicalComplex (.up ℕ)).map r = 0
  rw [← Functor.map_comp, kr_zero k r hs, Functor.map_zero]

private theorem kr_exact
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    (U : Cᵒᵖ) :
    (ShortComplex.mk _ _ (kr_app k r hs U)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  obtain ⟨w, ⟨s⟩⟩ := hs n
  exact (s.map (atObject U)).shortExact

private theorem theta_app (he : e.hom ≫ r = m • 𝟙 _)
    (U : Cᵒᵖ) : (sectMap e.hom).app U ≫ (sectMap r).app U = m • 𝟙 _ := by
  change ((atObject U).mapHomologicalComplex (.up ℕ)).map e.hom ≫
    ((atObject U).mapHomologicalComplex (.up ℕ)).map r = _
  rw [← Functor.map_comp, he, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

private def sequenceMap (he : e.hom ≫ r = m • 𝟙 _)
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    (U : Cᵒᵖ) :
    TorsionTotal.sequence m ((sect I).obj U) ⟶ ShortComplex.mk _ _ (kr_app k r hs U) :=
  have := (kr_exact k r hs U).mono_f
  { τ₁ := (kr_exact k r hs U).exact.lift
      ((TorsionTotal.sequence m ((sect I).obj U)).f ≫ (sectMap e.hom).app U) (by
        exact (Category.assoc _ _ _).trans ((congrArg _ (theta_app m r e he U)).trans
          (TorsionTotal.sequence m ((sect I).obj U)).zero))
    τ₂ := (sectMap e.hom).app U
    τ₃ := 𝟙 _
    comm₁₂ := (kr_exact k r hs U).exact.lift_f _ _
    comm₂₃ := (theta_app m r e he U).trans (Category.comp_id _).symm }

private theorem sequenceMap_quasi (he : e.hom ≫ r = m • 𝟙 _)
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    (hd : ∀ U, TorsionTotal.Divisible m ((sect I).obj U)) (U : Cᵒᵖ) :
    QuasiIso (sequenceMap m k r e he hs U).τ₁ := by
  refine ArcTotalExact.left_quasi _ (TorsionTotal.sequence_exact m _ (hd U))
    (kr_exact k r hs U) ?_ (inferInstanceAs (QuasiIso (𝟙 _)))
  exact inferInstanceAs (QuasiIso ((atObject U).mapHomotopyEquiv e).hom)

omit [HasSheafify T AddCommGrpCat.{v+1}] in
private theorem torsion_paste {A : Type*} [Category* A] {t t' i i' j j' f f' : A}
    {τ : t ⟶ j} {τ' : t' ⟶ j'} {κ : j ⟶ f} {κ' : j' ⟶ f'} {ι : t ⟶ i} {ι' : t' ⟶ i'}
    {θ : i ⟶ f} {θ' : i' ⟶ f'} {gt : t ⟶ t'} {gi : i ⟶ i'} {gj : j ⟶ j'} {gf : f ⟶ f'}
    (h₁ : τ ≫ κ = ι ≫ θ) (h₂ : τ' ≫ κ' = ι' ≫ θ') (h₃ : gt ≫ ι' = ι ≫ gi)
    (h₄ : gi ≫ θ' = θ ≫ gf) (h₅ : gj ≫ κ' = κ ≫ gf) :
    (gt ≫ τ') ≫ κ' = (τ ≫ gj) ≫ κ' := by
  rw [Category.assoc, h₂, reassoc_of% h₃, h₄, Category.assoc, h₅, reassoc_of% h₁]

private def torsionMap (he : e.hom ≫ r = m • 𝟙 _)
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    : sect I ⋙ TorsionTotal.part m _ ⟶ sect K where
  app U := (sequenceMap m k r e he hs U).τ₁
  naturality U V g := by
    have := (kr_exact k r hs V).mono_f
    apply (cancel_mono (ShortComplex.mk _ _ (kr_app k r hs V)).f).mp
    have h₁ : (sequenceMap m k r e he hs U).τ₁ ≫ (sectMap k).app U =
      (TorsionTotal.inclusion m AddCommGrpCat.{v+1}).app ((sect I).obj U) ≫
        (sectMap e.hom).app U := (sequenceMap m k r e he hs U).comm₁₂
    have h₂ : (sequenceMap m k r e he hs V).τ₁ ≫ (sectMap k).app V =
      (TorsionTotal.inclusion m AddCommGrpCat.{v+1}).app ((sect I).obj V) ≫
        (sectMap e.hom).app V := (sequenceMap m k r e he hs V).comm₁₂
    have h₃ := (TorsionTotal.inclusion m AddCommGrpCat.{v+1}).naturality ((sect I).map g)
    have h₄ := (sectMap e.hom).naturality g
    have h₅ := (sectMap k).naturality g
    exact torsion_paste h₁ h₂ h₃ h₄ h₅

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If multiplication by `m` on a complex of sheaves
with `m`-divisible sections factors as a homotopy equivalence and a split surjection with kernel
`K`, its `m`-torsion sections are naturally quasi-isomorphic to the sections of `K`. -/
public theorem exists_torsionMap (he : e.hom ≫ r = m • 𝟙 _)
    (hs : ∀ n, ∃ w : k.f n ≫ r.f n = 0, Nonempty (ShortComplex.mk (k.f n) (r.f n) w).Splitting)
    (hd : ∀ U, TorsionTotal.Divisible m ((sect I).obj U))
    : ∃ s : sect I ⋙ TorsionTotal.part m _ ⟶ sect K,
    ∀ U, QuasiIso (s.app U) :=
  ⟨torsionMap m k r e he hs, sequenceMap_quasi m k r e he hs hd⟩

omit [HasSheafify T AddCommGrpCat.{v+1}] in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Čech descent passes along a natural
quasi-isomorphism of functors with values in cochain complexes. -/
public theorem cech_transfer {X : C} {D : SimplexCategory ⥤ Cᵒᵖ}
    (a : (Functor.const SimplexCategory).obj (op X) ⟶ D)
    {P Q : Cᵒᵖ ⥤ CochainComplex AddCommGrpCat.{v+1} ℕ} (s : P ⟶ Q) (h : ∀ U, QuasiIso (s.app U))
    (hq : QuasiIso (totalAugmentation (cechAug a Q))) :
    QuasiIso (totalAugmentation (cechAug a P)) := by
  have hn := totalAugmentation_naturality (cechAug a P) (cechAug a Q) (s.app (op X))
    (Functor.whiskerLeft D s) (by
      refine NatTrans.ext (funext fun n ↦ ?_)
      exact s.naturality (a.app n))
  have : QuasiIso ((totalCochains AddCommGrpCat.{v+1}).map (Functor.whiskerLeft D s)) :=
    TorsionTotal.total_map _ fun n ↦ h (D.obj n)
  have := h (op X)
  have hc : QuasiIso (s.app (op X) ≫ totalAugmentation (cechAug a Q)) := inferInstance
  rw [← hn] at hc
  exact (quasiIso_iff_comp_right _ _).mp hc

end General

end Masullo.Complete.BettiLattices.FormalGluing.Support
