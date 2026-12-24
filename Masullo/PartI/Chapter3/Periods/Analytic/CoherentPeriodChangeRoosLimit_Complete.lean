module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeRoosLimit_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Complete
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import StacksFrontier.Homology.HomComplex.Basic

/-!
# Objectwise commutation of finite-poset Roos derived limits with derived completion

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.

Over any finite poset `I`, we construct the strict chain-level isomorphism
`homComplex_roosNormTotal_iso` commuting the Hom complex `Hom^•(L, -)` with the finite-width
normalized Roos total complex `roosNormTotal I` (with no sign twist), and deduce that
`roosDerivedLimit I` commutes canonically with valuewise derived completion
`CoherentChange.completeDiagram I A f` (`completeDiagram_rlim_iso`). The derived completion of a
Roos total complex is computed on a valuewise K-injective resolution, whose Roos total complex is
K-injective. No naturality in the index poset is asserted here.
-/
public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.RoosLimit

open CategoryTheory Limits DerivedCategory CoherentChange
open DerivedCompletion StacksDraft.DerivedHom CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard

section Helpers

variable {C : Type*} [Category* C] [Preadditive C]

/-- A finite sum of cochains, evaluated at a pair of degrees. -/
private theorem cochain_sum_v {F G : CochainComplex C ℤ} {J : Type*} (s : Finset J) {n : ℤ}
    (f : J → Cochain F G n) (p q : ℤ) (h : p + n = q) :
    (∑ i ∈ s, f i).v p q h = ∑ i ∈ s, (f i).v p q h :=
  map_sum (⟨⟨fun z : Cochain F G n => z.v p q h, Cochain.zero_v p q h⟩,
    fun z₁ z₂ => Cochain.add_v z₁ z₂ p q h⟩ : Cochain F G n →+ (F.X p ⟶ G.X q)) f s

/-- The degree transport of `CoherentPeriodChangeRoosLimit_Chains` is the `XIsoOfEq` component. -/
private theorem xIsoOfEq_hom_app_hom {A : Type} [CommRing A] {I : Type} [PartialOrder I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) {a b : ℤ} (h : a = b) (i : I) :
    ((K.XIsoOfEq h).hom.app i).hom = transport K h i := rfl

end Helpers

section CompletionCommutation

variable (A : Type) [CommRing A]

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (c := ComplexShape.up ℤ)

/-- Paper: Complete I.3.5.3.2, p. 103 (finite descent commutes with completion).
Chain-level strict isomorphism commuting `HomComplexR A L -` with `roosNormTotal I`,
with zero sign twist. -/
def homComplex_roosNormTotal_iso (I : Type) [PartialOrder I]
    (L : CochainComplex (ModuleCat.{0} A) ℤ) :
    roosNormTotal (A := A) I ⋙
        (Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L) ≅
      ((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
        ((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L)) ⋙ collectQ) ⋙
        roosNormTotal (A := A) I :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        { hom := ModuleCat.ofHom
            { toFun z c :=
                Cochain.mk fun a b' hab' =>
                  z.v a (b' + (c.1 : ℤ)) (by omega) ≫
                    ModuleCat.ofHom (LinearMap.proj c) ≫
                    (K.XIsoOfEq (by omega : b' + (c.1 : ℤ) - (c.1 : ℤ) = b')).hom.app c.2.last
              map_add' z₁ z₂ := funext fun c => Cochain.ext _ _ fun a b' hab' => by
                simp only [Cochain.mk_v, Cochain.add_v, Preadditive.add_comp]
                rfl
              map_smul' r z := funext fun c => Cochain.ext _ _ fun a b' hab' => by
                simp only [Cochain.mk_v, Cochain.smul_v, Linear.smul_comp, RingHom.id_apply]
                rfl }
          inv := ModuleCat.ofHom
            { toFun w :=
                Cochain.mk fun a b hab =>
                  ModuleCat.ofHom (LinearMap.pi fun c : Chain I =>
                    ((w c).v a (b - (c.1 : ℤ)) (by omega)).hom)
              map_add' w₁ w₂ := Cochain.ext _ _ fun a b hab =>
                ModuleCat.hom_ext (LinearMap.ext fun y => funext fun c => by
                  let w₁c : Cochain L (((cofc).obj K).obj c.2.last) (n - (c.1 : ℤ)) := w₁ c
                  let w₂c : Cochain L (((cofc).obj K).obj c.2.last) (n - (c.1 : ℤ)) := w₂ c
                  change (((w₁c + w₂c).v a (b - (c.1 : ℤ)) (by omega)).hom) y =
                    ((w₁c.v a (b - (c.1 : ℤ)) (by omega)).hom) y +
                    ((w₂c.v a (b - (c.1 : ℤ)) (by omega)).hom) y
                  rw [Cochain.add_v, ModuleCat.hom_add, LinearMap.add_apply])
              map_smul' r w := Cochain.ext _ _ fun a b hab =>
                ModuleCat.hom_ext (LinearMap.ext fun y => funext fun c => by
                  let wc : Cochain L (((cofc).obj K).obj c.2.last) (n - (c.1 : ℤ)) := w c
                  change (((r • wc).v a (b - (c.1 : ℤ)) (by omega)).hom) y =
                    r • ((wc.v a (b - (c.1 : ℤ)) (by omega)).hom) y
                  rw [Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply]) }
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun z =>
            Cochain.ext _ _ fun a b hab =>
              ModuleCat.hom_ext (LinearMap.ext fun y => funext fun c => by
                change ((K.XIsoOfEq (by omega : b - (c.1 : ℤ) + (c.1 : ℤ) - (c.1 : ℤ) =
                    b - (c.1 : ℤ))).hom.app c.2.last).hom
                    (((z.v a (b - (c.1 : ℤ) + (c.1 : ℤ)) (by omega)).hom y) c) =
                  ((z.v a b hab).hom y) c
                have hbeq : b - (c.1 : ℤ) + (c.1 : ℤ) = b := by omega
                have haux : ∀ (b' : ℤ) (hb' : b' = b) (h1 : a + n = b') (h2 : b' - (c.1 : ℤ) = b - (c.1 : ℤ)),
                    ((K.XIsoOfEq h2).hom.app c.2.last).hom (((z.v a b' h1).hom y) c) =
                      ((z.v a b hab).hom y) c := by
                  rintro _ rfl _ _
                  simp
                exact haux (b - (c.1 : ℤ) + (c.1 : ℤ)) hbeq _ _))
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun w => funext fun c =>
            Cochain.ext _ _ fun a b' hab' =>
              ModuleCat.hom_ext (LinearMap.ext fun y => by
                change ((K.XIsoOfEq (by omega : b' + (c.1 : ℤ) - (c.1 : ℤ) = b')).hom.app
                    c.2.last).hom (((w c).v a (b' + (c.1 : ℤ) - (c.1 : ℤ)) (by omega)).hom y) =
                  ((w c).v a b' hab').hom y
                have haux : ∀ (b'' : ℤ) (hb'' : b'' = b') (h1 : a + (n - (c.1 : ℤ)) = b''),
                    ((K.XIsoOfEq hb'').hom.app c.2.last).hom (((w c).v a b'' h1).hom y) =
                      ((w c).v a b' hab').hom y := by
                  rintro _ rfl _
                  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, NatTrans.id_app,
                    ModuleCat.hom_id]
                  rfl
                exact haux (b' + (c.1 : ℤ) - (c.1 : ℤ)) (by omega) _)) })
      (fun n m hnm => by
        have hnm' : n + 1 = m := hnm
        let HK : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ :=
          ((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
            ((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L)) ⋙
            collectQ).obj K
        refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun ⟨p, σ⟩ =>
          Cochain.ext _ _ fun a b' hab' => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
        dsimp only at hab'
        have hδ : (δ n m z).v a (b' + (p : ℤ)) (by omega) =
            z.v a (b' + (p : ℤ) - 1) (by omega) ≫
              ((roosNormTotal (A := A) I).obj K).d (b' + (p : ℤ) - 1) (b' + (p : ℤ)) +
            m.negOnePow • L.d a (a + 1) ≫ z.v (a + 1) (b' + (p : ℤ)) (by omega) :=
          δ_v n m hnm' z a (b' + (p : ℤ)) (by omega) (b' + (p : ℤ) - 1) (a + 1) rfl rfl
        symm
        cases p with
        | zero =>
          change ((K.XIsoOfEq (by omega : b' + (0 : ℕ) - (0 : ℕ) = b')).hom.app σ.last).hom
              ((((δ n m z).v a (b' + (0 : ℕ)) (by omega)).hom y) ⟨0, σ⟩) =
            ((((roosNormD HK n m).hom _ ⟨0, σ⟩ :
              Cochain L (((cofc).obj K).obj σ.last) (m - (0 : ℕ))).v a b' hab').hom) y
          rw [hδ]
          erw [roosNormD_apply_zero HK hnm']
          simp only [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def, ModuleCat.hom_zsmul,
            LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
          erw [Pi.add_apply, Pi.smul_apply, map_add, map_zsmul]
          change ((K.XIsoOfEq (by omega : b' + (0 : ℕ) - (0 : ℕ) = b')).hom.app σ.last).hom
              (((roosNormD K (b' + (0 : ℕ) - 1) (b' + (0 : ℕ))).hom
                ((z.v a (b' + (0 : ℕ) - 1) (by omega)).hom y)) ⟨0, σ⟩) +
            (m.negOnePow : ℤ) • ((K.XIsoOfEq _).hom.app σ.last).hom
              (((z.v (a + 1) (b' + (0 : ℕ)) (by omega)).hom ((L.d a (a + 1)).hom y)) ⟨0, σ⟩) = _
          erw [roosNormD_apply_zero K (by omega : b' + (0 : ℕ) - 1 + 1 = b' + (0 : ℕ))]
          have hδR : ∀ w : Cochain L (((cofc).obj K).obj σ.last) (n - (0 : ℕ)),
              (δ (n - (0 : ℕ)) (m - (0 : ℕ)) w).v a b' hab' =
              w.v a (b' - 1) (by omega) ≫ (((cofc).obj K).obj σ.last).d (b' - 1) b' +
              (m - (0 : ℕ)).negOnePow • L.d a (a + 1) ≫ w.v (a + 1) b' (by omega) := fun w =>
            δ_v (n - (0 : ℕ)) (m - (0 : ℕ)) (by omega) w a b' hab' (b' - 1) (a + 1) rfl rfl
          let w₀ : Cochain L (((cofc).obj K).obj σ.last) (n - (0 : ℕ)) :=
            Cochain.mk fun a₁ b₁ hab₁ =>
              z.v a₁ (b₁ + (0 : ℕ)) (by omega) ≫
                ModuleCat.ofHom (LinearMap.proj (⟨0, σ⟩ : Chain I)) ≫
                (K.XIsoOfEq (by omega : b₁ + (0 : ℕ) - (0 : ℕ) = b₁)).hom.app σ.last
          change ((K.XIsoOfEq _).hom.app σ.last).hom
              (((K.d (b' + (0 : ℕ) - 1 - (0 : ℕ)) (b' + (0 : ℕ) - (0 : ℕ))).app σ.last).hom
                (((z.v a (b' + (0 : ℕ) - 1) (by omega)).hom y) ⟨0, σ⟩)) +
            (m.negOnePow : ℤ) • ((K.XIsoOfEq _).hom.app σ.last).hom
              (((z.v (a + 1) (b' + (0 : ℕ)) (by omega)).hom ((L.d a (a + 1)).hom y)) ⟨0, σ⟩) =
            (((δ (n - (0 : ℕ)) (m - (0 : ℕ)) w₀).v a b' hab').hom) y
          rw [hδR]
          simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
            LinearMap.comp_apply]
          congr 1
          · have haux : ∀ (q : ℤ) (hq : q = b' - 1 + ((0 : ℕ) : ℤ)) (h1 : a + n = q),
                ((K.XIsoOfEq (by omega : b' + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = b')).hom.app
                  σ.last).hom (((K.d (q - ((0 : ℕ) : ℤ)) (b' + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))).app
                    σ.last).hom (((z.v a q h1).hom y) ⟨0, σ⟩)) =
                ((K.d (b' - 1) b').app σ.last).hom
                  (transport K (by omega : b' - 1 + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = b' - 1) σ.last
                    (((z.v a (b' - 1 + ((0 : ℕ) : ℤ)) (by omega)).hom y) ⟨0, σ⟩)) := by
              rintro _ rfl _
              exact (transport_d K (by omega) (by omega) σ.last _).symm
            exact haux (b' + ((0 : ℕ) : ℤ) - 1) (by omega) _
          · congr 1
            simp
        | succ p' =>
          change ((K.XIsoOfEq (by omega : b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b')).hom.app
              σ.last).hom ((((δ n m z).v a (b' + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom y) ⟨p' + 1, σ⟩) =
            ((((roosNormD HK n m).hom _ ⟨p' + 1, σ⟩ :
              Cochain L (((cofc).obj K).obj σ.last) (m - ((p' + 1 : ℕ) : ℤ))).v a b' hab').hom) y
          rw [hδ]
          erw [roosNormD_apply_succ HK hnm']
          simp only [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def, ModuleCat.hom_zsmul,
            LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
          erw [Pi.add_apply, Pi.smul_apply, map_add, map_zsmul]
          change ((K.XIsoOfEq _).hom.app σ.last).hom
              (((roosNormD K (b' + ((p' + 1 : ℕ) : ℤ) - 1) (b' + ((p' + 1 : ℕ) : ℤ))).hom
                ((z.v a (b' + ((p' + 1 : ℕ) : ℤ) - 1) (by omega)).hom y)) ⟨p' + 1, σ⟩) +
            (m.negOnePow : ℤ) • ((K.XIsoOfEq _).hom.app σ.last).hom
              (((z.v (a + 1) (b' + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom ((L.d a (a + 1)).hom y))
                ⟨p' + 1, σ⟩) = _
          erw [roosNormD_apply_succ K
            (by omega : b' + ((p' + 1 : ℕ) : ℤ) - 1 + 1 = b' + ((p' + 1 : ℕ) : ℤ))]
          simp only [map_add, map_zsmul, map_sum]
          have hδR : ∀ w : Cochain L (((cofc).obj K).obj σ.last) (n - ((p' + 1 : ℕ) : ℤ)),
              (δ (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)) w).v a b' hab' =
              w.v a (b' - 1) (by omega) ≫ (((cofc).obj K).obj σ.last).d (b' - 1) b' +
              (m - ((p' + 1 : ℕ) : ℤ)).negOnePow • L.d a (a + 1) ≫ w.v (a + 1) b' (by omega) :=
            fun w => δ_v (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)) (by omega) w a b' hab'
              (b' - 1) (a + 1) rfl rfl
          let w₀ : Cochain L (((cofc).obj K).obj σ.last) (n - ((p' + 1 : ℕ) : ℤ)) :=
            Cochain.mk fun a₁ b₁ hab₁ =>
              z.v a₁ (b₁ + ((p' + 1 : ℕ) : ℤ)) (by omega) ≫
                ModuleCat.ofHom (LinearMap.proj (⟨p' + 1, σ⟩ : Chain I)) ≫
                (K.XIsoOfEq (by omega : b₁ + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b₁)).hom.app
                  σ.last
          have hR_d : ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
              ((δ (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)) w₀).v a b' hab')).hom y =
              (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
                ((K.d (b' - 1) b').app σ.last).hom
                  (transport K (by omega : b' - 1 + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b' - 1)
                    σ.last (((z.v a (b' - 1 + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom y) ⟨p' + 1, σ⟩)) +
              (m.negOnePow : ℤ) •
                transport K (by omega : b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b') σ.last
                  (((z.v (a + 1) (b' + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom ((L.d a (a + 1)).hom y))
                    ⟨p' + 1, σ⟩) := by
            rw [hδR]
            simp only [ModuleCat.hom_zsmul, ModuleCat.hom_add, ModuleCat.hom_comp,
              LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, smul_add]
            congr 1
            rw [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_smul,
              ← Units.val_mul, ← Int.negOnePow_add,
              show ((p' + 1 : ℕ) : ℤ) + (m - ((p' + 1 : ℕ) : ℤ)) = m by omega]
            rfl
          erw [Cochain.add_v, cochain_sum_v, ModuleCat.hom_add, LinearMap.add_apply,
            ModuleCat.hom_sum, LinearMap.sum_apply]
          have h1 : transport K (by omega : b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b') σ.last
              (((K.d (b' + ((p' + 1 : ℕ) : ℤ) - 1 - ((p' + 1 : ℕ) : ℤ))
                (b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
                (((z.v a (b' + ((p' + 1 : ℕ) : ℤ) - 1) (by omega)).hom y) ⟨p' + 1, σ⟩)) =
              ((K.d (b' - 1) b').app σ.last).hom
                (transport K (by omega : b' - 1 + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b' - 1)
                  σ.last (((z.v a (b' - 1 + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom y) ⟨p' + 1, σ⟩)) := by
            have haux : ∀ (q : ℤ) (hq : q = b' - 1 + ((p' + 1 : ℕ) : ℤ)) (h1 : a + n = q),
                transport K (by omega : b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b') σ.last
                  (((K.d (q - ((p' + 1 : ℕ) : ℤ))
                    (b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ))).app σ.last).hom
                    (((z.v a q h1).hom y) ⟨p' + 1, σ⟩)) =
                ((K.d (b' - 1) b').app σ.last).hom
                  (transport K (by omega : b' - 1 + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b' - 1)
                    σ.last (((z.v a (b' - 1 + ((p' + 1 : ℕ) : ℤ)) (by omega)).hom y) ⟨p' + 1, σ⟩)) := by
              rintro _ rfl _
              exact (transport_d K (by omega) (by omega) σ.last _).symm
            exact haux (b' + ((p' + 1 : ℕ) : ℤ) - 1) (by omega) _
          have h2 : ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
              transport K (by omega : b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ) = b') σ.last
                (((K.X (b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                  (transport K
                    (by omega : b' + ((p' + 1 : ℕ) : ℤ) - 1 - (p' : ℤ) =
                      b' + ((p' + 1 : ℕ) : ℤ) - ((p' + 1 : ℕ) : ℤ))
                    (σ.face j).last
                    (((z.v a (b' + ((p' + 1 : ℕ) : ℤ) - 1) (by omega)).hom y) ⟨p', σ.face j⟩))) =
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                ((K.X b').map (σ.faceLastHom j)).hom
                  (transport K (by omega : b' + (p' : ℤ) - (p' : ℤ) = b') (σ.face j).last
                    (((z.v a (b' + (p' : ℤ)) (by omega)).hom y) ⟨p', σ.face j⟩)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [transport_map K, transport_trans, ← transport_map K]
            have haux : ∀ (q : ℤ) (hq : q = b' + (p' : ℤ)) (h1 : a + n = q) (h2 : q - (p' : ℤ) = b'),
                ((K.X b').map (σ.faceLastHom j)).hom
                  (transport K h2 (σ.face j).last (((z.v a q h1).hom y) ⟨p', σ.face j⟩)) =
                ((K.X b').map (σ.faceLastHom j)).hom
                  (transport K (by omega : b' + (p' : ℤ) - (p' : ℤ) = b') (σ.face j).last
                    (((z.v a (b' + (p' : ℤ)) (by omega)).hom y) ⟨p', σ.face j⟩)) := by
              rintro _ rfl _ _; rfl
            exact haux (b' + ((p' + 1 : ℕ) : ℤ) - 1) (by omega) _ _
          have hR_sum : ∀ j : Fin (p' + 2),
              (((((HK.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                (transport HK (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ)) (σ.face j).last
                  (Cochain.mk fun a₁ b₁ hab₁ =>
                    z.v a₁ (b₁ + (p' : ℤ)) (by omega) ≫ ModuleCat.ofHom (LinearMap.proj ⟨p', σ.face j⟩) ≫
                      (K.XIsoOfEq (by omega : b₁ + (p' : ℤ) - (p' : ℤ) = b₁)).hom.app
                        (σ.face j).last)) :
                  Cochain L (((cofc).obj K).obj σ.last) (m - ((p' + 1 : ℕ) : ℤ))).v a b' hab').hom) y =
              ((K.X b').map (σ.faceLastHom j)).hom
                (transport K (by omega : b' + (p' : ℤ) - (p' : ℤ) = b') (σ.face j).last
                  (((z.v a (b' + (p' : ℤ)) (by omega)).hom y) ⟨p', σ.face j⟩)) := by
            intro j
            have htr_co : ∀ (r s : ℤ) (hrs : r = s) (w : (HK.X r).obj (σ.face j).last)
                (h2 : a + s = b'),
                ((transport HK hrs (σ.face j).last w :
                  Cochain L (((cofc).obj K).obj (σ.face j).last) s).v a b' h2) =
                  ((w : Cochain L (((cofc).obj K).obj (σ.face j).last) r).v a b' (by omega)) := by
              rintro _ _ rfl _ _; simp
            change ((((Cochain.ofHom (𝟙 L)).comp
                (transport HK (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ)) (σ.face j).last _)
                (zero_add _)).comp
                (Cochain.ofHom (((cofc).obj K).map (σ.faceLastHom j))) (add_zero _)).v a b' hab').hom y = _
            erw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
              Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp, htr_co]
            rfl
          change (((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) • _ +
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) • _ + _ =
            ((((p' + 1 : ℕ) : ℤ).negOnePow : ℤ) •
              ((δ (n - ((p' + 1 : ℕ) : ℤ)) (m - ((p' + 1 : ℕ) : ℤ)) w₀).v a b' hab')).hom y +
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) • _
          simp only [xIsoOfEq_hom_app_hom]
          rw [h1, hR_d]
          erw [h2]
          have hsum_eq :
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                ((K.X b').map (σ.faceLastHom j)).hom
                  (transport K (by omega : b' + (p' : ℤ) - (p' : ℤ) = b') (σ.face j).last
                    (((z.v a (b' + (p' : ℤ)) (by omega)).hom y) ⟨p', σ.face j⟩)) =
              ∑ j : Fin (p' + 2), ((j.val : ℤ).negOnePow : ℤ) •
                (((((HK.X (m - ((p' + 1 : ℕ) : ℤ))).map (σ.faceLastHom j)).hom
                  (transport HK (by omega : n - (p' : ℤ) = m - ((p' + 1 : ℕ) : ℤ)) (σ.face j).last _) :
                    Cochain L (((cofc).obj K).obj σ.last) (m - ((p' + 1 : ℕ) : ℤ))).v a b' hab').hom) y :=
            Finset.sum_congr rfl fun j _ => congrArg (((j.val : ℤ).negOnePow : ℤ) • ·) (hR_sum j).symm
          refine (add_right_comm _ _ _).trans ?_
          congr 1))
    (fun {K₁ K₂} φ => by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      funext c
      refine Cochain.ext _ _ fun a b' hab' => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      change ((K₂.XIsoOfEq (by omega : b' + (c.1 : ℤ) - (c.1 : ℤ) = b')).hom.app c.2.last).hom
          ((((((Cochain.ofHom (𝟙 L)).comp z (zero_add n)).comp
            (Cochain.ofHom ((roosNormTotal (A := A) I).map φ)) (add_zero n)).v
            a (b' + (c.1 : ℤ)) (by omega)).hom y) c) =
        (((((Cochain.ofHom (𝟙 L)).comp _ (zero_add (n - (c.1 : ℤ)))).comp
          (Cochain.ofHom (((cofc).map φ).app c.2.last)) (add_zero (n - (c.1 : ℤ)))).v
          a b' hab').hom) y
      erw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
        Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v]
      exact (transport_f φ (by omega : b' + (c.1 : ℤ) - (c.1 : ℤ) = b') c.2.last _).symm)


/-- Valuewise functorial K-injective resolution on complexes of diagrams. -/
private def diagKInjRes (I : Type) [SmallCategory I] :
    CochainComplex (I ⥤ ModuleCat.{0} A) ℤ ⥤ CochainComplex (I ⥤ ModuleCat.{0} A) ℤ :=
  (cofc) ⋙ (Functor.whiskeringRight I _ _).obj
    (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) ⋙ collectQ

/-- Canonical quasi-isomorphism `K ⟶ diagKInjRes A I K`. -/
private def diagKInjIncl (I : Type) [SmallCategory I] :
    𝟭 (CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) ⟶ diagKInjRes A I :=
  Functor.whiskerRight
    (Functor.whiskerLeft (cofc)
      ((Functor.whiskeringRight I _ _).map
        (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A))))
    collectQ

private theorem diagKInjIncl_quasiIso (I : Type) [SmallCategory I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    QuasiIso ((diagKInjIncl A I).app K) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  exact (Stacks.Injectives.kInjectiveResolutionInclusion_quasiIso (ModuleCat.{0} A)
    ((((evaluation I (ModuleCat.{0} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K))

private theorem diagKInjRes_roos_isKInjective (I : Type) [PartialOrder I] [Finite I]
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    CochainComplex.IsKInjective ((roosNormTotal (A := A) I).obj ((diagKInjRes A I).obj K)) :=
  roosNormTotal_kInjective I ((diagKInjRes A I).obj K) fun i =>
    inferInstanceAs (CochainComplex.IsKInjective
      ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj
        ((((evaluation I (ModuleCat.{0} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K)))

/-- Natural isomorphism `roosNormTotal I ⋙ Q ≅ diagKInjRes A I ⋙ roosNormTotal I ⋙ Q`. -/
private def roosNormKInjQ (I : Type) [PartialOrder I] [Finite I] :
    roosNormTotal (A := A) I ⋙ DerivedCategory.Q ≅
      diagKInjRes A I ⋙ roosNormTotal (A := A) I ⋙ DerivedCategory.Q := by
  refine @asIso _ _ _ _
    (Functor.whiskerRight (Functor.whiskerRight (diagKInjIncl A I) (roosNormTotal (A := A) I))
      DerivedCategory.Q) ?_
  have : ∀ K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ,
      IsIso ((Functor.whiskerRight
        (Functor.whiskerRight (diagKInjIncl A I) (roosNormTotal (A := A) I))
        DerivedCategory.Q).app K) := by
    intro K
    change IsIso (DerivedCategory.Q.map ((roosNormTotal (A := A) I).map ((diagKInjIncl A I).app K)))
    have : QuasiIso ((diagKInjIncl A I).app K) := diagKInjIncl_quasiIso A I K
    have : QuasiIso ((roosNormTotal (A := A) I).map ((diagKInjIncl A I).app K)) :=
      roosNormTotal_quasiIso I ((diagKInjIncl A I).app K)
    exact Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} A) (.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)
  exact NatIso.isIso_of_isIso_app _

/-- Natural isomorphism on complexes computing `derivedCompletionFunctor` on
`(roosNormTotal I).obj ((diagKInjRes A I).obj K)` via `cechHom`. -/
private def roosKInjCechIso (I : Type) [PartialOrder I] [Finite I] {r : ℕ} (f : Fin r → A) :
    diagKInjRes A I ⋙ roosNormTotal (A := A) I ⋙ DerivedCategory.Q ⋙
        DerivedCompletion.derivedCompletionFunctor A f ≅
      diagKInjRes A I ⋙ roosNormTotal (A := A) I ⋙ cechHom A f ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun K =>
      have := diagKInjRes_roos_isKInjective A I K
      (derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((roosNormTotal (A := A) I).obj ((diagKInjRes A I).obj K)))
    (fun {K₁ K₂} φ => by
      have := diagKInjRes_roos_isKInjective A I K₁
      have := diagKInjRes_roos_isKInjective A I K₂
      have h := (derivedHomAdjunction (R := A)).homIso_naturality (𝟙 (cechCx A f))
        ((roosNormTotal (A := A) I).map ((diagKInjRes A I).map φ))
      rw [CategoryTheory.Functor.map_id, CategoryTheory.op_id] at h
      exact h)

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (derived `(p, ξ)`-completion in the
coefficient change). Valuewise derived completion commutes canonically with
`roosDerivedLimit I`. -/
def completeDiagram_rlim_iso (I : Type) [PartialOrder I] [Finite I] {r : ℕ} (f : Fin r → A) :
    roosDerivedLimit (A := A) I ⋙ DerivedCompletion.derivedCompletionFunctor A f ≅
      completeDiagram I A f ⋙ roosDerivedLimit (A := A) I :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (.up ℤ))
    (DerivedCategory.Q ⋙ roosDerivedLimit (A := A) I ⋙
      DerivedCompletion.derivedCompletionFunctor A f)
    (DerivedCategory.Q ⋙ completeDiagram I A f ⋙ roosDerivedLimit (A := A) I)
    (roosDerivedLimit (A := A) I ⋙ DerivedCompletion.derivedCompletionFunctor A f)
    (completeDiagram I A f ⋙ roosDerivedLimit (A := A) I)
    (Functor.isoWhiskerRight (roosDerivedLimitQ (A := A) I)
        (DerivedCompletion.derivedCompletionFunctor A f) ≪≫
      Functor.isoWhiskerRight (roosNormKInjQ A I)
        (DerivedCompletion.derivedCompletionFunctor A f) ≪≫
      roosKInjCechIso A I f ≪≫
      Functor.isoWhiskerLeft (diagKInjRes A I)
        (Functor.isoWhiskerRight (homComplex_roosNormTotal_iso A I (cechCx A f))
          DerivedCategory.Q) ≪≫
      Functor.isoWhiskerLeft (completeValues I A f) (roosDerivedLimitQ (A := A) I).symm ≪≫
      Functor.isoWhiskerRight (completeDiagramQ I A f).symm (roosDerivedLimit (A := A) I))

/-- Characterizing equation of `completeDiagram_rlim_iso` on a complex of diagrams: pass to the
valuewise functorial K-injective resolution, compute derived completion of its (K-injective) Roos
total complex by the Hom complex out of the extended Čech complex, and commute the Hom complex
with the Roos total complex strictly. -/
theorem completeDiagram_rlim_iso_hom_app_Q (I : Type) [PartialOrder I] [Finite I] {r : ℕ}
    (f : Fin r → A) (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    haveI : CochainComplex.IsKInjective ((roosNormTotal (A := A) I).obj
        (((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
          (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) ⋙ collectQ).obj K)) :=
      roosNormTotal_kInjective I _ fun i =>
        inferInstanceAs (CochainComplex.IsKInjective
          ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj
            ((((evaluation I (ModuleCat.{0} A)).obj i).mapHomologicalComplex (.up ℤ)).obj K)))
    (completeDiagram_rlim_iso A I f).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCompletion.derivedCompletionFunctor A f).map
          ((roosDerivedLimitQ (A := A) I).hom.app K) ≫
        (DerivedCompletion.derivedCompletionFunctor A f).map (DerivedCategory.Q.map
          ((roosNormTotal (A := A) I).map ((Functor.whiskerRight
            (Functor.whiskerLeft (cofc)
              ((Functor.whiskeringRight I _ _).map
                (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A))))
            collectQ).app K))) ≫
        ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
          ((roosNormTotal (A := A) I).obj
            (((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
              (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) ⋙ collectQ).obj K))).hom ≫
        DerivedCategory.Q.map ((homComplex_roosNormTotal_iso A I (cechCx A f)).hom.app
          (((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
            (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) ⋙ collectQ).obj K)) ≫
        (roosDerivedLimitQ (A := A) I).inv.app ((completeValues I A f).obj K) ≫
        (roosDerivedLimit (A := A) I).map ((completeDiagramQ I A f).inv.app K) := by
  simp [completeDiagram_rlim_iso, Localization.Lifting.iso, roosNormKInjQ, roosKInjCechIso]
  rfl


/-- `homComplex_roosNormTotal_iso` commutes with reindexing `roosNormPull u` on the nose. -/
theorem homComplex_roosNormTotal_iso_pull {I J : Type} [PartialOrder I] [PartialOrder J]
    (u : J ⥤ I) (L : CochainComplex (ModuleCat.{0} A) ℤ)
    (K : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    ((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L)).map
        ((roosNormPull (A := A) u).app K) ≫
      (homComplex_roosNormTotal_iso A J L).hom.app
        ((((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex (.up ℤ)).obj K) =
    (homComplex_roosNormTotal_iso A I L).hom.app K ≫
      (roosNormPull (A := A) u).app
        (((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
          ((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L)) ⋙ collectQ).obj K) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  funext c
  rcases c with ⟨p, τ⟩
  refine Cochain.ext _ _ fun a b' hab' => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  have hab'' : a + (n - (p : ℤ)) = b' := hab'
  let K' := (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapHomologicalComplex
    (.up ℤ)).obj K
  let HK : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ :=
    ((cofc) ⋙ (Functor.whiskeringRight I _ _).obj
      ((Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op L)) ⋙ collectQ).obj K
  change transport K' (by omega : b' + (p : ℤ) - (p : ℤ) = b') τ.last
      ((((((Cochain.ofHom (𝟙 L)).comp z (zero_add n)).comp
        (Cochain.ofHom ((roosNormPull (A := A) u).app K)) (add_zero n)).v
        a (b' + (p : ℤ)) (by omega)).hom y) ⟨p, τ⟩) = _
  erw [Cochain.comp_v _ _ (add_zero n) a (b' + (p : ℤ)) (b' + (p : ℤ)) (by omega)
    (add_zero _), Cochain.ofHom_v, Cochain.id_comp]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [roosNormPull_app_f]
  erw [roosNormPullF_apply]
  rw [HomologicalComplex.comp_f]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [roosNormPull_app_f]
  erw [roosNormPullF_apply]
  by_cases hs : StrictMono (fun m => u.obj (τ.toFun m))
  · simp only [hs, ↓reduceDIte]
    erw [transport_whiskerLeft]
    rfl
  · simp only [hs, ↓reduceDIte, map_zero]
    rfl

end CompletionCommutation

end Masullo.Foundations.PrismaticSite.RoosLimit
