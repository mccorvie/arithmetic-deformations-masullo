module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Transition
import StacksFrontier.CategoryTheory.Localization.NatTransMapDerivedCategory

/-!
# The conormal sequence, transitions and values

Complete, Theorem II.3.8.3.1, pp. 209–210. The projection of the conormal sequence is the
transition `S ⊗ᴸ K → T ⊗ᴸ K` of `HodgeTateSheaf_Transition`, for modules and for diagrams. The value
at an index of the sequence of a diagram is the sequence of its value, connecting maps included.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.Foundations.PrismaticSite.HodgeTate
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

section Abstract

variable {A S T : Type*} [Category* A] [Category* S] [Category* T]
  [Abelian A] [Abelian S] [Abelian T]
  [HasDerivedCategory A] [HasDerivedCategory S] [HasDerivedCategory T]
  {Us : S ⥤ A} {Ut : T ⥤ A} {V : T ⥤ S}
  [Us.Additive] [PreservesFiniteLimits Us] [PreservesFiniteColimits Us]
  [Ut.Additive] [PreservesFiniteLimits Ut] [PreservesFiniteColimits Ut]
  [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

theorem derivedComp_inv_Q (k : V ⋙ Us ≅ Ut) (K : CochainComplex T ℤ) :
    (derivedComp k).inv.app (DerivedCategory.Q.obj K) =
      Ut.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex k.inv (.up ℤ)).app K) ≫
        Us.mapDerivedCategoryFactors.inv.app ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
        Us.mapDerivedCategory.map (V.mapDerivedCategoryFactors.inv.app K) := by
  change (NatTrans.mapDerivedCategory k.inv).app _ ≫
    (Functor.mapDerivedCategoryCompIso V Us).inv.app _ = _
  rw [compIso_inv_app_Q, NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

private theorem transition_paste {C C' : Type*} [Category* C] [Category* C'] (F : C ⥤ C')
    {a b : C'} {x y z : C} {f : a ⟶ F.obj x} {g : x ⟶ y} {h : y ⟶ z} {u : a ⟶ b} {f' : b ⟶ F.obj y}
    {n v : C'} {u' : a ⟶ n} {s : n ⟶ b} {s' : b ⟶ n} {t : n ⟶ v} {r : v ⟶ F.obj z} {h' : z ⟶ y}
    (h₁ : f ≫ F.map g = u ≫ f') (hu : u = u' ≫ s) (hs : s ≫ s' = 𝟙 n)
    (hf : f' = s' ≫ t ≫ r ≫ F.map h') (hh : h' ≫ h = 𝟙 z) :
    f ≫ F.map (g ≫ h) = u' ≫ t ≫ r := by
  rw [F.map_comp, reassoc_of% h₁, hu, hf]
  simp only [Category.assoc, reassoc_of% hs, ← F.map_comp, hh, F.map_id, Category.comp_id]

/-- On a complex, a transition between derived reductions is induced by the transition between the
termwise reductions. -/
theorem formalTransition_model (k : V ⋙ Us ≅ Ut)
    {Ls : DerivedCategory A ⥤ DerivedCategory S} {Lt : DerivedCategory A ⥤ DerivedCategory T}
    (as : Ls ⊣ Us.mapDerivedCategory) (at' : Lt ⊣ Ut.mapDerivedCategory)
    {K : CochainComplex A ℤ} {Ks : CochainComplex S ℤ} {Kt : CochainComplex T ℤ}
    (us : K ⟶ (Us.mapHomologicalComplex (.up ℤ)).obj Ks)
    (ut : K ⟶ (Ut.mapHomologicalComplex (.up ℤ)).obj Kt)
    (qs : Ls.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj Ks)
    (qt : Lt.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj Kt)
    (hs : as.homEquiv _ _ qs = DerivedCategory.Q.map us ≫ Us.mapDerivedCategoryFactors.inv.app Ks)
    (ht : at'.homEquiv _ _ qt = DerivedCategory.Q.map ut ≫ Ut.mapDerivedCategoryFactors.inv.app Kt)
    (p : Ks ⟶ (V.mapHomologicalComplex (.up ℤ)).obj Kt)
    (hp : us ≫ (Us.mapHomologicalComplex (.up ℤ)).map p =
      ut ≫ (NatTrans.mapHomologicalComplex k.inv (.up ℤ)).app Kt) :
    formalTransition as at' (derivedComp k) (DerivedCategory.Q.obj K) ≫
        V.mapDerivedCategory.map qt ≫ V.mapDerivedCategoryFactors.hom.app Kt =
      qs ≫ DerivedCategory.Q.map p := by
  apply (as.homEquiv _ _).injective
  rw [as.homEquiv_naturality_right, as.homEquiv_naturality_right, hs]
  have e : as.homEquiv _ _ (formalTransition as at' (derivedComp k) (DerivedCategory.Q.obj K)) =
      at'.unit.app _ ≫ (derivedComp k).inv.app (Lt.obj (DerivedCategory.Q.obj K)) :=
    Equiv.apply_symm_apply _ _
  rw [e]
  have h₁ : (at'.unit.app _ ≫ (derivedComp k).inv.app (Lt.obj (DerivedCategory.Q.obj K))) ≫
      Us.mapDerivedCategory.map (V.mapDerivedCategory.map qt) =
      at'.homEquiv _ _ qt ≫ (derivedComp k).inv.app (DerivedCategory.Q.obj Kt) := by
    have n := (derivedComp k).inv.naturality qt
    dsimp only [Functor.comp_obj, Functor.comp_map] at n
    rw [Category.assoc, ← n, at'.homEquiv_unit, Category.assoc]
  refine (transition_paste Us.mapDerivedCategory h₁ ht (Iso.inv_hom_id_app _ _)
    (derivedComp_inv_Q k Kt) (Iso.inv_hom_id_app _ _)).trans ?_
  have n := Us.mapDerivedCategoryFactors.inv.naturality p
  dsimp only [Functor.comp_obj, Functor.comp_map] at n
  rw [Category.assoc, ← n, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hp]

end Abstract

section Modules
universe u
attribute [local instance] HasDerivedCategory.standard
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (c : ConormalData R S T)

private theorem proj_eq {A S : Type*} [Category* A] [Category* S] [Abelian A] [Abelian S]
    [HasDerivedCategory A] [HasDerivedCategory S]
    (𝒟 : DerivedSequence A S) (t : 𝒟.mid ⟶ 𝒟.thd)
    (h : ∀ K, t.app (DerivedCategory.Q.obj K) ≫ 𝒟.c₃.app K =
      𝒟.c₂.app K ≫ DerivedCategory.Q.map (𝒟.seq.obj K).g) : 𝒟.proj = t := by
  refine models_ext 𝒟.models fun K hK => ?_
  have := 𝒟.iso₃ K hK
  rw [← cancel_mono (𝒟.c₃.app K), h K]
  exact 𝒟.proj_app K

private theorem twistProj_unit (M : ModuleCat.{u+1} R) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj.{u+1} c.σ).unit.app M ≫
      (ModuleCat.restrictScalars.{u+1} c.σ).map (c.proj.app M)) x =
    ((ModuleCat.extendRestrictScalarsAdj.{u+1} c.ρ).unit.app M ≫
      (ModuleCat.restrictScalarsComp' c.σ c.τ c.ρ c.comp).hom.app _) x := by
  let := c.ρ.toAlgebra
  refine (twistProj_tmul c.σ c.ρ c.τ c.comp M 1 x).trans ?_
  exact congrArg (· ⊗ₜ[R] x) (map_one c.τ)

/-- The projection of the conormal sequence of modules is the transition map. -/
theorem module_proj (hc : c.Principal) (K : DerivedCategory (ModuleCat.{u+1} R)) :
    (moduleData c hc).sequence.proj.app K = moduleTransition c.σ c.τ c.ρ c.comp K := by
  let t : (moduleData c hc).sequence.mid ⟶ (moduleData c hc).sequence.thd :=
    { app := fun K => moduleTransition c.σ c.τ c.ρ c.comp K
      naturality := fun _ _ f => formalTransition_natural _ _ _ f }
  refine NatTrans.congr_app (proj_eq (moduleData c hc).sequence t fun K => ?_) K
  refine formalTransition_model (ModuleCat.restrictScalarsComp' c.σ c.τ c.ρ c.comp).symm
    (totalDerivedExtensionScalars.{u,u,u+1} c.σ).adjunction
    (totalDerivedExtensionScalars.{u,u,u+1} c.ρ).adjunction _ _ _ _
    (comparison_transpose c.σ K) (comparison_transpose c.ρ K) _ ?_
  ext n x
  exact twistProj_unit c (K.X n) x

variable (D₀ : Type (u + 1)) [SmallCategory D₀]

/-- The projection of the conormal sequence of diagrams is the transition map. -/
theorem diagram_proj (hc : c.Principal) (K : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) :
    (diagramData c D₀ hc).sequence.proj.app K = diagramTransition c.σ c.τ c.ρ c.comp K := by
  let t : (diagramData c D₀ hc).sequence.mid ⟶ (diagramData c D₀ hc).sequence.thd :=
    { app := fun K => diagramTransition c.σ c.τ c.ρ c.comp K
      naturality := fun _ _ f => formalTransition_natural _ _ _ f }
  refine NatTrans.congr_app (proj_eq (diagramData c D₀ hc).sequence t fun K => ?_) K
  refine formalTransition_model (V := resDiagFunctor (D₀ := D₀) c.τ)
    (Us := resDiagFunctor (D₀ := D₀) c.σ) (Ut := resDiagFunctor (D₀ := D₀) c.ρ)
    ((Functor.whiskeringRight D₀ _ _).mapIso
      (ModuleCat.restrictScalarsComp' c.σ c.τ c.ρ c.comp).symm)
    (extDiagramAdj D₀ c.σ) (extDiagramAdj D₀ c.ρ) _ _ _ _
    (diagComparison_transpose c.σ K) (diagComparison_transpose c.ρ K) _ ?_
  ext n j x
  exact twistProj_unit c ((K.X n).obj j) x

variable {D₀} (i : D₀)

/-- The derived reduction of a value, compared with the value of the derived reduction. -/
@[expose] def evalInv (σ : R →+* S) : extDiagram D₀ σ ⋙ evalDerived i ⟶
    evalDerived i ⋙ (totalDerivedExtensionScalars.{u,u,u+1} σ).functor :=
  inv (extEval D₀ σ i)

instance evalInv_isIso (σ : R →+* S) : IsIso (evalInv i σ) := by
  unfold evalInv
  infer_instance

theorem extEval_evalInv (σ : R →+* S) (K : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) :
    (extEval D₀ σ i).app K ≫ (evalInv i σ).app K = 𝟙 _ :=
  (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app (IsIso.hom_inv_id _) K)

theorem evalInv_extEval (σ : R →+* S) (K : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) :
    (evalInv i σ).app K ≫ (extEval D₀ σ i).app K = 𝟙 _ :=
  (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app (IsIso.inv_hom_id _) K)

private theorem invert {C : Type*} [Category* C] {a b x y z : C} {e : a ⟶ b} {e' : b ⟶ a}
    {q : b ⟶ x} {f : x ⟶ y} {l : a ⟶ z} {m : z ⟶ y} (he : e' ≫ e = 𝟙 b)
    (h : (e ≫ q) ≫ f = l ≫ m) {j : y ⟶ y} (hj : j = 𝟙 y) : e' ≫ l ≫ m = q ≫ f ≫ j := by
  rw [← h, hj, Category.assoc, reassoc_of% he, Category.comp_id]

/-- Evaluation at an index, as a comparison of the conormal sequences. -/
@[expose] def evalMap (hc : c.Principal) :
    CoefficientData.Map (diagramData c D₀ hc) (moduleData c hc)
    ((evaluation D₀ (ModuleCat.{u+1} R)).obj i) ((evaluation D₀ (ModuleCat.{u+1} S)).obj i)
    ((evaluation D₀ (ModuleCat.{u+1} T)).obj i) where
  thick := { app := fun M => 𝟙 ((ModuleCat.extendScalars.{u,u,u+1} c.σ).obj (M.obj i))
             naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  red := { app := fun M => 𝟙 ((ModuleCat.extendScalars.{u,u,u+1} c.ρ).obj (M.obj i))
           naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  sub := { app := fun M => 𝟙 (c.twist.obj (M.obj i))
           naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  quo := (evalResIso c.τ i).hom
  i M := (Category.comp_id _).trans (((congrArg (· ≫ _) ((Category.id_comp _).trans
    (c.twist.map_id _))).trans (Category.id_comp _)).symm)
  p M := ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((ModuleCat.restrictScalars.{u+1} c.τ).map_id _))).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  dthick := evalInv i c.σ
  dred := evalInv i c.ρ
  reg K := by
    rintro ⟨d, e, g, hK⟩
    exact ⟨d, e, g, fun n => have := hK n; inferInstanceAs (Mono ((d • 𝟙 (K.X n)).app i))⟩
  hthick K := by
    refine invert (evalInv_extEval i c.σ _) (diagComparison_value c.σ K i) ?_
    exact (congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => rfl)).trans
      (DerivedCategory.Q.map_id _)
  hred K := by
    refine invert (evalInv_extEval i c.ρ _) (diagComparison_value c.ρ K i) ?_
    exact (congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => rfl)).trans
      (DerivedCategory.Q.map_id _)

end Modules

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
