module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Classes
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cone
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Initial
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying

/-!
# The legs of the homotopy limit of a strict diagram

Paper: Complete I.1.6.4.3, p. 46.
The cone over the replacement of a strict diagram restricts to the replaced diagram, and its leg at
an object is the class of the evaluation of the total complex.
-/

public section
noncomputable section

open CategoryTheory TauCeti TauCeti.DGNerve Opposite Simplicial SSet
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim.Diagram

open SectionLimit Splice CAlgEndpoint

attribute [local instance] CategoryTheory.uliftCategory

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

/-- The projection of the limit to an object is the evaluation. -/
theorem pr_zero_eq (D : Diagram R J) (j : J) : D.pr (ComposableArrows.mk₀ j) 0 ∅ 0 =
    (Cochain.ofHom (D.system.evalAt j) : DGHom R 0 D.limit (D.X j)) := by
  refine ev_ext fun p q hq c ↦ ?_
  obtain rfl : q = p := by omega
  exact (D.ev_proj _ _ _ _ _ _ _ _ c).trans (Eq.trans (System.evalAt_f _ j q c).symm
    (ev_ofHom (X := D.limit) (Y := D.X j) (D.system.evalAt j) q c).symm)

/-- The edge of the cone to an object. -/
theorem leg_cone_edge (D : Diagram R J) (j : J) :
    ((joinLeg (K := nerve (ULift.{1} J)) (ComposableArrows.mk₀ (ULift.up.{1} j))).map D.cone).edge =
      (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem D.limit (D.X j) (D.system.evalAt j)⟩).edge := by
  have h : ((joinLeg (K := nerve (ULift.{1} J)) (ComposableArrows.mk₀ (ULift.up.{1} j))).map
      D.cone).edge = part D.cone (k := 0) (ComposableArrows.mk₀ (ULift.up.{1} j)) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  refine h.trans ((D.part_cone_vertex_edgeMk j).trans ?_)
  exact congrArg (fun f ↦ (dgNerve.edgeMk R (KInj R) f).edge) (Subtype.ext (D.pr_zero_eq j))

/-- The strict diagram of replacements is the diagram of the limit cone. -/
theorem toNerve_ofFunctor (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    (ofFunctor F).toNerve = nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ F) ≫ replaced R := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_)
  exact ofSimplices_simplex _ (fun κ ↦ Simplex.ofComposableArrows (κ ⋙ F ⋙ replacementFunctor R))
    (fun _ ↦ rfl) (fun κ α ↦ Simplex.map_ofComposableArrows (κ ⋙ F ⋙ replacementFunctor R) α)
    (down (k := n.unop.len) κ)

theorem inr_cone_ofFunctor (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    join.inr _ _ ≫ (ofFunctor F).cone =
      nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ F) ≫ replaced R :=
  (inr_cone _).trans (toNerve_ofFunctor F)

private theorem isIso_cast {E : Type*} [Category* E] {a a' b b' : E} (ha : a' = a) (hb : b = b')
    (f : a ⟶ b) (hf : IsIso f) : IsIso (eqToHom ha ≫ f ≫ eqToHom hb) := by
  subst ha hb
  simpa using hf

private theorem cast_solve {E : Type*} [Category* E] {a a' b b' c c' d : E} (h₁ : a' = a)
    (h₂ : b = b') (h₃ : c = c') (h₄ : c' = d) {u : a ⟶ d} {ψ : a' ⟶ b} {v : b' ⟶ c'}
    (h₅ : d = c) (h₆ : b = b')
    (h : eqToHom h₁ ≫ u ≫ eqToHom h₅ = ψ ≫ eqToHom h₆ ≫ v ≫ eqToHom h₃.symm) :
    u = (eqToHom h₁.symm ≫ ψ ≫ eqToHom h₂) ≫ v ≫ eqToHom h₄ := by
  subst h₁ h₂ h₃ h₄
  simpa using h

/-- **The leg of the limit cone.** Let `ν` be a quasi-isomorphism from a complex `N` to the total
complex of a strict diagram, with component `f` at an object `j`. The cone point is equivalent to
the replacement of `N`, and the leg at `j` is the replacement of `f`. -/
theorem exists_leg_eq (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    {N : CochainComplex (ModuleCat.{0} R) ℤ} (ν : N ⟶ (System.ofFunctor F).lim) (hν : QuasiIso ν)
    (j : J) (f : N ⟶ F.obj j) (hf : ν ≫ (System.ofFunctor F).evalAt j = f) :
    ∃ (ψ : HomotopyCategory.mk ((ofFunctor F).cone.app (op ⦋0⦌) (joinApex (nerve (ULift.{1} J)))) ⟶
        (diagram (replaced R)).obj N) (h : (diagram (replaced R)).obj (F.obj j) =
          HomotopyCategory.mk ((ofFunctor F).cone.app (op ⦋0⦌)
            ((join.inr Δ[0] (nerve (ULift.{1} J))).app (op ⦋0⦌)
                (nerveEquiv.symm (ULift.up.{1} j))))),
      IsIso ψ ∧ HomotopyCategory.homMk ((joinLeg (K := nerve (ULift.{1} J))
        (nerveEquiv.symm (ULift.up.{1} j))).map (ofFunctor F).cone) =
          ψ ≫ (diagram (replaced R)).map f ≫ eqToHom h := by
  let D := ofFunctor F
  let ν' : N ⟶ D.limit.obj := ν ≫ System.limMap (System.toReplacement F)
  have hν' : QuasiIso ν' := by
    have := System.quasiIso_limMap_toReplacement F
    exact quasiIso_comp _ _
  obtain ⟨ψ, hψ, hψ'⟩ := exists_classOf_eq D.limit ν' hν'
  have h₁ := hψ' (F.obj j) f (D.system.evalAt j) (by
    change (ν ≫ System.limMap (System.toReplacement F)) ≫ _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·)
      (System.limMap_evalAt (System.toReplacement F) j)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf))
  have a₀ : D.cone.app (op ⦋0⦌) (joinApex (nerve (ULift.{1} J))) = (dgNerveEquiv R _).symm D.limit :=
    (SSet.yonedaEquiv_comp _ _).symm.trans D.inl_cone_app
  have a₁ (M : CochainComplex (ModuleCat.{0} R) ℤ) : (dgNerveEquiv R _).symm (replacement M) =
      (replaced R).app (op ⦋0⦌) (nerveEquiv.symm M) :=
    (Equiv.symm_apply_eq _).2 (Eq.trans (b := Simplex.obj ((replaced R).app (op ⦋0⦌)
      (nerveEquiv.symm M)) 0) rfl (dgNerveEquiv_apply R _ _).symm)
  have a₂ : (replaced R).app (op ⦋0⦌) (nerveEquiv.symm (F.obj j)) = D.cone.app (op ⦋0⦌)
      ((join.inr Δ[0] (nerve (ULift.{1} J))).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up.{1} j))) := by
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up.{1} j)))
      (inr_cone_ofFunctor F)).symm
    exact congrArg ((replaced R).app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm
      ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ F) (ULift.up.{1} j)).symm
  refine ⟨eqToHom (congrArg _ a₀) ≫ ψ ≫ eqToHom (congrArg _ (a₁ N)), congrArg HomotopyCategory.mk
      a₂, ?_, ?_⟩
  · exact isIso_cast _ _ _ hψ
  · have h₂ := homMk_cast a₀ (a₂.symm.trans (a₁ (F.obj j)).symm) _
      (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem D.limit (D.X j) (D.system.evalAt j)⟩)
      (D.leg_cone_edge j)
    have h₃ := homMk_cast (a₁ N).symm (a₁ (F.obj j)).symm ((nerve.edgeMk f).map (replaced R))
      (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem (replacement N) (replacement (F.obj j))
        ((injectiveReplacement (ModuleCat.{0} R)).map f)⟩) (replaced_edge f)
    refine cast_solve _ _ (congrArg HomotopyCategory.mk (a₁ (F.obj j))) _ _ _
        (h₂.trans (h₁.trans (congrArg (ψ ≫ ·) h₃.symm)))

end Masullo.Complete.EInfinity.Holim.Diagram
