module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Change
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Values

/-!
# The conormal triangle of sheaf complexes

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17346–17423).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Section 6.

For ring maps `B → S → T` as for `B → B/J² → B/J`, `conormalTriangle` is the distinguished triangle
`K̄ ⊗ L → K₂ → K̄ →` of complexes of étale sheaves of `S`-modules, where `K̄` and `K₂` are the
sheafified derived reductions of the same coherent diagram of prismatic sections and `L` is the
conormal module. The second map is `reducedSheafTransition`. The third map is obtained from the
short exact sequences of a regular model of the diagram; no model of the sheaf complex is chosen and
no flatness of its terms is assumed.

`conormalTriangle_chart` computes the connecting map on derived sections over every chart.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.ADIV.PrimeComparison.HodgeTateChart
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (c : ConormalData P.obj.carrier S T)

/-- Derived sheafification commutes with a coefficient functor, on one complex of presheaves. -/
@[expose] def coefAt (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive] [Φ.IsRightAdjoint]
    [Φ.IsLeftAdjoint] (K : DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} T)) :
    (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory.obj
        ((diagCoef Φ (FormalEt X)ᵒᵖ).mapDerivedCategory.obj K) ≅
      (sheafCoef Φ (JEt X)).mapDerivedCategory.obj
        ((presheafToSheaf (JEt X) (ModuleCat.{u+1} T)).mapDerivedCategory.obj K) :=
  (asIso (coefSquare Φ (JEt X))).app K

/-- The conormal sequence of derived diagrams indexed by the étale charts. -/
@[expose] def chartSequence (hc : c.Principal) :
    DerivedSequence ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} P.obj.carrier)
    ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} S) :=
  (diagramData c (FormalEt X)ᵒᵖ hc).sequence

/-- The first map of the triangle of sheaves. -/
@[expose] def conormalInclusion (hc : c.Principal) :
    (sheafCoef c.twist (JEt X)).mapDerivedCategory.obj (reducedSheaf X c.ρ) ⟶
      reducedSheaf X c.σ :=
  (coefAt X c.twist (reducedPresheaf X c.ρ)).inv ≫
    (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory.map
      ((chartSequence X c hc).incl.app (chartDiagram X))

/-- The connecting map of derived presheaves. -/
@[expose] def presheafConnecting (hc : c.Principal) :
    ShiftedHom ((resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) c.τ).mapDerivedCategory.obj
        (reducedPresheaf X c.ρ))
      ((diagCoef c.twist (FormalEt X)ᵒᵖ).mapDerivedCategory.obj (reducedPresheaf X c.ρ)) (1 : ℤ) :=
  (chartSequence X c hc).conn.app (chartDiagram X)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The connecting map `K̄ ⟶ (K̄ ⊗ L)⟦1⟧` of complexes of
étale sheaves of `S`-modules. -/
@[expose] def conormalConnecting (hc : c.Principal) :
    ShiftedHom ((sheafRestrict (JEt X) c.τ).mapDerivedCategory.obj (reducedSheaf X c.ρ))
      ((sheafCoef c.twist (JEt X)).mapDerivedCategory.obj (reducedSheaf X c.ρ)) (1 : ℤ) :=
  (coefAt X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedPresheaf X c.ρ)).inv ≫
    ShiftedHom.map (presheafConnecting X c hc)
      (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory ≫
    (coefAt X c.twist (reducedPresheaf X c.ρ)).hom⟦(1 : ℤ)⟧'

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The triangle of sheaf complexes attached to
`J/J² → B/J² → B/J`. -/
@[expose] def conormalTriangle (hc : c.Principal) :
    Triangle (DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} S))) :=
  Triangle.mk (conormalInclusion X c hc) (reducedSheafTransition c.τ X c.σ c.ρ c.comp)
    (conormalConnecting X c hc)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The conormal triangle of sheaf complexes is
distinguished. -/
theorem conormalTriangle_distinguished (hc : c.Principal) : conormalTriangle X c hc ∈
    distTriang (DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} S))) := by
  let F := (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory
  let q₁ := coefAt X c.twist (reducedPresheaf X c.ρ)
  let q₃ := coefAt X (ModuleCat.restrictScalars.{u+1} c.τ) (reducedPresheaf X c.ρ)
  have h := F.map_distinguished _ ((chartSequence X c hc).triangle_distinguished (chartDiagram X))
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ q₁.symm (Iso.refl _) q₃.symm ?_ ?_ ?_)
  · exact Category.comp_id _
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (_ ≫ ·) q₃.hom_inv_id).trans ((Category.comp_id _).trans ?_)
    exact congrArg F.map (diagram_proj c _ hc (chartDiagram X)).symm
  · refine (Category.assoc _ _ _).trans (congrArg (q₃.inv ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact (Functor.map_comp _ _ _).symm.trans ((congrArg (shiftFunctor _ (1 : ℤ)).map
      q₁.hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))

/-- The second map of the conormal triangle is the transition of sheaf complexes. -/
theorem conormalTriangle_mor₂ (hc : c.Principal) :
    (conormalTriangle X c hc).mor₂ = reducedSheafTransition c.τ X c.σ c.ρ c.comp := by rfl

section Charts

/-- The comparison of a coefficient functor applied to the reduced cohomology of a chart with the
derived sections of the sheaf complex. -/
@[expose] def coefComparison (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive]
    [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] (V : FormalEt X) :
    Φ.mapDerivedCategory.obj ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj
        (RGammaDelta P V.obj)) ⟶
      (chartSections X S V).obj
        ((sheafCoef Φ (JEt X)).mapDerivedCategory.obj (reducedSheaf X c.ρ)) :=
  Φ.mapDerivedCategory.map (reducedComparison X c.ρ V) ≫
    (chartChange X Φ V).app (reducedSheaf X c.ρ)

/-- The connecting map of the conormal sequence of the prismatic cohomology of a chart. -/
@[expose] def chartConnecting (hc : c.Principal) (V : FormalEt X) :
    (ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj (RGammaDelta P V.obj)) ⟶
      (c.twist.mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj
          (RGammaDelta P V.obj)))⟦(1 : ℤ)⟧ :=
  (moduleData c hc).sequence.conn.app (RGammaDelta P V.obj)

private theorem shifted_pre {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ]
    [HasShift B ℤ] (F : A ⥤ B) [F.CommShift ℤ] {a b d : A} {n : ℤ} (g : a ⟶ b)
    (f : ShiftedHom b d n) :
    ShiftedHom.map (show ShiftedHom a d n from g ≫ f) F = F.map g ≫ ShiftedHom.map f F := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

private theorem shifted_post {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ]
    [HasShift B ℤ] (F : A ⥤ B) [F.CommShift ℤ] {a b d : A} {n : ℤ} (f : ShiftedHom a b n)
    (g : b ⟶ d) :
    ShiftedHom.map (show ShiftedHom a d n from f ≫ g⟦n⟧') F =
      ShiftedHom.map f F ≫ (F.map g)⟦n⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality]

/-- The unit of an adjunction compatible with shifts, on a shifted morphism. -/
private theorem unit_shifted {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ]
    [HasShift B ℤ] {F : A ⥤ B} {R : B ⥤ A} [F.CommShift ℤ] [R.CommShift ℤ] (a : F ⊣ R)
    [NatTrans.CommShift a.unit ℤ] {x y : A} {x' y' : B} {n : ℤ} (f : ShiftedHom x y n)
    (q : F.obj x ≅ x') (q' : F.obj y ⟶ y') :
    (a.unit.app x ≫ R.map q.hom) ≫ ShiftedHom.map
        (show ShiftedHom x' y' n from q.inv ≫ ShiftedHom.map f F ≫ q'⟦n⟧') R =
      f ≫ (a.unit.app y ≫ R.map q')⟦n⟧' := by
  have h := ShiftedHom.map_naturality f a.unit
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.id_map, ShiftedHom.comp_map] at h
  have e := (shifted_pre R q.inv (show ShiftedHom _ y' n from ShiftedHom.map f F ≫ q'⟦n⟧')).trans
    (congrArg (R.map q.inv ≫ ·) (shifted_post R (ShiftedHom.map f F) q'))
  rw [Functor.map_comp, reassoc_of% h, e, Category.assoc, ← R.map_comp_assoc, q.hom_inv_id,
    R.map_id, Category.id_comp]

/-- The connecting map of the triangle of sheaves extends the connecting map of derived presheaves
along the sheafification units. -/
private theorem connecting_unit (hc : c.Principal) :
    ((diagCoef (ModuleCat.restrictScalars.{u+1} c.τ) (FormalEt X)ᵒᵖ).mapDerivedCategory.map
        (reducedSheafUnit X c.ρ) ≫
          (sectionsCoef (ModuleCat.restrictScalars.{u+1} c.τ) (JEt X)).app (reducedSheaf X c.ρ)) ≫
        ShiftedHom.map (conormalConnecting X c hc)
          (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor =
      presheafConnecting X c hc ≫
        ((diagCoef c.twist (FormalEt X)ᵒᵖ).mapDerivedCategory.map (reducedSheafUnit X c.ρ) ≫
          (sectionsCoef c.twist (JEt X)).app (reducedSheaf X c.ρ))⟦(1 : ℤ)⟧' := by
  have := derivedReflection_shift (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S))
  have h₃ := sectionsCoef_unit (ModuleCat.restrictScalars.{u+1} c.τ) (JEt X)
    (reducedPresheaf X c.ρ)
  have h₁ := sectionsCoef_unit c.twist (JEt X) (reducedPresheaf X c.ρ)
  refine (congrArg (· ≫ _) h₃).trans (Eq.trans ?_ (congrArg (fun t => presheafConnecting X c hc ≫
    (shiftFunctor _ (1 : ℤ)).map t) h₁).symm)
  exact unit_shifted (derivedReflection (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S)))
    (presheafConnecting X c hc) (coefAt X (ModuleCat.restrictScalars.{u+1} c.τ) _)
    (coefAt X c.twist _).hom

/-- The isomorphism `reducedAt` in terms of `evalInv`. -/
theorem reducedAt_hom (V : FormalEt X) : (reducedAt X c.ρ V).hom =
    (evalInv (op V) c.ρ).app (chartDiagram X) ≫
      (totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.map
        (sectionDiagramAt P (forgetEt X).op (op V)).hom := by
  have h := extEval_evalInv (op V) c.ρ (chartDiagram X)
  have hi : IsIso ((extEval (FormalEt X)ᵒᵖ c.ρ (op V)).app (chartDiagram X)) := inferInstance
  refine congrArg (· ≫ _) ?_
  change inv ((extEval (FormalEt X)ᵒᵖ c.ρ (op V)).app (chartDiagram X)) = _
  exact IsIso.inv_eq_of_hom_inv_id h

/-- The value of an outer term of the presheaf sequence on a chart. -/
private def outerAt (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive]
    [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] (V : FormalEt X) :
    (evalDerived (op V)).obj ((diagCoef Φ (FormalEt X)ᵒᵖ).mapDerivedCategory.obj
        (reducedPresheaf X c.ρ)) ≅
      Φ.mapDerivedCategory.obj ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).functor.obj
        (RGammaDelta P V.obj)) :=
  (asIso (evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V))).app _ ≪≫
    Φ.mapDerivedCategory.mapIso (reducedAt X c.ρ V)

private theorem paste_outer {C : Type*} [Category* C] {a b d e f g : C} {x : a ⟶ b} {y : b ⟶ d}
    {z : d ⟶ e} {w : e ⟶ f} {v : b ⟶ e} {u : a ⟶ g} {t : g ⟶ e} {s : g ⟶ f} (h₁ : y ≫ z = v)
    (h₂ : x ≫ v = u ≫ t) (h₃ : t ≫ w = s) : (x ≫ y) ≫ z ≫ w = u ≫ s := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃]

private theorem paste_connecting {C : Type*} [Category* C] [HasShift C ℤ] {a b d e f g : C}
    {δ : a ⟶ b⟦(1 : ℤ)⟧} {x : b ⟶ d} {y₁ : b ⟶ e} {y₂ : e ⟶ d} {z : a ⟶ f} {w₁ : a ⟶ g}
    {w₂ : g ⟶ f} {ε : f ⟶ d⟦(1 : ℤ)⟧} {ε' : g ⟶ e⟦(1 : ℤ)⟧}
    (h₁ : x = y₁ ≫ y₂) (h₂ : z = w₁ ≫ w₂)
    (hδ : δ ≫ y₁⟦(1 : ℤ)⟧' = w₁ ≫ ε') (hn : w₂ ≫ ε = ε' ≫ y₂⟦(1 : ℤ)⟧') :
    δ ≫ x⟦(1 : ℤ)⟧' = z ≫ ε := by
  rw [h₁, h₂, Functor.map_comp, reassoc_of% hδ, Category.assoc, hn]

private theorem paste_chart {C : Type*} [Category* C] {a b d e f g : C}
    {w : a ⟶ b} {q : b ⟶ d} {m m' : d ⟶ e} {u : a ⟶ d} {δ : a ⟶ f} {u' : f ⟶ e} {w' : f ⟶ g}
    {q' : g ⟶ e} {ε : b ⟶ g} (hm : m = m') (hu : w ≫ q = u) (hδ : u ≫ m' = δ ≫ u')
    (hu' : w' ≫ q' = u') (hε : δ ≫ w' = w ≫ ε) : w ≫ q ≫ m = w ≫ ε ≫ q' := by
  rw [hm, reassoc_of% hu, hδ, ← hu', reassoc_of% hε]

private theorem outerAt_comparison (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive]
    [Φ.IsRightAdjoint] [Φ.IsLeftAdjoint] (V : FormalEt X) :
    (outerAt X c Φ V).hom ≫ coefComparison X c Φ V =
      (evalDerived (op V)).map ((diagCoef Φ (FormalEt X)ᵒᵖ).mapDerivedCategory.map
        (reducedSheafUnit X c.ρ) ≫ (sectionsCoef Φ (JEt X)).app (reducedSheaf X c.ρ)) := by
  have n := (evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V)).naturality (reducedSheafUnit X c.ρ)
  have h := chartChange_app X Φ V (reducedSheaf X c.ρ)
  dsimp only [Functor.comp_obj, Functor.comp_map] at n
  have e : (reducedAt X c.ρ V).hom ≫ reducedComparison X c.ρ V =
      (evalDerived (op V)).map (reducedSheafUnit X c.ρ) := (reducedAt X c.ρ V).hom_inv_id_assoc _
  have e' := (Φ.mapDerivedCategory.map_comp _ _).symm.trans (congrArg Φ.mapDerivedCategory.map e)
  refine (paste_outer e' n.symm h).trans ((evalDerived (op V)).map_comp _ _).symm

private theorem outerAt_connecting (hc : c.Principal) (V : FormalEt X) :
    ShiftedHom.map (presheafConnecting X c hc)
          ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).obj (op V)).mapDerivedCategory ≫
        (outerAt X c c.twist V).hom⟦(1 : ℤ)⟧' =
      (outerAt X c (ModuleCat.restrictScalars.{u+1} c.τ) V).hom ≫ chartConnecting X c hc V := by
  have h := (evalMap c (op V) hc).change.conn (chartDiagram X)
  have n := (moduleData c hc).sequence.conn.naturality
    (sectionDiagramAt P (forgetEt X).op (op V)).hom
  have e (Φ : ModuleCat.{u+1} T ⥤ ModuleCat.{u+1} S) [Φ.Additive] [Φ.IsRightAdjoint]
      [Φ.IsLeftAdjoint] := (congrArg ((evalCoef Φ (D₀ := (FormalEt X)ᵒᵖ) (op V)).app
        (reducedPresheaf X c.ρ) ≫ ·) ((congrArg Φ.mapDerivedCategory.map
          (reducedAt_hom X c V)).trans (Φ.mapDerivedCategory.map_comp _ _))).trans
            (Category.assoc _ _ _).symm
  exact paste_connecting (e c.twist) (e (ModuleCat.restrictScalars.{u+1} c.τ)) h n

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On the derived sections of every étale chart, the
connecting map of the conormal triangle of sheaf complexes is the connecting map of the conormal
sequence of the prismatic cohomology of the chart. There is no sign. -/
theorem conormalTriangle_chart (hc : c.Principal) (V : FormalEt X) :
    coefComparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V ≫
        ShiftedHom.map (conormalConnecting X c hc) (chartSections X S V) =
      chartConnecting X c hc V ≫ (coefComparison X c c.twist V)⟦(1 : ℤ)⟧' := by
  let E := ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).obj (op V)).mapDerivedCategory
  let R := (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor
  rw [← cancel_epi (outerAt X c (ModuleCat.restrictScalars.{u+1} c.τ) V).hom]
  have e : ShiftedHom.map (conormalConnecting X c hc) (chartSections X S V) =
      ShiftedHom.map (ShiftedHom.map (conormalConnecting X c hc) R) E :=
    ShiftedHom.comp_map (conormalConnecting X c hc) R E
  have h₃ := outerAt_comparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V
  have h₁ := congrArg (shiftFunctor (DerivedCategory (ModuleCat.{u+1} S)) (1 : ℤ)).map
    (outerAt_comparison X c c.twist V)
  have h := congrArg (fun t => ShiftedHom.map (show ShiftedHom _ _ (1 : ℤ) from t) E)
    (connecting_unit X c hc)
  exact paste_chart e h₃ (((shifted_pre E _ _).symm.trans h).trans (shifted_post E _ _))
    ((Functor.map_comp _ _ _).symm.trans h₁) (outerAt_connecting X c hc V)

private theorem inclusion_unit (hc : c.Principal) :
    ((diagCoef c.twist (FormalEt X)ᵒᵖ).mapDerivedCategory.map (reducedSheafUnit X c.ρ) ≫
          (sectionsCoef c.twist (JEt X)).app (reducedSheaf X c.ρ)) ≫
        (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor.map
          (conormalInclusion X c hc) =
      (chartSequence X c hc).incl.app (chartDiagram X) ≫ reducedSheafUnit X c.σ := by
  let a := derivedReflection (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S))
  have h₁ := sectionsCoef_unit c.twist (JEt X) (reducedPresheaf X c.ρ)
  refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (((sheafToPresheaf (JEt X)
    (ModuleCat.{u+1} S)).rightDerivedFunctor.map_comp _ _).symm.trans (congrArg
      (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor.map
        ((coefAt X c.twist (reducedPresheaf X c.ρ)).hom_inv_id_assoc _)))).trans ?_
  exact (a.unit.naturality ((chartSequence X c hc).incl.app (chartDiagram X))).symm

private theorem paste_incl {C : Type*} [Category* C] {a b d f g h k : C} {w₁ : a ⟶ b}
    {w₂ : b ⟶ d} {i : a ⟶ f} {r : f ⟶ g} {r' : g ⟶ h} {s : h ⟶ k}
    {i' : d ⟶ h} {m : b ⟶ g} {q : f ⟶ k} {q' : f ⟶ h} (hr : q' = r ≫ r') (hs : q' ≫ s = q)
    (h₁ : i ≫ r = w₁ ≫ m) (h₂ : w₂ ≫ i' = m ≫ r') : i ≫ q = (w₁ ≫ w₂) ≫ i' ≫ s := by
  rw [← hs, hr, Category.assoc, reassoc_of% h₁, Category.assoc, reassoc_of% h₂]

/-- On derived sections of every chart, the first map of the conormal triangle of sheaf complexes
is the inclusion of the conormal sequence of the prismatic cohomology of the chart. -/
theorem conormalInclusion_chart (hc : c.Principal) (V : FormalEt X) :
    coefComparison X c c.twist V ≫ (chartSections X S V).map (conormalInclusion X c hc) =
      (moduleData c hc).sequence.incl.app (RGammaDelta P V.obj) ≫ reducedComparison X c.σ V := by
  refine (cancel_epi (outerAt X c c.twist V).hom).mp ?_
  have h := ((evalDerived (op V)).map_comp _ _).symm.trans ((congrArg (evalDerived (op V)).map
    (inclusion_unit X c hc)).trans ((evalDerived (op V)).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (outerAt_comparison X c c.twist V)).trans (h.trans ?_))
  have e : (outerAt X c c.twist V).hom = _ := (congrArg ((evalCoef c.twist (D₀ := (FormalEt X)ᵒᵖ)
    (op V)).app (reducedPresheaf X c.ρ) ≫ ·) ((congrArg c.twist.mapDerivedCategory.map
      (reducedAt_hom X c V)).trans (c.twist.mapDerivedCategory.map_comp _ _))).trans
        (Category.assoc _ _ _).symm
  have hσ : (reducedAt X c.σ V).hom = (evalInv (op V) c.σ).app (chartDiagram X) ≫
      (totalDerivedExtensionScalars.{u,u,u+1} c.σ).functor.map
        (sectionDiagramAt P (forgetEt X).op (op V)).hom :=
    congrArg (· ≫ _) (IsIso.inv_eq_of_hom_inv_id (extEval_evalInv (op V) c.σ (chartDiagram X)))
  rw [e]
  exact paste_incl hσ ((reducedAt X c.σ V).hom_inv_id_assoc _)
    ((evalMap c (op V) hc).change.incl (chartDiagram X))
    ((moduleData c hc).sequence.incl.naturality (sectionDiagramAt P (forgetEt X).op (op V)).hom)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The conormal triangle of the prismatic cohomology of a
chart maps to the derived sections of the conormal triangle of sheaf complexes. -/
@[expose] def conormalTriangleAt (hc : c.Principal) (V : FormalEt X) :
    (moduleData c hc).sequence.triangle (RGammaDelta P V.obj) ⟶
      (chartSections X S V).mapTriangle.obj (conormalTriangle X c hc) where
  hom₁ := coefComparison X c c.twist V
  hom₂ := reducedComparison X c.σ V
  hom₃ := coefComparison X c (ModuleCat.restrictScalars.{u+1} c.τ) V
  comm₁ := (conormalInclusion_chart X c hc V).symm
  comm₂ := ((reducedSheafTransition_at X c.σ c.τ c.ρ c.comp V).trans
    (congrArg (· ≫ _) (module_proj c hc _).symm)).symm
  comm₃ := (conormalTriangle_chart X c hc V).symm

/-- For a smooth target the reduced comparison along `R → T` is an isomorphism. -/
theorem reducedComparison_quotient_isIso (hc : c.Principal) (hX : SmoothPadic P X)
    (V : FormalEt X) : IsIso (reducedComparison X c.ρ V) := by
  obtain ⟨d, e, g⟩ := hc
  exact reducedComparison_isIso X c.ρ d c.surjective_quot g.ker_eq g.regular hX V

/-- For a smooth target the reduced comparison along `R → S` is an isomorphism. -/
theorem reducedComparison_thickening_isIso (hc : c.Principal) (hX : SmoothPadic P X)
    (V : FormalEt X) : IsIso (reducedComparison X c.σ V) := by
  obtain ⟨d, e, g⟩ := hc
  exact reducedComparison_isIso X c.σ (d * d) c.surjective g.ker_thick_eq
    (mul_mem g.regular g.regular) hX V

/-- For a smooth target `chartScalars` is an isomorphism on the reduced complex. -/
theorem chartScalars_reduced_isIso (hc : c.Principal) (hX : SmoothPadic P X) (V : FormalEt X) :
    IsIso ((chartScalars X c.τ V).app (reducedSheaf X c.ρ)) := by
  obtain ⟨d, e, g⟩ := hc
  exact chartScalars_isIso X c.σ c.τ c.ρ c.comp (d * d) d c.surjective g.ker_thick_eq
    (mul_mem g.regular g.regular) c.surjective_quot g.ker_eq g.regular hX V

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. For a smooth target the derived sections of the conormal
triangle on every étale chart are the conormal triangle of its prismatic cohomology. -/
theorem conormalTriangleAt_isIso (hc : c.Principal) (hX : SmoothPadic P X) (V : FormalEt X) :
    IsIso (conormalTriangleAt X c hc V) := by
  have h₂ : IsIso (conormalTriangleAt X c hc V).hom₂ :=
    reducedComparison_thickening_isIso X c hc hX V
  have h₃ : IsIso (conormalTriangleAt X c hc V).hom₃ :=
    IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _
      (reducedComparison_quotient_isIso X c hc hX V)) (chartScalars_reduced_isIso X c hc hX V)
  have h₁ : IsIso (conormalTriangleAt X c hc V).hom₁ := isIso₁_of_isIso₂₃ _
    ((moduleData c hc).sequence.triangle_distinguished _)
    ((chartSections X S V).map_distinguished _ (conormalTriangle_distinguished X c hc)) h₂ h₃
  exact Triangle.isIso_of_isIsos _ h₁ h₂ h₃

/-- For a smooth target the comparison for the conormal twist is an isomorphism. -/
theorem coefComparison_twist_isIso (hc : c.Principal) (hX : SmoothPadic P X) (V : FormalEt X) :
    IsIso (coefComparison X c c.twist V) := by
  have := conormalTriangleAt_isIso X c hc hX V
  exact inferInstanceAs (IsIso (conormalTriangleAt X c hc V).hom₁)

/-- For a smooth target the conormal twist commutes with derived sections of the reduced complex. -/
theorem chartChange_twist_isIso (hc : c.Principal) (hX : SmoothPadic P X) (V : FormalEt X) :
    IsIso ((chartChange X c.twist V).app (reducedSheaf X c.ρ)) := by
  have h := coefComparison_twist_isIso X c hc hX V
  have h' : IsIso (c.twist.mapDerivedCategory.map (reducedComparison X c.ρ V)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (reducedComparison_quotient_isIso X c hc hX V)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h' h

end Charts

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
