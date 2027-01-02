module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Local
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom
import Masullo.Foundations.PrismaticSite.EtaleDescent

/-!
# Reduction of prismatic sections over the small étale site

Complete, Theorem II.3.8.3.1, p. 209 (TeX 17346-17355).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9.

Let `P = (B, I)` be a bounded prism, `X` a formal target over it and `σ : B → S` a ring map.
`reducedPresheaf X σ` is the derived extension of scalars along `σ` of the coherent diagram of
prismatic sections of the étale charts of `X`, as an object of
`DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat S)`. Its value at every chart `V` is the derived
extension of scalars of `RGammaDelta P V.obj` (`reducedAt`), compatibly with restriction and with
the reduction map.

`reducedSheaf X σ` is its sheafification, a complex of étale sheaves of `S`-modules. If `σ` is the
quotient by a nonzerodivisor and `X` is smooth, `reducedEval` computes its derived sections on
every chart. The ring `S` is only a target of the ring map `σ`; no prism structure on `S` is used.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.HodgeTate

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory DiagramExtension
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

section Paste
variable {C : Type*} [Category* C]

private theorem paste_natural {A A' B B' D D' : C} (x : A ⟶ B) (x' : A' ⟶ B') [IsIso x]
    [IsIso x'] {m : A ⟶ A'} {n : B ⟶ B'} {f : A ⟶ D} {f' : A' ⟶ D'} {r : D ⟶ D'}
    (h : m ≫ x' = x ≫ n) (h' : m ≫ f' = f ≫ r) :
    n ≫ inv x' ≫ f' = (inv x ≫ f) ≫ r := by
  rw [Category.assoc, ← h', IsIso.eq_inv_comp, ← reassoc_of% h, IsIso.hom_inv_id_assoc]

private theorem paste_unit {C' : Type*} [Category* C'] (R : C' ⥤ C) {A B E : C} {X Y Z : C'}
    {m : A ⟶ B} {q : B ⟶ R.obj Y} {t : A ⟶ R.obj X} (x : X ⟶ Y) [IsIso x] {f : X ⟶ Z}
    {s : A ⟶ E} {w : E ⟶ R.obj Z} (h : t ≫ R.map x = m ≫ q) (h' : t ≫ R.map f = s ≫ w) :
    m ≫ q ≫ R.map (inv x ≫ f) = s ≫ w := by
  rw [← h', ← reassoc_of% h, ← R.map_comp, IsIso.hom_inv_id_assoc]

private theorem inv_square {A A' B B' : C} (x : A ≅ B) (x' : A' ≅ B') {m : A ⟶ A'} {n : B ⟶ B'}
    (h : m ≫ x'.hom = x.hom ≫ n) : x.inv ≫ m = n ≫ x'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

private theorem paste_squares {A A' B B' D D' : C} {x : A ⟶ B} {y : B ⟶ D} {x' : A' ⟶ B'}
    {y' : B' ⟶ D'} {m : A ⟶ A'} {n : B ⟶ B'} {r : D ⟶ D'} (h : x ≫ n = m ≫ x')
    (h' : y ≫ r = n ≫ y') : (x ≫ y) ≫ r = m ≫ x' ≫ y' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem map_square {D : Type*} [Category* D] (F : C ⥤ D) {A B B' E : C} {a : A ⟶ B}
    {b : B ⟶ E} {c : A ⟶ B'} {d : B' ⟶ E} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]
end Paste

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)

/-- The coherent diagram of prismatic sections of the étale charts of `X`. -/
@[expose] def chartDiagram :
    DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} P.obj.carrier) :=
  Plus.ι.obj (sectionDiagram P (forgetEt X).op)

section Presheaf
variable {S : Type u} [CommRing S] (σ : P.obj.carrier →+* S)

/-- Paper: Theorem II.3.8.3.1, p. 209. The coherent derived presheaf of `S`-modules obtained from
the prismatic sections of the étale charts by derived extension of scalars along `σ`. -/
@[expose] def reducedPresheaf : DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} S) :=
  (extDiagram (FormalEt X)ᵒᵖ σ).obj (chartDiagram X)

/-- The reduction map on coherent diagrams. -/
@[expose] def reducedUnit : chartDiagram X ⟶
    (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) σ).mapDerivedCategory.obj (reducedPresheaf X σ) :=
  (extDiagramAdj (FormalEt X)ᵒᵖ σ).unit.app (chartDiagram X)

/-- Paper: Theorem II.3.8.3.1, p. 209. The value of the reduced presheaf at an étale chart is the
derived extension of scalars of the prismatic cohomology of the chart. -/
@[expose] def reducedAt (V : FormalEt X) :
    (evalDerived (op V)).obj (reducedPresheaf X σ) ≅
      (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.obj (RGammaDelta P V.obj) :=
  (@asIso _ _ _ _ ((extEval (FormalEt X)ᵒᵖ σ (op V)).app (chartDiagram X))
    (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (extEval_isIso (FormalEt X)ᵒᵖ σ (op V)) _)).symm ≪≫
    (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.mapIso
      (sectionDiagramAt P (forgetEt X).op (op V))

/-- The values of the reduced presheaf respect restriction between étale charts. -/
theorem reducedAt_natural {V W : FormalEt X} (f : V ⟶ W) :
    (NatTrans.mapDerivedCategory ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).map f.op)).app
          (reducedPresheaf X σ) ≫ (reducedAt X σ V).hom =
      (reducedAt X σ W).hom ≫
        (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.map (deltaPullback P f.left) := by
  have hi := extEval_isIso (FormalEt X)ᵒᵖ σ (op V)
  have hj := extEval_isIso (FormalEt X)ᵒᵖ σ (op W)
  exact paste_natural ((extEval (FormalEt X)ᵒᵖ σ (op W)).app (chartDiagram X))
    ((extEval (FormalEt X)ᵒᵖ σ (op V)).app (chartDiagram X))
    (extEval_natural (FormalEt X)ᵒᵖ σ f.op (chartDiagram X))
    (map_square (totalDerivedExtensionScalars.{u,u,u+1} σ).functor
      (sectionDiagramAt_natural P (forgetEt X).op f.op))

/-- At every chart, the reduction map of diagrams is the reduction map of the prismatic
cohomology of the chart. -/
theorem reducedAt_unit (V : FormalEt X) :
    (evalDerived (op V)).map (reducedUnit X σ) ≫
        (evalSquare (FormalEt X)ᵒᵖ σ (op V)).app (reducedPresheaf X σ) ≫
          (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (reducedAt X σ V).hom =
      (sectionDiagramAt P (forgetEt X).op (op V)).hom ≫
        (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction.unit.app (RGammaDelta P V.obj) := by
  have hi := extEval_isIso (FormalEt X)ᵒᵖ σ (op V)
  let D := totalDerivedExtensionScalars.{u,u,u+1} σ
  exact paste_unit (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory
    ((extEval (FormalEt X)ᵒᵖ σ (op V)).app (chartDiagram X))
    (unit_mateEquiv_symm (extDiagramAdj (FormalEt X)ᵒᵖ σ) D.adjunction
      (evalSquare (FormalEt X)ᵒᵖ σ (op V)) (chartDiagram X)).symm
    (D.adjunction.unit.naturality (sectionDiagramAt P (forgetEt X).op (op V)).hom).symm

/-- Paper: Theorem II.3.8.3.1, p. 209. If `σ` is the quotient by a nonzerodivisor `d`, the reduction
map is the cofibre of multiplication by `d` on the coherent diagram of prismatic sections. -/
theorem reducedPresheaf_triangle (d : P.obj.carrier) (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hr : d ∈ nonZeroDivisors P.obj.carrier) :
    ∃ δ, Pretriangulated.Triangle.mk (d • 𝟙 (chartDiagram X)) (reducedUnit X σ) δ ∈
      distTriang (DerivedCategory ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u+1} P.obj.carrier)) :=
  reduction_triangle σ d hσ hk hr (chartDiagram X)
end Presheaf

section Sheaf

/-- Derived sections on an étale chart of a complex of étale sheaves of `S`-modules. The inclusion
of sheaves into presheaves is derived; evaluation at the chart is exact. -/
@[expose] def chartSections (S : Type u) [CommRing S] (V : FormalEt X) :
    DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} S)) ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor ⋙ evalDerived (op V)

/-- Restriction of derived sections along a map of charts. -/
@[expose] def chartRestrict (S : Type u) [CommRing S] {V W : FormalEt X} (f : V ⟶ W) :
    chartSections X S W ⟶ chartSections X S V :=
  Functor.whiskerLeft _
    (NatTrans.mapDerivedCategory ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).map f.op))

variable {S : Type u} [CommRing S] (σ : P.obj.carrier →+* S)

/-- Paper: Theorem II.3.8.3.1, p. 209. The complex of étale sheaves of `S`-modules associated with
the reduced presheaf. -/
@[expose] def reducedSheaf : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u+1} S)) :=
  (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory.obj (reducedPresheaf X σ)

/-- The derived sheafification unit of the reduced presheaf. -/
@[expose] def reducedSheafUnit : reducedPresheaf X σ ⟶
    (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor.obj (reducedSheaf X σ) :=
  (derivedReflection (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S))).unit.app
    (reducedPresheaf X σ)

/-- The canonical map from the reduced cohomology of a chart to the derived sections of the
associated sheaf complex. It exists without hypotheses. -/
@[expose] def reducedComparison (V : FormalEt X) :
    (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.obj (RGammaDelta P V.obj) ⟶
      (chartSections X S V).obj (reducedSheaf X σ) :=
  (reducedAt X σ V).inv ≫ (evalDerived (op V)).map (reducedSheafUnit X σ)

/-- The canonical maps respect restriction between étale charts. -/
theorem reducedComparison_natural {V W : FormalEt X} (f : V ⟶ W) :
    reducedComparison X σ W ≫ (chartRestrict X S f).app (reducedSheaf X σ) =
      (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.map (deltaPullback P f.left) ≫
        reducedComparison X σ V :=
  paste_squares (inv_square _ _ (reducedAt_natural X σ f))
    ((NatTrans.mapDerivedCategory
      ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).map f.op)).naturality (reducedSheafUnit X σ))

/-- The coherent diagram of prismatic sections satisfies étale descent over `B` itself. This
removes the universe lift of the coefficient ring from `bs_4_4_etale_descent`. -/
theorem chartDiagram_local (hX : SmoothPadic P X) :
    IsLocalComplex (presheafToSheaf (JEt X) (ModuleCat.{u+1} P.obj.carrier)) (chartDiagram X) := by
  obtain ⟨θ, -⟩ := sectionDiagram_deltaEtPre P X
  exact local_of_iso _ θ.symm (local_lower (JEt X) P.obj.carrier (bs_4_4_etale_descent P X hX))

/-- Paper: Theorem II.3.8.3.1, p. 209. For a smooth target, the reduction of the prismatic
sections modulo a nonzerodivisor satisfies étale descent as a derived presheaf of `S`-modules. -/
theorem reducedPresheaf_local (d : P.obj.carrier) (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hr : d ∈ nonZeroDivisors P.obj.carrier)
    (hX : SmoothPadic P X) :
    IsLocalComplex (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)) (reducedPresheaf X σ) :=
  reduction_local (JEt X) σ d hσ hk hr (chartDiagram_local X hX)

/-- The reduced presheaf is recovered from its sheafification. -/
theorem reducedSheafUnit_isIso (d : P.obj.carrier) (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hr : d ∈ nonZeroDivisors P.obj.carrier)
    (hX : SmoothPadic P X) : IsIso (reducedSheafUnit X σ) :=
  isIso_unit_of_local (sheafificationAdjunction (JEt X) _) _
    (reducedPresheaf_local X σ d hσ hk hr hX)

/-- Paper: Theorem II.3.8.3.1, p. 209. For a smooth target, the canonical map identifies the reduced
prismatic cohomology of every étale chart with the derived sections of the sheaf complex. -/
theorem reducedComparison_isIso (d : P.obj.carrier) (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hr : d ∈ nonZeroDivisors P.obj.carrier)
    (hX : SmoothPadic P X) (V : FormalEt X) : IsIso (reducedComparison X σ V) := by
  have := reducedSheafUnit_isIso X σ d hσ hk hr hX
  exact IsIso.comp_isIso' (reducedAt X σ V).isIso_inv
    ((evalDerived (op V)).map_isIso (reducedSheafUnit X σ))
end Sheaf

section Ideal

private theorem invertible_generator {R : Type*} [CommRing R] (I : Ideal R) [Module.Invertible R I]
    {d : R} (h : I = Ideal.span {d}) : d ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  refine FaithfulSMul.eq_of_smul_eq_smul (α := I) fun x => ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h.le x.property)
  apply Subtype.ext
  change a * (x : R) = 0 * (x : R)
  rw [← hc, zero_mul, mul_left_comm, ha, mul_zero]

/-- A generator of the ideal of a prism is a nonzerodivisor, because the ideal is invertible. -/
theorem generator_regular {d : P.obj.carrier} (h : P.obj.prism.ideal = Ideal.span {d}) :
    d ∈ nonZeroDivisors P.obj.carrier :=
  have := P.obj.prism.invertible
  invertible_generator P.obj.prism.ideal h

/-- Paper: Theorem II.3.8.3.1, p. 209. The Hodge-Tate presheaf: the reduction of the prismatic
sections along the ring quotient `B → B / I`. No prism structure is put on `B / I`. -/
@[expose] def hodgeTatePresheaf : DerivedCategory ((FormalEt X)ᵒᵖ ⥤
    ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal)) :=
  reducedPresheaf X (Ideal.Quotient.mk P.obj.prism.ideal)

/-- Paper: Theorem II.3.8.3.1, p. 209. The Hodge-Tate complex of étale sheaves of modules over
`B / I`. -/
@[expose] def hodgeTateSheaf : DerivedCategory (Sheaf (JEt X)
    (ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal))) :=
  reducedSheaf X (Ideal.Quotient.mk P.obj.prism.ideal)

/-- The canonical map from the Hodge-Tate cohomology of a chart is an isomorphism if `I` is
principal and the target is smooth. -/
theorem hodgeTateComparison_isIso (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (V : FormalEt X) :
    IsIso (reducedComparison X (Ideal.Quotient.mk P.obj.prism.ideal) V) := by
  obtain ⟨d, hd⟩ := h.principal
  exact reducedComparison_isIso X _ d Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans hd)
    (generator_regular hd) hX V

/-- Paper: Theorem II.3.8.3.1, p. 209. The derived sections of the Hodge-Tate complex on every
étale chart `V`, including the whole target, are `B / I ⊗ᴸ RGammaDelta P V.obj`. -/
@[expose] def hodgeTateEval (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (V : FormalEt X) :
    (totalDerivedExtensionScalars.{u,u,u+1} (Ideal.Quotient.mk P.obj.prism.ideal)).functor.obj
        (RGammaDelta P V.obj) ≅
      (chartSections X (P.obj.carrier ⧸ P.obj.prism.ideal) V).obj (hodgeTateSheaf X) :=
  @asIso _ _ _ _ (reducedComparison X (Ideal.Quotient.mk P.obj.prism.ideal) V)
    (hodgeTateComparison_isIso X h hX V)

theorem hodgeTateEval_hom (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (V : FormalEt X) : (hodgeTateEval X h hX V).hom =
      reducedComparison X (Ideal.Quotient.mk P.obj.prism.ideal) V := by rfl

/-- Paper: Theorem II.3.8.3.1, p. 209. The reduction of the prismatic sections modulo `I ^ n`. -/
@[expose] def thickenedPresheaf (n : ℕ) : DerivedCategory ((FormalEt X)ᵒᵖ ⥤
    ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal ^ n)) :=
  reducedPresheaf X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n))

/-- The complex of étale sheaves associated with the reduction modulo `I ^ n`. -/
@[expose] def thickenedSheaf (n : ℕ) : DerivedCategory (Sheaf (JEt X)
    (ModuleCat.{u+1} (P.obj.carrier ⧸ P.obj.prism.ideal ^ n))) :=
  reducedSheaf X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n))

theorem thickenedComparison_isIso (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (n : ℕ) (V : FormalEt X) :
    IsIso (reducedComparison X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n)) V) := by
  obtain ⟨d, hd⟩ := h.principal
  refine reducedComparison_isIso X _ (d ^ n) Ideal.Quotient.mk_surjective ?_
    (pow_mem (generator_regular hd) n) hX V
  rw [Ideal.mk_ker, show P.obj.prism.ideal = Ideal.span {d} from hd, Ideal.span_singleton_pow]

/-- The derived sections on every étale chart of the reduction modulo `I ^ n`. -/
@[expose] def thickenedEval (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (n : ℕ) (V : FormalEt X) :
    (totalDerivedExtensionScalars.{u,u,u+1}
        (Ideal.Quotient.mk (P.obj.prism.ideal ^ n))).functor.obj (RGammaDelta P V.obj) ≅
      (chartSections X (P.obj.carrier ⧸ P.obj.prism.ideal ^ n) V).obj (thickenedSheaf X n) :=
  @asIso _ _ _ _ (reducedComparison X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n)) V)
    (thickenedComparison_isIso X h hX n V)

theorem thickenedEval_hom (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    (n : ℕ) (V : FormalEt X) : (thickenedEval X h hX n V).hom =
      reducedComparison X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n)) V := by rfl
end Ideal

end Masullo.Foundations.PrismaticSite.HodgeTate

end
end
