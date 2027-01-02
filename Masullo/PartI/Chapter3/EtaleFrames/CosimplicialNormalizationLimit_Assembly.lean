module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Discrete

/-!
# Moving a limit cone with a known leg

Paper: Complete I.1.6.4.3, p. 46.
A limit cone over a strict diagram, with a leg given by a map of the source category, is moved along
a map of quasicategories and along a comparison of the diagrams. The leg stays the class of the same
map, up to the comparisons.
-/

public section
noncomputable section

open CategoryTheory TauCeti SSet SSet.HomotopyCategory Opposite Simplicial MonoidalCategory

namespace Masullo.Complete.EInfinity.SectionLimit

open CAlgEndpoint

variable {A B P : SSet.{1}}

private theorem Comparison.congr_source {u u' v : A ⟶ B} {t : Components u v}
    (h : Comparison u v t) (e : u = u') : ∃ t', Comparison u' v t' ∧ ∀ x,
      t' x = eqToHom (congrArg (fun f : A ⟶ B ↦ HomotopyCategory.mk (f.app _ x)) e.symm) ≫ t x := by
  subst e
  exact ⟨t, h, fun x ↦ (Category.id_comp _).symm⟩

/-- The components at equal vertices agree. -/
theorem Components.congr_vertex {u v : A ⟶ B} (t : Components u v) {x y : A _⦋0⦌}
    (e : x = y) : t x = eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (u.app _ z)) e) ≫ t y ≫
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (v.app _ z)) e.symm) := by
  subst e
  simp

private theorem isIso_three {E : Type*} [Category* E] {a b c d : E} {f : a ⟶ b} {g : b ⟶ c}
    {h : c ⟶ d} (hf : IsIso f) (hg : IsIso g) (hh : IsIso h) : IsIso (f ≫ g ≫ h) := inferInstance

private theorem cast_vertex {E : Type*} [Category* E] {b d d' x x' y y' : E} {τ : b ⟶ d}
    (h₁ : b = x) (h₂ : d = d') (h₃ : x = x') (h₄ : y' = y) (h₅ : b = x') (h₆ : d' = d)
    {a : x ⟶ y} {a' : x' ⟶ y'} {θ : y ⟶ d'} (ha : a = eqToHom h₃ ≫ a' ≫ eqToHom h₄)
    (h : τ ≫ eqToHom h₂ = eqToHom h₁ ≫ a ≫ θ) :
    τ = eqToHom h₅ ≫ a' ≫ eqToHom h₄ ≫ θ ≫ eqToHom h₆ := by
  subst h₁ h₂ h₃ h₄
  subst ha
  simpa using h

private theorem cast_leg {E : Type*} [Category* E] {a b b₁ b₂ c₁ c₃ c₄ d d₁ n n₁ : E}
    {l : a ⟶ b} {l' : d ⟶ d₁} {σ : a ⟶ d} [IsIso σ] {ψ : a ⟶ n} {r : n ⟶ b₁} {ηn : n ⟶ n₁}
    {r' : n₁ ⟶ c₁} {η : b₁ ⟶ c₁} {θ : c₃ ⟶ c₄} {τ : b ⟶ d₁}
    (h₁ : b₁ = b) (h₂ : b = b₂) (h₃ : b₂ = b₁) (h₄ : c₁ = c₃) (h₅ : c₄ = d₁)
    (hl : l = ψ ≫ r ≫ eqToHom h₁) (hn : l ≫ τ = σ ≫ l') (hr : r ≫ η = ηn ≫ r')
    (hτ : τ = eqToHom (h₂.trans h₃) ≫ η ≫ eqToHom h₄ ≫ θ ≫ eqToHom h₅) :
    l' = (inv σ ≫ ψ ≫ ηn) ≫ r' ≫ eqToHom h₄ ≫ θ ≫ eqToHom h₅ := by
  subst h₁ h₂ h₄ h₅
  rw [Category.assoc, IsIso.eq_inv_comp, ← hn, hl, hτ, Category.assoc, Category.assoc,
    Category.assoc, ← reassoc_of% hr]
  simp

variable {C J : Type 1} [Category.{0} C] [Category.{0} J]

/-- **Moving a limit cone with a known leg.** Here `p` and `q` are two maps on the nerve of `C`,
compared through `h`. The cone `c` lies over the diagram `X` read through `p`, and its leg at `j` is
the image of `ρ` under `p`. The new cone lies over any diagram `f` compared with `X` read through
`q`, and its leg at `j` is the image of `ρ` under `q`. -/
theorem exists_isLimitCone_leg [Quasicategory B] {p : nerve C ⟶ P} {q : nerve C ⟶ B} {h : P ⟶ B}
    {tη : Components (p ≫ h) q} (hη : Comparison (p ≫ h) q tη) (X : J ⥤ C)
    {c : join Δ[0] (nerve J) ⟶ P} (hc : join.inr _ _ ≫ c = nerveMap X ≫ p)
    (hl : IsLimitCone (c ≫ h)) {f : nerve J ⟶ B} {tθ : Components (nerveMap X ≫ q) f}
    (hθ : Comparison (nerveMap X ≫ q) f tθ) (j : J) {N : C} (ρ : N ⟶ X.obj j)
    (ψ : HomotopyCategory.mk (c.app (op ⦋0⦌) (joinApex (nerve J))) ⟶ (diagram p).obj N) (hψ : IsIso ψ)
    (hj : (diagram p).obj (X.obj j) = HomotopyCategory.mk (c.app (op ⦋0⦌)
      ((join.inr Δ[0] (nerve J)).app (op ⦋0⦌) (nerveEquiv.symm j))))
    (hleg : homMk ((joinLeg (K := nerve J) (nerveEquiv.symm j)).map c) =
      ψ ≫ (diagram p).map ρ ≫ eqToHom hj) :
    ∃ (e : join Δ[0] (nerve J) ⟶ B) (he : join.inr _ _ ≫ e = f)
      (φ : HomotopyCategory.mk (e.app (op ⦋0⦌) (joinApex (nerve J))) ⟶ (diagram q).obj N),
      IsLimitCone e ∧ IsIso φ ∧ homMk ((joinLeg (K := nerve J) (nerveEquiv.symm j)).map e) =
        φ ≫ (diagram q).map ρ ≫ eqToHom (diagram_obj_nerveMap X q j).symm ≫
          tθ (nerveEquiv.symm j) ≫ eqToHom (congrArg (fun g : nerve J ⟶ B ↦
            HomotopyCategory.mk (g.app (op ⦋0⦌) (nerveEquiv.symm j))) he.symm) := by
  have e₁ : nerveMap X ≫ p ≫ h = join.inr _ _ ≫ c ≫ h := by
    rw [← Category.assoc, ← hc, Category.assoc]
  obtain ⟨t, ht, ht'⟩ := ((hη.pre (nerveMap X)).trans hθ).congr_source e₁
  obtain ⟨e, he, s, hle, hs, hs'⟩ := ht.exists_isLimitCone hl
  have := hs.isIso (joinApex (nerve J))
  have hη' := hη.isIso (nerveEquiv.symm N)
  refine ⟨e, he, inv (s (joinApex (nerve J))) ≫ (mapHomotopyCategory h).map ψ ≫
    tη (nerveEquiv.symm N), hle,
      isIso_three inferInstance (Functor.map_isIso (mapHomotopyCategory h) ψ) hη', ?_⟩
  refine cast_leg (l := homMk ((joinLeg (K := nerve J) (nerveEquiv.symm j)).map (c ≫ h)))
    (r := (diagram (p ≫ h)).map ρ) (η := tη (nerveEquiv.symm (X.obj j)))
    (τ := s ((join.inr Δ[0] (nerve J)).app (op ⦋0⦌) (nerveEquiv.symm j)))
    (congrArg (mapHomotopyCategory h).obj hj)
    (congrArg (fun f : nerve J ⟶ B ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) (nerveEquiv.symm j)))
      e₁.symm) (diagram_obj_nerveMap X (p ≫ h) j) (diagram_obj_nerveMap X q j).symm _
      ?_ (hs.natural (joinLeg (K := nerve J) (nerveEquiv.symm j)))
        (hη.natural (nerve.edgeMk ρ)) ?_
  · refine (congrArg (mapHomotopyCategory h).map hleg).trans ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map]
    rfl
  · exact cast_vertex _ (congrArg (fun g : nerve J ⟶ B ↦
      HomotopyCategory.mk (g.app (op ⦋0⦌) (nerveEquiv.symm j))) he) _ _ _ _
        (Components.congr_vertex tη (nerveMap_app_nerveEquiv_symm X j))
        ((hs' (nerveEquiv.symm j)).symm.trans (ht' (nerveEquiv.symm j)))

end Masullo.Complete.EInfinity.SectionLimit
