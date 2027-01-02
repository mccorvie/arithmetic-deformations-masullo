module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Transition

/-!
# Derived sections and transitions between reductions

Complete, Theorem II.3.8.3.1, p. 209 (TeX 17346-17355).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9.

For ring maps `B → S → T`, the transition on the complexes of étale sheaves is compared with the
transition on the derived presheaves. Restriction of scalars commutes with derived sections up to
the canonical map `sectionsRestrict`, which is the mate of the isomorphism between sheafification
and restriction of scalars. For quotients of `B` by a nonzerodivisor this map is an isomorphism on
the reduced complexes, and on every étale chart the transition of sheaves is the map
`S ⊗ᴸ RGammaDelta P V.obj → T ⊗ᴸ RGammaDelta P V.obj`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.HodgeTate

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory DiagramExtension
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

section Square
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

private theorem derived_isIso {F G : A ⥤ B}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (a : F ≅ G) :
    IsIso (NatTrans.mapDerivedCategory a.hom) :=
  inferInstanceAs (IsIso (natIsoMapDerivedCategory a).hom)

private theorem square_isIso {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ≅ L ⋙ S) : IsIso (square a.hom) := by
  have := derived_isIso a
  unfold square
  infer_instance

private theorem corner_isIso {A : Type*} [Category* A] {W X Y Z : A} {f : W ⟶ X} {g : X ⟶ Z}
    {h : W ⟶ Y} {k : Y ⟶ Z} (w : f ≫ g = h ≫ k) (hf : IsIso f) (hh : IsIso h) (hk : IsIso k) :
    IsIso g := by
  have : IsIso (f ≫ g) := by rw [w]; infer_instance
  exact IsIso.of_isIso_comp_left f g

private theorem paste_unit {A : Type*} [Category* A] {U V W X Y Z : A} {u : U ⟶ V} {a : V ⟶ W}
    {b : W ⟶ X} {t : U ⟶ Y} {v : Y ⟶ W} {r : Y ⟶ Z} {c : Z ⟶ X} (q : V ⟶ X) (hq : q = a ≫ b)
    (h₁ : u ≫ a = t ≫ v) (h₂ : r ≫ c = v ≫ b) : u ≫ q = t ≫ r ≫ c := by
  rw [hq, reassoc_of% h₁, h₂]

private theorem paste_chart {A A' : Type*} [Category* A] [Category* A'] (R : A' ⥤ A)
    {K L E G H N : A} {E' F' G' : A'} (x : K ≅ E) (y : E' ≅ F') {t : K ⟶ L} {m : E ⟶ R.obj F'}
    (s : L ≅ R.obj E') {u : E' ⟶ G'} {ru : L ⟶ G} (s' : G ≅ R.obj G') {c : G ⟶ H}
    {v : K ⟶ N} {w : N ⟶ H}
    (h₁ : t ≫ s.hom ≫ R.map y.hom = x.hom ≫ m) (h₂ : ru ≫ s'.hom = s.hom ≫ R.map u)
    (h₃ : v ≫ w = t ≫ ru ≫ c) :
    (x.inv ≫ v) ≫ w = m ≫ R.map (y.inv ≫ u) ≫ s'.inv ≫ c := by
  have e : m = x.inv ≫ t ≫ s.hom ≫ R.map y.hom := by rw [h₁, x.inv_hom_id_assoc]
  have k : s.hom ≫ R.map u ≫ s'.inv = ru := by
    rw [← Category.assoc, ← h₂, Category.assoc, s'.hom_inv_id, Category.comp_id]
  rw [Category.assoc, h₃, e, R.map_comp]
  simp only [Category.assoc]
  rw [← R.map_comp_assoc y.hom, y.hom_inv_id, R.map_id, Category.id_comp, reassoc_of% k]
end Square

section Sections
variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D)
  {S T : Type u} [CommRing S] [CommRing T] (τ : S →+* T)

/-- Derived sheafification commutes with restriction of scalars. -/
@[expose] def sheafSquare : (resDiagFunctor (D₀ := Dᵒᵖ) τ).mapDerivedCategory ⋙
    (presheafToSheaf J (ModuleCat.{u+1} S)).mapDerivedCategory ⟶
      (presheafToSheaf J (ModuleCat.{u+1} T)).mapDerivedCategory ⋙
        (sheafRestrict J τ).mapDerivedCategory :=
  square (T := resDiagFunctor (D₀ := Dᵒᵖ) τ) (R := presheafToSheaf J (ModuleCat.{u+1} S))
    (L := presheafToSheaf J (ModuleCat.{u+1} T)) (S := sheafRestrict J τ) (sheafRestrictIso J τ).hom

theorem sheafSquare_isIso : IsIso (sheafSquare J τ) :=
  square_isIso (T := resDiagFunctor (D₀ := Dᵒᵖ) τ) (R := presheafToSheaf J (ModuleCat.{u+1} S))
    (L := presheafToSheaf J (ModuleCat.{u+1} T)) (S := sheafRestrict J τ) (sheafRestrictIso J τ)

/-- The canonical comparison between derived sections before and after restriction of scalars. It is
the mate of `sheafSquare` under the two derived sheafification adjunctions. -/
@[expose] def sectionsRestrict :
    (sheafToPresheaf J (ModuleCat.{u+1} T)).rightDerivedFunctor ⋙
        (resDiagFunctor (D₀ := Dᵒᵖ) τ).mapDerivedCategory ⟶
      (sheafRestrict J τ).mapDerivedCategory ⋙
        (sheafToPresheaf J (ModuleCat.{u+1} S)).rightDerivedFunctor :=
  mateEquiv (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} T)))
    (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} S))) (sheafSquare J τ)

/-- The sheafification units are compatible with restriction of scalars. -/
theorem sectionsRestrict_unit (K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} T)) :
    (resDiagFunctor (D₀ := Dᵒᵖ) τ).mapDerivedCategory.map
        ((derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} T))).unit.app K) ≫
      (sectionsRestrict J τ).app _ =
    (derivedReflection (sheafificationAdjunction J (ModuleCat.{u+1} S))).unit.app _ ≫
      (sheafToPresheaf J (ModuleCat.{u+1} S)).rightDerivedFunctor.map ((sheafSquare J τ).app K) :=
  unit_mateEquiv _ _ (sheafSquare J τ) K

/-- If a complex over `T` and its restriction to `S` satisfy descent, restriction of scalars
commutes with the derived sections of the associated sheaf complex. -/
theorem sectionsRestrict_isIso (K : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u+1} T))
    (hT : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} T)) K)
    (hS : IsLocalComplex (presheafToSheaf J (ModuleCat.{u+1} S))
      ((resDiagFunctor (D₀ := Dᵒᵖ) τ).mapDerivedCategory.obj K)) :
    IsIso ((sectionsRestrict J τ).app
      ((presheafToSheaf J (ModuleCat.{u+1} T)).mapDerivedCategory.obj K)) := by
  have h₁ := isIso_unit_of_local (sheafificationAdjunction J (ModuleCat.{u+1} T)) K hT
  have h₂ := isIso_unit_of_local (sheafificationAdjunction J (ModuleCat.{u+1} S)) _ hS
  have h₃ := sheafSquare_isIso J τ
  exact corner_isIso (sectionsRestrict_unit J τ K) (Functor.map_isIso _ _) h₂
    (Functor.map_isIso _ _)
end Sections

section Targets
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (σ : P.obj.carrier →+* S) (τ : S →+* T)
  (ρ : P.obj.carrier →+* T)

/-- Paper: Theorem II.3.8.3.1, p. 209. The transition of sheaf complexes extends the transition of
derived presheaves along the two sheafification units. -/
theorem reducedSheafTransition_unit (h : ρ = τ.comp σ) :
    reducedSheafUnit X σ ≫ (sheafToPresheaf (JEt X) (ModuleCat.{u+1} S)).rightDerivedFunctor.map
        (reducedSheafTransition τ X σ ρ h) =
      reducedTransition X σ τ ρ h ≫
        (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) τ).mapDerivedCategory.map (reducedSheafUnit X ρ) ≫
          (sectionsRestrict (JEt X) τ).app (reducedSheaf X ρ) :=
  paste_unit _ (CategoryTheory.Functor.map_comp _ _ _)
    ((derivedReflection (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S))).unit.naturality
      (reducedTransition X σ τ ρ h)).symm
    (sectionsRestrict_unit (JEt X) τ (reducedPresheaf X ρ))

/-- Evaluation at a chart commutes with restriction of scalars. -/
theorem evalSquare_isIso (V : FormalEt X) : IsIso (evalSquare (FormalEt X)ᵒᵖ τ (op V)) :=
  square_isIso (T := resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) τ)
    (S := ModuleCat.restrictScalars.{u+1} τ)
    (evalResIso τ (op V))

/-- The canonical comparison between derived sections on a chart before and after restriction of
scalars. -/
@[expose] def chartScalars (V : FormalEt X) :
    chartSections X T V ⋙ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory ⟶
      (sheafRestrict (JEt X) τ).mapDerivedCategory ⋙ chartSections X S V :=
  Functor.whiskerLeft (sheafToPresheaf (JEt X) (ModuleCat.{u+1} T)).rightDerivedFunctor
      (@asIso _ _ _ _ (evalSquare (FormalEt X)ᵒᵖ τ (op V)) (evalSquare_isIso X τ V)).inv ≫
    Functor.whiskerRight (sectionsRestrict (JEt X) τ) (evalDerived (op V))

/-- Paper: Theorem II.3.8.3.1, p. 209. On the derived sections of every étale chart, the transition
of sheaf complexes is the map `S ⊗ᴸ RGammaDelta P V.obj → T ⊗ᴸ RGammaDelta P V.obj`. -/
theorem reducedSheafTransition_at (h : ρ = τ.comp σ) (V : FormalEt X) :
    reducedComparison X σ V ≫ (chartSections X S V).map (reducedSheafTransition τ X σ ρ h) =
      moduleTransition σ τ ρ h (RGammaDelta P V.obj) ≫
        (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map (reducedComparison X ρ V) ≫
          (chartScalars X τ V).app (reducedSheaf X ρ) := by
  let e := @asIso _ _ _ _ (evalSquare (FormalEt X)ᵒᵖ τ (op V)) (evalSquare_isIso X τ V)
  refine paste_chart (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory (reducedAt X σ V)
    (reducedAt X ρ V) (e.app (reducedPresheaf X ρ)) (e.app _) (reducedTransition_at X σ τ ρ h V)
    (e.hom.naturality (reducedSheafUnit X ρ)) ?_
  refine ((evalDerived (op V)).map_comp _ _).symm.trans ?_
  refine (congrArg (evalDerived (op V)).map (reducedSheafTransition_unit X σ τ ρ h)).trans ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- For quotients of `B` by nonzerodivisors, restriction of scalars commutes with the derived
sections of the reduced sheaf complex. -/
theorem reducedSections_isIso (h : ρ = τ.comp σ) (d e : P.obj.carrier)
    (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hd : d ∈ nonZeroDivisors P.obj.carrier)
    (hρ : Function.Surjective ρ) (hl : RingHom.ker ρ = Ideal.span {e})
    (he : e ∈ nonZeroDivisors P.obj.carrier) (hX : SmoothPadic P X) :
    IsIso ((sectionsRestrict (JEt X) τ).app (reducedSheaf X ρ)) :=
  sectionsRestrict_isIso (JEt X) τ _ (reducedPresheaf_local X ρ e hρ hl he hX)
    (local_of_restrict (JEt X) σ d hσ hk hd (local_of_iso _
      ((diagramComp (D₀ := (FormalEt X)ᵒᵖ) σ τ ρ h).app (reducedPresheaf X ρ)).symm
      (restrict_reduction_local (JEt X) ρ e hρ hl he (chartDiagram_local X hX))))

/-- The chart form of `reducedSections_isIso`. -/
theorem chartScalars_isIso (h : ρ = τ.comp σ) (d e : P.obj.carrier)
    (hσ : Function.Surjective σ)
    (hk : RingHom.ker σ = Ideal.span {d}) (hd : d ∈ nonZeroDivisors P.obj.carrier)
    (hρ : Function.Surjective ρ) (hl : RingHom.ker ρ = Ideal.span {e})
    (he : e ∈ nonZeroDivisors P.obj.carrier) (hX : SmoothPadic P X) (V : FormalEt X) :
    IsIso ((chartScalars X τ V).app (reducedSheaf X ρ)) := by
  have h₁ := reducedSections_isIso X σ τ ρ h d e hσ hk hd hρ hl he hX
  exact IsIso.comp_isIso' (Iso.isIso_inv ((@asIso _ _ _ _ (evalSquare (FormalEt X)ᵒᵖ τ (op V))
    (evalSquare_isIso X τ V)).app _)) ((evalDerived (op V)).map_isIso _)

/-- Paper: Theorem II.3.8.3.1, p. 209. The map from the complex over `B / I ^ n` to the Hodge-Tate
complex is, on every étale chart, the map `B / I ^ n ⊗ᴸ RGammaDelta → B / I ⊗ᴸ RGammaDelta`. -/
theorem thickenedSheafToHodgeTate_at {n : ℕ} (hn : n ≠ 0) (V : FormalEt X) :
    reducedComparison X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n)) V ≫
        (chartSections X (P.obj.carrier ⧸ P.obj.prism.ideal ^ n) V).map
          (thickenedSheafToHodgeTate X hn) =
      moduleTransition _ _ _ (Ideal.Quotient.factor_comp_mk (Ideal.pow_le_self hn)).symm
          (RGammaDelta P V.obj) ≫
        (ModuleCat.restrictScalars.{u+1} (Ideal.Quotient.factor (Ideal.pow_le_self
            (I := P.obj.prism.ideal) hn))).mapDerivedCategory.map
          (reducedComparison X (Ideal.Quotient.mk P.obj.prism.ideal) V) ≫
        (chartScalars X (Ideal.Quotient.factor (Ideal.pow_le_self (I := P.obj.prism.ideal) hn))
          V).app (hodgeTateSheaf X) :=
  reducedSheafTransition_at X _ _ _ _ V

/-- If `I` is principal and the target is smooth, the last map in `thickenedSheafToHodgeTate_at` is
an isomorphism. -/
theorem thickenedScalars_isIso (h : (P.obj.prism.ideal).IsPrincipal) (hX : SmoothPadic P X)
    {n : ℕ} (hn : n ≠ 0) (V : FormalEt X) :
    IsIso ((chartScalars X (Ideal.Quotient.factor (Ideal.pow_le_self (I := P.obj.prism.ideal) hn))
      V).app (hodgeTateSheaf X)) := by
  obtain ⟨d, hd⟩ := h.principal
  have hr := generator_regular hd
  refine chartScalars_isIso X (Ideal.Quotient.mk (P.obj.prism.ideal ^ n)) _ _
    (Ideal.Quotient.factor_comp_mk _).symm (d ^ n) d Ideal.Quotient.mk_surjective ?_ (pow_mem hr n)
    Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans hd) hr hX V
  rw [Ideal.mk_ker, show P.obj.prism.ideal = Ideal.span {d} from hd, Ideal.span_singleton_pow]
end Targets

end Masullo.Foundations.PrismaticSite.HodgeTate

end
end
