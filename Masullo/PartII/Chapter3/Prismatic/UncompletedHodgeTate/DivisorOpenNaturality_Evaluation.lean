module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_SecondPage

/-! # Spectral sequences of functors and functors of spectral sequences

Complete, Part II, §II.3.1.3, p. 176. A spectral sequence of contravariant functors of `X` has a value
at each `X`, and a map `f : Y ⟶ X` acts by a morphism of spectral sequences. The truncation filtration
of the étale hypercohomology is respected by every map `f`.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory
open Masullo.ADIV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Evaluation

variable {K D : Type*} [Category* K] [Category* D] [Abelian D] {κ : Type*}
  {c : ℤ → ComplexShape κ} {r : ℤ}

/-- Paper: Complete §II.3.1.3, p. 176. The value at an object of a spectral sequence of functors. -/
@[expose] def spectralAt (E : SpectralSequence (K ⥤ D) c r) (X : K) : SpectralSequence D c r where
  page s hs := (((evaluation K D).obj X).mapHomologicalComplex (c s)).obj (E.page s hs)
  iso s s' pq h hs := ((E.page s hs).sc pq).mapHomologyIso ((evaluation K D).obj X) ≪≫
    (E.iso s s' pq h hs).app X

/-- Paper: Complete §II.3.1.3, p. 176. A spectral sequence of functors is a functor to spectral
sequences. -/
@[expose] def spectralFunctor (E : SpectralSequence (K ⥤ D) c r) : K ⥤ SpectralSequence D c r where
  obj X := spectralAt E X
  map {X Y} f :=
    { hom := fun s hs => (NatTrans.mapHomologicalComplex ((evaluation K D).map f) (c s)).app
        (E.page s hs)
      comm := fun s s' pq h hs => by
        let S := (E.page s hs).sc pq
        have h₁ : ShortComplex.homologyMap (S.mapNatTrans ((evaluation K D).map f)) ≫
            (S.mapHomologyIso ((evaluation K D).obj Y)).hom =
            (S.mapHomologyIso ((evaluation K D).obj X)).hom ≫ S.homology.map f := by
          rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
          rfl
        have h₂ := (E.iso s s' pq h hs).hom.naturality f
        refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h₁).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (fun z => (S.mapHomologyIso ((evaluation K D).obj X)).hom ≫ z) h₂ }
  map_id X := SpectralSequence.hom_ext fun s hs => HomologicalComplex.hom_ext _ _ fun pq =>
    ((E.page s hs).X pq).map_id X
  map_comp f g := SpectralSequence.hom_ext fun s hs => HomologicalComplex.hom_ext _ _ fun pq =>
    ((E.page s hs).X pq).map_comp f g

end Evaluation

section Values

variable {K D : Type*} [Category* K] [Category* D] [Abelian D] {T : K ⥤ D}

private def valueIso (F : Subobject T) (X : K) {S : Subobject (T.obj X)}
    (h : imageSubobject (F.arrow.app X) = S) : (F : K ⥤ D).obj X ≅ (S : D) :=
  have : Mono (F.arrow.app X) := inferInstance
  have : Mono (factorThruImageSubobject (F.arrow.app X)) :=
    mono_of_mono_fac (imageSubobject_arrow_comp _)
  have : IsIso (factorThruImageSubobject (F.arrow.app X)) := isIso_of_mono_of_epi _
  asIso (factorThruImageSubobject (F.arrow.app X)) ≪≫ Subobject.isoOfEq _ _ h

private theorem valueIso_arrow (F : Subobject T) (X : K) {S : Subobject (T.obj X)}
    (h : imageSubobject (F.arrow.app X) = S) :
    (valueIso F X h).hom ≫ S.arrow = F.arrow.app X := by
  subst h
  simp only [valueIso, Iso.trans_hom, asIso_hom, Category.assoc, Subobject.isoOfEq_hom,
    Subobject.ofLE_arrow, imageSubobject_arrow_comp]

private theorem value_factors (F : Subobject T) {X Y : K} (f : X ⟶ Y) {S : Subobject (T.obj X)}
    {S' : Subobject (T.obj Y)} (h : imageSubobject (F.arrow.app X) = S)
    (h' : imageSubobject (F.arrow.app Y) = S') : S'.Factors (S.arrow ≫ T.map f) := by
  have e : S.arrow ≫ T.map f =
      ((valueIso F X h).inv ≫ (F : K ⥤ D).map f ≫ (valueIso F Y h').hom) ≫ S'.arrow := by
    rw [Category.assoc, Category.assoc, valueIso_arrow, F.arrow.naturality f,
      ← valueIso_arrow F X h, Category.assoc, Iso.inv_hom_id_assoc]
  rw [e]
  exact Subobject.factors_comp_arrow _

private theorem value_le {F F' : Subobject T} (hF : F' ≤ F) (X : K) {S S' : Subobject (T.obj X)}
    (h : imageSubobject (F.arrow.app X) = S) (h' : imageSubobject (F'.arrow.app X) = S') :
    S' ≤ S := by
  refine Subobject.le_of_comm
    ((valueIso F' X h').inv ≫ (Subobject.ofLE _ _ hF).app X ≫ (valueIso F X h).hom) ?_
  rw [Category.assoc, Category.assoc, valueIso_arrow]
  refine (congrArg (fun z => _ ≫ z) (NatTrans.congr_app (Subobject.ofLE_arrow hF) X)).trans ?_
  rw [← valueIso_arrow F' X h', Iso.inv_hom_id_assoc]

/-- The quotient of two steps of a filtration of a functor, at each object. -/
private theorem value_graded {F F' : Subobject T} (hF : F' ≤ F) (S S' : ∀ X, Subobject (T.obj X))
    (h : ∀ X, imageSubobject (F.arrow.app X) = S X)
    (h' : ∀ X, imageSubobject (F'.arrow.app X) = S' X) (hS : ∀ X, S' X ≤ S X)
    {Q : K ⥤ D} (e : Q ≅ cokernel (Subobject.ofLE _ _ hF)) :
    ∃ ρ : ∀ X, (S X : D) ⟶ Q.obj X, (∀ X, Epi (ρ X)) ∧
      (∀ X, ∃ w : Subobject.ofLE _ _ (hS X) ≫ ρ X = 0, (ShortComplex.mk _ _ w).Exact) ∧
      ∀ {X Y : K} (f : X ⟶ Y) (hf : (S Y).Factors ((S X).arrow ≫ T.map f)),
        ρ X ≫ Q.map f = (S Y).factorThru _ hf ≫ ρ Y := by
  let π := cokernel.π (Subobject.ofLE _ _ hF) ≫ e.inv
  have hπ : Epi π := epi_comp _ _
  have hz : Subobject.ofLE _ _ hF ≫ π = 0 := by
    rw [← Category.assoc, cokernel.condition, zero_comp]
  have hx : (ShortComplex.mk _ _ hz).Exact := by
    refine ShortComplex.exact_of_iso (S₁ := ShortComplex.mk _ _ (cokernel.condition
      (Subobject.ofLE _ _ hF))) (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e.symm ?_ ?_)
      (ShortComplex.exact_cokernel _)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Category.id_comp _
  have hc (X : K) : (Subobject.ofLE _ _ hF).app X ≫ (valueIso F X (h X)).hom =
      (valueIso F' X (h' X)).hom ≫ Subobject.ofLE _ _ (hS X) := by
    rw [← cancel_mono (S X).arrow, Category.assoc, Category.assoc, valueIso_arrow,
      Subobject.ofLE_arrow, valueIso_arrow]
    exact NatTrans.congr_app (Subobject.ofLE_arrow hF) X
  refine ⟨fun X => (valueIso F X (h X)).inv ≫ π.app X, fun X => ?_, fun X => ?_, fun {X Y} f hf => ?_⟩
  · have : Epi (π.app X) := inferInstance
    exact epi_comp _ _
  · have hw : Subobject.ofLE _ _ (hS X) ≫ (valueIso F X (h X)).inv ≫ π.app X = 0 := by
      have h₁ := NatTrans.congr_app hz X
      rw [← cancel_epi (valueIso F' X (h' X)).hom, ← Category.assoc, ← hc, Category.assoc,
        Iso.hom_inv_id_assoc, comp_zero]
      exact h₁
    refine ⟨hw, ShortComplex.exact_of_iso (S₁ := (ShortComplex.mk _ _ hz).map
      ((evaluation K D).obj X)) (ShortComplex.isoMk (valueIso F' X (h' X)) (valueIso F X (h X))
        (Iso.refl _) (hc X).symm ?_) (hx.map _)⟩
    exact (Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm
  · have h₁ : (valueIso F X (h X)).inv ≫ (F : K ⥤ D).map f ≫ (valueIso F Y (h Y)).hom =
        (S Y).factorThru _ hf := by
      rw [← cancel_mono (S Y).arrow, Subobject.factorThru_arrow, Category.assoc, Category.assoc,
        valueIso_arrow, F.arrow.naturality f, ← valueIso_arrow F X (h X), Category.assoc,
        Iso.inv_hom_id_assoc]
    rw [← h₁]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun z => _ ≫ z) (π.naturality f).symm

end Values

section Filtration

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

private theorem exists_filtration (d : ℕ) :
    ∃ F : ℕ → Subobject (etaleDiagram n M N k d), Antitone F ∧
      (∀ (i : ℕ) (X : SmFT G), imageSubobject ((F i).arrow.app (op X)) =
        etaleFiltration n M N k X d i) ∧ F 0 = ⊤ ∧ F (d + 1) = ⊥ := by
  obtain ⟨_, _, hE⟩ := etale_spectralSequence n M N k (fun i j =>
    (hypercohomology (finiteTypeInclusion G) (Coeff n M) i).obj ((Plus.singleFunctor _ 0).obj
      ((Plus.homologyFunctor _ (j : ℤ)).obj (Plus.Q.obj (bigHypersheaf n M N k)))))
    fun _ _ => ⟨Iso.refl _⟩
  obtain ⟨F, h, hF, h₀, h₁, -⟩ := hE d
  exact ⟨F, h, hF, h₀, h₁⟩

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The truncation filtration is decreasing. -/
theorem etaleFiltration_antitone (X : SmFT G) (d : ℕ) : Antitone (etaleFiltration n M N k X d) := by
  obtain ⟨F, h, hF, -⟩ := exists_filtration n M N k d
  exact fun i i' hi => value_le (h hi) (op X) (hF i X) (hF i' X)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The truncation filtration begins with the whole
hypercohomology group. -/
theorem etaleFiltration_zero (X : SmFT G) (d : ℕ) : etaleFiltration n M N k X d 0 = ⊤ := by
  obtain ⟨F, -, hF, h₀, -⟩ := exists_filtration n M N k d
  have h₁ : IsIso ((⊤ : Subobject (etaleDiagram n M N k d)).arrow.app (op X)) := inferInstance
  rw [← hF 0 X, h₀]
  exact (imageSubobject_mono _).trans (Subobject.mk_eq_top_of_isIso _)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The truncation filtration of the group of degree
`d` ends at step `d + 1`. -/
theorem etaleFiltration_last (X : SmFT G) (d : ℕ) : etaleFiltration n M N k X d (d + 1) = ⊥ := by
  obtain ⟨F, -, hF, -, h₁⟩ := exists_filtration n M N k d
  have h₂ : (⊥ : Subobject (etaleDiagram n M N k d)).arrow.app (op X) = 0 :=
    NatTrans.congr_app Subobject.bot_arrow (op X)
  rw [← hF (d + 1) X, h₁, h₂]
  exact imageSubobject_zero

variable {X Y Z : SmFT G}

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. Every map `f : Y ⟶ X` of smooth schemes of finite
type carries the truncation filtration of `ℍ^d(X_ét, 𝒞_{H_A,D})` into that of
`ℍ^d(Y_ét, 𝒞_{H_A,D})`. -/
theorem etaleFiltration_factors (f : Y ⟶ X) (d i : ℕ) :
    (etaleFiltration n M N k Y d i).Factors ((etaleFiltration n M N k X d i).arrow ≫
      (etaleDiagram n M N k d).map f.op) := by
  obtain ⟨F, -, hF, -⟩ := exists_filtration n M N k d
  exact value_factors (F i) f.op (hF i X) (hF i Y)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. Pullback along `f : Y ⟶ X` on the steps of the
truncation filtration. -/
@[expose] def filtrationPull (f : Y ⟶ X) (d i : ℕ) :
    (etaleFiltration n M N k X d i : ModuleCat.{0} (Coeff n M)) ⟶
      (etaleFiltration n M N k Y d i : ModuleCat.{0} (Coeff n M)) :=
  (etaleFiltration n M N k Y d i).factorThru _ (etaleFiltration_factors n M N k f d i)

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The pullback on a step is the restriction of the
pullback of hypercohomology. -/
theorem filtrationPull_arrow (f : Y ⟶ X) (d i : ℕ) :
    filtrationPull n M N k f d i ≫ (etaleFiltration n M N k Y d i).arrow =
      (etaleFiltration n M N k X d i).arrow ≫ (etaleDiagram n M N k d).map f.op :=
  Subobject.factorThru_arrow _ _ _

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The identity acts trivially on the steps. -/
theorem filtrationPull_id (d i : ℕ) : filtrationPull n M N k (𝟙 X) d i = 𝟙 _ := by
  rw [← cancel_mono (etaleFiltration n M N k X d i).arrow, filtrationPull_arrow]
  refine (congrArg (fun z => _ ≫ z) ((etaleDiagram n M N k d).map_id (op X))).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. Pullback on the steps reverses composition. -/
theorem filtrationPull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (d i : ℕ) :
    filtrationPull n M N k (g ≫ f) d i =
      filtrationPull n M N k f d i ≫ filtrationPull n M N k g d i := by
  rw [← cancel_mono (etaleFiltration n M N k Z d i).arrow, filtrationPull_arrow, Category.assoc,
    filtrationPull_arrow]
  refine (congrArg (fun z => _ ≫ z) ((etaleDiagram n M N k d).map_comp f.op g.op)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun z => z ≫ (etaleDiagram n M N k d).map g.op)
    (filtrationPull_arrow n M N k f d i).symm

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. A graded piece of the filtration by functors is at
each `X` the graded piece of the truncation filtration on the étale site of `X`, compatibly with all
pullbacks. -/
theorem exists_gradedMaps {d i : ℕ} (F : ℕ → Subobject (etaleDiagram n M N k d)) (h : Antitone F)
    (hF : ∀ (i : ℕ) (X : SmFT G), imageSubobject ((F i).arrow.app (op X)) =
      etaleFiltration n M N k X d i) {Q : (SmFT G)ᵒᵖ ⥤ ModuleCat.{0} (Coeff n M)}
    (e : Q ≅ cokernel (Subobject.ofLE _ _ (h (Nat.le_succ i)))) :
    ∃ ρ : ∀ X : SmFT G, (etaleFiltration n M N k X d i : ModuleCat.{0} (Coeff n M)) ⟶ Q.obj (op X),
      (∀ X, Epi (ρ X)) ∧
      (∀ X, ∃ w : Subobject.ofLE _ _ (etaleFiltration_antitone n M N k X d (Nat.le_succ i)) ≫
        ρ X = 0, (ShortComplex.mk _ _ w).Exact) ∧
      ∀ {X Y : SmFT G} (f : Y ⟶ X), ρ X ≫ Q.map f.op = filtrationPull n M N k f d i ≫ ρ Y := by
  obtain ⟨ρ, h₁, h₂, h₃⟩ := value_graded (h (Nat.le_succ i))
    (fun X => etaleFiltration n M N k X.unop d i)
    (fun X => etaleFiltration n M N k X.unop d (i + 1)) (fun X => hF i X.unop)
    (fun X => hF (i + 1) X.unop)
    (fun X => etaleFiltration_antitone n M N k X.unop d (Nat.le_succ i)) e
  exact ⟨fun X => ρ (op X), fun X => h₁ (op X), fun X => h₂ (op X), fun f => h₃ f.op _⟩

end Filtration

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
