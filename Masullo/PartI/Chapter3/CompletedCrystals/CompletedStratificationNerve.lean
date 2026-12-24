module

public import Masullo.PartI.Chapter2.Crystals.Stratifications
public import Masullo.PartI.Chapter3.CompletedCrystals.DescentLiftingCore

/-! Descent on one cosimplicial ring, as in Complete Lemma I.3.4.2.5.
The construction works before imposing any completeness or regularity hypotheses.
We use the same orientation and pullbacks as in Proposition I.2.2.1.1.

Restriction to degree zero is fully faithful by tensor generation. For essential
surjectivity, use the pullback at position zero on every simplex. The triangle on
`(0, i, j)` identifies the two induced maps along each edge `(i, j)`, including
degenerate edges. This gives all simplex maps and their composition law.

The scalar extension `bc` uses the literal vertex extension and `pullSwap`.
Theorems `bc_isEquivalence_iff` and `lowDegrees_iff` transfer the two hypotheses
of the lifting lemma between this description and `DescentLifting`. -/

public section
noncomputable section

namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian (onNerve B))
local notation "atΔ" t:arg => op (op t)

variable {B B' : Δ ⥤ CommRingCat.{0}}

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. A finite projective in degree zero with
the normalized stratification from the second endpoint to the first. -/
structure Strat (B : Δ ⥤ CommRingCat.{0}) where
  M : ModuleCat.{0} (B.obj ⦋0⦌)
  fin : Module.Finite (B.obj ⦋0⦌) M
  proj : Module.Projective (B.obj ⦋0⦌) M
  σ : Stratification B M

namespace Strat

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Intertwiners of the two edge maps. -/
@[ext] structure Hom (X Y : Strat B) where
  hom : X.M ⟶ Y.M
  comm : pullMap (B := B) 1 hom ≫ Y.σ.ε.hom = X.σ.ε.hom ≫ pullMap (B := B) 0 hom

section
variable {X Y Z : Strat B}

private theorem pull_id {n : ℕ} (i : Fin (n+1)) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    pullMap (B := B) i (𝟙 M) = 𝟙 _ :=
  (extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).map_id _

private theorem pull_comp {n : ℕ} (i : Fin (n+1)) {L M N : ModuleCat.{0} (B.obj ⦋0⦌)}
    (f : L ⟶ M) (g : M ⟶ N) :
    pullMap (B := B) i (f ≫ g) = pullMap (B := B) i f ≫ pullMap (B := B) i g :=
  (extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).map_comp _ _

instance instCategoryStrat : Category (Strat B) where
  Hom := Hom
  id X := ⟨𝟙 X.M, by rw [pull_id, pull_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [pull_comp, pull_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp] theorem id_hom (X : Strat B) : (𝟙 X : X ⟶ X).hom = 𝟙 X.M := rfl

@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A vertex isomorphism intertwining the edge is an isomorphism of descent data. -/
@[expose] def isoMk (e : X.M ≅ Y.M)
    (h : pullMap (B := B) 1 e.hom ≫ Y.σ.ε.hom = X.σ.ε.hom ≫ pullMap (B := B) 0 e.hom) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    apply (cancel_epi (pullMapIso (B := B) (1 : Fin 2) e).hom).mp
    change pullMap (B := B) 1 e.hom ≫ _ = pullMap (B := B) 1 e.hom ≫ _
    rw [← Category.assoc, ← pull_comp, e.hom_inv_id, pull_id, Category.id_comp,
      ← Category.assoc, h, Category.assoc, ← pull_comp, e.hom_inv_id, pull_id, Category.comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The underlying degree-zero module. -/
@[expose] def forget (B : Δ ⥤ CommRingCat.{0}) : Strat B ⥤ ModuleCat.{0} (B.obj ⦋0⦌) where
  obj X := X.M
  map f := f.hom

end
end Strat

section Scalars

variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]

/-- The generator `1 ⊗ x` in a scalar extension. -/
@[expose] def gen (p : S →+* T) {M : ModuleCat.{0} S} (x : M) : (extendScalars p).obj M :=
  (extendRestrictScalarsAdj p).unit.app M x

private theorem gen_ext (f : S →+* T) {M : ModuleCat.{0} S} {N : ModuleCat.{0} T}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (gen f x) = h (gen f x)) :
    g = h := by
  apply ((extendRestrictScalarsAdj f).homEquiv M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

private theorem map_gen (f : S →+* T) {M N : ModuleCat.{0} S} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (gen f x) = gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

private theorem gen_ext₂ (p : S →+* T) (s : T →+* U)
    {L : ModuleCat.{0} S} {N : ModuleCat.{0} U}
    {g h : (extendScalars s).obj ((extendScalars p).obj L) ⟶ N}
    (w : ∀ x : L, g (gen s (gen p x)) = h (gen s (gen p x))) : g = h := by
  apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
  apply gen_ext p
  exact w

private theorem adj_gen (p : S →+* T) {L : ModuleCat.{0} S} {N : ModuleCat.{0} T}
    (m : L ⟶ (restrictScalars p).obj N) (x : L) :
    ((extendRestrictScalarsAdj p).homEquiv _ _).symm m (gen p x) = m x :=
  congrArg (fun a => a x) (((extendRestrictScalarsAdj p).homEquiv L N).apply_symm_apply m)

private theorem finiteProjective_extension (p : S →+* T) (L : ModuleCat.{0} S)
    (h : Module.Finite S L ∧ Module.Projective S L) :
    Module.Finite T ((extendScalars p).obj L) ∧ Module.Projective T ((extendScalars p).obj L) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite T (TensorProduct S T L)),
    inferInstanceAs (Module.Projective T (TensorProduct S T L))⟩

end Scalars

section
variable {A B D : CommRingCat.{0}}

private theorem comp_gen (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem comp_gen_hom (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).hom (gen g.hom (gen f.hom x)) = gen k.hom x := by
  rw [← comp_gen f g k h M x]
  exact congrArg (fun a => a (gen k.hom x)) (pullComp f g k h M).inv_hom_id

private theorem eq_gen (k : A ⟶ D) (M : ModuleCat.{0} A) (k' : A ⟶ D) (e : k = k') (x : M) :
    (eqToIso (congrArg (fun a : A ⟶ D => (extendScalars a.hom).obj M) e)).hom
      (gen k.hom x) = gen k'.hom x := by
  subst k'
  rfl
end

section
variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
private theorem swap_gen {M : ModuleCat.{0} (B'.obj ⦋0⦌)} {n : ℕ} (i : Fin (n+1)) (x : M) :
    (pullSwap α (M' := M) i).hom (gen (α.app ⦋n⦌).hom
      (gen (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x)) =
    gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom (gen (α.app ⦋0⦌).hom x) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let e := α.naturality θ
  let t := eqToIso (congrArg (fun a : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ =>
    (extendScalars a.hom).obj M) e)
  let j := pullComp (α.app ⦋0⦌) (B.map θ) _ rfl M
  exact (congrArg j.inv ((congrArg t.hom
    (comp_gen_hom (B'.map θ) (α.app ⦋n⦌) _ rfl M x)).trans (eq_gen _ M _ e x))).trans
      (comp_gen _ _ _ rfl M x)
end

-- The two-dimensional calculation adapts the chart comparison in
-- Crystals.StratificationComparison. Here the vertex can be identified with
-- any isomorphic module, which also gives the calculation after base change.
section
variable {D E : Type*} [Category* D] [Category* E]
variable {A B C T L' : D} {L M N : E}
private theorem eps_cancel (p : A ≅ C) (q : B ≅ C) :
    (p ≪≫ q.symm).hom ≫ q.hom = p.hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eps_pull (F : D ⥤ E) (p : A ≅ C) (q : B ≅ C)
    (a : F.obj A ≅ L) (b : F.obj B ≅ M) (u : L ≅ N) (v : M ≅ N)
    (r : F.obj C ⟶ N) (e : A ≅ B) (he : e.hom ≫ q.hom = p.hom)
    (ha : a.hom ≫ u.hom = F.map p.hom ≫ r) (hb : b.hom ≫ v.hom = F.map q.hom ≫ r) :
    a.inv ≫ F.map e.hom ≫ b.hom ≫ v.hom = u.hom := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ha, hb, ← Category.assoc, ← F.map_comp, he]

private theorem eps_normal (a : A ≅ B) (b : B ⟶ C) (c : C ≅ A) (v : A ≅ L')
    (h : a.hom ≫ b ≫ c.hom ≫ v.hom = v.hom) :
    a.hom ≫ b ≫ c.hom = 𝟙 A := by
  rw [← cancel_mono v.hom, Category.assoc, Category.assoc, h, Category.id_comp]

private theorem eps_cocycle (u : A ≅ T) (v : B ≅ T) (w : C ≅ T) (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C)
    (ha : a ≫ v.hom = u.hom) (hb : b ≫ w.hom = v.hom) (hc : c ≫ w.hom = u.hom) :
    a ≫ b = c := by
  rw [← cancel_mono w.hom, Category.assoc, hb, ha, hc]

private theorem eps_morphism {A' B' C' : D}
    (u : A ≅ C) (v : B ≅ C) (u' : A' ≅ C') (v' : B' ≅ C') (e : A ≅ B) (e' : A' ≅ B')
    (a : A ⟶ A') (b : B ⟶ B') (t : C ⟶ C')
    (he : e.hom ≫ v.hom = u.hom) (he' : e'.hom ≫ v'.hom = u'.hom)
    (ha : a ≫ u'.hom = u.hom ≫ t) (hb : b ≫ v'.hom = v.hom ≫ t) :
    a ≫ e'.hom = e.hom ≫ b := by
  rw [← cancel_mono v'.hom, Category.assoc, he', ha, Category.assoc, hb, ← Category.assoc, he]

end

/-- Evaluation on the double opposite, with the original commutative coefficient ring. -/
@[expose] def fiber (B : Δ ⥤ CommRingCat.{0}) (X : Cart B) (t : Δ) :
    ModuleCat.{0} (B.obj t) := X.obj.obj (atΔ t)

section Restriction

variable (X : Cart B) {M : ModuleCat.{0} (B.obj ⦋0⦌)} (a : M ≅ fiber B X ⦋0⦌)

private def vertex {n : ℕ} (i : Fin (n+1)) : pull B i M ≅ fiber B X ⦋n⦌ :=
  pullMapIso (B := B) i a ≪≫ cartIso X.property.1 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op

private theorem cart_gen {t u : Δ} (f : t ⟶ u) (x : fiber B X t) :
    (cartIso X.property.1 f.op.op).hom (gen (B.map f).hom x) = X.obj.map f.op.op x :=
  adj_gen _ _ _

private theorem vertex_gen {n : ℕ} (i : Fin (n+1)) (x : M) :
    (vertex X a i).hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x) =
      X.obj.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op (a.hom x) :=
  (congrArg (cartIso X.property.1 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op).hom
    (map_gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom a.hom x)).trans (cart_gen X _ _)

private theorem cart_after {t u : Δ} (f : t ⟶ u) {L : ModuleCat.{0} (B.obj t)}
    (k : L ⟶ fiber B X t) (x : L) :
    (cartIso X.property.1 f.op.op).hom ((extendScalars (B.map f).hom).map k
      (gen (B.map f).hom x)) = X.obj.map f.op.op (k x) :=
  (congrArg (cartIso X.property.1 f.op.op).hom (map_gen (B.map f).hom k x)).trans
    (cart_gen X f (k x))

private theorem vertex_trans {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    (pullTrans B θ i M).hom ≫ (vertex X a (θ.toOrderHom i)).hom =
      (extendScalars (B.map θ).hom).map (vertex X a i).hom ≫ (cartIso X.property.1 θ.op.op).hom := by
  let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i)
  have w : B.map f ≫ B.map θ = B.map g := by rw [← B.map_comp]; rfl
  apply gen_ext₂ (B.map f).hom (B.map θ).hom
  intro x
  have left := (congrArg (vertex X a (θ.toOrderHom i)).hom
    (comp_gen_hom (B.map f) (B.map θ) (B.map g) w M x)).trans (vertex_gen X a (θ.toOrderHom i) x)
  have right := (cart_after X θ (vertex X a i).hom (gen (B.map f).hom x)).trans
    (congrArg (X.obj.map θ.op.op) (vertex_gen X a i x))
  exact left.trans ((X.obj.map_comp_apply f.op.op θ.op.op (a.hom x)).trans right.symm)

variable {ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}

private theorem vertex_edge (he : ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom)
    {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    (pullTrans B θ 1 M).inv ≫ (extendScalars (B.map θ).hom).map ε.hom ≫
      (pullTrans B θ 0 M).hom ≫ (vertex X a (θ.toOrderHom 0)).hom =
        (vertex X a (θ.toOrderHom 1)).hom :=
  eps_pull (extendScalars (B.map θ).hom) (vertex X a (1 : Fin 2))
    (vertex X a (0 : Fin 2)) (pullTrans B θ 1 _) (pullTrans B θ 0 _)
    (vertex X a (θ.toOrderHom 1)) (vertex X a (θ.toOrderHom 0))
    (cartIso X.property.1 θ.op.op).hom ε he (vertex_trans X a θ 1) (vertex_trans X a θ 0)

private theorem vertex_normal (he : ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom) :
    StratNormalized B ε := by
  let θ := SimplexCategory.σ (0 : Fin 1)
  exact eps_normal (pullTrans B θ 1 M).symm ((extendScalars (B.map θ).hom).map ε.hom)
    (pullTrans B θ 0 _) (vertex X a (0 : Fin 1)) (vertex_edge X a he θ)

private theorem vertex_along (he : ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3} (hi : i = θ.toOrderHom 1) (hj : θ.toOrderHom 0 = j) :
    (pullCongr B hi _ ≪≫ stratAlong B ε θ ≪≫ pullCongr B hj _).hom ≫ (vertex X a j).hom =
      (vertex X a i).hom := by
  subst i j
  simp only [pullCongr, eqToIso_refl, Iso.refl_trans, Iso.trans_refl, stratAlong,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact vertex_edge X a he θ

private theorem vertex_cocycle (he : ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom) :
    StratCocycle B ε :=
  eps_cocycle (vertex X a (2 : Fin 3)) (vertex X a (1 : Fin 3)) (vertex X a (0 : Fin 3))
    (stratEps12 B ε).hom (stratEps01 B ε).hom (stratEps02 B ε).hom
    (vertex_along X a he (SimplexCategory.δ (0 : Fin 3)) rfl rfl)
    (vertex_along X a he (SimplexCategory.δ (2 : Fin 3)) rfl rfl)
    (vertex_along X a he (SimplexCategory.δ (1 : Fin 3)) rfl rfl)

private def edge : pull B (1 : Fin 2) (fiber B X ⦋0⦌) ≅
    pull B (0 : Fin 2) (fiber B X ⦋0⦌) :=
  vertex X (Iso.refl _) 1 ≪≫ (vertex X (Iso.refl _) (0 : Fin 2)).symm

private theorem edge_vertex :
    (edge X).hom ≫ (vertex X (Iso.refl _) (0 : Fin 2)).hom = (vertex X (Iso.refl _) 1).hom :=
  eps_cancel _ _

private def shortObj : Strat B where
  M := fiber B X ⦋0⦌
  fin := (X.property.2 (atΔ ⦋0⦌)).1
  proj := (X.property.2 (atΔ ⦋0⦌)).2
  σ := ⟨edge X, vertex_normal X (Iso.refl _) (edge_vertex X),
    vertex_cocycle X (Iso.refl _) (edge_vertex X)⟩

private theorem vertex_morphism {Y : Cart B} (f : X ⟶ Y) (i : Fin 2) :
    pullMap (B := B) i (f.hom.app (atΔ ⦋0⦌)) ≫ (vertex Y (Iso.refl _) i).hom =
      (vertex X (Iso.refl _) i).hom ≫ f.hom.app (atΔ ⦋1⦌) := by
  let p := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  apply gen_ext (B.map p).hom
  intro x
  exact (congrArg (vertex Y (Iso.refl _) i).hom (map_gen (B.map p).hom (f.hom.app (atΔ ⦋0⦌)) x)).trans
    ((vertex_gen Y (Iso.refl _) i _).trans
      ((PresheafOfModules.naturality_apply f.hom p.op.op x).symm.trans
        (congrArg (f.hom.app (atΔ ⦋1⦌)) (vertex_gen X (Iso.refl _) i x)).symm))

/-- Restricting a cartesian module to degree zero and comparing its two vertex maps. -/
private def short (B : Δ ⥤ CommRingCat.{0}) : Cart B ⥤ Strat B where
  obj := shortObj
  map {X Y} f := ⟨f.hom.app (atΔ ⦋0⦌),
    eps_morphism (vertex X (Iso.refl _) (1 : Fin 2)) (vertex X (Iso.refl _) (0 : Fin 2))
      (vertex Y (Iso.refl _) (1 : Fin 2)) (vertex Y (Iso.refl _) (0 : Fin 2))
      (edge X) (edge Y) _ _ _ (edge_vertex X) (edge_vertex Y)
      (vertex_morphism X f 1) (vertex_morphism X f 0)⟩
  map_id _ := Strat.Hom.ext rfl
  map_comp _ _ := Strat.Hom.ext rfl

end Restriction

-- Conjugation by cartesian maps, used for both full faithfulness and Hom cochains.
section Transport
variable {A₁ A₃ : Type} [CommRing A₁] [CommRing A₃]

private theorem abs_hom_ext (a : A₁ →+* A₃) {M : ModuleCat.{0} A₁} {M' N' : ModuleCat.{0} A₃}
    (m : M ⟶ (restrictScalars a).obj M')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) {l₁ l₂ : M' ⟶ N'}
    (h : ∀ x : M, l₁ (m x) = l₂ (m x)) : l₁ = l₂ := by
  refine (cancel_epi (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)).mp ?_
  apply gen_ext a
  intro x
  exact (congrArg l₁ (adj_gen a m x)).trans ((h x).trans
    (congrArg l₂ (adj_gen a m x)).symm)

/-- Transport of a module map along cartesian identifications. -/
private def absTransport (a : A₁ →+* A₃) {M N : ModuleCat.{0} A₁}
    {M' N' : ModuleCat.{0} A₃} (m : M ⟶ (restrictScalars a).obj M')
    (n : N ⟶ (restrictScalars a).obj N')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) (l : M ⟶ N) : M' ⟶ N' :=
  inv (((extendRestrictScalarsAdj a).homEquiv _ _).symm m) ≫ (extendScalars a).map l ≫
    ((extendRestrictScalarsAdj a).homEquiv _ _).symm n

private theorem absTransport_apply (a : A₁ →+* A₃) {M N : ModuleCat.{0} A₁}
    {M' N' : ModuleCat.{0} A₃} (m : M ⟶ (restrictScalars a).obj M')
    (n : N ⟶ (restrictScalars a).obj N')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) (l : M ⟶ N) (x : M) :
    absTransport a m n hm l (m x) = n (l x) := by
  have h1 : inv (((extendRestrictScalarsAdj a).homEquiv _ _).symm m) (m x) =
      gen a x := by
    rw [← adj_gen a m x]
    exact congrArg (fun k => k (gen a x))
      (IsIso.hom_inv_id (((extendRestrictScalarsAdj a).homEquiv _ _).symm m))
  exact (congrArg (fun y => ((extendScalars a).map l ≫
    ((extendRestrictScalarsAdj a).homEquiv _ _).symm n) y) h1).trans (adj_gen a n (l x))

private def transport (a : A₁ →+* A₃) {M N : ModuleCat.{0} A₁}
    {M' N' : ModuleCat.{0} A₃} (m : M ⟶ (restrictScalars a).obj M')
    (n : N ⟶ (restrictScalars a).obj N')
    (hm : IsIso (((extendRestrictScalarsAdj a).homEquiv _ _).symm m)) : (M ⟶ N) →+ (M' ⟶ N') where
  toFun := absTransport a m n hm
  map_zero' := abs_hom_ext a m hm fun x =>
    (absTransport_apply a m n hm 0 x).trans (map_zero n.hom)
  map_add' l k := abs_hom_ext a m hm fun x =>
    (absTransport_apply a m n hm (l+k) x).trans ((map_add n.hom (l x) (k x)).trans
      (congrArg₂ (· + ·) (absTransport_apply a m n hm l x).symm
        (absTransport_apply a m n hm k x).symm))

end Transport

section Full
variable {X Y : Cart B} {t u v : Δ}

private def along (f : t ⟶ u) (l : fiber B X t ⟶ fiber B Y t) (k : fiber B X u ⟶ fiber B Y u) :
    Prop := ∀ x, k (X.obj.map f.op.op x) = Y.obj.map f.op.op (l x)

private def move (X Y : Cart B) (f : t ⟶ u) :
    (fiber B X t ⟶ fiber B Y t) →+ (fiber B X u ⟶ fiber B Y u) :=
  transport (B.map f).hom (X.obj.map f.op.op) (Y.obj.map f.op.op) (X.property.1 f.op.op)

private theorem move_along (X Y : Cart B) (f : t ⟶ u) (l : fiber B X t ⟶ fiber B Y t) :
    along f l (move X Y f l) :=
  absTransport_apply (B.map f).hom (X.obj.map f.op.op) (Y.obj.map f.op.op) (X.property.1 f.op.op) l

private theorem along.unique {f : t ⟶ u} {l : fiber B X t ⟶ fiber B Y t}
    {k k' : fiber B X u ⟶ fiber B Y u} (h : along f l k) (h' : along f l k') : k = k' :=
  abs_hom_ext (B.map f).hom (X.obj.map f.op.op) (X.property.1 f.op.op)
    fun x => (h x).trans (h' x).symm

private theorem along.trans {f : t ⟶ u} {g : u ⟶ v} {l : fiber B X t ⟶ fiber B Y t}
    {k : fiber B X u ⟶ fiber B Y u} {j : fiber B X v ⟶ fiber B Y v}
    (h : along f l k) (h' : along g k j) : along (f ≫ g) l j :=
  fun x => (congrArg j (X.obj.map_comp_apply f.op.op g.op.op x)).trans ((h' _).trans
    ((congrArg (Y.obj.map g.op.op) (h x)).trans (Y.obj.map_comp_apply f.op.op g.op.op (l x)).symm))

private theorem along_id (l : fiber B X t ⟶ fiber B Y t) : along (𝟙 t) l l := by
  intro x
  change l (X.obj.map (𝟙 _) x) = Y.obj.map (𝟙 _) (l x)
  simp only [PresheafOfModules.map_id]
  rfl

private theorem along_iff (i : Fin 2) (l : fiber B X ⦋0⦌ ⟶ fiber B Y ⦋0⦌)
    (k : fiber B X ⦋1⦌ ⟶ fiber B Y ⦋1⦌) :
    along (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) l k ↔
      (vertex X (Iso.refl _) i).hom ≫ k = pullMap (B := B) i l ≫ (vertex Y (Iso.refl _) i).hom := by
  let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  have h (x : fiber B X ⦋0⦌) := congrArg k (vertex_gen X (Iso.refl _) i x)
  have w (x : fiber B X ⦋0⦌) := (congrArg (vertex Y (Iso.refl _) i).hom
    (map_gen (B.map f).hom l x)).trans (vertex_gen Y (Iso.refl _) i (l x))
  constructor
  · intro a
    exact gen_ext (B.map f).hom fun x => (h x).trans ((a x).trans (w x).symm)
  · intro a x
    exact (h x).symm.trans ((congrArg (fun b => b (gen (B.map f).hom x)) a).trans (w x))

private theorem across_edge (φ : (short B).obj X ⟶ (short B).obj Y)
    (k : fiber B X ⦋1⦌ ⟶ fiber B Y ⦋1⦌)
    (h : along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (X := X) (Y := Y) φ.hom k) :
    along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (X := X) (Y := Y) φ.hom k := by
  let l : fiber B X ⦋0⦌ ⟶ fiber B Y ⦋0⦌ := φ.hom
  have w : pullMap (B := B) 1 l ≫ (edge Y).hom = (edge X).hom ≫ pullMap (B := B) 0 l := φ.comm
  have h₀ := (along_iff 0 l k).mp h
  refine (along_iff 1 l k).mpr ?_
  rw [← edge_vertex X, Category.assoc, h₀, ← Category.assoc, ← w, Category.assoc, edge_vertex Y]

private theorem all_vertices (φ : (short B).obj X ⟶ (short B).obj Y)
    (t : Δ) (i : Fin (t.len+1)) :
    along (SimplexCategory.const ⦋0⦌ t i) (X := X) (Y := Y) φ.hom
      (move X Y (SimplexCategory.const ⦋0⦌ t 0) φ.hom) := by
  let e := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  let p := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have h := move_along X Y p φ.hom
  have w := move_along X Y e (move X Y p φ.hom)
  have h₀ : along (SimplexCategory.const ⦋0⦌ t 0) (X := X) (Y := Y) φ.hom
      (move X Y e (move X Y p φ.hom)) := h.trans w
  rw [← h₀.unique (move_along X Y _ _)]
  exact (across_edge φ _ h).trans w

private theorem short_lift (φ : (short B).obj X ⟶ (short B).obj Y) :
    ∃! f : X ⟶ Y, (short B).map f = φ := by
  let k (t : Δ) := move X Y (SimplexCategory.const ⦋0⦌ t 0) φ.hom
  have hk (t : Δ) (i : Fin (t.len+1)) :
      along (SimplexCategory.const ⦋0⦌ t i) (X := X) (Y := Y) φ.hom (k t) :=
    all_vertices φ t i
  have nat {t u : Δ} (f : t ⟶ u) : along f (k t) (k u) := by
    have h := move_along X Y f (k t)
    have e := ((hk t 0).trans h).unique (hk u (f.toOrderHom 0))
    exact e ▸ h
  let g : X ⟶ Y := ObjectProperty.homMk
    { app := fun t => k t.unop.unop
      naturality f := ModuleCat.hom_ext (LinearMap.ext (nat f.unop.unop)) }
  refine ⟨g, Strat.Hom.ext ?_, fun g' hg => ?_⟩
  · have h := hk ⦋0⦌ 0
    rw [SimplexCategory.const_eq_id] at h
    exact h.unique (along_id _)
  · apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro t
    let p := SimplexCategory.const ⦋0⦌ t.unop.unop 0
    have h : along p (X := X) (Y := Y) (g'.hom.app (atΔ ⦋0⦌)) (g'.hom.app t) :=
      fun x => PresheafOfModules.naturality_apply g'.hom p.op.op x
    have w : g'.hom.app (atΔ ⦋0⦌) = φ.hom := congrArg Strat.Hom.hom hg
    rw [w] at h
    exact h.unique (hk _ 0)

end Full

-- Reconstruction. A base map is recorded by its values on sections. This
-- avoids equalities between different scalar actions on the same carrier.
section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
private def scalarComp (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) (M : ModuleCat.{0} S) :
    (extendScalars h).obj M ≅ (extendScalars g).obj ((extendScalars f).obj M) :=
  eqToIso (congrArg (fun z => (extendScalars z).obj M) w.symm) ≪≫
    (extendScalarsComp f g).app M

private theorem scalarComp_generator (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) {M : ModuleCat.{0} S} (x : M) :
    (scalarComp f g h w M).hom (gen h x) =
      gen g (gen f x) := by
  subst h
  simp only [scalarComp, eqToIso_refl, Iso.refl_trans]
  exact extendScalarsComp_hom_app_one_tmul f g M x

end

section ScalarExtension

variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    {L : ModuleCat.{0} S} {M : ModuleCat.{0} T} {N : ModuleCat.{0} U}

/-- A function exhibiting its target as the indicated extension of scalars. -/
private def BaseMap (p : S →+* T) (a : L → M) : Prop :=
  ∃ e : (extendScalars p).obj L ≅ M, ∀ x, e.hom (gen p x) = a x

private theorem BaseMap.of_gen (p : S →+* T) (L : ModuleCat.{0} S) :
    BaseMap p (gen p (M := L)) :=
  ⟨Iso.refl _, fun _ => rfl⟩

private theorem BaseMap.id (p : S →+* S) (h : p = RingHom.id _) (L : ModuleCat.{0} S) :
    BaseMap p (fun x : L => x) := by
  subst p
  exact ⟨(extendScalarsId S).app L, extendScalarsId_hom_app_one_tmul L⟩

private theorem BaseMap.comp {p : S →+* T} {s : T →+* U} {q : S →+* U}
    {a : L → M} {b : M → N} (ha : BaseMap p a) (hb : BaseMap s b) (h : s.comp p = q) :
    BaseMap q (fun x => b (a x)) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨scalarComp p s q h L ≪≫ (extendScalars s).mapIso e ≪≫ d, fun x => ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
    map_gen, he, hd]

private theorem BaseMap.factor {p : S →+* T} (s : T →+* U) {q : S →+* U}
    {a : L → M} {b : L → N} (ha : BaseMap p a) (hb : BaseMap q b) (h : s.comp p = q) :
    ∃ c : M → N, BaseMap s c ∧ ∀ x, c (a x) = b x := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let i := scalarComp p s q h L ≪≫ (extendScalars s).mapIso e
  let j := i.symm ≪≫ d
  refine ⟨fun y => j.hom (gen s y), ⟨j, fun _ => rfl⟩, fun x => ?_⟩
  have hi : i.hom (gen q x) = gen s (a x) := by
    simp only [i, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
      map_gen, he]
  dsimp only
  rw [← hi, ← ModuleCat.comp_apply, show i.hom ≫ j.hom = d.hom from i.hom_inv_id_assoc _, hd]

private theorem BaseMap.ext {p : S →+* T} {s : T →+* U}
    {a : L → M} {b c : M → N} (ha : BaseMap p a)
    (hb : BaseMap s b) (hc : BaseMap s c)
    (h : ∀ x, b (a x) = c (a x)) : b = c := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨i, hi⟩ := hc
  have hdi : d.hom = i.hom := by
    rw [← cancel_epi ((extendScalars s).map e.hom)]
    apply gen_ext₂
    intro x
    simp only [ModuleCat.comp_apply, map_gen, he, hd, hi, h]
  funext y
  rw [← hd, ← hi, hdi]

end ScalarExtension

section EdgePairs

variable {S T U V : Type} [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    {L : ModuleCat.{0} S} {N : ModuleCat.{0} U} {p₀ p₁ : S →+* T}
    {E : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L}

/-- The two maps from a vertex module into a common module are related by
the edge if they are induced by one base change from the edge module. -/
private def EdgePair (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (t : T →+* U) (a b : L → N) : Prop :=
  ∃ d : (extendScalars p₀).obj L → N, BaseMap t d ∧
    (∀ x, d (gen p₀ x) = a x) ∧ (∀ x, d (ε.hom (gen p₁ x)) = b x)

private theorem EdgePair.congr {t t' : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (ht : t = t') (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) :
    EdgePair E t' a' b' := by
  rw [← ht, ← funext ha, ← funext hb]
  exact h

private theorem EdgePair.unique {t : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (h' : EdgePair E t a' b') (h₀ : ∀ x, a x = a' x) :
    ∀ x, b x = b' x := by
  obtain ⟨d, hd, ha, hb⟩ := h
  obtain ⟨d', hd', ha', hb'⟩ := h'
  have he := (BaseMap.of_gen p₀ L).ext hd hd' fun x => (ha x).trans ((h₀ x).trans (ha' x).symm)
  subst d'
  exact fun x => (hb x).symm.trans (hb' x)

private theorem EdgePair.post {t : T →+* U} {s : U →+* V} {q : T →+* V}
    {a b : L → N} {P : ModuleCat.{0} V} {c : N → P}
    (h : EdgePair E t a b) (hc : BaseMap s c) (w : s.comp t = q) :
    EdgePair E q (fun x => c (a x)) (fun x => c (b x)) := by
  obtain ⟨d, hd, ha, hb⟩ := h
  exact ⟨_, hd.comp hc w, fun x => congrArg c (ha x), fun x => congrArg c (hb x)⟩

private theorem edgePair_exists (t : T →+* U) {q₀ q₁ : S →+* U}
    (w₀ : t.comp p₀ = q₀) (w₁ : t.comp p₁ = q₁)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    {a : L → N} (ha : BaseMap q₀ a) :
    ∃ b : L → N, BaseMap q₁ b ∧ EdgePair ε t a b := by
  obtain ⟨d, hd, e⟩ := (BaseMap.of_gen p₀ L).factor t ha w₀
  have h₁ : BaseMap p₁ (fun x => ε.hom (gen p₁ x)) := ⟨ε, fun _ => rfl⟩
  exact ⟨_, h₁.comp hd w₁, d, hd, e, fun _ => rfl⟩

end EdgePairs

section BaseIso

variable {S : Type} [CommRing S]

private theorem BaseMap.iso {L M : ModuleCat.{0} S} {p : S →+* S}
    {a : L → M} (ha : BaseMap p a) (hp : p = RingHom.id _) :
    ∃ e : L ≅ M, ∀ x, e.hom x = a x := by
  subst p
  obtain ⟨e, he⟩ := ha
  exact ⟨((extendScalarsId S).app L).symm ≪≫ e, he⟩

end BaseIso

section Triangle
variable (S : Strat B)

local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map B f)
local notation "p" i:arg => SimplexCategory.const ⦋0⦌ ⦋2⦌ i

private theorem face_pair (θ : ⦋1⦌ ⟶ ⦋2⦌) {N : ModuleCat.{0} (B.obj ⦋2⦌)}
    (k : pull B (θ.toOrderHom 0) S.M ≅ N) :
    EdgePair S.σ.ε (ρ θ) (fun x => k.hom (gen (ρ (p (θ.toOrderHom 0))) x))
      (fun x => k.hom ((stratAlong B S.σ.ε θ).hom (gen (ρ (p (θ.toOrderHom 1))) x))) := by
  let d := pullTrans B θ 0 S.M ≪≫ k
  have w (i : Fin 2) : B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ B.map θ =
      B.map (p (θ.toOrderHom i)) := by rw [← B.map_comp]; rfl
  refine ⟨fun y => d.hom (gen (ρ θ) y), ⟨d, fun _ => rfl⟩, ?_, ?_⟩
  · exact fun x => congrArg k.hom (comp_gen_hom _ _ _ (w 0) S.M x)
  · intro x
    let q := ρ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    have h := (congrArg ((extendScalars (ρ θ)).map S.σ.ε.hom)
      (comp_gen _ _ _ (w 1) S.M x)).trans (map_gen (ρ θ) S.σ.ε.hom (gen q x))
    exact congrArg (fun y => k.hom ((pullTrans B θ 0 S.M).hom y)) h.symm

private theorem face_pair_congr (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3}
    (hi : i = θ.toOrderHom 1) (hj : θ.toOrderHom 0 = j)
    {N : ModuleCat.{0} (B.obj ⦋2⦌)} (k : pull B j S.M ≅ N) :
    EdgePair S.σ.ε (ρ θ) (fun x => k.hom (gen (ρ (p j)) x))
      (fun x => k.hom ((pullCongr B hi _ ≪≫ stratAlong B S.σ.ε θ ≪≫ pullCongr B hj _).hom
        (gen (ρ (p i)) x))) := by
  subst i j
  simp only [pullCongr, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  exact face_pair S θ k

private theorem face_pair_comp (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3}
    (hi : i = θ.toOrderHom 1) (hj : θ.toOrderHom 0 = j)
    {N : ModuleCat.{0} (B.obj ⦋2⦌)} (k : pull B j S.M ≅ N) (m : pull B i S.M ⟶ N)
    (h : (pullCongr B hi _ ≪≫ stratAlong B S.σ.ε θ ≪≫ pullCongr B hj _).hom ≫ k.hom = m) :
    EdgePair S.σ.ε (ρ θ) (fun x => k.hom (gen (ρ (p j)) x))
      (fun x => m (gen (ρ (p i)) x)) := by
  subst m
  exact face_pair_congr S θ hi hj k

private theorem triple_pairs :
    ∃ b c : S.M → pull B (0 : Fin 3) S.M,
      EdgePair S.σ.ε (ρ (SimplexCategory.δ (2 : Fin 3))) (gen (ρ (p 0))) b ∧
      EdgePair S.σ.ε (ρ (SimplexCategory.δ (1 : Fin 3))) (gen (ρ (p 0))) c ∧
      EdgePair S.σ.ε (ρ (SimplexCategory.δ (0 : Fin 3))) b c := by
  let b := fun x : S.M => (stratEps01 B S.σ.ε).hom (gen (ρ (p 1)) x)
  let c := fun x : S.M => (stratEps02 B S.σ.ε).hom (gen (ρ (p 2)) x)
  refine ⟨b, c, ?_, ?_, ?_⟩
  · exact face_pair_congr S (SimplexCategory.δ (2 : Fin 3)) (i := 1) (j := 0)
      rfl rfl (Iso.refl _)
  · exact face_pair_congr S (SimplexCategory.δ (1 : Fin 3)) (i := 2) (j := 0)
      rfl rfl (Iso.refl _)
  · exact face_pair_comp S (SimplexCategory.δ (0 : Fin 3)) (i := 2) (j := 1)
      rfl rfl (stratEps01 B S.σ.ε) (stratEps02 B S.σ.ε).hom S.σ.cocycle

end Triangle

section Reconstruction
local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map B f)
local notation "pos" t:arg i:arg => SimplexCategory.const ⦋0⦌ t i

private theorem scalar_triangle (B : Δ ⥤ CommRingCat.{0}) {t u v : Δ}
    {f : t ⟶ u} {g : u ⟶ v} {h : t ⟶ v} (w : f ≫ g = h) :
    (B.map g).hom.comp (B.map f).hom = (B.map h).hom := by
  rw [← w, B.map_comp]
  rfl

private theorem scalar_id (B : Δ ⥤ CommRingCat.{0}) (t : Δ) :
    (B.map (𝟙 t)).hom = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (B.map_id t)

variable (S : Strat B)

/-- All positions in a simplex, expressed in the pullback at position zero. -/
private structure Positions (S : Strat B) where
  v (t : Δ) (i : Fin (t.len+1)) : S.M → pull B (0 : Fin (t.len+1)) S.M
  base (t i) : BaseMap (ρ (pos t i)) (v t i)
  pair (t i j) (h : i ≤ j) : EdgePair S.σ.ε (ρ (SimplexCategory.mkOfLe i j h)) (v t i) (v t j)

private theorem positions_exist (t : Δ) :
    ∃ v : Fin (t.len+1) → S.M → pull B (0 : Fin (t.len+1)) S.M,
      (∀ i, BaseMap (ρ (pos t i)) (v i)) ∧
      ∀ i j (h : i ≤ j), EdgePair S.σ.ε (ρ (SimplexCategory.mkOfLe i j h)) (v i) (v j) := by
  let a := gen (ρ (pos t 0)) (M := S.M)
  let e (i : Fin (t.len+1)) := SimplexCategory.mkOfLe 0 i (Fin.zero_le _)
  have hex (i : Fin (t.len+1)) :
      ∃ b : S.M → pull B (0 : Fin (t.len+1)) S.M,
        BaseMap (ρ (pos t i)) b ∧ EdgePair S.σ.ε (ρ (e i)) a b :=
    edgePair_exists (ρ (e i))
      (scalar_triangle B (f := pos ⦋1⦌ 0) (g := e i) (h := pos t 0) rfl)
      (scalar_triangle B (f := pos ⦋1⦌ 1) (g := e i) (h := pos t i) rfl)
      S.σ.ε (BaseMap.of_gen _ _)
  choose v hv hw using hex
  refine ⟨v, hv, fun i j h => ?_⟩
  let θ := SimplexCategory.mkOfLeComp 0 i j (Fin.zero_le _) h
  obtain ⟨d, hd, he⟩ := (BaseMap.of_gen (ρ (pos ⦋2⦌ 0)) S.M).factor (ρ θ)
    (BaseMap.of_gen (ρ (pos t 0)) S.M)
    (scalar_triangle B (f := pos ⦋2⦌ 0) (g := θ) (h := pos t 0) rfl)
  obtain ⟨b, c, hb, hc, hbc⟩ := triple_pairs S
  have fi : SimplexCategory.δ (2 : Fin 3) ≫ θ = e i :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have fj : SimplexCategory.δ (1 : Fin 3) ≫ θ = e j :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have fij : SimplexCategory.δ (0 : Fin 3) ≫ θ = SimplexCategory.mkOfLe i j h :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have hi := (hb.post hd (scalar_triangle B fi)).unique (hw i) he
  have hj := (hc.post hd (scalar_triangle B fj)).unique (hw j) he
  exact (hbc.post hd (scalar_triangle B fij)).congr rfl hi hj

private def positions : Positions S where
  v t := (positions_exist S t).choose
  base t := (positions_exist S t).choose_spec.1
  pair t := (positions_exist S t).choose_spec.2

variable {S}

private theorem Positions.arrow (P : Positions S) {t u : Δ} (f : t ⟶ u) :
    ∃ g : pull B (0 : Fin (t.len+1)) S.M → pull B (0 : Fin (u.len+1)) S.M,
      BaseMap (ρ f) g ∧ ∀ (i : Fin (t.len+1)) (x : S.M), g (P.v t i x) = P.v u (f.toOrderHom i) x := by
  obtain ⟨g, hg, h⟩ := (P.base t 0).factor (ρ f) (P.base u (f.toOrderHom 0))
    (scalar_triangle B (f := pos t 0) (g := f) (h := pos u (f.toOrderHom 0)) rfl)
  refine ⟨g, hg, fun i => ?_⟩
  have le := f.toOrderHom.monotone (Fin.zero_le i)
  have w : SimplexCategory.mkOfLe 0 i (Fin.zero_le _) ≫ f =
      SimplexCategory.mkOfLe _ _ le := SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  exact ((P.pair t 0 i (Fin.zero_le _)).post hg (scalar_triangle B w)).unique (P.pair u _ _ le) h

private def Positions.map (P : Positions S) {t u : Δ} (f : t ⟶ u) :
    pull B (0 : Fin (t.len+1)) S.M ⟶
      (restrictScalars (ρ f)).obj (pull B (0 : Fin (u.len+1)) S.M) :=
  (extendRestrictScalarsAdj (ρ f)).homEquiv _ _ (P.arrow f).choose_spec.1.choose.hom

private theorem Positions.apply (P : Positions S) {t u : Δ} (f : t ⟶ u) (x : pull B (0 : Fin (t.len+1)) S.M) :
    P.map f x = (P.arrow f).choose x := (P.arrow f).choose_spec.1.choose_spec x

private theorem Positions.map_v (P : Positions S) {t u : Δ} (f : t ⟶ u) (i : Fin (t.len+1)) (x : S.M) :
    P.map f (P.v t i x) = P.v u (f.toOrderHom i) x :=
  (P.apply f (P.v t i x)).trans ((P.arrow f).choose_spec.2 i x)

private theorem Positions.map_id (P : Positions S) (t : Δ) (x : pull B (0 : Fin (t.len+1)) S.M) :
    P.map (𝟙 t) x = x := by
  refine (P.apply (𝟙 t) x).trans (congrFun ((P.base t 0).ext (P.arrow (𝟙 t)).choose_spec.1
    (BaseMap.id _ (scalar_id B t) _) ?_) x)
  exact (P.arrow (𝟙 t)).choose_spec.2 0

private theorem Positions.map_comp (P : Positions S) {t u v : Δ} (f : t ⟶ u) (g : u ⟶ v)
    (x : pull B (0 : Fin (t.len+1)) S.M) : P.map (f ≫ g) x = P.map g (P.map f x) := by
  rw [P.apply, P.apply, P.apply]
  refine congrFun ((P.base t 0).ext (P.arrow (f ≫ g)).choose_spec.1
    ((P.arrow f).choose_spec.1.comp (P.arrow g).choose_spec.1
      (scalar_triangle B (f := f) (g := g) rfl)) ?_) x
  intro y
  exact ((P.arrow (f ≫ g)).choose_spec.2 0 y).trans (((P.arrow g).choose_spec.2
    (f.toOrderHom 0) y).symm.trans (congrArg (P.arrow g).choose ((P.arrow f).choose_spec.2 0 y).symm))

private theorem module_ext {R : Type} [Ring R] {M N : ModuleCat.{0} R}
    {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext h)

private def Positions.presheaf (P : Positions S) : PresheafOfModulesOfCommRing.{0} (onNerve B) :=
  PresheafOfModulesOfCommRing.mk
    (fun t => pull B (0 : Fin (t.unop.unop.len+1)) S.M)
    (fun f => P.map f.unop.unop)
    (fun t => by apply module_ext; exact P.map_id t.unop.unop)
    (fun f g => by apply module_ext; exact P.map_comp f.unop.unop g.unop.unop)

private theorem Positions.isCart (P : Positions S) : finiteCartesian (onNerve B) P.presheaf := by
  refine ⟨fun {t u} f => ?_, fun t => finiteProjective_extension (ρ (pos t.unop.unop 0)) S.M
    ⟨S.fin, S.proj⟩⟩
  let g := f.unop.unop
  let e := (P.arrow g).choose_spec.1.choose
  have w : ((extendRestrictScalarsAdj (ρ g)).homEquiv _ _).symm (P.map g) = e.hom :=
    ((extendRestrictScalarsAdj (ρ g)).homEquiv _ _).symm_apply_apply _
  exact (show IsIso (((extendRestrictScalarsAdj (ρ g)).homEquiv _ _).symm (P.map g)) by
    rw [w]; exact e.isIso_hom)

private def Positions.cart (P : Positions S) : Cart B := ⟨P.presheaf, P.isCart⟩

end Reconstruction

section Presentation

variable {S : Strat B} (X : Cart B) (a : S.M ≅ fiber B X ⦋0⦌)

private theorem vertex_comp (i : Fin 2) :
    pullMap (B := B) i a.hom ≫ (vertex X (Iso.refl _) i).hom = (vertex X a i).hom := by
  let p := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  apply gen_ext (B.map p).hom
  intro x
  exact (congrArg (vertex X (Iso.refl _) i).hom (map_gen (B.map p).hom a.hom x)).trans
    ((vertex_gen X (Iso.refl _) i (a.hom x)).trans (vertex_gen X a i x).symm)

private theorem presents_iff :
    (pullMap (B := B) 1 a.hom ≫ (edge X).hom = S.σ.ε.hom ≫ pullMap (B := B) 0 a.hom) ↔
      S.σ.ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom := by
  rw [← cancel_mono (vertex X (Iso.refl _) (0 : Fin 2)).hom, Category.assoc, edge_vertex,
    Category.assoc, vertex_comp X a, vertex_comp X a, eq_comm]

private def presentation
    (he : S.σ.ε.hom ≫ (vertex X a (0 : Fin 2)).hom = (vertex X a 1).hom) :
    S ≅ (short B).obj X :=
  Strat.isoMk a ((presents_iff X a).mpr he)

private theorem edge_of_pair {L : ModuleCat.{0} (B.obj ⦋1⦌)}
    (v₀ : pull B (0 : Fin 2) S.M ≅ L) (v₁ : pull B (1 : Fin 2) S.M ≅ L)
    (h : EdgePair S.σ.ε (RingHom.id (B.obj ⦋1⦌))
      (fun x => v₀.hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom x))
      (fun x => v₁.hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom x))) :
    S.σ.ε.hom ≫ v₀.hom = v₁.hom := by
  obtain ⟨d, hd, h₀, h₁⟩ := h
  obtain ⟨e, he⟩ := hd.iso rfl
  have h : e.hom = v₀.hom := gen_ext _ fun x => (he _).trans (h₀ x)
  rw [← h]
  exact gen_ext _ fun x => (he _).trans (h₁ x)

private theorem Positions.realizes (P : Positions S) : Nonempty (S ≅ (short B).obj P.cart) := by
  have w : (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom = RingHom.id _ := by
    rw [SimplexCategory.const_eq_id, scalar_id]
  obtain ⟨a, ha⟩ := (P.base ⦋0⦌ 0).iso w
  refine ⟨presentation P.cart a (edge_of_pair _ _ ?_)⟩
  have h (i : Fin 2) (x : S.M) : P.v ⦋1⦌ i x =
      (vertex P.cart a i).hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x) := by
    let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    exact (P.map_v f 0 x).symm.trans ((congrArg (P.map f) (ha x).symm).trans
      (vertex_gen P.cart a i x).symm)
  have r : SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  exact (P.pair ⦋1⦌ 0 1 (Fin.zero_le _)).congr
    ((congrArg (fun f => (B.map f).hom) r).trans (scalar_id B _)) (h 0) (h 1)

private theorem short_equivalence (B : Δ ⥤ CommRingCat.{0}) : (short B).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => (short_lift _).unique h rfl⟩
  full := ⟨fun {_ _} φ => (short_lift φ).exists⟩
  essSurj := ⟨fun S => ⟨(positions S).cart, (positions S).realizes.map Iso.symm⟩⟩

end Presentation

/-- Paper: Complete Lemma I.3.4.2.5, pp. 95–96. Normalized descent data with
their intertwiners are equivalent to finite projective cartesian modules on the
whole nerve. The inverse compares the two cartesian maps from degree zero. -/
def nerveEquiv (B : Δ ⥤ CommRingCat.{0}) : Strat B ≌ Cart B :=
  letI := short_equivalence B
  (short B).asEquivalence.symm

section Nerve
variable (S : Strat B)

/-- The vertex identification for the chosen inverse of restriction. -/
def nerveVertex : S.M ≅ fiber B ((nerveEquiv B).functor.obj S) ⦋0⦌ :=
  (Strat.forget B).mapIso ((nerveEquiv B).unitIso.app S)

/-- Identification of each simplex module by a specified position. -/
def nerveAt {n : ℕ} (i : Fin (n+1)) :
    pull B i S.M ≅ fiber B ((nerveEquiv B).functor.obj S) ⦋n⦌ :=
  vertex _ (nerveVertex S) i

theorem nerveAt_gen {n : ℕ} (i : Fin (n+1)) (x : S.M) :
    (nerveAt S i).hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x) =
      ((nerveEquiv B).functor.obj S).obj.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op.op
        ((nerveVertex S).hom x) :=
  vertex_gen _ (nerveVertex S) i x

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The two endpoint identifications
recover precisely the given edge isomorphism. -/
theorem nerveAt_edge :
    S.σ.ε.hom ≫ (nerveAt S (0 : Fin 2)).hom = (nerveAt S 1).hom :=
  (presents_iff _ (nerveVertex S)).mp (((nerveEquiv B).unitIso.hom.app S).comm)

theorem nerveVertex_natural {S T : Strat B} (f : S ⟶ T) :
    f.hom ≫ (nerveVertex T).hom = (nerveVertex S).hom ≫
      ((nerveEquiv B).functor.map f).hom.app (atΔ ⦋0⦌) :=
  congrArg Strat.Hom.hom ((nerveEquiv B).unitIso.hom.naturality f)

end Nerve

section Change
variable (u : B ⟶ B')
variable (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u))

/-- The base change isomorphism supplied by the adjoint of an extension's unit. -/
def extensionIso (X : Cart B) (t : Δ) :
    (extendScalars (u.app t).hom).obj (fiber B X t) ≅ fiber B' (P.push.obj X) t :=
  @asIso _ _ _ _ _ (P.baseChange X (atΔ t))

theorem extensionIso_gen (X : Cart B) (t : Δ) (x : fiber B X t) :
    (extensionIso u P X t).hom (gen (u.app t).hom x) = P.unit X (atΔ t) x :=
  adj_gen (u.app t).hom (P.unit X (atΔ t)) x

variable (S : Strat B)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Extend the edge and commute scalar
extension past each of the two pullbacks. -/
@[expose] def bcEdge :
    pull B' (1 : Fin 2) ((extendScalars (u.app ⦋0⦌).hom).obj S.M) ≅
    pull B' (0 : Fin 2) ((extendScalars (u.app ⦋0⦌).hom).obj S.M) :=
  (pullSwap u (M' := S.M) 1).symm ≪≫
    (extendScalars (u.app ⦋1⦌).hom).mapIso S.σ.ε ≪≫ pullSwap u (M' := S.M) 0

private def bcVertex :
    (extendScalars (u.app ⦋0⦌).hom).obj S.M ≅ fiber B' (P.push.obj ((nerveEquiv B).functor.obj S)) ⦋0⦌ :=
  (extendScalars (u.app ⦋0⦌).hom).mapIso (nerveVertex S) ≪≫
    extensionIso u P ((nerveEquiv B).functor.obj S) ⦋0⦌

private theorem bcVertex_gen (x : S.M) :
    (bcVertex u P S).hom (gen (u.app ⦋0⦌).hom x) =
      P.unit ((nerveEquiv B).functor.obj S) (atΔ ⦋0⦌) ((nerveVertex S).hom x) :=
  (congrArg (extensionIso u P ((nerveEquiv B).functor.obj S) ⦋0⦌).hom
    (map_gen (u.app ⦋0⦌).hom (nerveVertex S).hom x)).trans (extensionIso_gen u P _ _ _)

private theorem swap_vertex (i : Fin 2) :
    (pullSwap u (M' := S.M) i).hom ≫ (vertex _ (bcVertex u P S) i).hom =
      (extendScalars (u.app ⦋1⦌).hom).map (nerveAt S i).hom ≫
        (extensionIso u P ((nerveEquiv B).functor.obj S) ⦋1⦌).hom := by
  let X := (nerveEquiv B).functor.obj S
  let f := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  apply gen_ext₂ (B.map f).hom (u.app ⦋1⦌).hom
  intro x
  have left := (congrArg (vertex _ (bcVertex u P S) i).hom (swap_gen u i x)).trans
    ((vertex_gen _ (bcVertex u P S) i (gen (u.app ⦋0⦌).hom x)).trans
      (congrArg ((P.push.obj X).obj.map f.op.op) (bcVertex_gen u P S x)))
  have right := (congrArg (extensionIso u P X ⦋1⦌).hom
    (map_gen (u.app ⦋1⦌).hom (nerveAt S i).hom (gen (B.map f).hom x))).trans
    ((extensionIso_gen u P X ⦋1⦌ _).trans (congrArg (P.unit X (atΔ ⦋1⦌)) (nerveAt_gen S i x)))
  exact left.trans ((P.natural X f.op.op ((nerveVertex S).hom x)).trans right.symm)

private theorem bcEdge_vertex :
    (bcEdge u S).hom ≫ (vertex _ (bcVertex u P S) (0 : Fin 2)).hom =
      (vertex _ (bcVertex u P S) 1).hom := by
  let G := extendScalars (u.app ⦋1⦌).hom
  let X := (nerveEquiv B).functor.obj S
  let a := pullSwap u (M' := S.M) (1 : Fin 2)
  let b := pullSwap u (M' := S.M) (0 : Fin 2)
  let v := vertex (P.push.obj X) (bcVertex u P S) (0 : Fin 2)
  have h : a.inv ≫ G.map S.σ.ε.hom ≫ b.hom ≫ v.hom = (vertex _ (bcVertex u P S) 1).hom :=
    eps_pull G (nerveAt S 1) (nerveAt S 0) a b (vertex _ (bcVertex u P S) 1) v
      (extensionIso u P X ⦋1⦌).hom S.σ.ε (nerveAt_edge S) (swap_vertex u P S 1) (swap_vertex u P S 0)
  exact (Category.assoc _ _ _).trans ((congrArg (a.inv ≫ ·)
    (Category.assoc (G.map S.σ.ε.hom) b.hom v.hom)).trans h)

/-- Base change preserves both the diagonal normalization and the triangle. -/
theorem bcEdge_laws : StratNormalized B' (bcEdge u S) ∧ StratCocycle B' (bcEdge u S) := by
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)
  exact ⟨vertex_normal _ (bcVertex u P S) (bcEdge_vertex u P S),
    vertex_cocycle _ (bcVertex u P S) (bcEdge_vertex u P S)⟩

/-- The scalar extension at the vertex, equipped with the extended edge. -/
@[expose] def bcObj : Strat B' where
  M := (extendScalars (u.app ⦋0⦌).hom).obj S.M
  fin := by
    exact (finiteProjective_extension (u.app ⦋0⦌).hom S.M ⟨S.fin, S.proj⟩).1
  proj := by
    exact (finiteProjective_extension (u.app ⦋0⦌).hom S.M ⟨S.fin, S.proj⟩).2
  σ := ⟨bcEdge u S, (bcEdge_laws u S).1, (bcEdge_laws u S).2⟩

private def bcShort : bcObj u S ≅ (short B').obj (P.push.obj ((nerveEquiv B).functor.obj S)) :=
  presentation (S := bcObj u S) _ (bcVertex u P S) (bcEdge_vertex u P S)

private theorem bcVertex_natural {S T : Strat B} (f : S ⟶ T) :
    (extendScalars (u.app ⦋0⦌).hom).map f.hom ≫ (bcVertex u P T).hom =
      (bcVertex u P S).hom ≫ (P.push.map ((nerveEquiv B).functor.map f)).hom.app (atΔ ⦋0⦌) := by
  let g := (nerveEquiv B).functor.map f
  apply gen_ext (u.app ⦋0⦌).hom
  intro x
  have left := (congrArg (bcVertex u P T).hom (map_gen (u.app ⦋0⦌).hom f.hom x)).trans
    (bcVertex_gen u P T (f.hom x))
  have right := (congrArg ((P.push.map g).hom.app (atΔ ⦋0⦌)) (bcVertex_gen u P S x)).trans
    (P.on_maps g (atΔ ⦋0⦌) ((nerveVertex S).hom x))
  have w : (nerveVertex T).hom (f.hom x) = g.hom.app (atΔ ⦋0⦌) ((nerveVertex S).hom x) :=
    congrArg (fun k => k x) (nerveVertex_natural f)
  exact left.trans ((congrArg (P.unit _ (atΔ ⦋0⦌)) w).trans right.symm)

private theorem resolve_square {C : Type*} [Category* C] {A B D E : C}
    (a : A ≅ D) (b : B ≅ E) (f : A ⟶ B) (g : D ⟶ E) (h : f ≫ b.hom = a.hom ≫ g) :
    f = a.hom ≫ g ≫ b.inv := by
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Extended intertwiners respect the extended edge. -/
theorem bc_comm {S T : Strat B} (f : S ⟶ T) :
    pullMap (B := B') 1 ((extendScalars (u.app ⦋0⦌).hom).map f.hom) ≫ (bcEdge u T).hom =
      (bcEdge u S).hom ≫ pullMap (B := B') 0 ((extendScalars (u.app ⦋0⦌).hom).map f.hom) := by
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)
  let g := P.push.map ((nerveEquiv B).functor.map f)
  let k := (bcShort u P S).hom ≫ (short B').map g ≫ (bcShort u P T).inv
  have w : (extendScalars (u.app ⦋0⦌).hom).map f.hom =
      (bcVertex u P S).hom ≫ g.hom.app (atΔ ⦋0⦌) ≫ (bcVertex u P T).inv :=
    resolve_square (bcVertex u P S) (bcVertex u P T) _ _ (bcVertex_natural u P f)
  rw [w]
  exact k.comm

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Scalar extension of descent data
and intertwiners, with the edge given by `bcEdge`. -/
@[expose] def bc : Strat B ⥤ Strat B' where
  obj := bcObj u
  map f := ⟨(extendScalars (u.app ⦋0⦌).hom).map f.hom, bc_comm u f⟩
  map_id _ := Strat.Hom.ext ((extendScalars (u.app ⦋0⦌).hom).map_id _)
  map_comp f g := Strat.Hom.ext ((extendScalars (u.app ⦋0⦌).hom).map_comp f.hom g.hom)

variable {u} in
/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Extending short descent data and
then passing to the whole nerve agrees with any degreewise scalar extension. -/
def nerve_bc :
    bc u ⋙ (nerveEquiv B').functor ≅ (nerveEquiv B).functor ⋙ P.push :=
  Iso.compInverseIso (H := (nerveEquiv B').symm)
    (NatIso.ofComponents (fun S => bcShort u P S) (fun f => Strat.Hom.ext (bcVertex_natural u P f)))

private theorem unit_transpose {C D : Type*} [Category* C] [Category* D] (e : C ≌ D)
    {A : C} {X : D} (g : A ⟶ e.inverse.obj X) :
    e.unit.app A ≫ e.inverse.map (e.functor.map g ≫ 𝟙 _ ≫ e.counit.app X ≫ 𝟙 _) = g := by
  rw [Category.comp_id, Category.id_comp, Functor.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ e.inverse.map (e.counit.app X)) (e.unit_naturality g)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (e.unit_inverse_comp X)).trans (Category.comp_id g)))

private theorem nerve_bc_vertex (x : S.M) :
    ((nerve_bc P).hom.app S).hom.app (atΔ ⦋0⦌)
        ((nerveVertex ((bc u).obj S)).hom (gen (u.app ⦋0⦌).hom x)) =
      P.unit ((nerveEquiv B).functor.obj S) (atΔ ⦋0⦌) ((nerveVertex S).hom x) := by
  have w : (nerveEquiv B').unit.app ((bc u).obj S) ≫
      (nerveEquiv B').inverse.map ((nerve_bc P).hom.app S) = (bcShort u P S).hom :=
    unit_transpose (nerveEquiv B') (A := (bc u).obj S)
      (X := P.push.obj ((nerveEquiv B).functor.obj S)) (bcShort u P S).hom
  exact (congrArg (fun f => f.hom (gen (u.app ⦋0⦌).hom x)) w).trans (bcVertex_gen u P S x)

/-- The degreewise scalar extension of the nerve, computed using position zero.
This identification involves just the vertex pullbacks and the base change square. -/
@[expose] def nerveChange (t : Δ) :
    (extendScalars (u.app t).hom).obj (fiber B ((nerveEquiv B).functor.obj S) t) ≅
      fiber B' ((nerveEquiv B').functor.obj ((bc u).obj S)) t :=
  ((extendScalars (u.app t).hom).mapIso (nerveAt S (0 : Fin (t.len+1)))).symm ≪≫
    pullSwap u (M' := S.M) (0 : Fin (t.len+1)) ≪≫ nerveAt ((bc u).obj S) (0 : Fin (t.len+1))

private theorem nerve_bc_square (t : Δ) :
    (nerveChange u S t).hom ≫ ((nerve_bc P).hom.app S).hom.app (atΔ t) =
      (extensionIso u P ((nerveEquiv B).functor.obj S) t).hom := by
  let X := (nerveEquiv B).functor.obj S
  let i : Fin (t.len+1) := 0
  let f := SimplexCategory.const ⦋0⦌ t i
  let A := (extendScalars (u.app t).hom).mapIso (nerveAt S i)
  let D := pullSwap u (M' := S.M) i
  let E := nerveAt ((bc u).obj S) i
  let k := ((nerve_bc P).hom.app S).hom
  have h : D.hom ≫ E.hom ≫ k.app (atΔ t) = A.hom ≫ (extensionIso u P X t).hom := by
    apply gen_ext₂ (B.map f).hom (u.app t).hom
    intro x
    have w := (congrArg E.hom (swap_gen u i x)).trans
      (nerveAt_gen ((bc u).obj S) i (gen (u.app ⦋0⦌).hom x))
    have left := (congrArg (k.app (atΔ t)) w).trans
      ((PresheafOfModules.naturality_apply k f.op.op _).trans
        (congrArg ((P.push.obj X).obj.map f.op.op) (nerve_bc_vertex u P S x)))
    have right := (congrArg (extensionIso u P X t).hom
      (map_gen (u.app t).hom (nerveAt S i).hom (gen (B.map f).hom x))).trans
      ((extensionIso_gen u P X t _).trans (congrArg (P.unit X (atΔ t)) (nerveAt_gen S i x)))
    exact left.trans ((P.natural X f.op.op ((nerveVertex S).hom x)).trans right.symm)
  exact (Category.assoc A.inv (D.hom ≫ E.hom) (k.app (atΔ t))).trans
    ((congrArg (A.inv ≫ ·) ((Category.assoc D.hom E.hom (k.app (atΔ t))).trans h)).trans
      (A.inv_hom_id_assoc _))

/-- On each generator the comparison to an arbitrary extension gives its prescribed unit. -/
theorem nerve_bc_gen (t : Δ) (x : fiber B ((nerveEquiv B).functor.obj S) t) :
    ((nerve_bc P).hom.app S).hom.app (atΔ t) ((nerveChange u S t).hom (gen (u.app t).hom x)) =
      P.unit ((nerveEquiv B).functor.obj S) (atΔ t) x := by
  let X := (nerveEquiv B).functor.obj S
  exact (congrArg (fun k : (extendScalars (u.app t).hom).obj (fiber B X t) ⟶
    fiber B' (P.push.obj X) t => k (gen (u.app t).hom x)) (nerve_bc_square u P S t)).trans
      (extensionIso_gen u P X t x)

private theorem equivalence_square {C D C' D' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D']
    (e : C ≌ D) (e' : C' ≌ D') (f : C ⥤ C') (g : D ⥤ D')
    (i : f ⋙ e'.functor ≅ e.functor ⋙ g) : f.IsEquivalence ↔ g.IsEquivalence := by
  constructor
  · intro h
    have := Functor.isEquivalence_of_iso i
    exact Functor.isEquivalence_of_comp_left e.functor g
  · intro h
    have := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_right f e'.functor

/-- The equivalence hypothesis in the lifting lemma can be checked in either description. -/
theorem bc_isEquivalence_iff : (bc u).IsEquivalence ↔ P.push.IsEquivalence :=
  equivalence_square (nerveEquiv B) (nerveEquiv B') (bc u) P.push (nerve_bc P)

end Change

section Cech

/-- The cosimplicial module maps between cartesian systems, transported by
conjugating the extension of a map by the two cartesian isomorphisms. -/
def cartHom (X Y : Cart B) : HomDiagram X Y where
  groups := {
    obj t := AddCommGrpCat.of (fiber B X t ⟶ fiber B Y t)
    map f := AddCommGrpCat.ofHom (move X Y f)
    map_id t := by
      ext1
      exact AddMonoidHom.ext fun l => (move_along X Y (𝟙 t) l).unique (along_id l)
    map_comp f g := by
      ext1
      exact AddMonoidHom.ext fun l => (move_along X Y (f ≫ g) l).unique
        ((move_along X Y f l).trans (move_along X Y g _)) }
  value _ := AddEquiv.refl _
  transport f l x := move_along X Y f l x

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The cosimplicial abelian group
underlying the Čech complex with internal Hom coefficients. -/
@[expose] def homCech (M N : Strat B) : Δ ⥤ AddCommGrpCat.{0} :=
  (cartHom ((nerveEquiv B).functor.obj M) ((nerveEquiv B).functor.obj N)).groups

variable {X Y X' Y' : Cart B}

private def fiberIso (e : X ≅ X') (t : Δ) : fiber B X t ≅ fiber B X' t :=
  (PresheafOfModules.evaluation (onNerve B ⋙ forget₂ _ _) (atΔ t)).mapIso
    ((finiteCartesian (onNerve B)).ι.mapIso e)

private def conjugate {C : Type*} [Category* C] [Preadditive C] {A B D E : C}
    (a : A ≅ D) (b : B ≅ E) : (A ⟶ B) ≃+ (D ⟶ E) where
  toEquiv := a.homCongr b
  map_add' f g := by
    change a.inv ≫ (f+g) ≫ b.hom = (a.inv ≫ f ≫ b.hom) + (a.inv ≫ g ≫ b.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]

variable (U : HomDiagram X Y) (U' : HomDiagram X' Y') (a : X ≅ X') (b : Y ≅ Y')

private def conjugateAt (t : Δ) : U.groups.obj t ≃+ U'.groups.obj t :=
  (U.value t).trans ((conjugate (fiberIso a t) (fiberIso b t)).trans (U'.value t).symm)

private theorem conjugateAt_apply (t : Δ) (l : U.groups.obj t) (x : fiber B X' t) :
    U'.value t (conjugateAt U U' a b t l) x =
      b.hom.hom.app (atΔ t) (U.value t l (a.inv.hom.app (atΔ t) x)) :=
  congrArg (fun k => k x) ((U'.value t).apply_symm_apply
    (conjugate (fiberIso a t) (fiberIso b t) (U.value t l)))

private theorem conjugateAt_natural {t s : Δ} (f : t ⟶ s) (l : U.groups.obj t) :
    conjugateAt U U' a b s (U.groups.map f l) = U'.groups.map f (conjugateAt U U' a b t l) := by
  apply (U'.value s).injective
  refine abs_hom_ext (B.map f).hom (X'.obj.map f.op.op) (X'.property.1 f.op.op) fun x => ?_
  have w := (congrArg (U.value s (U.groups.map f l))
    (PresheafOfModules.naturality_apply a.inv.hom f.op.op x)).trans
      (U.transport f l (a.inv.hom.app (atΔ t) x))
  have left := (conjugateAt_apply U U' a b s (U.groups.map f l) (X'.obj.map f.op.op x)).trans
    ((congrArg (b.hom.hom.app (atΔ s)) w).trans
      (PresheafOfModules.naturality_apply b.hom.hom f.op.op _))
  exact left.trans ((U'.transport f (conjugateAt U U' a b t l) x).trans
    (congrArg (Y'.obj.map f.op.op) (conjugateAt_apply U U' a b t l x))).symm

/-- The generator formula determines a Hom diagram up to canonical isomorphism,
also when the two cartesian modules have been replaced by isomorphic ones. -/
def HomDiagram.congr : U.groups ≅ U'.groups :=
  NatIso.ofComponents (fun t => (conjugateAt U U' a b t).toAddCommGrpIso)
    (fun f => by
      ext1
      exact AddMonoidHom.ext (conjugateAt_natural U U' a b f))

theorem HomDiagram.congr_apply (t : Δ) (l : U.groups.obj t) (x : fiber B X t) :
    U'.value t ((U.congr U' a b).hom.app t l) (a.hom.hom.app (atΔ t) x) =
      b.hom.hom.app (atΔ t) (U.value t l x) := by
  have w : a.inv.hom.app (atΔ t) (a.hom.hom.app (atΔ t) x) = x :=
    congrArg (fun k => k x) (fiberIso a t).hom_inv_id
  exact (conjugateAt_apply U U' a b t l _).trans
    (congrArg (b.hom.hom.app (atΔ t)) (congrArg (U.value t l) w))

end Cech

section CechMap

variable (u : B ⟶ B') (P Q : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u))
    {X Y X' Y' : Cart B}

private def over (a : X ≅ X') (t : Δ) :
    fiber B' (P.push.obj X) t ≅ fiber B' (Q.push.obj X') t :=
  (extensionIso u P X t).symm ≪≫ (extendScalars (u.app t).hom).mapIso (fiberIso a t) ≪≫
    extensionIso u Q X' t

private theorem over_unit (a : X ≅ X') (t : Δ) (x : fiber B X t) :
    (over u P Q a t).hom (P.unit X (atΔ t) x) = Q.unit X' (atΔ t) (a.hom.hom.app (atΔ t) x) := by
  have h : (extensionIso u P X t).inv (P.unit X (atΔ t) x) = gen (u.app t).hom x := by
    rw [← extensionIso_gen u P X t x]
    exact congrArg (fun k => k (gen (u.app t).hom x)) (extensionIso u P X t).hom_inv_id
  exact (congrArg (fun y => (extensionIso u Q X' t).hom
    ((extendScalars (u.app t).hom).map (fiberIso a t).hom y)) h).trans
    ((congrArg (extensionIso u Q X' t).hom (map_gen _ (fiberIso a t).hom x)).trans
      (extensionIso_gen u Q X' t _))

private theorem over_natural (a : X ≅ X') {t s : Δ} (f : t ⟶ s) :
    (P.push.obj X).obj.map f.op.op ≫ (restrictScalars (B'.map f).hom).map (over u P Q a s).hom =
      (over u P Q a t).hom ≫ (Q.push.obj X').obj.map f.op.op := by
  refine abs_hom_ext (u.app t).hom (P.unit X (atΔ t)) (P.baseChange X (atΔ t)) fun x => ?_
  exact (congrArg (over u P Q a s).hom (P.natural X f.op.op x)).trans
    ((over_unit u P Q a s _).trans
      ((congrArg (Q.unit X' (atΔ s)) (PresheafOfModules.naturality_apply a.hom.hom f.op.op x)).trans
        ((Q.natural X' f.op.op _).symm.trans
          (congrArg ((Q.push.obj X').obj.map f.op.op) (over_unit u P Q a t x)).symm)))

/-- Two degreewise extensions over the same ring map agree on isomorphic inputs. -/
def extensionCongr (a : X ≅ X') : P.push.obj X ≅ Q.push.obj X' :=
  ObjectProperty.isoMk _ (PresheafOfModulesOfCommRing.isoMk
    (fun t => over u P Q a t.unop.unop) (fun _ _ f => over_natural u P Q a f.unop.unop))

variable (U : HomDiagram X Y) (V : HomDiagram (P.push.obj X) (P.push.obj Y))

/-- The defining generator equation for the map of Hom diagrams in `LowDegrees`. -/
@[expose] def OnGenerators (φ : U.groups ⟶ V.groups) : Prop :=
  ∀ (t : Δ) (l : U.groups.obj t) (x : X.obj.obj (atΔ t)),
    V.value t (φ.app t l) (P.unit X (atΔ t) x) = P.unit Y (atΔ t) (U.value t l x)

private def extendAt (t : Δ) : U.groups.obj t →+ V.groups.obj t :=
  (V.value t).symm.toAddMonoidHom.comp
    ((transport (u.app t).hom (P.unit X (atΔ t)) (P.unit Y (atΔ t))
      (P.baseChange X (atΔ t))).comp (U.value t).toAddMonoidHom)

private theorem extendAt_apply (t : Δ) (l : U.groups.obj t) (x : fiber B X t) :
    V.value t (extendAt u P U V t l) (P.unit X (atΔ t) x) = P.unit Y (atΔ t) (U.value t l x) := by
  let k := absTransport (u.app t).hom (P.unit X (atΔ t)) (P.unit Y (atΔ t))
    (P.baseChange X (atΔ t)) (U.value t l)
  exact (congrArg (fun m => m (P.unit X (atΔ t) x)) ((V.value t).apply_symm_apply k)).trans
    (absTransport_apply (u.app t).hom _ _ (P.baseChange X (atΔ t)) (U.value t l) x)

private theorem twice_ext {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
    {L : ModuleCat.{0} A} {M : ModuleCat.{0} D} {N R : ModuleCat.{0} E}
    (p : A →+* D) (q : D →+* E) (m : L ⟶ (restrictScalars p).obj M)
    (n : M ⟶ (restrictScalars q).obj N)
    (hm : IsIso (((extendRestrictScalarsAdj p).homEquiv _ _).symm m))
    (hn : IsIso (((extendRestrictScalarsAdj q).homEquiv _ _).symm n)) {f g : N ⟶ R}
    (h : ∀ x, f (n (m x)) = g (n (m x))) : f = g := by
  have w : n ≫ (restrictScalars q).map f = n ≫ (restrictScalars q).map g :=
    abs_hom_ext p m hm h
  exact abs_hom_ext q n hn fun x => congrArg (fun k => k x) w

private theorem extendAt_natural {t s : Δ} (f : t ⟶ s) (l : U.groups.obj t) :
    extendAt u P U V s (U.groups.map f l) = V.groups.map f (extendAt u P U V t l) := by
  apply (V.value s).injective
  refine twice_ext (u.app t).hom (B'.map f).hom (P.unit X (atΔ t))
    ((P.push.obj X).obj.map f.op.op) (P.baseChange X (atΔ t)) ((P.push.obj X).property.1 f.op.op)
    fun x => ?_
  have left := (congrArg (V.value s (extendAt u P U V s (U.groups.map f l)))
    (P.natural X f.op.op x)).trans ((extendAt_apply u P U V s _ _).trans
      (congrArg (P.unit Y (atΔ s)) (U.transport f l x)))
  have right := (V.transport f (extendAt u P U V t l) (P.unit X (atΔ t) x)).trans
    ((congrArg ((P.push.obj Y).obj.map f.op.op) (extendAt_apply u P U V t l x)).trans
      (P.natural Y f.op.op (U.value t l x)))
  exact left.trans right.symm

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The map on internal Hom extends
linear maps by scalars, using the specified extension units on both modules. -/
def homDiagramMap : U.groups ⟶ V.groups where
  app t := AddCommGrpCat.ofHom (extendAt u P U V t)
  naturality _ _ f := by
    ext1
    exact AddMonoidHom.ext (extendAt_natural u P U V f)

theorem homDiagramMap_spec : OnGenerators u P U V (homDiagramMap u P U V) :=
  extendAt_apply u P U V

/-- The generator condition characterizes the scalar extension of Hom diagrams. -/
theorem homDiagramMap_unique (φ : U.groups ⟶ V.groups) (h : OnGenerators u P U V φ) :
    φ = homDiagramMap u P U V := by
  apply NatTrans.ext
  funext t
  ext1
  refine AddMonoidHom.ext fun l => (V.value t).injective ?_
  exact abs_hom_ext (u.app t).hom (P.unit X (atΔ t)) (P.baseChange X (atΔ t))
    fun x => (h t l x).trans (extendAt_apply u P U V t l x).symm

variable (U' : HomDiagram X' Y') (V' : HomDiagram (Q.push.obj X') (Q.push.obj Y'))
    (a : X ≅ X') (b : Y ≅ Y')

private theorem change_generators (φ : U.groups ⟶ V.groups) (ψ : U'.groups ⟶ V'.groups)
    (h : OnGenerators u P U V φ) (h' : OnGenerators u Q U' V' ψ) (t : Δ)
    (l : U.groups.obj t) (x : fiber B X t) :
    V'.value t ((V.congr V' (extensionCongr u P Q a) (extensionCongr u P Q b)).hom.app t
        (φ.app t l)) ((over u P Q a t).hom (P.unit X (atΔ t) x)) =
      V'.value t (ψ.app t ((U.congr U' a b).hom.app t l))
        ((over u P Q a t).hom (P.unit X (atΔ t) x)) := by
  have left := (V.congr_apply V' (extensionCongr u P Q a) (extensionCongr u P Q b) t
    (φ.app t l) (P.unit X (atΔ t) x)).trans
    ((congrArg (over u P Q b t).hom (h t l x)).trans (over_unit u P Q b t _))
  have right := (congrArg (V'.value t (ψ.app t ((U.congr U' a b).hom.app t l)))
    (over_unit u P Q a t x)).trans ((h' t _ _).trans
      (congrArg (Q.unit Y' (atΔ t)) (U.congr_apply U' a b t l x)))
  exact left.trans right.symm

/-- The maps specified by their generator equations agree under the canonical
comparisons of diagrams, even for two different realizations of scalar extension. -/
theorem homDiagramMap_square (φ : U.groups ⟶ V.groups) (ψ : U'.groups ⟶ V'.groups)
    (h : OnGenerators u P U V φ) (h' : OnGenerators u Q U' V' ψ) :
    φ ≫ (V.congr V' (extensionCongr u P Q a) (extensionCongr u P Q b)).hom =
      (U.congr U' a b).hom ≫ ψ := by
  apply NatTrans.ext
  funext t
  ext1
  refine AddMonoidHom.ext fun l => (V'.value t).injective ?_
  apply (cancel_epi (over u P Q a t).hom).mp
  exact abs_hom_ext (u.app t).hom (P.unit X (atΔ t)) (P.baseChange X (atΔ t))
    (change_generators u P Q U V U' V' a b φ ψ h h' t l)

end CechMap

section Low
open AlgebraicTopology

variable (u : B ⟶ B') (M N : Strat B)

private def chosenExtension : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u) :=
  (exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)).some

local notation "nerve" R:arg Z:arg =>
  Functor.obj (Equivalence.functor (nerveEquiv R)) Z

private def cechTarget (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)) :
    homCech ((bc u).obj M) ((bc u).obj N) ≅
      (cartHom (P.push.obj (nerve B M)) (P.push.obj (nerve B N))).groups :=
  HomDiagram.congr
    (cartHom (nerve B' ((bc u).obj M)) (nerve B' ((bc u).obj N)))
    (cartHom (P.push.obj (nerve B M)) (P.push.obj (nerve B N)))
    ((nerve_bc P).app M) ((nerve_bc P).app N)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Scalar extension on the Čech Hom
groups, transported to the nerves of the two extended descent data. The
comparison below works for any realization of degreewise scalar extension. -/
def homCechMap : homCech M N ⟶ homCech ((bc u).obj M) ((bc u).obj N) :=
  let P := chosenExtension u
  homDiagramMap u P (cartHom (nerve B M) (nerve B N))
    (cartHom (P.push.obj (nerve B M)) (P.push.obj (nerve B N))) ≫ (cechTarget u M N P).inv

variable (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)) {X Y : Cart B}

/-- Evaluate a Čech cochain as a linear map on the simplex module. -/
def homCechValue (t : Δ) : (homCech M N).obj t ≃+
    (fiber B (nerve B M) t ⟶ fiber B (nerve B N) t) :=
  (cartHom (nerve B M) (nerve B N)).value t

/-- Cofaces and codegeneracies carry the value on a generator to its restriction. -/
theorem homCech_transport {t s : Δ} (f : t ⟶ s) (l : (homCech M N).obj t)
    (x : fiber B (nerve B M) t) :
    homCechValue M N s ((homCech M N).map f l) ((nerve B M).obj.map f.op.op x) =
      (nerve B N).obj.map f.op.op (homCechValue M N t l x) :=
  (cartHom (nerve B M) (nerve B N)).transport f l x

/-- The Čech comparison on generators, independent of any auxiliary extension. -/
theorem homCechMap_gen (t : Δ) (l : (homCech M N).obj t) (x : fiber B (nerve B M) t) :
    homCechValue ((bc u).obj M) ((bc u).obj N) t ((homCechMap u M N).app t l)
        ((nerveChange u M t).hom (gen (u.app t).hom x)) =
      (nerveChange u N t).hom (gen (u.app t).hom (homCechValue M N t l x)) := by
  let Q := chosenExtension u
  let U := cartHom (nerve B M) (nerve B N)
  let V := cartHom (Q.push.obj (nerve B M)) (Q.push.obj (nerve B N))
  let W := cartHom (nerve B' ((bc u).obj M)) (nerve B' ((bc u).obj N))
  let a := (nerve_bc Q).app M
  let b := (nerve_bc Q).app N
  let z := (nerveChange u M t).hom (gen (u.app t).hom x)
  let k := (homCechMap u M N).app t l
  have e : (W.congr V a b).hom.app t k = (homDiagramMap u Q U V).app t l :=
    congrArg (fun f => f ((homDiagramMap u Q U V).app t l)) ((cechTarget u M N Q).app t).inv_hom_id
  have w := (W.congr_apply V a b t k z).symm.trans
    ((congrArg (fun d => V.value t d (a.hom.hom.app (atΔ t) z)) e).trans
      ((congrArg (V.value t ((homDiagramMap u Q U V).app t l)) (nerve_bc_gen u Q M t x)).trans
        (homDiagramMap_spec u Q U V t l x)))
  exact (fiberIso b t).toLinearEquiv.injective
    (w.trans (nerve_bc_gen u Q N t (homCechValue M N t l x)).symm)

/-- Every map in the generator formulation of the lifting hypothesis is
isomorphic to the Čech map on short data presenting the two input modules. -/
theorem homCechMap_compare (a : nerve B M ≅ X) (b : nerve B N ≅ Y)
    (U : HomDiagram X Y) (V : HomDiagram (P.push.obj X) (P.push.obj Y))
    (φ : U.groups ⟶ V.groups) (h : OnGenerators u P U V φ) :
    ∃ (i : homCech M N ≅ U.groups)
      (j : homCech ((bc u).obj M) ((bc u).obj N) ≅ V.groups),
      homCechMap u M N ≫ j.hom = i.hom ≫ φ := by
  let Q := chosenExtension u
  let U₀ := cartHom (nerve B M) (nerve B N)
  let V₀ := cartHom (Q.push.obj (nerve B M)) (Q.push.obj (nerve B N))
  let e := V₀.congr V (extensionCongr u Q P a) (extensionCongr u Q P b)
  let d := cechTarget u M N Q
  refine ⟨U₀.congr U a b, d ≪≫ e, ?_⟩
  have w := homDiagramMap_square u Q P U₀ V₀ U V a b (homDiagramMap u Q U₀ V₀) φ
    (homDiagramMap_spec u Q U₀ V₀) h
  exact (Category.assoc (homDiagramMap u Q U₀ V₀) d.inv (d.hom ≫ e.hom)).trans
    ((congrArg (homDiagramMap u Q U₀ V₀ ≫ ·) (d.inv_hom_id_assoc e.hom)).trans w)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The three cohomology tests on the
alternating coface complex of the cosimplicial Hom groups. -/
@[expose] def H012 : Prop :=
  ∀ (M N : Strat B) (j : Fin 3), IsIso ((HomologicalComplex.homologyFunctor _ (.up ℕ) j.val).map
    ((alternatingCofaceMapComplex AddCommGrpCat).map (homCechMap u M N)))

private theorem iso_test {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A A' L L' : C}
    (f : A ⟶ L) (g : A' ⟶ L') (i : A ≅ A') (j : L ≅ L') (h : f ≫ j.hom = i.hom ≫ g) :
    IsIso (F.map f) ↔ IsIso (F.map g) := by
  have w := congrArg F.map h
  rw [F.map_comp, F.map_comp] at w
  exact (isIso_comp_right_iff (F.map f) (F.map j.hom)).symm.trans
    ((iff_of_eq (congrArg IsIso w)).trans (isIso_comp_left_iff _ _))

private theorem compare_cohomology (a : nerve B M ≅ X) (b : nerve B N ≅ Y)
    (U : HomDiagram X Y) (V : HomDiagram (P.push.obj X) (P.push.obj Y))
    (φ : U.groups ⟶ V.groups) (h : OnGenerators u P U V φ) (j : Fin 3) :
    IsIso ((HomologicalComplex.homologyFunctor _ (.up ℕ) j.val).map
      ((alternatingCofaceMapComplex AddCommGrpCat).map (homCechMap u M N))) ↔
    IsIso ((HomologicalComplex.homologyFunctor _ (.up ℕ) j.val).map
      ((alternatingCofaceMapComplex AddCommGrpCat).map φ)) := by
  obtain ⟨i, k, w⟩ := homCechMap_compare u M N P a b U V φ h
  exact iso_test (alternatingCofaceMapComplex AddCommGrpCat ⋙
    HomologicalComplex.homologyFunctor _ (.up ℕ) j.val) _ _ i k w

/-- Paper: Complete Lemma I.3.4.2.5, pp. 95–96. The low-degree hypothesis
for all cartesian systems is equivalent to the three tests on the actual
base change map of Čech complexes of short data. -/
theorem lowDegrees_iff : LowDegrees P ↔ H012 u := by
  constructor
  · intro h M N j
    obtain ⟨U, V, φ, hφ, hj⟩ := h (nerve B M) (nerve B N)
    exact (compare_cohomology u M N P (Iso.refl _) (Iso.refl _) U V φ hφ j).mpr (hj j)
  · intro h X Y
    let E := nerveEquiv B
    let U := cartHom X Y
    let V := cartHom (P.push.obj X) (P.push.obj Y)
    refine ⟨U, V, homDiagramMap u P U V, homDiagramMap_spec u P U V, fun j => ?_⟩
    exact (compare_cohomology u (E.inverse.obj X) (E.inverse.obj Y) P
      (E.counitIso.app X) (E.counitIso.app Y) U V _ (homDiagramMap_spec u P U V) j).mp (h _ _ j)

end Low

end Masullo.ADII.Site.Lifting
