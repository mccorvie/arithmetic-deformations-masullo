module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.CobarHomotopyTotal

/-!
# Naturality of the Roos–cobar edge homotopy

For Complete II.3.8.2.1, pp. 208–209. The universal edges are
`limitEdge` and `augEdge`, with homotopy `homotopy`. For a functor `d : H ⥤ E`
we distinguish two operations.

* `restrictPrefix` changes only the ordinary Roos strings and keeps the
  ambient cobar resolution. This is the restriction needed on charts.
* `restrictBoth` also changes the cobar strings and the joining arrow,
  and allows a map of coefficient diagrams on `H`.
-/

public section
noncomputable section

namespace Masullo.Roos.CobarHomotopy

open CategoryTheory Limits Preadditive

universe u
variable {R E : Type u} [CommRing R] [Category.{u} E] (M : E ⥤ ModuleCat.{u} R)

local notation "Z" => complexFunctor.obj
local notation "C" => cbObj

open HomologicalComplex₂
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

variable {H J : Type u} [Category.{u} H] [Category.{u} J] (d : H ⥤ E)

section Rows

/-- Restriction of ordinary Roos cochains by precomposition. -/
def pull : Z M ⟶ Z (d ⋙ M) where
  f n := ModuleCat.ofHom (X := ModuleCat.of R (Cochains M n))
    (Y := ModuleCat.of R (Cochains (d ⋙ M) n))
    { toFun := fun z σ => z (σ ⋙ d)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' i j h := by
    obtain rfl : i+1 = j := h
    refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => ?_)
    exact (dₗ_apply (d ⋙ M) i (fun s => z (s ⋙ d)) σ).trans
      (dₗ_apply M i z (σ ⋙ d)).symm

theorem pull_apply (n : ℕ) (z : Cochains M n) (σ : Fin (n+1) ⥤ H) :
    ((pull M d).f n).hom z σ = z (σ ⋙ d) := by rfl

theorem pull_natural {N : E ⥤ ModuleCat.{u} R} (f : M ⟶ N) :
    complexFunctor.map f ≫ pull N d = pull M d ≫ complexFunctor.map (Functor.whiskerLeft d f) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

theorem pull_comp (v : J ⥤ H) :
    pull M d ≫ pull (d ⋙ M) v = pull M (v ⋙ d) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- Restrict a coefficient complex before taking ordinary Roos cochains. -/
@[expose] def restrictComplex (K : CochainComplex (E ⥤ ModuleCat.{u} R) ℕ) :
    CochainComplex (H ⥤ ModuleCat.{u} R) ℕ :=
  (((Functor.whiskeringLeft _ _ _).obj d).mapHomologicalComplex upN).obj K

/-- Restriction of the inner strings in every coefficient degree. -/
def rowMap (K : CochainComplex (E ⥤ ModuleCat.{u} R) ℕ) :
    (complexFunctor.mapHomologicalComplex upN).obj K ⟶
      (complexFunctor.mapHomologicalComplex upN).obj (restrictComplex d K) where
  f q := pull (K.X q) d
  comm' i j _ := (pull_natural _ d (K.d i j)).symm

theorem rowMap_def (K : CochainComplex (E ⥤ ModuleCat.{u} R) ℕ) (q : ℕ) :
    (rowMap d K).f q = pull (K.X q) d := by rfl

end Rows

/-- Ordinary Roos cochains on `H` with the ambient cobar resolution restricted along `d`. -/
@[expose] def restricted : HomologicalComplex₂ (ModuleCat.{u} R) upN upN :=
  (complexFunctor.mapHomologicalComplex upN).obj (restrictComplex d (cobar M))

local notation "T" => HomologicalComplex₂.total (bicomplex M) upN
local notation "Td" => HomologicalComplex₂.total (restricted M d) upN

/-- Restrict the prefix of every cut, leaving the incoming arrow and suffix free. -/
def restrictPrefix : T ⟶ Td := total.map (rowMap d (cobar M)) upN

theorem restrictPrefix_def :
    restrictPrefix M d = total.map (rowMap d (cobar M)) upN := by rfl

/-- The homotopy on the restricted complex is obtained by postcomposition. -/
def restrictedHomotopy :
    Homotopy (limitEdge M ≫ restrictPrefix M d) (augEdge M ≫ restrictPrefix M d) :=
  (homotopy M).compRight (restrictPrefix M d)

theorem restrictedHomotopy_def (i j : ℕ) :
    (restrictedHomotopy M d).hom i j = (homotopy M).hom i j ≫ (restrictPrefix M d).f j := by
  rfl

/-- Inclusion into the total complex with only the prefix restricted. -/
@[expose] def restrictedIncl (q n k : ℕ) (h : q+n = k) :
    (Z (d ⋙ C M q)).X n ⟶ (Td).X k :=
  (restricted M d).ιTotal upN q n k h

theorem incl_restrictPrefix (q n k : ℕ) (h : q+n = k) :
    incl M q n k h ≫ (restrictPrefix M d).f k =
      (pull (C M q) d).f n ≫ restrictedIncl M d q n k h := by
  unfold incl restrictedIncl
  rw [restrictPrefix_def]
  erw [ιTotal_map, rowMap_def]
  rfl

theorem limitEdge_restrictPrefix (q : ℕ) :
    (limitEdge M ≫ restrictPrefix M d).f q =
      cone M q ≫ (pull (C M q) d).f 0 ≫ restrictedIncl M d q 0 q rfl := by
  rw [HomologicalComplex.comp_f, limitEdge_f, Category.assoc, incl_restrictPrefix]

theorem augEdge_restrictPrefix (n : ℕ) :
    (augEdge M ≫ restrictPrefix M d).f n =
      (pull M d).f n ≫ (complexFunctor.map (Functor.whiskerLeft d (cbAug M))).f n ≫
        restrictedIncl M d 0 n n (zero_add n) := by
  rw [HomologicalComplex.comp_f, augEdge_f, Category.assoc, incl_restrictPrefix,
    ← Category.assoc, aug_def]
  have e := congrArg (fun f => f.f n) (pull_natural M d (cbAug M))
  simp only [HomologicalComplex.comp_f] at e
  rw [e, Category.assoc]

theorem restrictedHomotopy_hom (k : ℕ) :
    (restrictedHomotopy M d).hom (k+1) k =
      ∑ p ∈ Finset.antidiagonal k, if h : p.1+p.2 = k then
        component M k p.1 p.2 h ≫ (pull (C M p.1) d).f p.2 ≫ restrictedIncl M d p.1 p.2 k h
      else 0 := by
  rw [restrictedHomotopy_def, homotopy_hom, diagonal_def, sum_comp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [dite_eq_left h, dite_eq_left h, Category.assoc, incl_restrictPrefix]

theorem restrictedComponent_apply (k q n : ℕ) (h : q+n = k) (z : Cochains M (k+1))
    (σ : Fin (n+1) ⥤ H) (τ : Fin (q+1) ⥤ E) (g : d.obj (σ.obj (Fin.last n)) ⟶ τ.obj 0) :
    cbEv M τ g ((component M k q n h ≫ (pull (C M q) d).f n).hom z σ) =
      (-1 : ℤ)^(n*(q+1)) •
        (M.map (eqToHom (splice (k+1) (by omega) (σ ⋙ d) τ g).property)).hom
          (z (splice (k+1) (by omega) (σ ⋙ d) τ g).val) := by
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, pull_apply]
  exact component_apply M k q n h z (σ ⋙ d) τ g

section Chart

variable (v : J ⥤ H) {b : J ⥤ E}

/-- Further restriction on rows, allowing a strict equality of the composite functor
with the specified new index functor. -/
def changePrefix (e : v ⋙ d = b) : restricted M d ⟶ restricted M b :=
  rowMap v (restrictComplex d (cobar M)) ≫ eqToHom (congrArg (restricted M) e)

theorem changePrefix_def (e : v ⋙ d = b) :
    changePrefix M d v e =
      rowMap v (restrictComplex d (cobar M)) ≫ eqToHom (congrArg (restricted M) e) := by rfl

/-- On a chart transition, transport the incoming arrow at the last vertex
of the restricted string. The ambient suffix is unchanged. -/
theorem changePrefix_apply (e : v ⋙ d = b) (q n : ℕ)
    (y : Cochains (d ⋙ C M q) n) (σ : Fin (n+1) ⥤ J)
    (τ : Fin (q+1) ⥤ E) (g : b.obj (σ.obj (Fin.last n)) ⟶ τ.obj 0) :
    cbEv M τ g ((((changePrefix M d v e).f q).f n).hom y σ) =
      cbEv M τ (eqToHom (congrArg (fun F : J ⥤ E => F.obj (σ.obj (Fin.last n))) e) ≫ g)
        (y (σ ⋙ v)) := by
  subst b
  erw [changePrefix_def, eqToHom_refl, Category.comp_id, rowMap_def, pull_apply,
    eqToHom_refl, Category.id_comp]

theorem changePrefix_id (e : 𝟭 H ⋙ d = d) : changePrefix M d (𝟭 H) e = 𝟙 _ := by
  erw [changePrefix_def, eqToHom_refl, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun q => HomologicalComplex.hom_ext _ _ fun n => ?_
  rfl

theorem changePrefix_comp {L : Type u} [Category.{u} L] (w : L ⥤ J) {c : L ⥤ E}
    (e : v ⋙ d = b) (r : w ⋙ b = c) (s : (w ⋙ v) ⋙ d = c) :
    changePrefix M d v e ≫ changePrefix M b w r = changePrefix M d (w ⋙ v) s := by
  subst b
  subst c
  erw [changePrefix_def, changePrefix_def, changePrefix_def,
    eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  exact pull_comp (d ⋙ (cobar M).X q) v w

theorem rowMap_changePrefix (e : v ⋙ d = b) :
    rowMap d (cobar M) ≫ changePrefix M d v e = rowMap b (cobar M) := by
  subst b
  erw [changePrefix_def, eqToHom_refl, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  exact pull_comp ((cobar M).X q) d v

theorem restrictPrefix_natural (e : v ⋙ d = b) :
    restrictPrefix M d ≫ total.map (changePrefix M d v e) upN = restrictPrefix M b := by
  rw [restrictPrefix_def, restrictPrefix_def]
  erw [← total.map_comp, rowMap_changePrefix]
  rfl

theorem restrictedHomotopy_natural (e : v ⋙ d = b) (i j : ℕ) :
    (restrictedHomotopy M d).hom i j ≫ (total.map (changePrefix M d v e) upN).f j =
      (restrictedHomotopy M b).hom i j := by
  rw [restrictedHomotopy_def, restrictedHomotopy_def, Category.assoc,
    ← HomologicalComplex.comp_f, restrictPrefix_natural]

end Chart

section Both

variable {N : H ⥤ ModuleCat.{u} R} (f : d ⋙ M ⟶ N)

/-- Restrict a Roos string and change its coefficient at the final vertex. -/
def pullWith : Z M ⟶ Z N := pull M d ≫ complexFunctor.map f

theorem pullWith_def : pullWith M d f = pull M d ≫ complexFunctor.map f := by rfl

theorem pullWith_apply (n : ℕ) (z : Cochains M n) (σ : Fin (n+1) ⥤ H) :
    ((pullWith M d f).f n).hom z σ = (f.app (σ.obj (Fin.last n))).hom (z (σ ⋙ d)) := by
  erw [pullWith_def, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    complexFunctor_map_f_apply, natₗ_apply, pull_apply]

/-- Restrict the suffix and the incoming arrow in degree `q`. -/
def pullCobar (q : ℕ) : d ⋙ C M q ⟶ C N q where
  app x := ModuleCat.ofHom (X := (C M q).obj (d.obj x)) (Y := (C N q).obj x)
    (LinearMap.pi fun τ => LinearMap.pi fun g =>
      (f.app (τ.obj (Fin.last q))).hom.comp (cbEv M (τ ⋙ d) (d.map g)))
  naturality x y a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => cbObj_ext N fun τ g => ?_)
    change (f.app _).hom (cbEv M (τ ⋙ d) (d.map a ≫ d.map g) z) =
      (f.app _).hom (cbEv M (τ ⋙ d) (d.map (a ≫ g)) z)
    rw [d.map_comp]

theorem pullCobar_apply (q : ℕ) (x : H) (z : (C M q).obj (d.obj x))
    (τ : Fin (q+1) ⥤ H) (g : x ⟶ τ.obj 0) :
    cbEv N τ g (((pullCobar M d f q).app x).hom z) =
      (f.app (τ.obj (Fin.last q))).hom (cbEv M (τ ⋙ d) (d.map g) z) := by rfl

private theorem pullCobar_d (q : ℕ) :
    pullCobar M d f q ≫ (cobar N).d q (q+1) =
      Functor.whiskerLeft d ((cobar M).d q (q+1)) ≫ pullCobar M d f (q+1) := by
  refine NatTrans.ext (funext fun x => ModuleCat.hom_ext (LinearMap.ext fun z =>
    cbObj_ext N fun τ g => ?_))
  change cbEv N τ g (cbDₗ N q x (((pullCobar M d f q).app x).hom z)) =
    (f.app _).hom (cbEv M (τ ⋙ d) (d.map g) (cbDₗ M q (d.obj x) z))
  erw [cbEv_cobar_d, cbEv_cobar_d, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [map_zsmul]
  apply congrArg (_ • ·)
  let θ := (SimplexCategory.δ j).toOrderHom
  let a := τ.map (homOfLE (Fin.zero_le (θ 0)))
  let b := τ.map (homOfLE (Fin.le_last (θ (Fin.last q))))
  change (N.map b).hom ((f.app _).hom
    (cbEv M ((θ.monotone.functor ⋙ τ) ⋙ d) (d.map (g ≫ a)) z)) =
      (f.app _).hom ((M.map (d.map b)).hom
        (cbEv M ((θ.monotone.functor ⋙ τ) ⋙ d) (d.map g ≫ d.map a) z))
  rw [d.map_comp]
  exact ConcreteCategory.congr_hom (f.naturality b).symm _

/-- The bicomplex map restricting both directions. -/
def bothMap : bicomplex M ⟶ bicomplex N where
  f q := pullWith (C M q) d (pullCobar M d f q)
  comm' i j h := by
    obtain rfl : i+1 = j := h
    change pullWith (C M i) d (pullCobar M d f i) ≫ complexFunctor.map ((cobar N).d i (i+1)) =
      complexFunctor.map ((cobar M).d i (i+1)) ≫
        pullWith (C M (i+1)) d (pullCobar M d f (i+1))
    erw [pullWith_def, pullWith_def, Category.assoc, ← complexFunctor.map_comp,
      pullCobar_d, complexFunctor.map_comp, ← Category.assoc _ (pull _ d), pull_natural,
      Category.assoc]
    rfl

theorem bothMap_def (q : ℕ) :
    (bothMap M d f).f q = pullWith (C M q) d (pullCobar M d f q) := by rfl

/-- The total chain map restricting both strings. -/
def restrictBoth : T ⟶ (bicomplex N).total upN := total.map (bothMap M d f) upN

theorem restrictBoth_def : restrictBoth M d f = total.map (bothMap M d f) upN := by rfl

theorem incl_restrictBoth (q n k : ℕ) (h : q+n = k) :
    incl M q n k h ≫ (restrictBoth M d f).f k =
      (pullWith (C M q) d (pullCobar M d f q)).f n ≫ incl N q n k h := by
  unfold incl
  erw [restrictBoth_def, ιTotal_map, bothMap_def]
  rfl

theorem restrictBoth_id :
    restrictBoth M (𝟭 E) (N := M) (𝟙 M) = 𝟙 _ := by
  have e : bothMap M (𝟭 E) (N := M) (𝟙 M) = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun q => HomologicalComplex.hom_ext _ _ fun n => ?_
    rfl
  rw [restrictBoth_def, e, total.map_id]

theorem restrictBoth_comp (v : J ⥤ H) {P : J ⥤ ModuleCat.{u} R} (g : v ⋙ N ⟶ P) :
    restrictBoth M d f ≫ restrictBoth N v g =
      restrictBoth M (v ⋙ d) (Functor.whiskerLeft v f ≫ g) := by
  have e : bothMap M d f ≫ bothMap N v g =
      bothMap M (v ⋙ d) (Functor.whiskerLeft v f ≫ g) := by
    refine HomologicalComplex.hom_ext _ _ fun q => HomologicalComplex.hom_ext _ _ fun n => ?_
    rfl
  rw [restrictBoth_def, restrictBoth_def, restrictBoth_def, ← total.map_comp, e]

theorem cone_natural (q : ℕ) :
    cone M q ≫ (pullWith (C M q) d (pullCobar M d f q)).f 0 =
      (pullWith M d f).f q ≫ cone N q := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => cbObj_ext N fun τ g => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [pullWith_apply, pullCobar_apply, cone_apply, cone_apply, cbEv_limπₗ, cbEv_limπₗ,
    pullWith_apply]

theorem aug_natural (n : ℕ) :
    aug M n ≫ (pullWith (C M 0) d (pullCobar M d f 0)).f n =
      (pullWith M d f).f n ≫ aug N n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => cbObj_ext N fun τ g => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [pullWith_apply, pullCobar_apply, aug_apply, aug_apply, pullWith_apply]
  exact ConcreteCategory.congr_hom (f.naturality g) _

theorem limitEdge_natural :
    limitEdge M ≫ restrictBoth M d f = pullWith M d f ≫ limitEdge N := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, limitEdge_f, limitEdge_f,
    Category.assoc, incl_restrictBoth, ← Category.assoc, cone_natural, Category.assoc]

theorem augEdge_natural :
    augEdge M ≫ restrictBoth M d f = pullWith M d f ≫ augEdge N := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, augEdge_f, augEdge_f,
    Category.assoc, incl_restrictBoth, ← Category.assoc, aug_natural, Category.assoc]

section Join

private theorem cbEv_heq {q : ℕ} {x : E} (z : (C M q).obj x)
    {s t : Fin (q+1) ⥤ E} (e : s = t)
    (a : x ⟶ s.obj 0) (b : x ⟶ t.obj 0) (ha : HEq a b) :
    HEq (cbEv M s a z) (cbEv M t b z) := by
  subst t
  rw [eq_of_heq ha]

private theorem cut_natural_apply (k q n : ℕ) (h : q+n+1 = k)
    (z : Cochains M k) (σ : Fin (n+1) ⥤ H)
    (τ : Fin (q+1) ⥤ H) (g : σ.obj (Fin.last n) ⟶ τ.obj 0) :
    (f.app (τ.obj (Fin.last q))).hom
        (cbEv M (τ ⋙ d) (d.map g) ((cut M k q n h).hom z (σ ⋙ d))) =
      cbEv N τ g ((cut N k q n h).hom (((pullWith M d f).f k).hom z) σ) := by
  induction n generalizing q with
  | zero =>
    subst k
    erw [cut_zero_apply, cut_zero_apply, pullWith_apply]
    have aux (s t : Fin (q+2) ⥤ E) (e : s = t) : HEq (z s) (z t) := by subst t; rfl
    exact congrArg (f.app (τ.obj (Fin.last q))).hom
      (eq_of_heq (aux _ _ (precomp_comp_functor τ g d)))
  | succ n ih =>
    erw [cut_succ_apply, cut_succ_apply]
    let a := σ.map (homOfLE (Fin.le_last (Fin.last n).castSucc))
    let s := Fin.castSuccFunctor (n+1) ⋙ σ
    refine Eq.trans ?_ (ih (q+1) (by omega) s (ComposableArrows.precomp τ g) a)
    exact congrArg (f.app (τ.obj (Fin.last q))).hom
      (eq_of_heq (cbEv_heq M ((cut M k (q+1) n (by omega)).hom z (s ⋙ d))
        (precomp_comp_functor τ g d) (d.map a) (d.map a) HEq.rfl))

end Join

theorem cut_natural (k q n : ℕ) (h : q+n+1 = k) :
    cut M k q n h ≫ (pullWith (C M q) d (pullCobar M d f q)).f n =
      (pullWith M d f).f k ≫ cut N k q n h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => cbObj_ext N fun τ g => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [pullWith_apply, pullCobar_apply]
  exact cut_natural_apply M d f k q n h z σ τ g

theorem component_natural (k q n : ℕ) (h : q+n = k) :
    component M k q n h ≫ (pullWith (C M q) d (pullCobar M d f q)).f n =
      (pullWith M d f).f (k+1) ≫ component N k q n h := by
  rw [component_def, component_def, zsmul_comp, cut_natural, comp_zsmul]

theorem diagonal_natural (k : ℕ) :
    diagonal M k ≫ (restrictBoth M d f).f k =
      (pullWith M d f).f (k+1) ≫ diagonal N k := by
  rw [diagonal_def, diagonal_def, sum_comp, comp_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [dite_eq_left h, dite_eq_left h, Category.assoc, incl_restrictBoth,
    ← Category.assoc, component_natural, Category.assoc]

/-- Naturality of all components of the actual homotopy, including off the diagonal. -/
theorem homotopy_natural (i j : ℕ) :
    (homotopy M).hom i j ≫ (restrictBoth M d f).f j =
      (pullWith M d f).f i ≫ (homotopy N).hom i j := by
  by_cases h : j+1 = i
  · subst i
    rw [homotopy_hom, homotopy_hom, diagonal_natural]
  · rw [(homotopy M).zero i j h, (homotopy N).zero i j h, comp_zero, zero_comp]

end Both

end Masullo.Roos.CobarHomotopy
