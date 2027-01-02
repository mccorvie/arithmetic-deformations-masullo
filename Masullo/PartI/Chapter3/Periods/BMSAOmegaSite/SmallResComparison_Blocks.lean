module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_SplitDescent

/-!
# Adjoining blocks and shifting simplices

`Adjoined L` is a functorial choice of the coproduct with one universal
L-point. A finite family is adjoined one member at a time, with its
splitting. `MaxSimplex` has the operators preserving the last vertex. The
shift of simplices is left adjoint to forgetting this condition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.SplitDescent

open CategoryTheory CategoryTheory.Limits

section Adjoin

variable {T : Type 1} [Category.{0} T]

/-- A functorial choice of the universal arrow which adjoins one L-point
to every object. -/
structure Adjoined (L : T ⥤ Type) where
  obj : T → T
  unit : ∀ E, E ⟶ obj E
  block : ∀ E, L.obj (obj E)
  universal : ∀ {E F : T} (f : E ⟶ F) (y : L.obj F),
    ∃! g : obj E ⟶ F, unit E ≫ g = f ∧ L.map g (block E) = y

namespace Adjoined

variable {L : T ⥤ Type} (a : Adjoined L)

/-- The arrow out of the adjoined object. -/
@[expose] def lift {E F : T} (f : E ⟶ F) (y : L.obj F) : a.obj E ⟶ F := (a.universal f y).choose

theorem unit_lift {E F : T} (f : E ⟶ F) (y : L.obj F) : a.unit E ≫ a.lift f y = f :=
  (a.universal f y).choose_spec.1.1

theorem lift_block {E F : T} (f : E ⟶ F) (y : L.obj F) : L.map (a.lift f y) (a.block E) = y :=
  (a.universal f y).choose_spec.1.2

theorem ext {E F : T} {g h : a.obj E ⟶ F} (hu : a.unit E ≫ g = a.unit E ≫ h)
    (hb : L.map g (a.block E) = L.map h (a.block E)) : g = h :=
  (a.universal (a.unit E ≫ h) (L.map h (a.block E))).unique ⟨hu, hb⟩ ⟨rfl, rfl⟩

/-- Adjoining a block is functorial. -/
@[expose] def map {E F : T} (f : E ⟶ F) : a.obj E ⟶ a.obj F := a.lift (f ≫ a.unit F) (a.block F)

theorem unit_map {E F : T} (f : E ⟶ F) : a.unit E ≫ a.map f = f ≫ a.unit F := a.unit_lift _ _

theorem map_block {E F : T} (f : E ⟶ F) : L.map (a.map f) (a.block E) = a.block F :=
  a.lift_block _ _

/-- The functor to objects with a chosen L-point. -/
@[expose] def functor : T ⥤ L.Elements where
  obj E := L.elementsMk (a.obj E) (a.block E)
  map f := ⟨a.map f, a.map_block f⟩
  map_id E := by
    apply Functor.Elements.Hom.ext
    apply a.ext
    · exact (a.unit_map _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
    · exact a.map_block _ |>.trans (by erw [L.map_id]; rfl)
  map_comp {E F K} f g := by
    apply Functor.Elements.Hom.ext
    apply a.ext
    · refine (a.unit_map _).trans (Eq.symm ?_)
      change a.unit E ≫ a.map f ≫ a.map g = _
      rw [← Category.assoc, a.unit_map, Category.assoc, a.unit_map, Category.assoc]
    · refine (a.map_block _).trans (Eq.symm ?_)
      change L.map (a.map f ≫ a.map g) _ = _
      rw [L.map_comp]
      exact (congrArg (L.map (a.map g)) (a.map_block f)).trans (a.map_block g)

/-- Adjoining a block is left adjoint to forgetting it. -/
@[expose] def adjunction : a.functor ⊣ Functor.Elements.π L :=
  Adjunction.mk'
    { homEquiv := fun E X =>
        { toFun := fun g => a.unit E ≫ g.hom
          invFun := fun f => ⟨a.lift f X.val, a.lift_block f X.val⟩
          left_inv := fun g => by
            apply Functor.Elements.Hom.ext
            exact a.ext (a.unit_lift _ _) ((a.lift_block _ _).trans g.map_val.symm)
          right_inv := fun f => a.unit_lift f X.val }
      unit :=
        { app := a.unit
          naturality := fun _ _ f => (a.unit_map f).symm }
      counit :=
        { app := fun X => ⟨a.lift (𝟙 X.obj) X.val, a.lift_block _ _⟩
          naturality := fun X Y f => by
            apply Functor.Elements.Hom.ext
            apply a.ext
            · change a.unit X.obj ≫ a.map f.hom ≫ a.lift _ _ = a.unit X.obj ≫ a.lift _ _ ≫ f.hom
              rw [← Category.assoc, a.unit_map, Category.assoc, a.unit_lift, ← Category.assoc,
                a.unit_lift, Category.id_comp, Category.comp_id]
            · change L.map (a.map f.hom ≫ a.lift _ _) _ = L.map (a.lift _ _ ≫ f.hom) _
              rw [L.map_comp, L.map_comp]
              exact ((congrArg (L.map _) (a.map_block f.hom)).trans (a.lift_block _ _)).trans
                ((congrArg (L.map f.hom) (a.lift_block _ _)).trans f.map_val).symm }
      homEquiv_unit := rfl
      homEquiv_counit := fun {E X f} => by
        apply Functor.Elements.Hom.ext
        apply a.ext
        · change a.unit E ≫ a.lift _ _ = a.unit E ≫ a.map f ≫ a.lift _ _
          rw [a.unit_lift, ← Category.assoc, a.unit_map, Category.assoc, a.unit_lift]
          exact (Category.comp_id _).symm
        · change L.map (a.lift _ _) _ = L.map (a.map f ≫ a.lift _ _) _
          rw [L.map_comp, a.lift_block]
          exact ((congrArg (L.map _) (a.map_block f)).trans (a.lift_block _ _)).symm }

variable {𝓜 : Type*} [Category* 𝓜]

/-- Coefficients split off from the adjoined object, naturally in the
objects under each fixed c. No compatibility between different c is asked. -/
@[expose] def Splits (M : T ⥤ 𝓜) : Prop := ∀ c : T,
  ∃ r : ∀ x : Under c, M.obj (a.obj x.right) ⟶ M.obj x.right,
    (∀ {x y : Under c} (f : x ⟶ y), M.map (a.map f.right) ≫ r y = r x ≫ M.map f.right) ∧
    ∀ x, M.map (a.unit x.right) ≫ r x = 𝟙 _

theorem Splits.comp {M : T ⥤ 𝓜} (h : a.Splits M) {𝓝 : Type*} [Category* 𝓝] (W : 𝓜 ⥤ 𝓝) :
    a.Splits (M ⋙ W) := fun c => by
  obtain ⟨r, hn, hr⟩ := h c
  refine ⟨fun x => W.map (r x), fun f => ?_, fun x => ?_⟩
  · exact (W.map_comp _ _).symm.trans ((congrArg W.map (hn f)).trans (W.map_comp _ _))
  · exact (W.map_comp _ _).symm.trans ((congrArg W.map (hr x)).trans (W.map_id _))

end Adjoined

end Adjoin

section Product

variable {T : Type 1} [Category.{0} T]

/-- Pairs of points. -/
@[expose] def pairPoints (L L₁ : T ⥤ Type) : T ⥤ Type where
  obj E := L.obj E × L₁.obj E
  map f := TypeCat.ofHom fun x => (L.map f x.1, L₁.map f x.2)
  map_id E := by ext x <;> simp
  map_comp f g := by ext x <;> simp

/-- Adjoin two blocks one after the other. -/
@[expose] def Adjoined.pair {L L₁ : T ⥤ Type} (a : Adjoined L) (a₁ : Adjoined L₁) :
    Adjoined (pairPoints L L₁) where
  obj E := a₁.obj (a.obj E)
  unit E := a.unit E ≫ a₁.unit _
  block E := (L.map (a₁.unit _) (a.block E), a₁.block _)
  universal {E F} f y := by
    refine ⟨a₁.lift (a.lift f y.1) y.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Category.assoc, a₁.unit_lift, a.unit_lift]
    · refine Prod.ext ?_ (a₁.lift_block _ _)
      change L.map _ (L.map _ _) = _
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, a₁.unit_lift, a.lift_block]
    · rintro g ⟨hu, hb⟩
      refine a₁.ext ?_ ((congrArg Prod.snd hb).trans (a₁.lift_block _ _).symm)
      rw [a₁.unit_lift]
      refine a.ext ((Category.assoc _ _ _).symm.trans (hu.trans (a.unit_lift _ _).symm)) ?_
      rw [a.lift_block, L.map_comp, ConcreteCategory.comp_apply]
      exact congrArg Prod.fst hb

theorem Adjoined.pair_map {L L₁ : T ⥤ Type} (a : Adjoined L) (a₁ : Adjoined L₁) {E F : T}
    (f : E ⟶ F) : (a.pair a₁).map f = a₁.map (a.map f) := by
  refine ((a.pair a₁).universal _ _).unique
    ⟨(a.pair a₁).unit_map f, (a.pair a₁).map_block f⟩ ⟨?_, ?_⟩
  · change (a.unit E ≫ a₁.unit _) ≫ a₁.map (a.map f) = f ≫ a.unit F ≫ a₁.unit _
    rw [Category.assoc, a₁.unit_map, ← Category.assoc, a.unit_map, Category.assoc]
  · refine Prod.ext ?_ (a₁.map_block _)
    change L.map (a₁.map _) (L.map _ _) = L.map _ _
    rw [← ConcreteCategory.comp_apply, ← L.map_comp, a₁.unit_map, L.map_comp,
      ConcreteCategory.comp_apply, a.map_block]

theorem Adjoined.Splits.pair {𝓜 : Type*} [Category* 𝓜] {M : T ⥤ 𝓜} {L L₁ : T ⥤ Type}
    {a : Adjoined L} {a₁ : Adjoined L₁} (h : a.Splits M) (h₁ : a₁.Splits M) :
    (a.pair a₁).Splits M := fun c => by
  obtain ⟨r, hn, hr⟩ := h c
  obtain ⟨r', hn', hr'⟩ := h₁ c
  let t (x : Under c) : Under c := Under.mk (x.hom ≫ a.unit x.right)
  let tm {x y : Under c} (f : x ⟶ y) : t x ⟶ t y := Under.homMk (a.map f.right) (by
    change (x.hom ≫ a.unit _) ≫ a.map _ = y.hom ≫ _
    rw [Category.assoc, a.unit_map, ← Category.assoc, Under.w])
  refine ⟨fun x => r' (t x) ≫ r x, fun {x y} f => ?_, fun x => ?_⟩
  · rw [a.pair_map a₁]
    have e : M.map (a₁.map (a.map f.right)) ≫ r' (t y) = r' (t x) ≫ M.map (a.map f.right) :=
      hn' (tm f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r y) e).trans
      ((Category.assoc _ _ _).trans ((congrArg (r' (t x) ≫ ·) (hn f)).trans
        (Category.assoc _ _ _).symm)))
  · change M.map (a.unit _ ≫ a₁.unit _) ≫ _ = _
    have e : M.map (a₁.unit (a.obj x.right)) ≫ r' (t x) = 𝟙 _ := hr' (t x)
    rw [M.map_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (M.map (a.unit x.right) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r x) e).trans
        (Category.id_comp _)))).trans (hr x))

/-- Families of points. -/
@[expose] def familyPoints {ι : Type} (L : ι → T ⥤ Type) : T ⥤ Type where
  obj E := ∀ j, (L j).obj E
  map f := TypeCat.ofHom fun x j => (L j).map f (x j)
  map_id E := by ext x j; simp
  map_comp f g := by ext x j; simp

/-- Transport along a natural bijection of points. -/
@[expose] def Adjoined.congr {L L₁ : T ⥤ Type} (a : Adjoined L) (e : L ≅ L₁) : Adjoined L₁ where
  obj := a.obj
  unit := a.unit
  block E := e.hom.app _ (a.block E)
  universal {E F} f y := by
    have h (g : a.obj E ⟶ F) : L₁.map g (e.hom.app _ (a.block E)) =
        e.hom.app _ (L.map g (a.block E)) := (NatTrans.naturality_apply e.hom g _).symm
    have hi (z : L₁.obj F) : e.hom.app F (e.inv.app F z) = z := by
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
    have hi' (z : L.obj F) : e.inv.app F (e.hom.app F z) = z := by
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]; rfl
    refine ⟨a.lift f (e.inv.app F y), ⟨a.unit_lift _ _, ?_⟩, ?_⟩
    · rw [h, a.lift_block, hi]
    · rintro g ⟨hu, hb⟩
      refine a.ext (hu.trans (a.unit_lift _ _).symm) ?_
      rw [a.lift_block, ← hb, h, hi']

theorem Adjoined.congr_map {L L₁ : T ⥤ Type} (a : Adjoined L) (e : L ≅ L₁) {E F : T}
    (f : E ⟶ F) : (a.congr e).map f = a.map f := by
  refine ((a.congr e).universal _ _).unique
    ⟨(a.congr e).unit_map f, (a.congr e).map_block f⟩ ⟨a.unit_map f, ?_⟩
  change L₁.map (a.map f) (e.hom.app _ _) = e.hom.app _ _
  rw [← NatTrans.naturality_apply, a.map_block]

theorem Adjoined.Splits.congr {𝓜 : Type*} [Category* 𝓜] {M : T ⥤ 𝓜} {L L₁ : T ⥤ Type}
    {a : Adjoined L} (h : a.Splits M) (e : L ≅ L₁) : (a.congr e).Splits M := fun c => by
  obtain ⟨r, hn, hr⟩ := h c
  exact ⟨r, fun f => by rw [a.congr_map]; exact hn f, hr⟩

/-- A finite family of blocks can be adjoined, and splits, if this holds for
each member. -/
theorem exists_family {𝓜 : Type*} [Category* 𝓜] (M : T ⥤ 𝓜) :
    ∀ (n : ℕ) (L : Fin n → T ⥤ Type), (∀ j, ∃ a : Adjoined (L j), a.Splits M) →
      ∃ a : Adjoined (familyPoints L), a.Splits M
  | 0, L, _ => by
    refine ⟨⟨id, fun E => 𝟙 E, fun _ j => Fin.elim0 j, fun f y => ⟨f, ⟨Category.id_comp _,
      funext fun j => Fin.elim0 j⟩, fun g hg => (Category.id_comp _).symm.trans hg.1⟩⟩, ?_⟩
    refine fun c => ⟨fun x => 𝟙 _, fun {x y} f => ?_, fun x => ?_⟩
    · let a : Adjoined (familyPoints L) := ⟨id, fun E => 𝟙 E, fun _ j => Fin.elim0 j,
        fun f y => ⟨f, ⟨Category.id_comp _, funext fun j => Fin.elim0 j⟩,
          fun g hg => (Category.id_comp _).symm.trans hg.1⟩⟩
      have e : a.map f.right = f.right :=
        (Category.id_comp _).symm.trans ((a.unit_map f.right).trans (Category.comp_id _))
      change M.map (a.map f.right) ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [e]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (M.map_id _)
  | n + 1, L, h => by
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨a₁, ha'⟩ := exists_family M n (fun j => L j.succ) (fun j => h j.succ)
    let e : pairPoints (L 0) (familyPoints fun j : Fin n => L j.succ) ≅ familyPoints L :=
      { hom := { app := fun E => TypeCat.ofHom fun x => Fin.cons x.1 x.2
                 naturality := fun E F f => by
                  ext x
                  exact funext fun j => Fin.cases rfl (fun _ => rfl) j }
        inv := { app := fun E => TypeCat.ofHom fun x => (x 0, fun j => x j.succ)
                 naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext E x; rfl
        inv_hom_id := by
          ext E x
          exact funext fun j => Fin.cases rfl (fun _ => rfl) j }
    exact ⟨(a.pair a₁).congr e, (ha.pair ha').congr e⟩

end Product

section Simplex

/-- Simplices with operators which preserve the last vertex. -/
structure MaxSimplex : Type where
  base : SimplexCategory

namespace MaxSimplex

/-- Operators preserving the last vertex. -/
@[ext] structure Hom (m n : MaxSimplex) : Type where
  map : m.base ⟶ n.base
  last : map.toOrderHom (Fin.last _) = Fin.last _

instance instCategoryMaxSimplex : Category.{0} MaxSimplex where
  Hom := Hom
  id m := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.map ≫ g.map, (congrArg g.map.toOrderHom f.last).trans g.last⟩

/-- Forget the condition on the last vertex. -/
@[expose] def forget : MaxSimplex ⥤ SimplexCategory where
  obj := base
  map f := f.map

/-- Inclusion of a simplex as the initial face of its shift. -/
@[expose] def face (m : SimplexCategory) : m ⟶ SimplexCategory.mk (m.len + 1) :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h => h⟩

/-- Extend an operator by the last vertex on a new last vertex. -/
@[expose] def extend {m n : SimplexCategory} (f : m ⟶ n) :
    SimplexCategory.mk (m.len + 1) ⟶ n :=
  SimplexCategory.Hom.mk ⟨Fin.lastCases (Fin.last _) f.toOrderHom, fun i j => by
    have hl := Fin.lastCases_last (motive := fun _ => Fin (n.len + 1))
      (last := Fin.last _) (cast := f.toOrderHom)
    have hc (k) := Fin.lastCases_castSucc (motive := fun _ => Fin (n.len + 1))
      (last := Fin.last _) (cast := f.toOrderHom) k
    refine Fin.lastCases (fun _ => ?_) (fun j => ?_) j
    · exact (Fin.le_last _).trans_eq hl.symm
    · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
      · exact absurd h (not_le.mpr (Fin.castSucc_lt_last j))
      · exact (hc i).trans_le ((f.toOrderHom.monotone h).trans_eq (hc j).symm)⟩

theorem extend_last {m n : SimplexCategory} (f : m ⟶ n) :
    (extend f).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ => Fin (n.len + 1))

theorem extend_castSucc {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (extend f).toOrderHom i.castSucc = f.toOrderHom i :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (n.len + 1)) i

theorem face_extend {m n : SimplexCategory} (f : m ⟶ n) : face m ≫ extend f = f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  exact funext fun i => extend_castSucc f i

theorem shift_ext {m n : SimplexCategory} {f g : SimplexCategory.mk (m.len + 1) ⟶ n}
    (h : face m ≫ f = face m ≫ g)
    (hl : f.toOrderHom (Fin.last _) = g.toOrderHom (Fin.last _)) : f = g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  refine Fin.lastCases hl (fun i => ?_) i
  exact congrArg (fun k : m ⟶ n => k.toOrderHom i) h

/-- Adjoin a last vertex. -/
@[expose] def shift : SimplexCategory ⥤ MaxSimplex where
  obj m := ⟨SimplexCategory.mk (m.len + 1)⟩
  map f := ⟨extend (f ≫ face _), extend_last _⟩
  map_id m := by
    apply Hom.ext
    apply shift_ext
    · exact (face_extend _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
    · exact extend_last _
  map_comp {m n k} f g := by
    apply Hom.ext
    apply shift_ext
    · refine (face_extend _).trans (Eq.symm ?_)
      change face m ≫ extend (f ≫ face n) ≫ extend (g ≫ face k) = _
      rw [← Category.assoc, face_extend, Category.assoc, face_extend, Category.assoc]
    · refine (extend_last _).trans (Eq.symm ?_)
      exact (congrArg (extend (g ≫ face k)).toOrderHom (extend_last _)).trans (extend_last _)

theorem face_shift {m n : SimplexCategory} (f : m ⟶ n) :
    face m ≫ (shift.map f).map = f ≫ face n := face_extend _

/-- Adjoining a last vertex is left adjoint to the forgetful functor. -/
@[expose] def adjunction : shift ⊣ forget :=
  Adjunction.mk'
    { homEquiv := fun m n =>
        { toFun := fun g => face m ≫ g.map
          invFun := fun f => ⟨extend f, extend_last _⟩
          left_inv := fun g => Hom.ext (shift_ext (face_extend _)
            ((extend_last _).trans g.last.symm))
          right_inv := fun f => face_extend f }
      unit :=
        { app := face
          naturality := fun _ _ f => (face_shift f).symm }
      counit :=
        { app := fun n => ⟨extend (𝟙 _), extend_last _⟩
          naturality := fun m n f => by
            apply Hom.ext
            apply shift_ext
            · change face m.base ≫ extend (f.map ≫ face n.base) ≫ extend (𝟙 _) =
                face m.base ≫ extend (𝟙 _) ≫ f.map
              rw [← Category.assoc, face_extend, Category.assoc, face_extend, ← Category.assoc,
                face_extend, Category.id_comp, Category.comp_id]
            · refine (congrArg (extend (𝟙 n.base)).toOrderHom (extend_last _)).trans ?_
              exact (extend_last _).trans
                ((congrArg f.map.toOrderHom (extend_last _)).trans f.last).symm }
      homEquiv_unit := rfl
      homEquiv_counit := fun {m n f} => by
        apply Hom.ext
        apply shift_ext
        · refine (face_extend f).trans (Eq.symm ?_)
          change face m ≫ extend (f ≫ face n.base) ≫ extend (𝟙 _) = f
          rw [← Category.assoc, face_extend]
          exact (Category.assoc f (face n.base) _).trans
            ((congrArg (f ≫ ·) (face_extend _)).trans (Category.comp_id f))
        · refine (extend_last _).trans (Eq.symm ?_)
          exact (congrArg (extend (𝟙 n.base)).toOrderHom (extend_last _)).trans (extend_last _) }

/-- The one-point simplex. -/
@[expose] def point : MaxSimplex := ⟨SimplexCategory.mk 0⟩

/-- It is initial among operators preserving the last vertex. -/
@[expose] def pointInitial : IsInitial point :=
  IsInitial.ofUniqueHom
    (fun n => ⟨SimplexCategory.Hom.mk ⟨fun _ => Fin.last _, fun _ _ _ => le_rfl⟩, rfl⟩)
    (fun n f => by
      apply Hom.ext
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      have : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      rw [this]
      exact f.last)

end MaxSimplex

end Simplex

section Raise

universe w v v₁ u u₁
variable {C : Type u} {D : Type u₁} [Category.{v} C] [Category.{v₁} D] {G : C ⥤ D} {U : D ⥤ C}

/-- Raise an adjunction to small categories in the next universe. -/
@[expose] def raiseAdjunction (adj : G ⊣ U) :
    (AsSmall.down ⋙ G ⋙ AsSmall.up : AsSmall.{w} C ⥤ AsSmall.{w} D) ⊣
      (AsSmall.down ⋙ U ⋙ AsSmall.up) :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X => ⟨adj.unit.app (ULift.down X)⟩
                naturality := fun _ _ f => ULift.ext (adj.unit.naturality (ULift.down f)) }
      counit := { app := fun X => ⟨adj.counit.app (ULift.down X)⟩
                  naturality := fun _ _ f => ULift.ext (adj.counit.naturality (ULift.down f)) }
      left_triangle := by
        ext X
        exact ULift.ext ((congrArg (G.map (adj.unit.app (ULift.down X)) ≫ ·)
          (Category.id_comp _)).trans (adj.left_triangle_components (ULift.down X)))
      right_triangle := by
        ext X
        exact ULift.ext ((congrArg (adj.unit.app (U.obj (ULift.down X)) ≫ ·)
          (Category.id_comp _)).trans (adj.right_triangle_components (ULift.down X))) }

end Raise

end Masullo.Foundations.PrismaticSite.SplitDescent
