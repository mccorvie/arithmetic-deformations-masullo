module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Loc
public import Mathlib.CategoryTheory.Grothendieck

/-!
# A split model for the category of operators

Keep the source tuple and the pointed map along which it is to be
transported. Use the relative Yoneda description of arrows out of this
formal pushforward. Restriction along a pointed map is then precomposition
in the test variable. All the coherence is in the representing property
of the ordinary tensor pushforward.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory TauCeti CategoryOfOperators SSet
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- A formal pushforward into arity `n`. -/
structure Packet (n : FinPointed.{1}) where
  src : KFlatOp R
  along : src.base ⟶ n

variable {R} {n m l : FinPointed.{1}}

namespace Packet

/-- A morphism acts by precomposition on every outgoing operator over
a specified pointed map. -/
structure Hom (X Y : Packet R n) where
  app : ∀ {T : KFlatOp R} (k : n ⟶ T.base) (φ : Y.src ⟶ T),
    φ.base = Y.along ≫ k → (X.src ⟶ T)
  base : ∀ {T : KFlatOp R} (k : n ⟶ T.base) (φ : Y.src ⟶ T) (h),
    (app k φ h).base = X.along ≫ k
  naturality : ∀ {S T : KFlatOp R} (k : n ⟶ S.base) (φ : Y.src ⟶ S) (h)
    (g : S ⟶ T), app k φ h ≫ g =
      app (k ≫ g.base) (φ ≫ g) (by rw [comp_base, h, Category.assoc])

variable {X Y Z : Packet R n}

@[ext] theorem hom_ext {f g : Hom X Y}
    (e : ∀ (T : KFlatOp R) (k : n ⟶ T.base) (φ : Y.src ⟶ T) (h),
      f.app k φ h = g.app k φ h) : f = g := by
  cases f
  cases g
  congr
  funext T k φ h
  exact e T k φ h

private theorem app_congr (f : Hom X Y) {T : KFlatOp R} {k : n ⟶ T.base}
    {φ ψ : Y.src ⟶ T} {h g} (e : φ = ψ) : f.app k φ h = f.app k ψ g := by
  subst ψ
  rfl

instance packetCategory : Category (Packet R n) where
  Hom := Hom
  id _ := ⟨fun _ φ _ ↦ φ, fun _ _ h ↦ h, fun _ _ _ _ ↦ rfl⟩
  comp f g := {
    app := fun k φ h ↦ f.app k (g.app k φ h) (g.base k φ h)
    base := fun k φ h ↦ f.base k _ _
    naturality := by
      intro S T k φ h i
      refine (f.naturality _ _ _ _).trans ?_
      exact app_congr f (g.naturality k φ h i) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (R) in
/-- Strict transport is postcomposition on objects. -/
@[expose] def shift (u : n ⟶ m) : Packet R n ⥤ Packet R m where
  obj X := ⟨X.src, X.along ≫ u⟩
  map f := {
    app := fun k φ h ↦ f.app (u ≫ k) φ h
    base := fun k φ h ↦ f.base (u ≫ k) φ h
    naturality := fun k φ h g ↦ f.naturality (u ≫ k) φ h g }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An operator between the sources with a commuting triangle of arities. -/
@[expose] def induced (φ : X.src ⟶ Y.src) (e : φ.base ≫ Y.along = X.along) : X ⟶ Y where
  app _ ψ _ := φ ≫ ψ
  base k ψ h := by rw [comp_base, h, ← Category.assoc, e]
  naturality _ ψ _ g := Category.assoc φ ψ g

/-- An untransported tuple. -/
@[expose] def pureObj (X : KFlatOp R) : Packet R X.base := ⟨X, 𝟙 _⟩

/-- A map to an untransported tuple is determined by one operator. -/
theorem to_pure {T : KFlatOp R} {A : Packet R T.base} (f : A ⟶ pureObj T) :
    ∃ (φ : A.src ⟶ T) (h : φ.base = A.along), f = induced φ h := by
  refine ⟨f.app (𝟙 _) (𝟙 T) rfl, f.base _ _ _, ?_⟩
  apply hom_ext
  intro S k ψ h
  change ψ.base = k at h
  subst k
  have e := f.naturality (𝟙 _) (𝟙 T) rfl ψ
  exact (app_congr f (Category.id_comp ψ).symm).trans e.symm

private theorem factor {T : KFlatOp R} (k : n ⟶ T.base) (φ : X.src ⟶ T)
    (h : φ.base = X.along ≫ k) :
    ∃! ψ : X.src.pushforward X.along ⟶ T, ψ.base = k ∧ X.src.toPushforward X.along ≫ ψ = φ := by
  have : (toFinPointed Flat).IsHomLift (X.along ≫ k) φ := isHomLift_iff.mpr h
  simpa only [isHomLift_iff] using CategoryTheory.Functor.IsStronglyCocartesian.universal_property
    (toFinPointed Flat) X.along (X.src.toPushforward X.along) k _ rfl φ

/-- Recover a formal pushforward from its tensor value by universal factorization. -/
def unpack (X : Packet R n) : pureObj (X.src.pushforward X.along) ⟶ X where
  app k φ h := (factor k φ h).choose
  base k φ h := (factor k φ h).choose_spec.1.1
  naturality k φ h g := by
    apply (factor (X := X) (k ≫ g.base) (φ ≫ g) (by rw [comp_base, h, Category.assoc])).choose_spec.2
    exact ⟨(comp_base _ _).trans (congrArg (· ≫ g.base) (factor k φ h).choose_spec.1.1),
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (factor k φ h).choose_spec.1.2)⟩

/-- The tensor tuple represents the formal pushforward, by the
universal property of the coCartesian operator. -/
@[expose] def evaluateIso (X : Packet R n) : X ≅ pureObj (X.src.pushforward X.along) where
  hom := induced (X.src.toPushforward X.along) rfl
  inv := unpack X
  hom_inv_id := by
    apply hom_ext
    intro T k φ h
    exact (factor k φ h).choose_spec.1.2
  inv_hom_id := by
    apply hom_ext
    intro T k φ h
    exact ((factor (X := X) k (X.src.toPushforward X.along ≫ φ)
      (congrArg (X.along ≫ ·) h)).choose_spec.2 φ ⟨h, rfl⟩).symm

variable (R)

/-- Include tuples into the split fibre using identity base maps. -/
@[expose] def includeTuples (n : FinPointed.{1}) : (Fin n.len → Flat) ⥤ Packet R n where
  obj X := pureObj ((ι Flat n).obj X)
  map f := induced ((ι Flat n).map f) rfl
  map_id X := by
    apply hom_ext
    intro T k φ h
    exact (congrArg (· ≫ φ) ((ι Flat n).map_id X)).trans (Category.id_comp φ)
  map_comp f g := by
    apply hom_ext
    intro T k φ h
    exact (congrArg (· ≫ φ) ((ι Flat n).map_comp f g)).trans (Category.assoc _ _ _)

instance includeTuplesEquivalence : (includeTuples R n).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g h
    apply (ι Flat n).map_injective
    have e := congrArg (fun z : (includeTuples R n).obj X ⟶ (includeTuples R n).obj Y ↦
      z.app (𝟙 _) (𝟙 ((ι Flat n).obj Y)) rfl) h
    exact (Category.comp_id _).symm.trans (e.trans (Category.comp_id _))
  · intro X Y f
    obtain ⟨φ,h,rfl⟩ := to_pure (T := (ι Flat n).obj Y) f
    obtain ⟨ψ,rfl⟩ := exists_ι_map_eq (C := Flat) (Y := X) (Y' := Y) φ h
    exact ⟨ψ,rfl⟩
  · intro X
    exact ⟨(X.src.pushforward X.along).obj, ⟨(evaluateIso X).symm⟩⟩

end Packet

variable (R)

/-- Strict diagram of ordinary categories presenting the operator opfibration. -/
@[expose] def splitCat : FinPointed.{1} ⥤ Cat.{1,1} where
  obj n := Cat.of (Packet R n)
  map u := (Packet.shift R u).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison functor from operators into the Grothendieck construction. -/
@[expose] def toSplit : KFlatOp R ⥤ Grothendieck (splitCat R) where
  obj X := ⟨X.base, Packet.pureObj X⟩
  map φ := ⟨φ.base, Packet.induced φ rfl⟩
  map_id X := by
    refine Grothendieck.ext _ _ rfl ?_
    apply Packet.hom_ext
    intro T k φ h
    exact Category.id_comp φ
  map_comp f g := by
    refine Grothendieck.ext _ _ rfl ?_
    apply Packet.hom_ext
    intro T k φ h
    exact Category.assoc f g φ

theorem toSplit_over : toSplit R ⋙ Grothendieck.forget (splitCat R) = arity R := rfl

private def readOp {X Y : KFlatOp R} (f : (toSplit R).obj X ⟶ (toSplit R).obj Y) : X ⟶ Y :=
  Packet.Hom.app (X := (Packet.shift R f.base).obj (Packet.pureObj X))
    (Y := Packet.pureObj Y) f.fiber (𝟙 _) (𝟙 Y) rfl

/-- The split replacement is equivalent to the original operator category over arities. -/
instance toSplitEquivalence : (toSplit R).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g h
    exact (Category.comp_id _).symm.trans ((congrArg (readOp R) h).trans (Category.comp_id _))
  · intro X Y f
    change Grothendieck.Hom _ _ at f
    obtain ⟨φ,h,hφ⟩ := Packet.to_pure (T := Y)
      (A := (Packet.shift R f.base).obj (Packet.pureObj X)) f.fiber
    refine ⟨φ, Grothendieck.ext _ _ h ?_⟩
    cases f with
    | mk u a =>
      change X ⟶ Y at φ
      change φ.base = u at h
      subst u
      exact hφ.symm
  · rintro ⟨n, X⟩
    change Packet R n at X
    exact ⟨X.src.pushforward X.along, ⟨Grothendieck.isoMk (Iso.refl n)
      (Packet.evaluateIso X).symm⟩⟩

open Packet Masullo.ADII.Affine.DerivedPilot

/-- Comparison with tensor transport on the included tuples. -/
def tensorIso (u : n ⟶ m) :
    includeTuples R n ⋙ shift R u ≅ tensorTransport R u ⋙ includeTuples R m :=
  NatIso.ofComponents (fun X ↦ evaluateIso ((shift R u).obj ((includeTuples R n).obj X))) (by
    intro X Y f
    apply Packet.hom_ext
    intro T k φ h
    let a := (ι Flat n).map f
    let b := ((ι Flat n).obj Y).toPushforward u
    let c := ((ι Flat n).obj X).toPushforward u
    let d := (ι Flat m).map ((tensorTransport R u).map f)
    exact (Category.assoc a b φ).symm.trans
      ((congrArg (· ≫ φ) (tensorTransport_naturality u f)).trans (Category.assoc c d φ)))

/-- Mark the componentwise quasi-isomorphisms, closed under isomorphisms
of arrows in the split fibre. -/
@[expose] def packetQuasiIso (n : FinPointed.{1}) : MorphismProperty (Packet R n) :=
  fun _ _ f ↦ ∃ (X Y : Fin n.len → Flat) (g : X ⟶ Y), tupleQuasiIso R n g ∧
    Nonempty (Arrow.mk f ≅ Arrow.mk ((includeTuples R n).map g))

theorem shift_quasiIso (u : n ⟶ m) {X Y : Packet R n} (f : X ⟶ Y)
    (hf : packetQuasiIso R n f) : packetQuasiIso R m ((shift R u).map f) := by
  obtain ⟨A,B,g,hg,⟨e⟩⟩ := hf
  exact ⟨_,_,_,tensorTransport_quasiIso u g hg, ⟨(shift R u).mapArrow.mapIso e ≪≫
    Arrow.isoMk ((tensorIso R u).app A) ((tensorIso R u).app B)
      ((tensorIso R u).hom.naturality g).symm⟩⟩

private theorem packet_id (X : Packet R n) : packetQuasiIso R n (𝟙 X) := by
  let Y := (X.src.pushforward X.along).obj
  refine ⟨Y,Y,𝟙 Y, ?_, ⟨Arrow.isoMk (evaluateIso X) (evaluateIso X) ?_⟩⟩
  · intro j
    exact inferInstanceAs (QuasiIso (𝟙 (Y j).obj))
  · change _ ≫ (includeTuples R n).map (𝟙 Y) = 𝟙 X ≫ _
    rw [Category.id_comp, (includeTuples R n).map_id]
    exact Category.comp_id _

/-- Nerves of the split fibres, marked by vertical quasi-isomorphisms. -/
@[expose] def markedPacket (n : FinPointed.{1}) : MarkedSSet.{1} where
  toSSet := nerve (Packet R n)
  marked := marking (packetQuasiIso R n)
  σ_mem_marked x := by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨_,_,_,packet_id R X, by rw [nerve.edgeMk_id]; rfl⟩

/-- The strict diagram of marked nerves. -/
@[expose] def splitFibres : FinPointed.{1} ⥤ MarkedSSet.{1} where
  obj := markedPacket R
  map u := ⟨nerveMap (shift R u), by
    rintro _ ⟨X,Y,f,hf,rfl⟩
    exact ⟨_,_,_,shift_quasiIso R u f hf, (nerveMap_app_mk₁ (shift R u) f).symm⟩⟩
  map_id n := MarkedSSet.hom_ext rfl
  map_comp f g := MarkedSSet.hom_ext rfl

/-- The localized diagram of quasicategories. -/
@[expose] def D : FinPointed.{1} ⥤ SSet.{1} := splitFibres R ⋙ functorialLoc

instance diagramQuasicategory (n : FinPointed.{1}) : Quasicategory ((D R).obj n) :=
  functorialLocQuasicategory _

/-- The comparison of diagrams is a localization at each arity. -/
@[expose] def localizeFibres : splitFibres R ⋙ MarkedSSet.forget ⟶ D R :=
  CategoryTheory.Functor.whiskerLeft (splitFibres R) localizationMap

theorem localizeFibres_isLocalization (n : FinPointed.{1}) :
    SSet.IsLocalization ((localizeFibres R).app n) (marking (packetQuasiIso R n)) :=
  localizationMap_isLocalization (markedPacket R n)

end Masullo.Complete.EInfinity.RelativeNerve
