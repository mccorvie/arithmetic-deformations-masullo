module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Transport
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Tests
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Scalars

/-!
# Frobenius on the prismatic base change arrow

Restriction is the composite of reindexing tests, projection of points, and
restriction of the scalar action on the same test rings. The first two maps
are linear. For the last map both composites act on a test by its Frobenius.
We compare them over the common ring map before transposing.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Pasting
variable {A B : Type u} [CommRing A] [CommRing B]
  (f : A →+* B) (σ : A →+* A) (τ : B →+* B)

private theorem pre_heq {g : A →+* B} (e : f = g)
    {X Y : DerivedCategory (ModuleCat.{u} A)} {Z : DerivedCategory (ModuleCat.{u} B)}
    (q : X ⟶ Y)
    {a : Y ⟶ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj Z}
    {b : Y ⟶ (ModuleCat.restrictScalars.{u} g).mapDerivedCategory.obj Z}
    (h : HEq a b) : HEq (q ≫ a) (q ≫ b) := by
  subst g
  rw [eq_of_heq h]

private theorem paste (e : f.comp σ = τ.comp f)
    {X Y : DerivedCategory (ModuleCat.{u} A)} {Z : DerivedCategory (ModuleCat.{u} B)}
    (q : X ⟶ Y)
    (a : X ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj X)
    (b : Y ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj Y)
    (c : Z ⟶ (ModuleCat.restrictScalars.{u} τ).mapDerivedCategory.obj Z)
    (r : Y ⟶ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj Z)
    (hq : q ≫ b = a ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.map q)
    (hr : HEq (Semilinear.comp σ f b r) (Semilinear.comp f τ r c)) :
    HEq (Semilinear.comp σ f a (q ≫ r)) (Semilinear.comp f τ (q ≫ r) c) := by
  have h := pre_heq (f.comp σ) e q (a := Semilinear.comp σ f b r)
    (b := Semilinear.comp f τ r c) hr
  unfold Semilinear.comp at *
  erw [Functor.map_comp, Category.assoc, ← Category.assoc a, ← hq, Category.assoc,
    Category.assoc]
  exact h

private theorem linear_comp {C : Type*} [Category* C] (T : C ⥤ C) {K M N : C}
    (u : K ⟶ M) (v : M ⟶ N) {a : K ⟶ T.obj K} {b : M ⟶ T.obj M} {c : N ⟶ T.obj N}
    (h : u ≫ b = a ≫ T.map u) (k : v ≫ c = b ≫ T.map v) :
    (u ≫ v) ≫ c = a ≫ T.map (u ≫ v) := by
  rw [Category.assoc, k, ← Category.assoc, h, Category.assoc, T.map_comp]

end Pasting

section Equality

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology Cᵒᵖ)
  {R S : Type (u+1)} [CommRing R] [CommRing S] {f g : R →+* S}
  {D : C ⥤ ModuleCat.{u+1} R} (B : C ⥤ ModuleCat.{u+1} S)
  (v : D ⟶ B ⋙ ModuleCat.restrictScalars.{u+1} f)
  (w : D ⟶ B ⋙ ModuleCat.restrictScalars.{u+1} g) (H : C ⥤ Type u)

private theorem coeff_heq (e : f = g)
    (h : ∀ j (x : D.obj j), (v.app j x : B.obj j) = (w.app j x : B.obj j)) : HEq v w := by
  subst g
  apply heq_of_eq
  apply NatTrans.ext
  funext j
  exact ModuleCat.hom_ext (LinearMap.ext (h j))

private theorem sections_heq (e : f = g) (h : HEq v w) :
    HEq (Plus.ι.map (scalarSections J R S f B v H)) (Plus.ι.map (scalarSections J R S g B w H)) := by
  subst g
  rw [eq_of_heq h]

private theorem sheaf_heq (e : f = g) (h : HEq v w) :
    HEq (scalarCoeff J R S f B v H) (scalarCoeff J R S g B w H) := by
  subst g
  rw [eq_of_heq h]

end Equality

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)
local notation "φP" => DeltaRing.frobenius p P.obj.carrier
local notation "φQ" => DeltaRing.frobenius p Q.obj.carrier
local notation "ρ" => f.hom.toRingHom

/-- The equality of the scalar composites for a morphism of bounded prisms. -/
theorem prism_frob_square : (ρ).comp φP = (φQ).comp ρ := by
  ext x
  exact f.hom.map_frobenius x

section Lifted

local notation "J" => testTopology Q
local notation "𝐃" => Under.map f ⋙ testModules P
local notation "v" => Functor.whiskerLeft (Under.map f) (frobTests P)

private theorem lifted_square :
    ((ρ).ulift.{u+1,u+1}).comp (φP).ulift = ((φQ).ulift.{u+1,u+1}).comp (ρ).ulift := by
  ext x
  exact f.hom.map_frobenius x.down

private theorem test_square :
    HEq (v ≫ Functor.whiskerRight (testModules_res f) (ModuleCat.restrictScalars.{u+1} (φP).ulift))
      (testModules_res f ≫ Functor.whiskerRight (frobTests Q)
        (ModuleCat.restrictScalars.{u+1} (ρ).ulift)) :=
  coeff_heq (testModules Q) (D := 𝐃) (f := ((ρ).ulift.{u+1,u+1}).comp (φP).ulift)
    (g := ((φQ).ulift.{u+1,u+1}).comp (ρ).ulift) _ _ (lifted_square f) (fun _ _ => rfl)

variable (H : Under Q ⥤ Type u)

/-- The two maps on sheaves agree over the equal composite scalar maps.
Heterogeneous equality keeps both scalar actions explicit. -/
theorem testModules_res_frob :
    HEq (scalarCoeff J _ _ (φP).ulift 𝐃 v H ≫
      (sheafCompose (onElements H J) (ModuleCat.restrictScalars.{u+1} (φP).ulift)).map
        (scalarCoeff J _ _ (ρ).ulift (testModules Q) (testModules_res f) H))
      (scalarCoeff J _ _ (ρ).ulift (testModules Q) (testModules_res f) H ≫
      (sheafCompose (onElements H J) (ModuleCat.restrictScalars.{u+1} (ρ).ulift)).map
        (scalarCoeff J _ _ (φQ).ulift (testModules Q) (frobTests Q) H)) := by
  erw [scalarCoeff_comp, scalarCoeff_comp]
  exact sheaf_heq J (testModules Q) _ _ H (lifted_square f) (test_square f)

private theorem scalar_square :
    HEq (Semilinear.comp (φP).ulift (ρ).ulift
        (Plus.ι.map (scalarSections J _ _ (φP).ulift 𝐃 v H))
        (Plus.ι.map (scalarSections J _ _ (ρ).ulift (testModules Q) (testModules_res f) H)))
      (Semilinear.comp (ρ).ulift (φQ).ulift
        (Plus.ι.map (scalarSections J _ _ (ρ).ulift (testModules Q) (testModules_res f) H))
        (Plus.ι.map (scalarSections J _ _ (φQ).ulift (testModules Q) (frobTests Q) H))) := by
  unfold Semilinear.comp
  erw [scalarSections_comp J (φP).ulift (ρ).ulift 𝐃 (testModules Q) v (testModules_res f) H,
    scalarSections_comp J (ρ).ulift (φQ).ulift (testModules Q) (testModules Q)
      (testModules_res f) (frobTests Q) H]
  exact sections_heq J (testModules Q) _ _ H (lifted_square f) (test_square f)

end Lifted

section Restriction
variable [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]
  (X : PadicFormalTarget P)

local notation "𝓗" => points Q (bc f X)
local notation "𝓜" => Under.map f ⋙ testModules P
local notation "𝓕" => Functor.whiskerLeft (Under.map f) (frobTests P)
local notation "𝓙" => testTopology Q
local notation "𝓟" => pullTests f (ULift P.obj.carrier) (points P X) (testModules P)
local notation "𝓠" => pullSections 𝓙 (ULift P.obj.carrier) (projectPoint f X) 𝓜

private theorem linear_square :
    Plus.ι.map (𝓟 ≫ 𝓠) ≫
      Plus.ι.map (scalarSections 𝓙 _ _ (φP).ulift 𝓜 𝓕 𝓗) =
    Plus.ι.map (scalarSections (testTopology P) _ _ (φP).ulift
      (testModules P) (frobTests P) (points P X)) ≫
      (ModuleCat.restrictScalars.{u+1} (φP).ulift.{u+1,u+1}).mapDerivedCategory.map
        (Plus.ι.map (𝓟 ≫ 𝓠)) := by
  let T := (ModuleCat.restrictScalars.{u+1} (φP).ulift.{u+1,u+1}).mapDerivedCategoryPlus
  have h := linear_comp T 𝓟 𝓠
    (scalarSections_tests f _ _ (φP).ulift (points P X) (testModules P) (frobTests P))
    (scalarSections_natural 𝓙 _ _ (φP).ulift (projectPoint f X) 𝓜 𝓕)
  exact (Plus.ι.map_comp _ _).symm.trans ((congrArg (Plus.ι.map ·) h).trans (Plus.ι.map_comp _ _))

/-- Frobenius commutes with the actual restriction on lifted derived
sections, over the equal composite ring maps. -/
theorem restrictDeltaUp_frob :
    HEq (Semilinear.comp (φP).ulift (ρ).ulift
      (twistedAction (flatTopology P X) _ (φP).ulift (deltaO P X) (deltaOFrob P X))
      (restrictDeltaUp f X))
    (Semilinear.comp (ρ).ulift (φQ).ulift (restrictDeltaUp f X)
      (twistedAction (flatTopology Q (bc f X)) _ (φQ).ulift
        (deltaO Q (bc f X)) (deltaOFrob Q (bc f X)))) := by
  have er : restrictDeltaUp f X = Plus.ι.map (𝓟 ≫ 𝓠) ≫
      Plus.ι.map (scalarSections 𝓙 _ _ (ρ).ulift (testModules Q) (testModules_res f) 𝓗) := by
    rw [← Plus.ι.map_comp, Category.assoc]
    rfl
  rw [frobTests_sections, frobTests_sections, er]
  exact paste _ _ _ (lifted_square f) _ _ _ _ _ (linear_square f X) (scalar_square f 𝓗)

/-- Paper: Complete II.3.8.2.1, p. 208. The adjoint of prismatic base change
intertwines the two prism Frobenii through the scalar restriction square. -/
theorem restrictDelta_frob :
    deltaFrob P X ≫ (ModuleCat.restrictScalars.{u+1} φP).mapDerivedCategory.map (restrictDelta f X) ≫
      (Semilinear.square ρ φP φQ (prism_frob_square f)).hom.app (RGammaDelta Q (bc f X)) =
    restrictDelta f X ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map
      (deltaFrob Q (bc f X)) := by
  apply Semilinear.square_of_comp
  rw [deltaFrob_def, deltaFrob_def]
  let a := twistedAction (flatTopology P X) _ (φP).ulift (deltaO P X) (deltaOFrob P X)
  let b := twistedAction (flatTopology Q (bc f X)) _ (φQ).ulift
    (deltaO Q (bc f X)) (deltaOFrob Q (bc f X))
  let r := restrictDeltaUp f X
  change HEq (Semilinear.comp φP ρ (Semilinear.down φP a) (Semilinear.down ρ r))
    (Semilinear.comp ρ φQ (Semilinear.down ρ r) (Semilinear.down φQ b))
  erw [Semilinear.down_comp φP ρ a r, Semilinear.down_comp ρ φQ r b]
  exact Semilinear.down_congr _ (prism_frob_square f) (restrictDeltaUp_frob f X)

/-- Paper: Complete II.3.8.2.1, p. 208. The named, uncompleted base change
arrow intertwines the extended Frobenius and the target prism Frobenius. -/
theorem rawBC_frob :
    Semilinear.extend ρ φP φQ (prism_frob_square f) (deltaFrob P X) ≫
      (ModuleCat.restrictScalars.{u+1} φQ).mapDerivedCategory.map (rawBC f X) =
    rawBC f X ≫ deltaFrob Q (bc f X) := by
  apply Semilinear.extend_transpose
  change deltaFrob P X ≫ (ModuleCat.restrictScalars.{u+1} φP).mapDerivedCategory.map
      ((extAdj f).homEquiv _ _ (rawBC f X)) ≫
      (Semilinear.square ρ φP φQ (prism_frob_square f)).hom.app (RGammaDelta Q (bc f X)) =
    (extAdj f).homEquiv _ _ (rawBC f X) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map
      (deltaFrob Q (bc f X))
  rw [rawBC_adj]
  exact restrictDelta_frob f X

end Restriction
end Masullo.Foundations.PrismaticSite
