module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Laurent

/-!
# Maps of affine charts on the Laurent rings

Complete, Theorem II.3.8.4.1, p. 211. An affine chart is a map from the formal target of `Spec R` to
`X`, together with a Čech–Alexander diagram of `R` whose rings are localized at the Frobenius orbit of
a generator of the ideal. A map of nerves over a map of affine charts induces maps of the
Čech–Alexander rings, and hence of the Laurent rings. We prove that the comparison of the Laurent
rings with the localized structure sheaf commutes with these maps.

The map of models is an arbitrary map of formal targets over `X`. It need not come from a map of
algebras.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti
open NearbyCech NearbyRoof
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u

section Tests

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}

private theorem eqToHom_under {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
    (c : (Site P (ULift.down V').left)ᵒᵖ) :
    (toUnder P X).map ((eqToHom (modelTriangle X f)).app c) =
      𝟙 ((toUnder P (ULift.down V').left).obj c) := by
  rw [eqToHom_app, eqToHom_map]
  rfl

private theorem testMap_under {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ} (α : N ⟶ N' ⋙ (siteMap f.down.left).op)
    (a : SimplexCategory) : (toUnder P X).map ((NearbyRoof.testMap (modelTests P X V)
        (modelTests P X V') (siteMap f.down.left).op α (modelTriangle X f)).app a) =
      (toUnder P (ULift.down V).left).map (α.app a) := by
  have h := (toUnder P X).map_comp ((modelTests P X V).map (α.app a))
    ((eqToHom (modelTriangle X f)).app (N'.obj a))
  exact h.trans ((congrArg (_ ≫ ·) (eqToHom_under f (N'.obj a))).trans (Category.comp_id _))

private theorem deltaPre_up {c d : (Site P X)ᵒᵖ} (t : c ⟶ d)
    (z : ((toUnder P X).obj c).right.obj.carrier) :
    (deltaPre P X).map t (ULift.up z) = ULift.up (((toUnder P X).map t).right.hom.toRingHom z) := rfl

private theorem testMap_hom {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ} (α : N ⟶ N' ⋙ (siteMap f.down.left).op)
    (a : SimplexCategory) : ((toUnder P X).map ((NearbyRoof.testMap (modelTests P X V)
        (modelTests P X V') (siteMap f.down.left).op α (modelTriangle X f)).app a)).right.hom =
      ((toUnder P (ULift.down V).left).map (α.app a)).right.hom :=
  congrArg (fun g : (toUnder P (ULift.down V).left).obj (N.obj a) ⟶
    (toUnder P (ULift.down V').left).obj (N'.obj a) => g.right.hom) (testMap_under f α a)

private theorem testMap_up {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ} (α : N ⟶ N' ⋙ (siteMap f.down.left).op)
    (a : SimplexCategory) (z : ((toUnder P (ULift.down V).left).obj (N.obj a)).right.obj.carrier) :
    (deltaPre P X).map ((NearbyRoof.testMap (modelTests P X V)
        (modelTests P X V') (siteMap f.down.left).op α (modelTriangle X f)).app a) (ULift.up z) =
      (ULift.up (((toUnder P (ULift.down V).left).map (α.app a)).right.hom.toRingHom z) :
        ULift.{u+1} ((toUnder P (ULift.down V').left).obj (N'.obj a)).right.obj.carrier) := by
  have h := congrArg (fun g => g.toRingHom z) (testMap_hom f α a)
  refine (deltaPre_up (X := X) ((NearbyRoof.testMap (modelTests P X V)
        (modelTests P X V') (siteMap f.down.left).op α (modelTriangle X f)).app a) z).trans ?_
  exact congrArg (ULift.up.{u+1}) h

end Tests

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R R' : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} {x : target P R ⟶ X}
  {x' : target P R' ⟶ X} {D : RelativeCech p R} {D' : RelativeCech p R'}
  {f : affineModel x' ⟶ affineModel x} (α : siteNerve x D ⟶ siteNerve x' D' ⋙ (siteMap f.down.left).op)

section Rings

/-- The map of Čech–Alexander rings underlying a map of nerves. -/
@[expose] def ringChange (a : SimplexCategory) : D.rings.obj a →+* D'.rings.obj a :=
  ((toUnder P (ULift.down (affineModel x)).left).map (α.app a)).right.hom.toRingHom

theorem ringChange_natural {a b : SimplexCategory} (θ : a ⟶ b) (z : D.rings.obj a) :
    ringChange α b ((D.rings.map θ).hom z) = (D'.rings.map θ).hom (ringChange α a z) := by
  let U := toUnder P (ULift.down (affineModel x)).left
  have h := congrArg (fun g => (U.map g).right.hom) (α.naturality θ)
  have h₁ := Prism.Hom.comp_apply (U.map (α.app b)).right.hom
    (U.map ((siteNerve x D).map θ)).right.hom z
  have h₂ := Prism.Hom.comp_apply
    (U.map ((siteNerve x' D' ⋙ (siteMap f.down.left).op).map θ)).right.hom (U.map (α.app a)).right.hom z
  exact (h₁.symm.trans (congrArg (fun g => g.toRingHom z) h)).trans h₂

theorem ringChange_base (a : SimplexCategory) (s : ULift.{u+1} P.obj.carrier) :
    ringChange α a (baseMap a s) = baseMap a s :=
  (Prism.Hom.comp_apply _ _ s.down).symm.trans (congrArg (fun g : P ⟶ _ => g.hom.toRingHom s.down)
    (Under.w ((toUnder P (ULift.down (affineModel x)).left).map (α.app a))))

theorem ringChange_frob (a : SimplexCategory) (z : D.rings.obj a) :
    ringChange α a (@DeltaRing.frobenius p.val _ _ _ (D.point a).delta z) =
      @DeltaRing.frobenius p.val _ _ _ (D'.point a).delta (ringChange α a z) :=
  ((toUnder P (ULift.down (affineModel x)).left).map (α.app a)).right.hom.map_frobenius z

/-- The map of the tests of `X` underlying a map of nerves. -/
@[expose] def chartTests : siteNerve x D ⋙ modelTests P X (affineModel x) ⟶
    siteNerve x' D' ⋙ modelTests P X (affineModel x') :=
  NearbyRoof.testMap (modelTests P X (affineModel x)) (modelTests P X (affineModel x'))
    (siteMap f.down.left).op α (modelTriangle X f)

theorem chartTests_eq : chartTests α = NearbyRoof.testMap (modelTests P X (affineModel x))
    (modelTests P X (affineModel x')) (siteMap f.down.left).op α (modelTriangle X f) := rfl

/-- The map of nerves over `X` acts on the structure presheaf by the maps of Čech–Alexander rings. -/
theorem testMap_structure (a : SimplexCategory) (z : D.rings.obj a) :
    (deltaPre P X).map ((chartTests α).app a) (structureEquiv x D a z) =
      structureEquiv x' D' a (ringChange α a z) := by
  rw [chartTests_eq]
  exact testMap_up f α a z

end Rings

section Laurent

variable {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen) (E' : RelativeLaurent D' o.gen)

/-- A ring homomorphism from a Laurent ring is determined by the Čech–Alexander ring. -/
theorem laurent_hom_ext {e : P.obj.carrier} (E : RelativeLaurent D e) (a : SimplexCategory) {S : Type*}
    [CommRing S] {g g' : E.rings.obj a →+* S} (h : ∀ z, g (E.loc a z) = g' (E.loc a z)) : g = g' := by
  let _ := (E.loc a).toAlgebra
  have := E.localizes a
  exact IsLocalization.ringHom_ext (Submonoid.closure (Set.range fun n : ℕ =>
    algebraMap P.obj.carrier (D.rings.obj a) ((DeltaRing.frobenius p.val P.obj.carrier)^[n] e)))
      (RingHom.ext h)

private theorem exists_laurentMap {e : P.obj.carrier} (E : RelativeLaurent D e) (E' : RelativeLaurent D' e)
    (a : SimplexCategory) : ∃ g : E.rings.obj a →+* E'.rings.obj a,
      ∀ z, g (E.loc a z) = E'.loc a (ringChange α a z) := by
  let _ := (E.loc a).toAlgebra
  have := E.localizes a
  let W := Submonoid.closure (Set.range fun n : ℕ =>
    algebraMap P.obj.carrier (D.rings.obj a) ((DeltaRing.frobenius p.val P.obj.carrier)^[n] e))
  have hW : W ≤ (IsUnit.submonoid (E'.rings.obj a)).comap ((E'.loc a).comp (ringChange α a)) := by
    rw [Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    have h := (isFraction E' a).isUnit
      ⟨ULift.up ((DeltaRing.frobenius p.val P.obj.carrier)^[n] e), Submonoid.subset_closure ⟨n, rfl⟩⟩
    exact (congrArg (fun t => IsUnit (E'.loc a t)) (ringChange_base α a _)).mpr h
  exact ⟨IsLocalization.lift (M := W) fun y => hW y.2, fun z => IsLocalization.lift_eq _ z⟩

/-- The map of Laurent rings in one degree. -/
def laurentMap {e : P.obj.carrier} (E : RelativeLaurent D e) (E' : RelativeLaurent D' e)
    (a : SimplexCategory) : E.rings.obj a →+* E'.rings.obj a := (exists_laurentMap α E E' a).choose

theorem laurentMap_loc {e : P.obj.carrier} (E : RelativeLaurent D e) (E' : RelativeLaurent D' e)
    (a : SimplexCategory) (z : D.rings.obj a) :
    laurentMap α E E' a (E.loc a z) = E'.loc a (ringChange α a z) :=
  (exists_laurentMap α E E' a).choose_spec z

/-- The map of Laurent rings induced by a map of nerves. -/
@[expose] def laurentChange {e : P.obj.carrier} (E : RelativeLaurent D e) (E' : RelativeLaurent D' e) :
    E.rings ⟶ E'.rings where
  app a := CommRingCat.ofHom (laurentMap α E E' a)
  naturality a b θ := by
    apply CommRingCat.hom_ext
    refine laurent_hom_ext E a fun z => ?_
    change laurentMap α E E' b ((E.rings.map θ).hom (E.loc a z)) =
      (E'.rings.map θ).hom (laurentMap α E E' a (E.loc a z))
    rw [E.natural, laurentMap_loc, laurentMap_loc, E'.natural, ringChange_natural]

theorem laurentChange_frob {e : P.obj.carrier} (E : RelativeLaurent D e) (E' : RelativeLaurent D' e) :
    E.frob ≫ laurentChange α E E' = laurentChange α E E' ≫ E'.frob := by
  refine NatTrans.ext (funext fun a => CommRingCat.hom_ext (laurent_hom_ext E a fun z => ?_))
  change laurentMap α E E' a ((E.frob.app a).hom (E.loc a z)) =
    (E'.frob.app a).hom (laurentMap α E E' a (E.loc a z))
  rw [E.frob_loc, laurentMap_loc, laurentMap_loc, E'.frob_loc, ringChange_frob]

/-- The comparison of fractions commutes with maps of affine charts. -/
theorem laurentFraction_change (a : SimplexCategory) (y : E.rings.obj a) :
    laurentFraction x' E' a (laurentMap α E E' a y) =
      (additiveLocalization (denominators P)).map ((deltaPre P X).map ((chartTests α).app a))
        (laurentFraction x E a y) := by
  obtain ⟨z, s, h⟩ := (isFraction E a).surj y
  have h' : E'.loc a (baseMap a s) * laurentMap α E E' a y = E'.loc a (ringChange α a z) := by
    rw [← ringChange_base α a s, ← laurentMap_loc α E E', ← laurentMap_loc α E E', ← map_mul, h]
  rw [laurentFraction_eq x E a s h, laurentFraction_eq x' E' a s h', ← testMap_structure α a z]
  exact (additiveLocalization_mk (denominators P) _ (structureEquiv x D a z) _).symm

/-- The map of the additive groups of the Laurent rings. -/
@[expose] def laurentGroupsChange : laurentGroups E ⟶ laurentGroups E' :=
  Functor.whiskerRight (Functor.whiskerRight (laurentChange α E E')
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}))
      AddCommGrpCat.uliftFunctor.{u+1, u}

theorem laurentToPre_change : laurentGroupsChange α E E' ≫ laurentToPre x' E' = laurentToPre x E ≫
    Functor.whiskerRight (Functor.whiskerRight (chartTests α) (deltaPre P X))
        (additiveLocalization (denominators P)) :=
  NatTrans.ext (funext fun a => AddCommGrpCat.ext fun y => laurentFraction_change α E E' a y.down)

theorem diagramUnit_change : Functor.whiskerRight (Functor.whiskerRight (chartTests α) (deltaPre P X))
      (additiveLocalization (denominators P)) ≫ diagramUnit x' D' =
    diagramUnit x D ≫ Functor.whiskerRight (Functor.whiskerRight (chartTests α) (deltaO P X).obj)
      (additiveLocalization (denominators P)) :=
  NatTrans.ext (funext fun _ => ((additiveLocalization (denominators P)).map_comp _ _).symm.trans
    ((congrArg (additiveLocalization (denominators P)).map
      ((toSheafify (flatTopology P X) (deltaPre P X)).naturality _)).trans
        ((additiveLocalization (denominators P)).map_comp _ _)))

/-- The comparison of the Laurent rings with the localized structure sheaf commutes with maps of
affine charts. -/
theorem laurentToSheaf_change : laurentGroupsChange α E E' ≫ laurentToSheaf x' E' = laurentToSheaf x E ≫
    Functor.whiskerRight (Functor.whiskerRight (chartTests α) (deltaO P X).obj)
        (additiveLocalization (denominators P)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (laurentToPre_change α E E')).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (diagramUnit_change α)).trans
    (Category.assoc _ _ _).symm)

end Laurent

end Masullo.Foundations.PrismaticSite.NearbyLaurent
