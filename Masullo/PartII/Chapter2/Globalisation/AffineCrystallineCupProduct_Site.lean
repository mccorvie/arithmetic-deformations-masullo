module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Restriction

/-! # Functions on the small crystalline site

Complete, Theorem II.2.3.2.1, pp. 166–167. The structure sheaf of the crystalline site of `Y` over
`(B, 0)` as a diagram of `B`-algebras, and the chains of objects of the site.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

/-- The `B`-algebra of functions on an object of the crystalline site over `(B, 0)`. -/
@[expose] def objectFunctions (T : GlobalCris.Object (trivialSituation g)) : CommAlgCat.{u} B :=
  letI := (crystallineScalars g T).toAlgebra
  CommAlgCat.of B T.D.B

/-- The structure sheaf of the crystalline site as a diagram of `B`-algebras. -/
@[expose] def siteFunctions :
    (GlobalCris.Object (trivialSituation g))ᵒᵖ ⥤ CommAlgCat.{u} B where
  obj T := objectFunctions g T.unop
  map {T T'} v :=
    letI := (crystallineScalars g T.unop).toAlgebra
    letI := (crystallineScalars g T'.unop).toAlgebra
    CommAlgCat.ofHom
      { v.unop.ring with
        commutes' := RingHom.congr_fun (crystallineScalars_comp g v.unop) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem siteFunctions_map_apply {T T' : (GlobalCris.Object (trivialSituation g))ᵒᵖ} (v : T ⟶ T')
    (x : T.unop.D.B) : ((siteFunctions g).map v).hom x = v.unop.ring x := by rfl

/-- The modules underlying `siteFunctions` are the sections of the sheaf `𝒪_cris` of
`B`-modules. -/
theorem coefficients_siteFunctions :
    coefficients (siteFunctions g) = crystallineModulePresheaf g := by rfl

end Masullo.PartII.Chapter2.AffineCup
