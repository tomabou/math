import Rank2.Device.File.Codec
import Rank2.Device.Serialize.Tables

/-! The two kinds of stored tables. -/
set_option autoImplicit false
namespace Rank2.Device.File
open Serialize OnlineExposure.Program

private def fromOption {A : Type} (z : Option A) (a : Online.Guard A)
    (hz : z = some a.spec) : {x : A // x = a.spec} :=
  ⟨z.get (by simp [hz]),by subst z;rfl⟩

instance : Codec UniformMM.Config where
  put := putConfig
  read w s e := fromOption (getConfig w) s (by rw [←e,get_putConfig])

instance : Codec Catalog where
  put := putCatalog
  read w s e :=
    ⟨getCatalog w ⟨s.spec,e⟩, putCatalog_injective
      ((put_getCatalog _ _).trans e.symm)⟩

end Rank2.Device.File
