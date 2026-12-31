import Rank2.Device.File.Parameters
import Rank2.Device.Main.Build

/-! The short and long calls, rank inspection and front end. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace Rank2.Device.File
variable {X Y : Type} [Codec X] [Codec Y]

instance : Codec Batch.Table :=
  via (fun x => (x.matrix,x.radix))
    (fun b h => ⟨b.1,b.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.ok)⟩)
    (fun _ => rfl)

instance : Codec (Batch.Kit X) :=
  via (fun x => (x.warm,x.solve,x.merge))
    (fun b _ => ⟨b.1,b.2.1,b.2.2⟩)
    (fun _ => rfl)

instance {f : X → Boundary} : Codec (Batch.Recipe f) :=
  via (fun x => (x.key,x.Q,x.l,x.merge))
    (fun b h => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.valid)⟩)
    (fun _ => rfl)

instance : Codec (Pivot.Reader X) :=
  via (fun x => (x.op,x.B,x.k))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.hk)⟩)
    (fun _ => rfl)

instance : Codec (Pivot.Panel X Y) :=
  via (fun x => (x.first,x.second,x.test,x.T,x.i))
    (fun b h => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.hi)⟩)
    (fun _ => rfl)

instance {u : X → Station} {v : Y → Boundary} : Codec (Pivot.Recipe u v) :=
  via (fun x => (x.panel,x.B,x.Q,x.l,x.R,x.η))
    (fun b h => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,
      b.2.2.2.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.proof)⟩)
    (fun _ => rfl)

instance {mk : X → Resources} : Codec (Search mk) :=
  via (fun x => (x.initial,x.localStage,x.finish))
    (fun b _ => ⟨b.1,b.2.1,b.2.2⟩)
    (fun _ => rfl)

instance {mk : X → Resources} : Codec (Pair mk) :=
  via (fun x => (x.search,x.restart,x.grid,x.rank))
    (fun b _ => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2⟩)
    (fun _ => rfl)

instance : Codec Source :=
  via (fun x => (x.outer,x.passes))
    (fun b _ => ⟨b.1,b.2⟩)
    (fun _ => rfl)

end Rank2.Device.File
