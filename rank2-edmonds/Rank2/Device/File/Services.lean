import Rank2.Device.File.Atoms
import Rank2.Device.Assets.Compile
import Rank2.Device.Phase.Board

/-! Store just the numerical fields of basic arithmetic services. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace Rank2.Device.File

instance : Codec OnlineWeight.Scheme :=
  via (fun x => (x.b,x.k,x.g))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.labels),
      (by obtain ⟨u,rfl⟩ := h;exact u.guard)⟩)
    (fun _ => rfl)

instance : Codec OnlineInner.Supply :=
  via (fun x => (x.bit,x.radix,x.panel,x.clear,x.square))
    (fun b h => ⟨b.1,b.2.1,
      (by obtain ⟨u,rfl⟩ := h;exact u.valid),
      b.2.2.1,b.2.2.2.1,
      (by obtain ⟨u,rfl⟩ := h;exact u.min),
      b.2.2.2.2⟩)
    (fun _ => rfl)

instance : Codec OnlineInner.Packets.Cluster :=
  via (fun x => (x.vertex,x.prime,x.radix))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.ok)⟩)
    (fun _ => rfl)

instance : Codec OnlineInner.Align :=
  via (fun x => (x.radix,x.thin,x.square))
    (fun b h => ⟨b.1,
      (by obtain ⟨u,rfl⟩ := h;exact u.hk),
      b.2.1,b.2.2⟩)
    (fun _ => rfl)

instance : Codec OnlineDelay.Schemes :=
  via (fun x => (x.mul,x.solve))
    (fun b _ => ⟨b.1,b.2⟩)
    (fun _ => rfl)

instance : Codec OnlineExposure.Program.Engine :=
  via (fun x => (x.table,x.radix,x.panel))
    (fun b h => ⟨b.1,b.2.1,
      (by obtain ⟨u,rfl⟩ := h;exact u.min),
      b.2.2⟩)
    (fun _ => rfl)

instance : Codec OnlineSchedule.Hardware :=
  via (fun x => (x.query,x.update,x.total))
    (fun b _ => ⟨b.1,b.2.1,b.2.2⟩)
    (fun _ => rfl)

instance : Codec OnlineMeso.Pivot :=
  via (fun x => (x.Q,x.C,x.G,x.u))
    (fun b h => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.bank)⟩)
    (fun _ => rfl)

end Rank2.Device.File
