import Rank2.Device.File.Services

/-! The search kernels and the three phase schedules. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace Rank2.Device.File
variable {X : Type} [Codec X]

instance : Codec Assets.AtomSeed :=
  via (fun x => (x.prime,x.center))
    (fun b _ => ⟨b.1,b.2⟩)
    (fun _ => rfl)

instance : Codec Assets.Inner :=
  via (fun x => (x.first,x.second,x.focus,x.finish,x.expose,x.align))
    (fun b _ => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,
      b.2.2.2.2.2⟩)
    (fun _ => rfl)

instance : Codec Assets.Params :=
  via (fun x => (x.inner,x.merge,x.radix,x.activation,x.linear,x.feed,x.panels,x.part,x.moves,x.grid,x.width))
    (fun b h => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,
      b.2.2.2.2.2.1,b.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.2.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.merge_ok),
      (by obtain ⟨u,rfl⟩ := h;exact u.active_ok)⟩)
    (fun _ => rfl)

instance : Codec Assets.Input :=
  via (fun x => (x.params,x.η))
    (fun b h => ⟨b.1,b.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.proof)⟩)
    (fun _ => rfl)

instance : Codec Phase.Low :=
  via (fun x => (x.chips,x.L,x.layout))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.ready)⟩)
    (fun _ => rfl)

instance : Codec (Phase.Track (17/25) (91/100) (18/25)) :=
  via (fun x => (x.chips,x.L,x.layout))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.ready)⟩)
    (fun _ => rfl)

instance : Codec (Phase.Track (49/100) (41/50) (17/25)) :=
  via (fun x => (x.chips,x.L,x.layout))
    (fun b h => ⟨b.1,b.2.1,b.2.2,
      (by obtain ⟨u,rfl⟩ := h;exact u.ready)⟩)
    (fun _ => rfl)

instance : Codec (Phase.Local X) :=
  via (fun x => (x.stock,x.low))
    (fun b _ => ⟨b.1,b.2⟩)
    (fun _ => rfl)

instance : Codec (Phase.Start X) :=
  via (fun x => (x.toLocal,x.pivot))
    (fun b _ => ⟨b.1,b.2⟩)
    (fun _ => rfl)

instance : Codec (Phase.Finish X) :=
  via (fun x => (x.toStart,x.high,x.medium,x.B))
    (fun b _ => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2⟩)
    (fun _ => rfl)

end Rank2.Device.File
