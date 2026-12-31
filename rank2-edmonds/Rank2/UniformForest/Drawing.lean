import Rank2.UniformForest.Packet

/-! Connect the recovered strip, the activation update, and the
complete outline computation. No propagation of an untested
monotonicity assumption through arbitrary execution paths. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}

noncomputable def draw (T : Rebuild.Task A d m p) (law : Law J)
    (v : Found J) (l : Expansion m p) :
    Flow (Both A (Expansion.Columns m p)) (fun _ : Draft.Shape J => Expansion.Columns m p) :=
  (Draft.outline J l (J.post law.proper v.val)
    ((T.pull .fst).switch .snd)).bind fun H => .send H .snd

@[macro_inline] def process (t : Activation.Desk T c b) (hd : Describes D Y)
    (v : Found J) (l : Activation.Stamp Y s (Rebuild.map f))
    (w : Notes m p) (hw : Coded (J.post law.proper v.val) w) :
    FF' (draw T law v l.view) (Packet.shape (law:=law) (s:=s) (f:=f))
      (max (c+32) 2049) (5*m+275) := by
  unfold draw
  apply either l.fresh.inside (show l.fresh.inside=true ↔
    Inside Y.forest.active l.view.region from l.ok.inside)
  · intro hi
    have hp := law.legal (L:=l.view) (J.posted law.proper v.val) hi
    refine (Outline.builder t.base.switched D w l.fresh.live hd hw l.ok.live hp).bind
      (b':=2) ?_
    intro s
    exact FF'.send (view:=Packet.shape) ⟨v,w,hw,l,hp,s⟩ EC.snd
  · intro hn
    rw [Draft.outline,dite_eq_right hn]
    exact FF'.fail.pad (by omega)

@[macro_inline] def processPosted (t : Activation.Desk T c b) (hd : Describes D Y)
    (law : Law J) (hu : Holds J u) (v : Found J)
    (l : Activation.Stamp Y s (Rebuild.map f)) :
    FF' (draw T law v l.view) (Packet.shape (law:=law) (s:=s) (f:=f))
      (max (c+32) 2049) (50*m+285) := by
  let q := fill (refresh u v.data)
  have hq := posted hu law.proper v
  exact (FF'.charge q (b:=45*m+9) ⟨hq.work,Nat.eq_zero_of_le_zero hq.peak⟩
    (process t hd v l q.val hq.val)).pad (by omega)

end Exterior
end Rank2.UniformForest
