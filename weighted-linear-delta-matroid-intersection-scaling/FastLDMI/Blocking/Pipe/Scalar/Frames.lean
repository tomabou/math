import FastLDMI.Blocking.Pipe.Scalar.World

/-! Explicit field loads and constructor writes. These fixed structural operations never traverse an array or invoke a user-supplied function. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

/-- A pair stores references or scalar slots, so unpacking a right-nested
tuple of r arguments takes r-1 pairs of loads. Constructing the target
record takes r stores, one header and a tag for a sum constructor. -/
inductive FrameOp (w : Zone I X K) : {D E : Type} → ℕ → (D → E) → Type 1 where
  | unit {P} : FrameOp w 1 (fun _ : P => ())
  | bid_token {D} : FrameOp w 1 (fun q : Bid D I K => q.token)
  | bid_x {D} : FrameOp w 1 (fun q : Bid D I K => q.x)
  | bid_y {D} : FrameOp w 1 (fun q : Bid D I K => q.y)
  | bid {D} : FrameOp w 8 (fun q : D × (I → K) × (I → K) =>
    (Bid.mk q.1 q.2.1 q.2.2 : Bid D I K))
  | pulse_message {P} : FrameOp w 1 (fun q : Pulse I P => q.message)
  | pulse_column {P} : FrameOp w 1 (fun q : Pulse I P => q.column)
  | pulse_whole {P} : FrameOp w 1 (fun q : Pulse I P => q.whole)
  | pulse {P} : FrameOp w 8 (fun q : Option P × Option I × Bool =>
      (Pulse.mk q.1 q.2.1 q.2.2 : Pulse I P))
  | lane_l : FrameOp w 1 (fun q : Lane I K => q.l)
  | lane_x : FrameOp w 1 (fun q : Lane I K => q.x)
  | lane_r : FrameOp w 1 (fun q : Lane I K => q.r)
  | lane_j : FrameOp w 1 (fun q : Lane I K => q.j)
  | lane : FrameOp w 11 (fun q : Finset I × (I → K) × Finset I × I =>
    (Lane.mk q.1 q.2.1 q.2.2.1 q.2.2.2 : Lane I K))
  | packet_a : FrameOp w 1 (fun q : Packet I X K => q.a)
  | packet_b : FrameOp w 1 (fun q : Packet I X K => q.b)
  | packet_x : FrameOp w 1 (fun q : Packet I X K => q.x)
  | packet_y : FrameOp w 1 (fun q : Packet I X K => q.y)
  | packet : FrameOp w 11 (fun q : X × X × (I → K) × (I → K) =>
    (Packet.mk q.1 q.2.1 q.2.2.1 q.2.2.2 : Packet I X K))
  | tape_book : FrameOp w 1 (fun q : Tape X I K ℕ => q.book)
  | tape_listed : FrameOp w 1 (fun q : Tape X I K ℕ => q.listed)
  | tape_child : FrameOp w 1 (fun q : Tape X I K ℕ => q.child)
  | tape_spare : FrameOp w 1 (fun q : Tape X I K ℕ => q.spare)
  | tape : FrameOp w 11 (fun q : Memo X I K × Finset X × ℕ × List X =>
    (Tape.mk q.1 q.2.1 q.2.2.1 q.2.2.2 : Tape X I K ℕ))
  | memo_used : FrameOp w 1 (fun q : Memo X I K => q.used)
  | memo_val : FrameOp w 1 (fun q : Memo X I K => q.val)
  | memo_key : FrameOp w 1 (fun q : Memo X I K => q.key)
  | memo_mask : FrameOp w 1 (fun q : Memo X I K => q.mask)
  | memo : FrameOp w 11 (fun q : Finset X × (X → I → K) × (X → X) × (X → Finset I) =>
    (Memo.mk q.1 q.2.1 q.2.2.1 q.2.2.2 : Memo X I K))
  | task_φ : FrameOp w 1 (fun q : TaskB I X K => q.φ)
  | task_face : FrameOp w 1 (fun q : TaskB I X K => q.face)
  | task_tail : FrameOp w 1 (fun q : TaskB I X K => q.tail)
  | task : FrameOp w 8 (fun q : (I → I) × Face I X K × TrailB I X K =>
    (TaskB.mk q.1 q.2.1 q.2.2 : TaskB I X K))
  | mail_number : FrameOp w 1 (fun q : Mail X I K => q.number)
  | mail_tag : FrameOp w 1 (fun q : Mail X I K => q.tag)
  | mail_anchor : FrameOp w 1 (fun q : Mail X I K => q.anchor)
  | mail_x : FrameOp w 1 (fun q : Mail X I K => q.x)
  | mail_y : FrameOp w 1 (fun q : Mail X I K => q.y)
  | mail : FrameOp w 14 (fun q : ℕ × Option X × X × (I → K) × (I → K) =>
    (Mail.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 : Mail X I K))
  | bill_ticks : FrameOp w 1 (fun q : Spool.Bill I => q.ticks)
  | bill_full : FrameOp w 1 (fun q : Spool.Bill I => q.full)
  | bill_columns : FrameOp w 1 (fun q : Spool.Bill I => q.columns)
  | bill : FrameOp w 8 (fun q : ℕ × ℕ × Finset I =>
    (Spool.Bill.mk q.1 q.2.1 q.2.2 : Spool.Bill I))
  | face_root : FrameOp w 3 (fun q : Packet I X K =>
    (Face.root q : Face I X K))
  | face_inner : FrameOp w 6 (fun q : Lane I K × X =>
    (Face.inner q.1 q.2 : Face I X K))
  | trail_stop {D} : FrameOp w 1 (fun _ : D => (TrailB.stop : TrailB I X K))
  | trail_first : FrameOp w 12 (fun q : Face I X K × I × Option (X × X) × TrailB I X K =>
    (TrailB.first q.1 q.2.1 q.2.2.1 q.2.2.2 : TrailB I X K))
  | trail_second : FrameOp w 15 (fun q : Face I X K × I × Option (X × X) × Finset I × TrailB I X K =>
    (TrailB.second q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 : TrailB I X K))
  | hook_stop {D} : FrameOp w 1 (fun _ : D => (Hook.stop : Hook I X K))
  | hook_tie : FrameOp w 9 (fun q : X × X × Hook I X K =>
    (Hook.tie q.1 q.2.1 q.2.2 : Hook I X K))
  | hook_resume : FrameOp w 12 (fun q : X × Option X × (I → K) × Hook I X K =>
    (Hook.resume q.1 q.2.1 q.2.2.1 q.2.2.2 : Hook I X K))
  | ctxt_stop {D} : FrameOp w 1 (fun _ : D => (ContextA.stop : ContextA I K))
  | ctxt_root : FrameOp w 9 (fun q : (I → K) × (I → K) × I =>
    (ContextA.root q.1 q.2.1 q.2.2 : ContextA I K))
  | ctxt_left : FrameOp w 9 (fun q : Lane I K × I × ContextA I K =>
    (ContextA.left q.1 q.2.1 q.2.2 : ContextA I K))
  | ctxt_right : FrameOp w 6 (fun q : Lane I K × ContextA I K =>
    (ContextA.right q.1 q.2 : ContextA I K))
  | fore_idle : FrameOp w 6 (fun q : (I → I) × (X → X) =>
    (Front.idle q.1 q.2 : Front I X K))
  | fore_notify : FrameOp w 9 (fun q : (I → I) × (X → X) × Packet I X K =>
    (Front.notify q.1 q.2.1 q.2.2 : Front I X K))
  | fore_root : FrameOp w 12 (fun q : (I → I) × (X → X) × (I → K) × (I → K) =>
    (Front.root q.1 q.2.1 q.2.2.1 q.2.2.2 : Front I X K))
  | fore_look : FrameOp w 12 (fun q : (I → I) × (X → X) × Lane I K × ContextA I K =>
    (Front.look q.1 q.2.1 q.2.2.1 q.2.2.2 : Front I X K))
  | fore_back : FrameOp w 12 (fun q : (I → I) × (X → X) × Finset I × ContextA I K =>
    (Front.back q.1 q.2.1 q.2.2.1 q.2.2.2 : Front I X K))
  | chit_item : FrameOp w 6 (fun q : Packet I X K × Bool =>
    (Chit.item q.1 q.2 : Chit I X K))
  | chit_leaf {D} : FrameOp w 1 (fun _ : D => (Chit.leaf : Chit I X K))
  | chit_fork : FrameOp w 3 (fun q : I =>
    (Chit.fork q : Chit I X K))
  | cur_idle : FrameOp w 6 (fun q : (I → I) × ActiveTape X I K =>
    (Cursor.idle q.1 q.2 : Cursor I X K))
  | cur_start : FrameOp w 6 (fun q : TaskB I X K × ActiveTape X I K =>
    (Cursor.start q.1 q.2 : Cursor I X K))
  | cur_read : FrameOp w 6 (fun q : TaskB I X K × ActiveTape X I K =>
    (Cursor.read q.1 q.2 : Cursor I X K))
  | cur_branch : FrameOp w 9 (fun q : TaskB I X K × ActiveTape X I K × I =>
    (Cursor.branch q.1 q.2.1 q.2.2 : Cursor I X K))
  | cur_bottom : FrameOp w 6 (fun q : TaskB I X K × ActiveTape X I K =>
    (Cursor.bottom q.1 q.2 : Cursor I X K))
  | cur_flat : FrameOp w 12 (fun q : TaskB I X K × ActiveTape X I K × X × X =>
    (Cursor.flat q.1 q.2.1 q.2.2.1 q.2.2.2 : Cursor I X K))
  | cur_walk : FrameOp w 21 (fun q : TaskB I X K × ActiveTape X I K × Bool × X × Option X × (I → K) × Hook I X K =>
    (Cursor.walk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 : Cursor I X K))
  | cur_pop : FrameOp w 15 (fun q : TaskB I X K × ActiveTape X I K × Bool × X × Hook I X K =>
    (Cursor.pop q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 : Cursor I X K))
  | cur_swallow : FrameOp w 12 (fun q : TaskB I X K × ActiveTape X I K × ℕ × Finset I =>
    (Cursor.swallow q.1 q.2.1 q.2.2.1 q.2.2.2 : Cursor I X K))
  | cur_confirm : FrameOp w 9 (fun q : TaskB I X K × ActiveTape X I K × Finset I =>
    (Cursor.confirm q.1 q.2.1 q.2.2 : Cursor I X K))
  | cur_back : FrameOp w 12 (fun q : (I → I) × ActiveTape X I K × TrailB I X K × Finset I =>
    (Cursor.back q.1 q.2.1 q.2.2.1 q.2.2.2 : Cursor I X K))

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
