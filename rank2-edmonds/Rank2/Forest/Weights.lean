import Rank2.Forest.Inspected

/-! Conditional internal screening. Its cost is the exact sum of
fees over the components reached, including the first positive
component of an ordered scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {A D : Wire} {a : A K} {b : D K} {r : Registers A s d n}
    {q : Handler m n p s.delay}

namespace Inspection

abbrev Mark (n : ℕ) (s : Lane m p) := (Fin n × Badge m p) ⊕ Visit s.Y

def weigh (j : Design m n p) (T : Assets f d m p) (r : Registers A s d n)
    (q : Handler m n p s.delay) : Select A (Mark n s) :=
  (inspect f j r q).bind fun
    | .inl t => .label (.inl t)
    | .inr o =>
      (QueueOrder.plan o j.single j.limit).bind fun ls =>
      (Inner.orderedAsk j.single r.grid (r.depot q) T.jobs s.Y ls (r.square q)).bind fun u =>
        .label (.inr ⟨o,u⟩)

def internal (f : Rates) (j : Design m n p) (Y : Memory m p) (o : Visit Y) :=
  ∑ i ∈ o.reply.seen, Inner.askFee Y.forest f.inner f.η (f.charge j) (f.part j) i

def Judge (f : Rates) (j : Design m n p) (s : Lane m p) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) :
    Mark n s → ℕ → Prop
  | .inl t, w => t.2.Valid s.Y.forest.active (Board.place C R v u) (pickRow L t.1) ∧
      w ≤ scanW f j (Fintype.card s.I)
  | .inr o, w => L*s.Y.forest.Q C (R*v) = 0 ∧ o.Valid j.single j.limit C R v u ∧
      w ≤ scanW f j (Fintype.card s.I) + internal f j s.Y o

def weightH (f : Rates) (j : Design m n p) (c d h : ℕ) :=
  max (scanH f j h) (f.innerP.eval (c+f.front j h+d+m))

theorem weighed (T : Assets f d m p) (hw : Watching f j r q g a c u h z x L C R v l) :
    Flows g (weigh j T r q) a
      (fun t b k => Judge f j s L C R v l.u t k ∧ b = a) (weightH f j c d h) := by
  have hs (i : s.Y.nodes) : Bridge.Safe (s.Y.forest.tree i) C (R*v) :=
    ⟨fun _ hi => hw.now.good.safe.prepared.kept.live _ (s.Y.cover.inside i _ hi),
      hw.now.good.safe.prepared.kept.edges i⟩
  unfold weightH weigh
  refine Flows.bind (inspected_tables hw) ?_
  rintro (t|o) x' w ⟨⟨hj,hx⟩,hw'⟩ <;> subst x'
  · exact Flows.label ⟨⟨hj,hw'.trans (Nat.le_add_right ..)⟩,rfl⟩
  have hp := QueueOrder.planned g a o j.single j.limit
  refine Flows.bind_same (Flows.weaken hp (Nat.zero_le _)) ?_
  rintro ls x' v₀ ⟨⟨hl,hx⟩,hv⟩
  subst x'
  have hf := Inner.orderedAsked T.ready hw.depot hw.view.grid.meets hw.now.profile.alphabet
    (Y:=s.Y) (single:=j.single) hs hw.square hl
  refine hf.bind_same ?_
  rintro y _ b ⟨hy,rfl,hb⟩
  have he := Nat.add_le_add (Nat.add_le_add hw' hv) hb
  rw [Nat.add_assoc w] at he
  exact Flows.label ⟨⟨hj.1,⟨hj.2,hy⟩,he⟩,rfl⟩

end Inspection
end Rank2.Forest.Epoch
