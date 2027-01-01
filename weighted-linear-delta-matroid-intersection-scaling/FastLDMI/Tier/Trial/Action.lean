import FastLDMI.Tier.Trial.Support

/-! # Locality is closed under the sequence of elementary actions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {I J K : Type} [DecidableEq I] [Fintype I] [Field K]
  {C D : I → Prop} {R S A M : Matrix I I K}


inductive Acts (C : I → Prop) : (Matrix I I K → Matrix I I K) → Prop where
  | add {M} (p : Supported C M) : Acts C (fun R => R+M)
  | change {M} (p : Confined C M) : Acts C (fun R => Mᵀ*R*M)
  | thenDo {f g} (a : Acts C f) (b : Acts C g) : Acts C (fun R => g (f R))

namespace Acts
variable {f : Matrix I I K → Matrix I I K} (t : Acts C f)
include t

theorem inside (e : EqualOn C R S) : EqualOn C (f R) (f S) := by
  induction t generalizing R S with
  | add u => exact e.add _
  | change u => exact e.change u
  | thenDo _ _ a b => exact b (a e)

theorem away (d : Separate D C) (e : EqualOn D R S) : EqualOn D (f R) S := by
  induction t generalizing R with
  | add u => exact e.away d u
  | change u => exact e.skip d u
  | thenDo _ _ a b => exact b (a e)

theorem hollow (h : Hollow C R) : Hollow C (f R) := by
  induction t generalizing R with
  | add u => exact h.add u
  | change u => exact h.change u
  | thenDo _ _ a b => exact b (a h)

theorem widen (g : ∀ i, C i → D i) : Acts D f := by
  induction t with
  | add p => exact .add (p.widen g)
  | change p => exact .change (p.widen g)
  | thenDo _ _ a b => exact a.thenDo b
end Acts

open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

def head (e : V ≃ Fin m) (s : Traverse.Entry V K) (w u : Fin n) (R : Grid (Fin m) (Fin n) K) :=
  match s.frame with
  | none => R + tie K (e s.item.hub) u
  | some v => (packet e s v).opened R w u

def action (e : V ≃ Fin m) (s : Traverse.Entry V K) (w u : Fin n)
    (R : Grid (Fin m) (Fin n) K) :=
  (act (Fin n) (Stream.linear e s))ᵀ * Trial.head e s w u R *
    act (Fin n) (Stream.linear e s) + Frontier.pad (Fin n) (-(contact e s))

omit [Fintype V] in
theorem head_eq (e : V ≃ Fin m) (p : Good s) (w u : Fin n) (G : Sq K (m+n)) :
    Pending.decode (applyList G (beginCode e s w u)) =
      Trial.head e s w u (Pending.decode G) := by
  unfold beginCode Trial.head
  cases b : s.frame with
  | none => exact Pending.decode_link G _ _
  | some v =>
    obtain ⟨_,_,_,_,_,y⟩ := p.receipt _ b
    exact Tier.Emit.computed y e w u G

theorem tick_eq (r : Axis V) (e : V ≃ Fin m) (p : Good s) (w u : Fin n) (G : Sq K (m+n)) :
    Pending.decode (applyList G (tick r e s w u)) =
      action e s w u (Pending.decode G) := by
  rw [tick,Pending.apply_append,Pending.apply_append,drop_exact r p,
    show ∀ Z : Sq K (m+n), applyList Z [gate n e s] =
      Instruction.apply Z (gate n e s) from fun _ => rfl,gate_exact,head_eq _ p]
  rfl

theorem turning (K : Type) [Field K] (c : C i) (d : u ∈ E) :
    Acts (active C E)
      (fun R : Grid (Fin m) (Fin n) K => relocate R i u) :=
  (Acts.change (fresh_local K c d)).thenDo (.add (tied K c d))

omit [Fintype V] in
theorem Local.head (p : Local C s e) (i : w ∈ E) (j : u ∈ E) :
    Acts (active C E) (Trial.head e s w u) := by
  unfold Trial.head
  cases b : s.frame with
  | none => exact .add (tied K p.hub j)
  | some v =>
    exact (((turning K p.hub i).thenDo (.add (padded E (p.storage v).minus))).thenDo
      (.change (lifted E (p.mixing v)))).thenDo (turning K (p.origin _ b) j)

omit [Fintype V] in
theorem Local.action (p : Local C s e) (i : w ∈ E) (j : u ∈ E) :
    Acts (active C E) (Trial.action e s w u) :=
  ((p.head i j).thenDo (.change (lifted E p.linear))).thenDo (.add (padded E p.skew.minus))

end
end FastLDMI.Tier.Trial
