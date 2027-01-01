import FastLDMI.TS2.Planner.Guard

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Planner

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (collect vector restrict vector_time vector_val restrict_val restrict_time cons join)
open Compress
variable {t : Twig V K} {c : V → Twig V K} {fuel : ℕ} {v : Ambient.Layout V} {g : List V}

def partitionAt (v : Ambient.Layout V) (C : Finset V) (f : V → V) (i : V) := Ambient.mask v fun j => do
  let b ← Pulse.bit C j
  let k ← read f j
  let h ← Ambient.equal v k i
  Pulse.both b h

theorem partition_ok (v : Ambient.Layout V) (C : Finset V) (f : V → V) (i : V) :
    (partitionAt v C f i).Ensures (· = part C f i) (6 + 28 * v.len) := by
  constructor
  · ext j
    simp [partitionAt,Ambient.mask_val,mem_part,Pulse.bit,Ambient.equal_val,
      Pulse.read,Pulse.both,test_val]
  apply le_trans (Ambient.mask_le v (n:=20) _)
  · omega
  intro j
  simp only [bind_time,Pulse.bit,Ambient.equal,Pulse.equal,Pulse.read,Pulse.both,test_time,ref_time]
  split <;> omega

def visit (v : Ambient.Layout V) (emit : Maker V K a) (C : Finset V) (f : V → V)
    (c : V → Twig V K) (i : V) (Q : Queue a K) := do
  let S ← partitionAt v C f i
  let t ← read c i
  emit S i t Q

def Below (P : Input V K) (C : Finset V) (x : Bed V K) (L : Matrix V V K)
    (c : V → Twig V K) :=
  ∀ i, inside C i → Real P (region (inside C) x.m (x.m i)) (x.m i) x.q L (c (x.m i))

variable {emit : Maker V K a}

theorem visit_ok (t : Correct o mode E d γ D P fuel emit) (y : ∀ i ∈ C, D i)
    (b : Below P C x L c) (u : i ∈ sons C x.m) (a₀ : (part C x.m i).card ≤ fuel)
    (v : Ambient.Layout V) (Q : Queue a K) :
    (visit v emit C x.m c i Q).Ensures
      (More Q (Sequence.Valid o mode E d γ P (part C x.m i) i x.q L))
      (100*(Fintype.card V+1)+rate V*Ledger.cost (part C x.m i)) := by
  obtain ⟨z,k⟩ := mem_sons.mp u
  have j := b i z
  rw [k,←part_def] at j
  have r := t (fun _ u => y _ (mem_part.mp u).1) a₀ j Q
  have s := partition_ok v C x.m i
  unfold visit
  apply Pulse.Ensures.mono
  · apply Pulse.fixed s.1 s.2
    apply Pulse.after_time (n:=3) le_rfl
    exact r
  rw [Ambient.length_eq]
  omega

end Planner

end
end FastLDMI.TS2
