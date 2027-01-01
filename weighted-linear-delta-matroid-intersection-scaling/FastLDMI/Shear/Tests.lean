import FastLDMI.Shear.Return

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def every (l : List V) (p : V → Pulse Bool) := roll l p true both

theorem every_val (l : List V) (p : V → Pulse Bool) :
    (every l p).val ↔ ∀ i ∈ l, (p i).val := by
  induction l with
  | nil => simp [every,roll]
  | cons j l ih =>
    change (both (p j).val (every l p).val).val ↔ _
    simp only [both_val,ih,List.forall_mem_cons]

theorem every_le (l : List V) {p : V → Pulse Bool} (h : ∀ i, (p i).time ≤ n) :
    (every l p).time ≤ 3+l.length*(n+3+6) :=
  roll_le l true both h (fun a b => by cases a <;> exact le_rfl)

def includes (l : List V) (E F : Finset V) :=
  every l fun i => do
    let a ← bit E i
    let b ← bit F i
    let p ← neg a
    either p b

def disjoint (l : List V) (E F : Finset V) :=
  every l fun i => do
    let a ← bit E i
    let b ← bit F i
    let p ← both a b
    neg p

theorem includes_val (e : D ⊆ C) (v : Axis V) (F : Finset V) :
    (includes (listing v C) D F).val ↔ D ⊆ F := by
  simp only [includes,every_val,bind_val,either_val,neg_val,bit,decide_eq_true_eq]
  constructor
  · intro g i t
    have s : i ∈ listing v C := List.mem_toFinset.mp (by rw [toFin];exact e t)
    exact (g i s).resolve_left (not_not.mpr t)
  exact fun g _ _ => or_iff_not_imp_left.mpr (fun t => g (not_not.mp t))

theorem disjoint_val (e : D ⊆ C) (v : Axis V) (F : Finset V) :
    (disjoint (listing v C) D F).val ↔ quiet D F := by
  simp only [disjoint,every_val,bind_val,both_val,neg_val,bit,decide_eq_true_eq,quiet,
    Finset.disjoint_left]
  constructor
  · intro g i a b
    exact g i (List.mem_toFinset.mp (by rw [toFin];exact e a)) ⟨a,b⟩
  exact fun g _ _ t => g t.1 t.2

theorem includes_le (l : List V) (E F : Finset V) :
    (includes l E F).time ≤ 3+l.length*(15+3+6) :=
  every_le l (fun i => by simp [bind_time,bit,Pulse.neg,either,test_time])

theorem disjoint_le (l : List V) (E F : Finset V) :
    (disjoint l E F).time ≤ 3+l.length*(15+3+6) :=
  every_le l (fun i => by simp [bind_time,bit,Pulse.neg,Pulse.both,test_time])


end
end FastLDMI.Shear
