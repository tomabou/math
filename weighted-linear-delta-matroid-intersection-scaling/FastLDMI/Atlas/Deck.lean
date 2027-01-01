import FastLDMI.Atlas.Slot

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}


def deck (v : Axis V) (J C : Finset V) : Finset V :=
  univ.filter fun i => J.card ≤ place v i ∧ place v i < C.card

@[simp] theorem in_deck : i ∈ deck v J C ↔ J.card ≤ place v i ∧ place v i < C.card := by
  simp [deck]

theorem deck_le (v : Axis V) (J C : Finset V) :
    (deck v J C).card ≤ C.card - J.card := by
  rw [← Nat.card_Ico]
  exact card_le_card_of_injOn (place v) (fun i a => mem_Ico.mpr (in_deck.mp a)) (place_inj v).injOn

theorem probe_in (v : Axis V) (s : J.card < C.card) (h : V) :
    probe v C h ∈ deck v J C := by
  have := place_probe v (C:=C) (card_pos.mp (by omega)) h
  rw [in_deck];omega

def interval (v : Axis V) (J C : Finset V) := do
  let k ← size v J
  let t ← size v C
  let a ← vector v.indices
  let r ← Rack.number v v.len a
  Pulse.mask v fun i => do
    let j ← read r i
    let b ← Pulse.le k j.val
    let c ← Pulse.lt j.val t
    Pulse.both b c

theorem interval_val (v : Axis V) (J C : Finset V) : (interval v J C).val = deck v J C := by
  ext i
  simp only [interval,bind_val,size_val,vector_val,mask_val,Axis.mem_bits,both_val,
    Pulse.read,Pulse.le,Pulse.lt,decide_eq_true_eq,in_deck,place]

theorem interval_le (v : Axis V) (J C : Finset V) :
    (interval v J C).time ≤ 120*(v.len+1) := by
  exact (block (size_le ..) fun _ => block (size_le ..) fun _ =>
    block (vector_time _).le fun _ => block (Rack.number_le ..) fun _ =>
    mask_le _ (n:=15) (fun _ => by
      simp only [bind_time,Pulse.read,Pulse.le,Pulse.lt,Grove.Code.both_time]
      decide)).trans (by unfold Axis.len;omega)


end
end FastLDMI.Atlas
