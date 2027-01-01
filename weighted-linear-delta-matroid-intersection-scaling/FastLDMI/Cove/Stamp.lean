import FastLDMI.Cove.Fetch

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Cove
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin Quay
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}

variable {S : Finset (Seat a)} {E : List (Slot V K)}


def setBit (i : V) (x : V → Bool) := Pulse.put x i true

def lists (d : Axis V) (l : List V) := do
  let z ← Pulse.tab d (fun _ => Pulse.ref false)
  let x ← Pulse.roll l Pulse.ref z setBit
  Pulse.mask d (Pulse.read x)

theorem lists_ok (d : Axis V) (l : List V) :
    (lists d l).val = l.toFinset ∧ (lists d l).time ≤ 20*(d.len+l.length+1) := by
  let z := fun _ : V => false
  have v : (Pulse.roll l Pulse.ref z setBit).val =
      fun i => decide (i ∈ l.toFinset) := by
    rw [Pulse.roll_val]
    induction l with
    | nil => simp [z]
    | cons i l ih =>
      rw [List.foldr_cons,ih]
      funext j
      by_cases a : j = i
      · subst j;simp [setBit,Pulse.put]
      simp [setBit,Pulse.put,a]
  have u := Pulse.tab_le d (p:=fun _ => Pulse.ref false) (n:=1) (fun _ => le_rfl)
  have y := Pulse.roll_le l (p:=Pulse.ref) z setBit (n:=1) (m:=4)
    (fun _ => le_rfl) (fun _ _ => le_rfl)
  have x : (Pulse.tab d (fun _ => Pulse.ref false)).val = z := rfl
  simp only [lists,Pulse.bind_time,Pulse.bind_val,x,v]
  refine ⟨?_,?_⟩
  · ext;simp [Pulse.mask_val,Pulse.read,Axis.mem_bits]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Pulse.mask_le _
    (n:=3) (fun _ => le_rfl)) _) _).trans (by omega)

def merge (d : Axis V) (s t : Finset V) := Pulse.mask d (fun i => do
  let a ← Pulse.bit s i
  let b ← Pulse.bit t i
  Pulse.either a b)

theorem merge_ok (d : Axis V) (s t : Finset V) :
    (merge d s t).val = s ∪ t ∧ (merge d s t).time ≤ 20*(d.len+1) := by
  constructor
  · ext;simp [merge,Pulse.mask_val,Axis.mem_bits,Pulse.either_val,Pulse.bit]
  refine (Pulse.mask_le _ (n:=11) (fun i => ?_)).trans (by omega)
  simp only [Pulse.bind_time,Pulse.bind_val,Pulse.bit,Pulse.either,
    Pulse.test_time,Pulse.ref_time];simp

theorem nodup_bound (d : Axis V) (h : l.Nodup) : l.length ≤ d.len := by
  rw [Axis.length_eq,←List.toFinset_card_of_nodup h];exact Finset.card_le_univ _


end
end FastLDMI.Cove
