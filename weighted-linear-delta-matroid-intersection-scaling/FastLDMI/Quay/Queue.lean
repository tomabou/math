import FastLDMI.Quay.Masks

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Quay
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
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


def pairUp (x : Fin a × Fin a) := do
  let i ← Pulse.fst x
  let j ← Pulse.snd x
  Pulse.join (seat i) (seat j)

def queue (T : List (Fin a × Fin a)) := Pulse.roll T pairUp [] Pulse.cons

theorem queue_ok (T : List (Fin a × Fin a)) :
    (queue T).val = T.map pair ∧ (queue T).time ≤ 30*(T.length+1) := by
  constructor
  · rw [queue,Pulse.roll_val]
    induction T with
    | nil => rfl
    | cons i T ih => rw [List.foldr_cons,List.map_cons,ih];rfl
  exact (Pulse.roll_le _ _ _ (n:=10) (m:=5) (fun _ => le_rfl)
    (fun _ _ => le_rfl)).trans (by omega)

def parade (n : ℕ) (l : List V) : Pulse (List (Stop V n)) := do
  let t ← Pulse.roll l (fun i => Pulse.ref (Sum.inr i : Stop V n)) [] Pulse.cons
  Pulse.roll (List.finRange n) (fun i => Pulse.ref (Sum.inl i)) t Pulse.cons

omit [Fintype V] [DecidableEq V] in
theorem parade_ok (n : ℕ) (l : List V) :
    (parade n l).val = Atoll.line n l ∧
    (parade n l).time ≤ 15*(l.length+n+1) := by
  let R := fun i : V => Pulse.ref (Sum.inr i : Stop V n)
  let L := fun i : Fin n => Pulse.ref (Sum.inl i : Stop V n)
  have s : (Pulse.roll l R [] Pulse.cons).val = l.map Sum.inr := by
    rw [Pulse.roll_val]
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons,List.map_cons,ih];rfl
  unfold parade
  constructor
  · rw [Pulse.bind_val,s,Pulse.roll_val,Atoll.line]
    induction List.finRange n with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons,List.map_cons,List.cons_append,ih];rfl
  have v := Pulse.roll_le l (p:=R) [] Pulse.cons (n:=1) (m:=5) (fun _ => le_rfl)
    (fun _ _ => le_rfl)
  have u := Pulse.roll_le (List.finRange n) (p:=L) (l.map Sum.inr) Pulse.cons (n:=1)
    (m:=5) (fun _ => le_rfl) (fun _ _ => le_rfl)
  rw [List.length_finRange] at u
  rw [Pulse.bind_time,s]
  exact (Nat.add_le_add (Nat.add_le_add_right v 1) u).trans (by omega)


end
end FastLDMI.Quay
