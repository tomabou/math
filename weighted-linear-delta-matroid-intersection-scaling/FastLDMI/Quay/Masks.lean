import FastLDMI.Quay.Board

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


def included (s : Finset (Fin a)) (j : Seat a) := do
  let r ← Pulse.restrict a j.val
  Pulse.cases r (fun _ => Pulse.equal (row a) j (hub a)) (Pulse.bit s)

def reserve (s : Finset (Fin a)) := Pulse.mask (row a) (included s)

theorem reserve_ok (s : Finset (Fin a)) :
    (reserve s).val = slots s ∧ (reserve s).time ≤ 50*(a+1) := by
  constructor
  · ext i
    rw [reserve,Pulse.mask_val,Axis.mem_bits]
    simp only [included,Pulse.bind_val,Pulse.restrict_val]
    rcases Basin.split i with ⟨j,rfl⟩|rfl|rfl
    · rw [dif_pos (show (seat j).val < a from j.isLt)]
      change decide (j ∈ s) = true ↔ seat j ∈ Basin.slots s
      simp [Basin.slots,(seat_lt j).ne,strict.injective.eq_iff]
    · rw [dif_neg (show ¬ (hub a).val < a by exact lt_irrefl _)]
      simp [Pulse.cases,Pulse.equal,Basin.slots]
    rw [dif_neg (show ¬ (gap a).val < a by simp [gap])]
    have z : gap a ∉ slots s := fun k => (mem_erase.mp (room _ k)).1 rfl
    simp [Pulse.cases,Pulse.equal,z,(hub_lt a).ne']
  refine (Pulse.mask_le _ (n:=14) (fun i => ?_)).trans ?_
  · simp only [included,Pulse.bind_time,Pulse.restrict_time,Pulse.restrict_val]
    split <;> rfl
  rw [Axis.length_eq,Fintype.card_fin];omega

def lane (o : Many.Extended.Reply V K) (i : Stop V n) :=
  Pulse.view i (fun j => do
    let m ← Pulse.ref o.omitColumn
    let b ← Pulse.read m j.val
    Pulse.xor b true) (fun _ => Pulse.ref true)

def lanes (d : Axis V) (n : ℕ) (o : Many.Extended.Reply V K) :=
  Pulse.tab (axis d n) (lane o)

omit [DecidableEq V] [Field K] [DecidableEq K] in
theorem lanes_ok (d : Axis V) (n : ℕ) (o : Many.Extended.Reply V K) :
    (lanes d n o).val = Basin.visible o ∧
    (lanes d n o).time ≤ 20*(n+d.len+1) := by
  constructor
  · funext e
    cases e with
    | inl j =>
      change decide (o.omitColumn j.val ≠ true) = !o.omitColumn j.val
      cases o.omitColumn j.val <;> rfl
    | inr => rfl
  refine (Pulse.tab_le _ (n:=12) (fun i => ?_)).trans ?_
  · cases i
    · exact le_rfl
    exact show 4 ≤ 12 by decide
  rw [axis_size];omega


end
end FastLDMI.Quay
