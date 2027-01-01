import FastLDMI.Peel.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}

open Scan.Machine.Code

theorem visit_sum {α : Type} (f : α → ℕ) (r : List α) :
    visits f r = (r.map f).sum + r.length * 4 := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [visits,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem tab_sum {α : Type} (v : Axis V) (f : V → Pulse α) :
    (tab v f).time = 4 + ((∑ i, (f i).time) + v.len * 4) := by
  have e : v.indices.toFinset = univ := by ext; simp [v.contains]
  change 4 + visits (fun i => (f i).time) v.indices = _
  rw [visit_sum,← List.sum_toFinset _ v.nodup,e];rfl

def someCells (v : Axis V) (C : Finset V) (f : V → Pulse K) :=
  tab v fun i => do
    let b ← bit C i
    test b (fun _ => f i) (fun _ => ref 0)

theorem someCells_val (v : Axis V) (C : Finset V) (f : V → Pulse K) (i : V) :
    (someCells v C f).val i = if i ∈ C then (f i).val else 0 := by
  simp [someCells,tab_val,bit,test_val]

theorem someCells_le (v : Axis V) (C : Finset V) {f : V → Pulse K}
    (y : ∀ i, (f i).time ≤ n) :
    (someCells v C f).time ≤ 4 + 11*v.len + C.card*n := by
  rw [someCells,tab_sum]
  simp only [bind_time,bit,test_time,ref_time,decide_eq_true_eq]
  have b (i : V) : 3 + 1 + (2 + if i ∈ C then (f i).time else 1) ≤
      7 + (if i ∈ C then n else 0) := by
    have := y i
    split <;> omega
  have a := sum_le_sum (s:=univ) (fun i _ => b i)
  conv_rhs at a => rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,smul_eq_mul,show (univ.filter fun i => i ∈ C) = C by ext; simp] at a
  rw [v.length_eq]
  norm_num at a ⊢
  omega

end
end FastLDMI.Thaw
