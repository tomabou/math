import FastLDMI.Basin.Main
import FastLDMI.Pulse.Index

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


def fin (a : ℕ) := (standardOrder a).axis
def row (a : ℕ) := fin (a+2)
def axis (d : Axis V) (n : ℕ) : Axis (Stop V n) := (fin n).sum d

def pay {α : Type} (x : Measured α) : Pulse α :=
  Pulse.invoke ⟨x.result,x.time⟩

@[simp] theorem pay_time {α : Type} (x : Measured α) : (pay x).time = 1+x.time := rfl
@[simp] theorem pay_val {α : Type} (x : Measured α) : (pay x).val = x.result := rfl

def extend {α : Type} (u : Fin a → α) (x y : α) (j : Seat a) := do
  let r ← Pulse.restrict a j.val
  Pulse.cases r (fun _ => do
    let h ← Pulse.equal (row a) j (hub a)
    Pulse.test h (fun _ => Pulse.ref x) (fun _ => Pulse.ref y)) (fun i => Pulse.read u i)

theorem extend_ok {α : Type} (u : Fin a → α) (x y : α) (j : Seat a) :
    (extend u x y j).val = Basin.lift u x y j ∧ (extend u x y j).time ≤ 20 := by
  simp only [extend,Pulse.bind_val,Pulse.bind_time,Pulse.restrict_val,Pulse.restrict_time]
  rcases Basin.split j with ⟨i,rfl⟩|rfl|rfl
  · rw [dif_pos (show (seat i).val < a from i.isLt),at_seat]
    exact ⟨rfl,show 7+1+(3+3) ≤ 20 by decide⟩
  · rw [dif_neg (show ¬ (hub a).val < a by exact lt_irrefl _),at_hub]
    simp [Pulse.cases,Pulse.test_val,Pulse.test_time,Pulse.equal]
  rw [dif_neg (show ¬ (gap a).val < a by simp [gap]),at_gap]
  simp [Pulse.cases,Pulse.test_val,Pulse.test_time,Pulse.equal,(hub_lt a).ne']

def longer {α : Type} (u : Fin a → α) (x y : α) := Pulse.tab (row a) (extend u x y)

theorem longer_ok {α : Type} (u : Fin a → α) (x y : α) :
    (longer u x y).val = Basin.lift u x y ∧ (longer u x y).time ≤ 60*(a+1) := by
  refine ⟨funext fun i => (extend_ok u x y i).1,?_⟩
  refine (Pulse.tab_le _ (fun i => (extend_ok u x y i).2)).trans ?_
  rw [Axis.length_eq,Fintype.card_fin];omega


end
end FastLDMI.Quay
