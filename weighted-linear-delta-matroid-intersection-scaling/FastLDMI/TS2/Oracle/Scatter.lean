import FastLDMI.TS2.Oracle.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Oracle

open Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {m n k c l N C : ℕ} {A : PairTable m K}
    {α g : Labels m → K} {d : Finset (Fin m)} {w : Fin m → ℕ}
    {D : Finset (Labels m)} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K}

variable {h : Fin m → Fin m} {a : Axis (Fin m)} {i : Fin m} {y : Fin m → K}

def push (h : Fin m → Fin m) (α : Labels m → K) (i : Fin m) (x : Fin m → K) := do
  let j ← read h i
  let v ← read α (inl i)
  let u ← read x j
  let t ← Pulse.fadd v u
  put x j t

theorem push_val (h : Fin m → Fin m) (α : Labels m → K) (i : Fin m) (x : Fin m → K) :
    (push h α i x).val = α (inl i) • Star.unitVec K (h i) + x := by
  change Function.update x (h i) (α (inl i)+x (h i)) = _
  ext j
  by_cases c : j = h i
  · subst j;simp
  rw [Function.update_of_ne c]
  simp [c]

def scatter (a : Axis (Fin m)) (h : Fin m → Fin m) (α : Labels m → K) := do
  let z ← tab a fun i => read α (inr i)
  roll a.indices ref z (push h α)

theorem scatter_time (a : Axis (Fin m)) (h : Fin m → Fin m) (α : Labels m → K) :
    (scatter a h α).time ≤ 8+a.len*34 := by
  have x := tab_le a (p:=fun i => read α (inr i)) (n:=3) (fun _ => le_rfl)
  have t := roll_le a.indices (p:=ref) (tab a fun i => read α (inr i)).val (push h α)
    (n:=1) (m:=20) (fun _ => le_rfl) (fun _ _ => le_rfl)
  rw [scatter,bind_time]
  unfold Axis.len at *
  omega

theorem scatter_dot (a : Axis (Fin m)) (h : Fin m → Fin m) (α : Labels m → K) (y : Fin m → K) :
    y ⬝ᵥ (scatter a h α).val = (y ∘ Star.pointer h) ⬝ᵥ α := by
  let v := α ∘ inr
  have fold (L : List (Fin m)) :
      y ⬝ᵥ (roll L ref v (push h α)).val =
        (L.map (fun i => y (h i) * α (inl i))).sum + y ⬝ᵥ v := by
    induction L with
    | nil => simp [roll]
    | cons i L ih =>
      change y ⬝ᵥ (push h α i (roll L ref v (push h α)).val).val = _
      rw [push_val,dotProduct_add,ih,dotProduct_smul,smul_eq_mul,Star.dot_unit]
      simp [add_assoc,mul_comm]
  have t : a.indices.toFinset = univ := by ext; simp [a.contains]
  rw [show (scatter a h α).val = (roll a.indices ref v (push h α)).val from rfl,fold,
    ←List.sum_toFinset _ a.nodup,t]
  unfold dotProduct
  rw [Fintype.sum_sum_type]
  rfl

end Oracle

end
end FastLDMI.TS2
