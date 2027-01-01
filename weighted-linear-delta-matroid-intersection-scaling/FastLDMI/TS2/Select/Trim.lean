import FastLDMI.TS2.Select.Paint

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

variable {L : List (Fin m)} {Y : List (Fin n)} {l₀ : Fin m → Fin n}

variable {α : MM.Seed} {M : ℕ}

def trim (a : Axis (Fin m)) (o : Axis (Fin n)) (α : MM.Seed) (N : ℕ)
    (i : Fin n) (u : Fin m) (w : Fin m → ℕ) (Q : Fin n → Finset (Labels m))
    (X : Matrix (Fin n) (Fin m) K) := do
  let c ← charge a o w Q N
  let t ← Pulse.plus N 1
  let P ← Front.choose α X c t n o.indices
  paint a u i Q X P

theorem choose (q : Front.Fit α K m C) (x : Projection.Limit s w N)
    (t : s.Total B f) (v : Batch s B f w Q X) (o : Axis (Fin n)) :
    let g := Front.choose α X (prices Q w N) (N+1) n o.indices
    Picked s B f w N Q X g.val ∧ g.time ≤ 38+N*23+n*49+(400+C)*(n+m)*m := by
  have h : o.indices.length = n := (Axis.length_eq _).trans (Fintype.card_fin _)
  have b : ∀ i ∈ o.indices, prices Q w N i < N+1 :=
    fun _ _ => Nat.lt_succ_of_le (min_le_right _ _)
  obtain ⟨a,c⟩ := Front.choose_ok q o.nodup b h.le X
  rw [show o.indices.toFinset = univ from by ext;simp [o.contains]] at a
  rw [h] at c
  exact ⟨⟨v,a,t,x⟩,by omega⟩

theorem trim_ok (q : Front.Fit α K m C) (x : Projection.Limit s w N)
    (t : s.Total B f) (v : Batch s B f w Q X) (o : Axis (Fin n)) (a : Axis (Fin m))
    (i : Fin n) (u : Fin m) (y : m ≤ M) (z : n ≤ M) :
    let g := trim a o α N i u w Q X
    Compress.Optimal s w B f univ u g.val ∧ g.time ≤ 24*N+(1300+2*C)*M^2 := by
  obtain ⟨r,c⟩ := choose q x t v o
  have b := charge_time a o w Q N
  obtain ⟨k,g⟩ := paint_ok r a u i
  simp only [trim,bind_time,bind_val,charge_val,Pulse.plus]
  refine ⟨k,?_⟩
  have h : 0 < M := q.2.1.trans_le y
  have h₁ : M ≤ M^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ h
  have h₂ := Nat.mul_le_mul z y
  have h₃ := Nat.mul_le_mul y y
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left (400+C) (Nat.add_le_add z y)) y
  linarith

end Select

end
end FastLDMI.TS2
