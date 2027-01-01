import FastLDMI.TS2.Refill.Divide

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

open Recursive Oracle
variable {P : Strip.Rig (Fin m) (Labels m)}
    {A : Matrix (Fin m) (Fin m) K} {g : Fin m → K}

def deck (D : Finset (Fin m)) (i : Fin m) := (insert i D).disjSum (insert i D)

def bit (a : Axis (Fin m)) (D : Finset (Fin m)) (i j : Fin m) := do
  let b ← Pulse.equal a j i
  let f ← Pulse.bit D j
  Pulse.either b f

theorem bit_val (a : Axis (Fin m)) (D : Finset (Fin m)) (i j : Fin m) :
    (bit a D i j).val ↔ j ∈ insert i D := by
  simp [bit,Pulse.equal,Pulse.bit,Pulse.either_val]

def query (P : Strip.Rig (Fin m) (Labels m)) (D : Finset (Fin m)) :=
  tab P.d fun i => Pulse.mask P.u fun j => Pulse.view j (bit P.d D i) (bit P.d D i)

theorem query_val (P : Strip.Rig (Fin m) (Labels m)) (D : Finset (Fin m)) :
    (query P D).val = deck D := by
  ext i (j|j) <;> simp [query,tab_val,Pulse.mask_val,Pulse.view,bit_val,deck]

theorem query_time (P : Strip.Rig (Fin m) (Labels m)) (D : Finset (Fin m)) :
    (query P D).time ≤ 4+m*(8+2*m*18) := by
  have t (i j) : (bit P.d D i j).time = 11 := by
    simp [bit,Pulse.equal,Pulse.bit,Pulse.either,test_time]
  refine (tab_le P.d (n:=4+P.u.len*18) ?_).trans ?_
  · intro i
    apply Pulse.mask_le (n:=14)
    rintro (j|j) <;> change 3+(bit P.d D i j).time ≤ 14 <;> rw [t]
  simp only [Axis.length_eq,Fintype.card_fin,Recursive.Labels,Fintype.card_sum]
  linarith

def find (P : Strip.Rig (Fin m) (Labels m)) (t : Fin m → Fin m)
    (A : Matrix (Fin m) (Fin m) K) (g : Fin m → K) (D : Finset (Fin m)) := do
  let Z ← duplicate P.u t A g
  let B ← Pulse.fst Z
  let f ← Pulse.snd Z
  let Q ← query P D
  gather P P.d t B f Q

theorem find_ok (c : Strip.Limit P K N C) (h : t.Total A g) (D : Finset (Fin m)) :
    let Z := find P t.hub A g D
    Responds t A g D (Matrix.of Z.val) ∧ Z.time ≤ (Strip.rate C P.l+300)*N^2*P.T := by
  have p := query_time P D
  have q := duplicate_time P.u t.hub A g
  have j := plain_time P.u
  have m₀ : m ≤ N := by simpa using (Strip.dimension P.δ).le.trans c.rows
  have u : P.u.len ≤ N := (Strip.axis P.u P.α).le.trans c.axes
  have whole' (i) : Whole (home m) (deck D i) := whole (insert i D)
  obtain ⟨z,b⟩ := Strip.bounded c whole' (clean (Projection.legal h)) (g ∘ Star.pointer t.hub)
  let R := (Strip.sweep P (home m) (t.pair A) (deck D) (g ∘ Star.pointer t.hub)).val
  have x := pushAll_time P.d P.d t.hub R
  simp only [find,gather,bind_val,bind_time,duplicate_val,query_val,plain_val,Pulse.fst,Pulse.snd]
  constructor
  · intro i y
    rw [Slots.Success]
    change KernelTest _ (deck D i) _ _ ↔ y ⬝ᵥ (scatter P.d t.hub (R i)).val ≠ 0
    rw [(z i).1,scatter_dot]
  unfold R at x
  rw [Axis.length_eq,Fintype.card_fin] at x
  have l := Nat.le_mul_of_pos_right (N^2) c.pos
  have v : N ≤ N^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ c.positive
  have := c.positive
  linarith [Nat.mul_le_mul u u,Nat.mul_le_mul m₀ m₀]

end Refill

end
end FastLDMI.TS2
