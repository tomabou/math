import FastLDMI.Global.Delivery.Post

/-! # Collecting the exceptional labels and residual targets -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

def orBit (x y : Bool) := test x (fun _ => ref true) (fun _ => ref y)

theorem orBit_true (x y : Bool) : (orBit x y).val ↔ x ∨ y := by
  cases x <;> cases y <;> decide

theorem orBit_le (x y : Bool) : (orBit x y).time ≤ 3 := by cases x <;> exact le_rfl

def contains (v : Axis V) (i : V) (l : List V) := roll l (equal v i) false orBit

theorem contains_ok (v : Axis V) (i : V) (l : List V) :
    (contains v i l).val ↔ i ∈ l := by
  induction l with
  | nil => simp [contains,roll]
  | cons j l ih =>
    change (orBit (equal v i j).val (contains v i l).val).val ↔ _
    simp [orBit_true,ih,equal]

theorem contains_le (v : Axis V) (i : V) (l : List V) :
    (contains v i l).time ≤ 3+l.length*12 :=
  roll_le (n:=3) (m:=3) _ _ _ (fun _ => le_rfl) orBit_le

def moves (v : Axis V) (i : V) (l : Pack V K) :=
  roll l (fun t => do
    let a ← ref t.keys
    contains v i a) false orBit

theorem moves_ok (v : Axis V) (i : V) (l : Pack V K) :
    (moves v i l).val ↔ i ∈ scope l := by
  rw [mem_scope]
  induction l with
  | nil => simp [moves,roll,shifts]
  | cons t l ih =>
    change (orBit (contains v i t.keys).val (moves v i l).val).val ↔ i ∈ t.keys ++ shifts l
    rw [orBit_true,contains_ok,ih,List.mem_append]

theorem moves_le (v : Axis V) (i : V) (l : Pack V K) :
    (moves v i l).time ≤ 3+mass l*16 := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    change 4+(1+1+(contains v i t.keys).time)+1+(moves v i l).time+1+
      (orBit (contains v i t.keys).val (moves v i l).val).time ≤ 3+(t.width+mass l)*16
    have := orBit_le (contains v i t.keys).val (moves v i l).val
    have := contains_le v i t.keys
    unfold Stage.width
    omega

def screen (v : Axis V) (l : Pack V K) := mask v (fun i => moves v i l)

theorem screen_val (v : Axis V) (l : Pack V K) :
    (screen v l).val = scope l := by ext; simp [screen,mask_val,Axis.mem_bits,moves_ok]

theorem screen_le (v : Axis V) (l : Pack V K) :
    (screen v l).time ≤ 4+v.len*(3+mass l*16+4) :=
  mask_le v (fun i => moves_le v i l)

def others (v : Axis V) (Y G : Finset V) (s : Stage V K) :=
  mask v fun i => do
    let y ← bit Y i
    let g ← bit G i
    let a ← ref s.active
    let t ← bit a i
    test y (fun _ => test g (fun _ => ref false) (fun _ => ref t)) (fun _ => ref false)

theorem others_val (v : Axis V) (Y : Finset V) (l : Pack V K) (t : Stage V K) :
    (others v Y (scope l) t).val = rest l Y t := by
  ext i
  simp only [others,mask_val,Axis.mem_bits,bind_val,test_val,ref_val,bit,decide_eq_true_eq,
    rest,mem_inter,mem_sdiff]
  split_ifs <;> simp_all

theorem others_le (v : Axis V) (Y G : Finset V) (s : Stage V K) :
    (others v Y G s).time ≤ 4+v.len*24 := by
  refine mask_le (n:=20) v ?_
  intro i
  simp only [bind_time,test_time,ref_time,bit]
  split_ifs <;> decide

end
end FastLDMI.Global.Delivery
