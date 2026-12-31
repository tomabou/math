import NR53.SparsePressHandProgram

/-! A constant-size summary with the current length included. A push writes its predecessor and updates the summary from the same scalar data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

abbrev Info (F : Type) := (ℕ × ℤ) × (ℕ × ℕ) × ℕ × ℕ × F
def zero (F : Type) [Field F] : Info F := ((0,0),(0,0),0,0,0)

def info (i : ℕ) (v : Cell F) : Info F :=
  let h := v.2.2
  ((v.1,v.2.1),(h.2.1,h.1),Pile.accumulate h i v.1 0)

def peak (x : File F) (o : ℕ) := (x.flags o).1
def length (x : File F) (o : ℕ) := (x.flags o).2.2.2.1
def delta (x : File F) (o i : ℕ) :=
  x.vectors o i - if decide (i = peak x o) then 1 else 0

def jump (i j m last : ℕ) (gain : ℤ) (sum : ℕ) (f : F) (v : Info F) : Info F :=
  ((j,if decide (i = j) then v.1.2+gain else v.1.2-gain),
    (v.2.1.1+m,last),v.2.2.1+sum,v.2.2.2.1+(if i = j then sum else 0),v.2.2.2.2+f)

def append (x : File F) (i o : ℕ) (v : Info F) : Info F :=
  jump i (peak x o) 1 (length x o).toNat (length x o) (length x o).toNat (delta x o i) v

def frame (x : File F) (i o : ℕ) (v : Info F) : FrameAt F :=
  (v.2.1.2,v.1.1,delta x o i,x.data o,v.2.2.1,v.2.2.2.1,v.2.2.2.2+delta x o i)

theorem push (y : (x.flags o).2.2.2.2 i = true) (v : Cell F) :
    info i (x.write i o v) = append x i o (info i v) := by
  simp only [info,File.write,y,↓reduceIte,append,jump,delta,length,peak]
  simp only [Pile.add,Pile.accumulate,Pile.prefixAt,Nat.succ_ne_zero,↓reduceIte,
    Nat.add_sub_cancel,store_same,add_zero]
  all_goals rfl

theorem frame_at (y : (x.flags o).2.2.2.2 i = true) (v : Cell F) :
    (x.write i o v).2.2.2.2 v.2.2.2.1 = frame x i o (info i v) := by
  simp only [File.write,y,↓reduceIte,Pile.add,store_same,frame,info,delta,peak,Pile.accumulate,add_zero]
  all_goals rfl

def state (x : File F) (i o : ℕ) := info i (x.cell i o)

theorem state_add (y : (x.flags o).2.2.2.2 i = true) :
    state x i (o+1) = append x i o (state x i o) := push y _

theorem state_skip (y : (x.flags o).2.2.2.2 i ≠ true) :
    state x i (o+1) = state x i o := by
  change info i (x.write i o (x.cell i o)) = _
  rw [File.write,ite_eq_right y]
  rfl

/-! Two cumulative lengths give the signed price and absolute stack deltas of a whole interval. -/
abbrev Totals := Mem (ℤ × ℕ)

def advance (x : File F) (o : ℕ) (y : Totals) : Totals :=
  store y (o+1) ((y o).1+length x o,(y o).2+(length x o).toNat)

def trace (x : File F) := scan (fun _ => ((0:ℤ),0)) (advance x)
def totals (x : File F) := trace x x.count

theorem previous (h : a ≤ b) : trace x b a = trace x a a := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ b r ih =>
    change store (trace x b) (b+1) _ a = _
    rw [store_other _ _ (by omega),ih]

theorem next_total (h : o < x.count) :
    totals x (o+1) = ((totals x o).1+length x o,(totals x o).2+(length x o).toNat) := by
  rw [totals,previous h,previous h.le]
  rw [trace,scan,advance,store_same]

theorem grows (l : a ≤ b) (u : b ≤ x.count) :
    (totals x a).2 ≤ (totals x b).2 := by
  induction b,l using Nat.le_induction with
  | base => exact le_rfl
  | succ b r ih =>
    rw [next_total u]
    exact (ih (Nat.le_of_succ_le u)).trans (Nat.le_add_right _ _)

theorem join (i j m p q : ℕ) (x y : ℤ) (s t : ℕ) (f g : F) (v : Info F) :
    jump i j 1 q y t g (jump i j m p x s f v) = jump i j (m+1) q (x+y) (s+t) (f+g) v := by
  by_cases e : i = j
  · simp only [jump,e,decide_true,↓reduceIte,add_assoc]
  simp [jump,e,sub_sub,add_assoc]

def amount (p : Totals) (a b : ℕ) := (p b).2 - (p a).2
def charge (p : Totals) (a b : ℕ) := (p b).1 - (p a).1

theorem plus_amount (l : a ≤ o) (h : o < x.count) :
    amount (totals x) a (o+1) = amount (totals x) a o + (length x o).toNat := by
  have := grows l h.le
  rw [amount,amount,next_total h]
  dsimp only
  omega

theorem plus_charge (h : o < x.count) :
    charge (totals x) a (o+1) = charge (totals x) a o + length x o := by
  rw [charge,charge,next_total h]
  dsimp only
  omega

/-! Jump over an entire block or a prefix of it, using one non-zero candidate and the suffix start. -/
section

abbrev Ranges := Table × Grid ℕ × Grid ℕ

structure Good (x : File F) (v : Ranges) : Prop where
  partition : Runs.Blocks x.count (peak x) v.1
  inside : ∀ k < v.1.1, ∀ i < x.width, cut v.1 k ≤ v.2.1 k i ∧ v.2.1 k i ≤ cut v.1 (k+1)
  live : ∀ k < v.1.1, ∀ o, cut v.1 k ≤ o → o < cut v.1 (k+1) → ∀ i < x.width,
    (x.flags o).2.2.2.2 i = true ↔ v.2.1 k i ≤ o
  hit : ∀ k < v.1.1, ∀ o, cut v.1 k ≤ o → o < cut v.1 (k+1) → ∀ i < x.width,
    delta x o i ≠ 0 → v.2.2 k i = o

def term (x : File F) (v : Ranges) (k i o : ℕ) :=
  let a := v.2.1 k i
  let p := v.2.2 k i
  if p < a then 0 else if p < o then delta x p i else 0

def block (x : File F) (v : Ranges) (p : Totals) (k i o : ℕ) (e : Info F) :=
  let a := v.2.1 k i
  if a < o then
    jump i (peak x (Runs.tip v.1 k)) (o-a) (length x (o-1)).toNat
      (charge p a o) (amount p a o) (term x v k i o) e
  else e

variable {v : Ranges}
namespace Good
variable (g : Good x v)
include g

theorem advance_sum (b : k < v.1.1) (l : v.2.1 k i ≤ o)
    (u : o < cut v.1 (k+1)) (e : i < x.width) :
    term x v k i (o+1) = term x v k i o + delta x o i := by
  unfold term
  by_cases h : v.2.2 k i = o
  · simp [h,not_lt.mpr l]
  have r : delta x o i = 0 :=
    of_not_not (fun z => h (g.hit k b o ((g.inside k b i e).1.trans l) u i e z))
  rw [r,add_zero]
  have q : v.2.2 k i < o+1 ↔ v.2.2 k i < o := by omega
  simp only [q]

theorem activated (b : k < v.1.1) (l : v.2.1 k i ≤ o)
    (u : o < cut v.1 (k+1)) (e : i < x.width) (y : Info F) :
    block x v (totals x) k i (o+1) y =
      append x i o (block x v (totals x) k i o y) := by
  have h : o < x.count := u.trans_le (g.partition.upper b)
  have f := g.partition.same k b o ((g.inside k b i e).1.trans l) u
  have t := g.advance_sum b l u e
  simp only [block,ite_eq_left (Nat.lt_succ_of_le l),Nat.add_sub_cancel,append,f,t]
  rcases l.eq_or_lt with q|q
  · have z : term x v k i o = 0 := by simp [term,q];intro d c;exact (c.not_ge d).elim
    rw [z,zero_add,q,ite_eq_right (lt_irrefl _),plus_amount le_rfl h,plus_charge h]
    simp [amount,charge]
  rw [ite_eq_left q,join,plus_amount l h,plus_charge h,Nat.succ_sub l]

theorem state_at (b : k < v.1.1) (l : cut v.1 k ≤ o)
    (u : o ≤ cut v.1 (k+1)) (e : i < x.width) :
    state x i o = block x v (totals x) k i o (state x i (cut v.1 k)) := by
  induction o,l using Nat.le_induction with
  | base => exact (ite_eq_right (not_lt.mpr (g.inside k b i e).1)).symm
  | succ o l ih =>
    by_cases q : v.2.1 k i ≤ o
    · rw [state_add ((g.live k b o l u i e).2 q),ih (Nat.le_of_succ_le u),
        g.activated b q u e]
    rw [state_skip (mt (g.live k b o l u i e).1 q),ih (Nat.le_of_succ_le u)]
    simp only [block,ite_eq_right (show ¬ v.2.1 k i < o+1 by omega),
      ite_eq_right (show ¬ v.2.1 k i < o by omega)]

end Good

end

end NR53.Branched.Refill.Fast
