import NR15.Flag.BayBeat
import NR15.Flag.ClockPins
import NR15.Flag.RidgeIndex
import NR15.Flag.WharfBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

/-- Assigns three numerical records per slot, namely the start, plus
the inverse lookup for its one or two stages. -/
abbrev Stamp := ℕ × Bool
abbrev Table := ℕ × Mem ℕ × Mem Stamp
abbrev Job (F : Type) := Ridge.Data F × ℕ

def trail (u : Job F) := u.1.2.2.2 u.2
def count (u : Job F) := u.1.2.1 u.2
def white (z : Ridge.Data F) (i : ℕ) :=
  decide (Fold.firstAt z.1.1.2 i < Fold.lastAt z.1.1.2 i)
def advance (z : Ridge.Data F) (i : ℕ) (a : Table) : Table :=
  let b := store a.2.2 a.1 (i,false)
  if white z i then (a.1+2,store a.2.1 i a.1,store b (a.1+1) (i,true))
  else (a.1+1,store a.2.1 i a.1,b)
def blank : Table := (0,(fun _ => 0),fun _ => (0,false))
def fill (u : Job F) := NR53.scan blank (fun i a => advance u.1 (trail u i) a)
def plan (u : Job F) := fill u (count u)

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)

theorem tint (q : Fold.Slot x) : white (Ridge.index x) q.val = late q := rfl

theorem prior (g : k ≤ pos p q+1) : (fill work₀ k).1 = time p q k := by
  induction k with
  | zero => simp [fill,NR53.scan,blank,time]
  | succ k ih =>
    have w := Nat.le_of_succ_le_succ g
    have v : trail work₀ k = (cell p q k).val := Ridge.read w
    rw [fill,NR53.scan,v,time_next,advance,tint]
    have m := ih (by omega)
    rw [fill] at m
    simp only [late,Ridge.width,decide_eq_true_eq,m]
    split <;> rfl

theorem last : (plan work₀).1 = finish p q := by
  rw [plan,show count work₀ = pos p q+1 from index_len p q]
  exact prior le_rfl

theorem progress (u : Beat p q q₀ d n) (w : pos p q₀ < k) (g : k ≤ pos p q+1) :
    (fill work₀ k).2.1 q₀.val = start p q₀ ∧
    (fill work₀ k).2.2 n = (q₀.val,d) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have b := Nat.le_of_succ_le_succ g
    have v : trail work₀ k = (cell p q k).val := Ridge.read b
    have z := prior (p:=p) (q:=q) (k:=k) (by omega)
    rw [fill,NR53.scan,v]
    change (advance (Ridge.index x) (cell p q k).val (fill work₀ k)).2.1 _ = _ ∧
      (advance (Ridge.index x) (cell p q k).val (fill work₀ k)).2.2 _ = _
    rcases (Nat.le_of_lt_succ w).lt_or_eq with e|rfl
    · have a : q₀.val ≠ (cell p q k).val :=
        fun h => e.ne ((congrArg (pos p) (Fin.ext h)).trans (current b).2)
      have f : time p q (pos p q₀+1) = finish p q₀ := u.sub.prefix_time le_rfl
      have m := u.after.trans_le (f.ge.trans ((regular p q).mono e (by omega)))
      have y := ih e (by omega)
      unfold advance
      split <;> simp only [store_other _ _ a,z,store_other _ _ m.ne,
        store_other _ _ (show n ≠ time p q k+1 from by omega)] <;> exact y
    have e : time p q (pos p q₀) = start p q₀ := u.sub.prefix_time (Nat.le_succ _)
    rw [cell_here u.sub]
    cases d
    · have g : n = start p q₀ := u.time
      unfold advance
      split <;> simp [g,z,e,store]
    have g : n = start p q₀+1 := u.time
    unfold advance
    simp [tint,late,u.openAt rfl,g,z,e,store]

theorem locate (u : Beat p q q₀ d n) :
    (plan work₀).2.1 q₀.val = start p q₀ ∧
    (plan work₀).2.2 n = (q₀.val,d) := by
  rw [plan,show count work₀ = pos p q+1 from index_len p q]
  exact progress u (Nat.lt_succ_of_le u.sub.time) le_rfl

end NR15.Flag.Aux.Sail
