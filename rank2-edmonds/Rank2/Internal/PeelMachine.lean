import Rank2.Internal.PeelTick

/-!
# Explicit deterministic support matching in linear time

There are n rows, n columns, and at most two endpoints per row.
Both endpoint arrays are input data. The only promise is that a perfect
assignment exists. The same program handles every allowed instance.
All field-independent arithmetic on indices and every array operation
are charged. The index sums never need an index type as array storage.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal
variable {n k : ℕ} {K : Type} [Field K] [DecidableEq K] {G : Graph n}

def setup (n : ℕ) : (k : ℕ) → k ≤ n → Code (Network n) (Score n)
  | 0,_ => .tab fun _ => .pair (.number 0) (.number 0)
  | k+1,h => .keep (setup n k (by omega)) (changeRow true .fst (.addr ⟨k,h⟩) .snd)

theorem setup_ok (g : Gauge K) (G : Graph n) (hk : k ≤ n) :
    Cost g (setup n k hk) (network G) (report G (segment n k)) (4*n+73*k) 0 := by
  induction k with
  | zero =>
    rw [setup,start_zero]
    have hr := Cost.number (A := Network n) g (network G) 0
    exact (Cost.table (fun _ : Fin n => hr.pair hr)).weaken (by simp;omega) le_rfl
  | succ k ih =>
    let t := report G (segment n k)
    have hb := Cost.fst (D := Score n) (net_low g G) t
    have ht := Cost.snd (A := Network n) (network G) (scores_low g t)
    have hi := Cost.addr (A := Both (Network n) (Score n)) g (network G,t) (⟨k,hk⟩ : Fin n)
    rw [setup,report_prefix G ⟨k,hk⟩]
    exact ((ih (by omega)).keep (changeRow_ok true hb hi ht)).weaken (by omega) le_rfl

def init (o : Fin n) : Code (Network n) (File n) :=
  let m : Code (Network n) (Rank2.Mask n) := .tab fun _ => .flag true
  let r : Code (Network n) (Arrows n) := .tab fun i => .addr i
  .pair (.pair (.pair m (.pair m r)) (setup n n le_rfl))
    (.pair (.number 0) (.pair (.flag false) (.addr o)))

theorem init_ok (g : Gauge K) (G : Graph n) (o : Fin n) :
    Cost g (init o) (network G) (file G (start o)) (86*n+3) 0 := by
  have hs := setup_ok g G (le_refl n)
  rw [finish_prefix] at hs
  have hm := Cost.table fun _ : Fin n => Cost.flag (A := Network n) g (network G) true
  have ha := Cost.table fun i : Fin n => Cost.addr (A := Network n) g (network G) i
  have hh := (hm.pair (hm.pair ha)).pair hs
  have hr := Cost.number (A := Network n) g (network G) 0
  have hf := Cost.flag (A := Network n) g (network G) false
  have ho := Cost.addr (A := Network n) g (network G) o
  exact (hh.pair (hr.pair (hf.pair ho))).weaken (by simp;omega) le_rfl

def run (o : Fin n) : ℕ → Code (Network n) (File n)
  | 0 => init o
  | k+1 => .keep (run o k) (advance o)

theorem run_ok (g : Gauge K) (h : G.Possible) (o : Fin n) (k : ℕ) :
    Cost g (run o k) (network G) (file G (iterate G o k)) (86*n+3+847*k) 0 := by
  induction k with
  | zero => exact init_ok g G o
  | succ k ih =>
    rw [run]
    exact (ih.keep (advance_ok g (iterate_ok h o k).1 o)).weaken (by omega) le_rfl

def solve (o : Fin n) : Code (Network n) (Arrows n) :=
  ((((run o (3*n)).seq .fst).seq .fst).seq .snd).seq .snd

theorem solve_ok (g : Gauge K) (h : G.Possible) (o : Fin n) :
    Cost g (solve o) (network G) (answer G o) (2627*n+3) 0 ∧ G.Match (answer G o) :=
  ⟨(run_ok g h o (3*n)).left.left.right.right.weaken (by omega) le_rfl,answer_ok h o⟩

end Rank2.Peel.Machine
