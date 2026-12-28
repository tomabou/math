import GMP.Time.Search.Pulse

/-!
# Checked loop for the grouped address
-/

namespace GMP.Search.Geometry.Stride

open GMP.Cost GMP.Cluster GMP.Queries.Digit

abbrev Task := (Env × ℕ) × ℕ × ℕ
abbrev Reply := Store × ℕ × ℕ

def run (t : Ticket) := Cost.loop t.1.2 (fun i p => tick (i,p)) t

def walk (t : Task) : Run Reply :=
  Cost.bind (run (t.1,t.2.1,t.2.2,1,0)) fun v =>
  ret (v.1.1.1,v.2.1,v.2.2.2.2)

theorem run_checked : Checked Bit run := by certify_cost [tick_checked]
theorem walk_checked : Checked Bit walk := by certify_cost [run_checked]

def destination (s : Store) (e d i j : ℕ) :=
  if e = 0 then down s d i j else landing s d i e

def recorded (s : Store) (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, i, j =>
    let b := steer s i e j
    b.toNat + 2 * recorded s e d (child s i b) (j/2)

theorem destination_step (s : Store) (e d i j : ℕ) :
    destination s e (d+1) i j =
      destination s e d (child s i (steer s i e j)) (j/2) := by
  by_cases z : e = 0
  · simp only [destination,steer,z,ite_true,down]
  simp only [destination,steer,z,ite_false,landing_step]

theorem recorded_pos (s : Store) (d i j : ℕ) {e : ℕ} (pos : 0 < e) :
    recorded s e d i j = route s e d i := by
  induction d generalizing i j with
  | zero => rfl
  | succ d ih => simp only [recorded,route,steer,ite_eq_right pos.ne',ih]

theorem recorded_zero (s : Store) (d i j : ℕ) (bound : j < 2^d) :
    recorded s 0 d i j = j := by
  induction d generalizing i j with
  | zero => simp at bound; exact bound.symm
  | succ d ih =>
    have lt : j/2 < 2^d := by rw [pow_succ] at bound; omega
    simp only [recorded,steer,ite_true,ih _ _ lt]
    by_cases h : j%2 = 1 <;> simp [h] <;> omega

def toEnd (t : Ticket) (d r : ℕ) := loopFrom (fun i p => tick (i,p)) d r t

theorem toEnd_spec (s : Store) (e p d r i j w z : ℕ) :
    let x := toEnd (((s,e),p),i,j,w,z) d r
    x.1.1 = ((s,e),p) ∧ x.1.2.1 = destination s e d i j ∧
      x.1.2.2.2.2 = recorded s e d i j*w+z ∧ x.2 ≤ 1 + 28*d := by
  induction d generalizing r i j w z with
  | zero => simp [toEnd,loopFrom,destination,landing,down,recorded]
  | succ d ih =>
    let b := steer s i e j
    obtain ⟨keep,out,code,bill⟩ := ih (r+1) (child s i b) (j/2) (2*w) (b.toNat*w+z)
    obtain ⟨step,charge⟩ := tick_spec s e p i j w z r
    unfold toEnd at keep out code bill ⊢
    simp only [loopFrom,step,visit,destination_step,recorded]
    refine ⟨keep,out,code.trans ?_,?_⟩
    · dsimp only [b]; ring
    dsimp only [b] at bill
    omega

theorem walk_spec (s : Store) (e d i j : ℕ) :
    let x := walk (((s,e),d),i,j)
    x.1 = (s,destination s e d i j,recorded s e d i j) ∧ x.2 ≤ 2+28*d := by
  obtain ⟨keep,out,code,bill⟩ := toEnd_spec s e d d 0 i j 1 0
  simp only [mul_one,add_zero] at code
  unfold toEnd at keep out code bill
  simp only [walk,run,loop,Cost.bind,ret,out,code,keep]
  exact ⟨trivial,by omega⟩

theorem encode (s : Store) (d i : ℕ) {e : ℕ} (pos : 0 < e) :
    (walk (((s,e),d),i,0)).1 = (s,landing s d i e,route s e d i) := by
  rw [(walk_spec _ _ _ _ _).1,destination,ite_eq_right pos.ne',recorded_pos _ _ _ _ pos]

theorem decode (s : Store) (d i j : ℕ) (bound : j < 2^d) :
    (walk (((s,0),d),i,j)).1 = (s,down s d i j,j) := by
  rw [(walk_spec _ _ _ _ _).1,destination,ite_eq_left rfl,recorded_zero _ _ _ _ bound]

end GMP.Search.Geometry.Stride
