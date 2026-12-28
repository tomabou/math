import Tests.NearBatches

/-!
# Where the full series occurs in the charged computation

At the beginning of the prescribed layer the short-loop prefix is still
on the increasing greedy solution. Its current phase is a sequence of full
batches and one last verification. We display the contribution of this
phase to the charge of the unsplit short loop.
-/

namespace GMP.NearCapacity
open GMP.Outer GMP.Cost UMP

theorem separate {α : Type} (f : ℕ → α → Run α) (s : α) (i a b : ℕ) :
    let x := loopFrom f a i s
    let y := f (i+a) x.1
    let z := loopFrom f b (i+a+1) y.1
    loopFrom f (a+1+b) i s = (z.1,x.2+y.2+1+z.2) := by
  induction a generalizing i s with
  | zero =>
    dsimp only
    rw [show 0+1+b = b+1 by omega,loopFrom,loopFrom]
    exact Prod.ext rfl (by simp only [Nat.add_zero]; omega)
  | succ a ih =>
    dsimp only
    rw [show a+1+1+b = a+1+b+1 by omega,loopFrom,ih]
    rw [loopFrom]
    rw [show i+1+a = i+(a+1) by omega]
    exact Prod.ext rfl (by dsimp only; omega)

theorem phase_in_loop (B : Backend) (s : Board) (a : ℕ)
    (fit : a+1 ≤ Driver.layerCount s.1.1) :
    let x := loopFrom (phase B) a 0 s
    let y := phase B a x.1
    let z := loopFrom (phase B) (Driver.layerCount s.1.1 - (a+1)) (a+1) y.1
    short B s = (z.1,(count s.1.1).2 + x.2 + y.2 + z.2 + 2) := by
  dsimp only
  have atPhase := separate (phase B) s 0 a (Driver.layerCount s.1.1 - (a+1))
  rw [Nat.add_sub_of_le fit,Nat.zero_add] at atPhase
  rw [short,Cost.bind,loop,(count_spec s.1.1).1,atPhase]
  exact Prod.ext rfl (by dsimp only; omega)

namespace Star

variable {k t p c : ℕ} {C : ℝ} {P : Backend}

def firstBoard (k t p : ℕ) :=
  (Greedy.routine.run (GMP.encode (graph k t p).pack.reduced)).1

theorem first (t : ℕ) (hk : 0 < k) (hp : 3 ≤ p) :
    firstBoard k t p =
      board (graph k t p) (choose k t (fun _ => false) (endpad (by omega : 0 < p) false)) :=
  Prod.ext (unchanged k t (by omega)) (passes t hk hp).2.2.2.1

def beginLayer (P : Backend) (k t p : ℕ) :=
  loopFrom (phase (Capped.wrap P)) (k-1) 0 (firstBoard k t p)

theorem prior (h : Capped.Laws P (graph k t p) c C)
    (fit : k ≤ Driver.layerCount (N k t p)) (hk : 0 < k) (hp : 3 ≤ p) :
    (beginLayer P k t p).1 =
      board (graph k t p) (choose k t (fun _ => false) (endpad (by omega : 0 < p) false)) := by
  let z := endpad (by omega : 0 < p) false
  have low := lower (k:=k) (t:=t) (fun _ => false) z
  have atStart : Lower (graph k t p).matrix (choose k t (fun _ => false) z)
      (Driver.dist (0+1)) :=
    ⟨low.feasible,fun I g => le_trans (by unfold Driver.dist; omega) (low.length I g)⟩
  obtain ⟨xs,u,_,history,len,result,_,_⟩ :=
    h.walk (f:=k-1) (i:=0) atStart (by omega)
  have e := unchanged_before history low (by omega)
  unfold beginLayer
  rw [first t hk hp]
  rw [e] at result
  exact result


/-- The actual call and its contribution to the complete short loop.
The start is computed from the simplified instance by the greedy routine.
Each entry of xs is the bill of one full table. The underfilled table
and its probe are included separately in Series.bill. -/
def Sharp (P : Backend) (k t p : ℕ) : Prop :=
  let n := N k t p
  let B := Capped.wrap P
  let a := params n (Driver.dist k)
  let x := beginLayer P k t p
  ∃ I xs, (graph k t p).Maximum I ∧
    let u := board (graph k t p) I
    let cost := Series.bill B a u xs + (configure n (Driver.dist k)).2 + 9
    let tail := loopFrom (phase B) (Driver.layerCount n - k) k u
    Series B a x.1 u xs ∧ xs.length = t ∧
      phase B (k-1) x.1 = (u,cost) ∧
      short B (firstBoard k t p) =
        (tail.1,(Outer.count n).2 + x.2 + cost + tail.2 + 2)

theorem sharp (h : Capped.Laws P (graph k t p) c C)
    (hk : 0 < k) (hp : 3 ≤ p) (fit : k ≤ Driver.layerCount (N k t p))
    (quota : Capped.cap (N k t p) k = 1) :
    Sharp P k t p := by
  let z := endpad (by omega : 0 < p) false
  have cfg : Short (N k t p) k := by
    have x := short_index (i:=k-1) (f:=0) (n:=N k t p) (by omega)
    rwa [Nat.sub_add_cancel hk] at x
  have size : (choose k t (fun _ => false) z).card + t = 1+t*(k+1) := by
    rw [count,Nat.mul_succ]
    exact Nat.add_assoc _ _ _
  obtain ⟨I,xs,best,series,len⟩ := bills h cfg quota (fun _ => false) z size
  have room : xs.length < N k t p / 2 + 1 := by
    have small : 2*t ≤ t*(2*k+2) := by
      rw [Nat.mul_comm 2 t]
      exact Nat.mul_le_mul_left _ (by omega)
    unfold N
    omega
  have seen := prior h fit hk hp
  have bt : (beginLayer P k t p).1.1.1 = N k t p := by rw [seen]; rfl
  have init : (firstBoard k t p).1.1 = N k t p := by rw [first t hk hp]; rfl
  rw [← seen] at series
  have part := Series.phase (i:=k-1) h.vertices bt (by rw [Nat.sub_add_cancel hk]; exact series) room
  rw [Nat.sub_add_cancel hk] at part
  refine ⟨I,xs,best,series,len,part,?_⟩
  have all := phase_in_loop (Capped.wrap P) (firstBoard k t p) (k-1) (by rw [init]; omega)
  rw [init,Nat.sub_add_cancel hk] at all
  unfold beginLayer at part
  dsimp only at all
  rw [part] at all
  exact all

end Star
end GMP.NearCapacity
