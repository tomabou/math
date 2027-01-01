import FastLDMI.Arms.DNS.Energy
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Active-layer and next-layer processing -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable {N : V → List V}
variable {c d r : List (V × V)}


def waveStep := steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,
  .read,.read,.read,.jump,.read,.jump,.read,.write,.write,.write,.write,.write]

def addStep := steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,
  .jump,.read,.read,.read,.read,.read,.write,.write,.write,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.jump,.read,.read,.read,.write,.write,.write,.write,.write]

def bfs (N : V → List V) : ℕ → (V → Stamp V) → ℕ →
    List (V × V) → List (V × V) → Measured (V → Stamp V)
  | 0,F,_,_,_ => ⟨F,waveStep⟩
  | _+1,F,_,[],[] => ⟨F,waveStep⟩
  | b+1,F,n,[],z :: d =>
    let t := bfs N b F (n+1) (z :: d) []
    ⟨t.result,t.time+waveStep⟩
  | b+1,F,n,(x,y) :: c,d =>
    if (F y).seen then
      let t := bfs N b F n c d
      ⟨t.result,t.time+waveStep⟩
    else
      let q := outgoing y (N y) d
      let t := bfs N b (enter F x y n) n c q.result
      ⟨t.result,t.time+q.time+addStep⟩

theorem Wave.bfs (g : Wave h B s root F n c d) (t : Sparse h B s root N a)
    {b : ℕ} (p : energy s a F c d < b) :
    Levels h B s root (DNS.bfs N b F n c d).result ∧
      (DNS.bfs N b F n c d).time ≤ 100*energy s a F c d+20 := by
  induction b generalizing F n c d with
  | zero => exact (Nat.not_lt_zero _ p).elim
  | succ b ih =>
    have w : waveStep = 20 := rfl
    have y : addStep = 38 := rfl
    cases c with
    | nil =>
      cases d with
      | nil => exact ⟨g.finish,by simp [DNS.bfs,w]⟩
      | cons z d =>
        have f : energy s a F (z :: d) [] < energy s a F [] (z :: d) := by
          simp only [energy,List.length_cons,List.length_nil];omega
        obtain ⟨l,k⟩ := ih g.advance (by omega)
        refine ⟨l,?_⟩
        simp only [DNS.bfs,w]
        omega
    | cons z c =>
      obtain ⟨i,j⟩ := z
      rw [DNS.bfs]
      cases e : (F j).seen with
      | true =>
        have f : energy s a F c d < energy s a F ((i,j) :: c) d := by
          simp only [energy,List.length_cons];omega
        obtain ⟨l,k⟩ := ih (g.past e) (by omega)
        refine ⟨l,?_⟩
        simp only [if_true,w];omega
      | false =>
        obtain ⟨r,x⟩ := g.newEdges t e
        have f := energy_enter e (g.current _ _ List.mem_cons_self).right i n c d x
        obtain ⟨l,k⟩ := ih r (by omega)
        refine ⟨l,?_⟩
        simp only [Bool.false_eq_true,if_false,outgoing_time,y]
        omega

def breadth (root : V → Bool) (N : V → List V) (a : ℕ) (l : List V) :
    Measured (V → Stamp V) :=
  let c := initStamp root l
  let p := openEdges root N l
  let r := bfs N (fuel a l.length) c.result 1 p.result []
  ⟨r.result,c.time+p.time+r.time+steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.mul,
    .add,.mul,.add,.read,.mul,.add,.mul,.add,.read,.mul,.add,.read,.read,.jump,.write]⟩

theorem Sparse.breadth (g : Sparse h B s root N a) (p : l.toFinset = s) (n : l.Nodup) :
    Levels h B s root (DNS.breadth root N a l).result ∧
    (DNS.breadth root N a l).time ≤ 100+5000*(a+1)*l.length := by
  have w : ∀ i ∈ l, i ∈ s := fun i y => p ▸ List.mem_toFinset.mpr y
  have f := energy_initial g p n
  obtain ⟨z,u⟩ := (g.begin p).bfs g f
  have c := initStamp_time root l
  have d := (g.openEdges w).2
  refine ⟨z,?_⟩
  simp only [DNS.breadth,steps,List.length_cons,List.length_nil]
  have m : 3+16*l.length + (3+(16+15*(3*a+1))*l.length) +
      100*(fuel a l.length-1)+20+24 ≤ 100+5000*(a+1)*l.length := by
    simp only [fuel,fuelPer,Nat.add_sub_cancel];ring_nf;omega
  omega

end FastLDMI.Arms.DNS
