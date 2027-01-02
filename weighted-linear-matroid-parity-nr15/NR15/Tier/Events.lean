import NR15.Tier.Schedule
import NR15.Tier.LinkCost
import NR15.Tier.Changes

/-! Sparse timestamps and a reduction from a batch to a valid timeline. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open Finset NR53 NR15.Tier.Stream

def event (m : Mem ℕ) (n : ℕ) :=
  NR53.scan (fun _ => 0) (fun j s => store s (m j) (j+1)) n

theorem event_at {m : Mem ℕ} {n j : ℕ}
    (inj : ∀ i < n, ∀ j < n, m i = m j → i = j) (h : j < n) :
    event m n (m j) = j+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (event m n) (m n) (n+1) (m j) = _
    by_cases e : j = n
    · simp [e]
    rw [store_other _ _ (fun q => e (inj _ h _ (Nat.lt_succ_self _) q))]
    exact ih (fun i hi l hl => inj _ (Nat.lt_succ_of_lt hi) _ (Nat.lt_succ_of_lt hl)) (by omega)

theorem event_hit {m : Mem ℕ} {n k : ℕ} (h : event m n k ≠ 0) :
    ∃ j < n, m j = k := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases e : k = m n
    · exact ⟨_,Nat.lt_succ_self _,e.symm⟩
    change store (event m n) (m n) (n+1) k ≠ 0 at h
    rw [store_other _ _ e] at h
    obtain ⟨j,u,w⟩ := ih h
    exact ⟨j,Nat.lt_succ_of_lt u,w⟩

def timeline (v : Grid Bool) (n b : ℕ) := times (links v n b) n

structure Batch (F : Type) where
  n : ℕ
  q : ℕ
  b : ℕ
  X : Grid F
  v : Grid Bool
  L : Grid Bool

abbrev Raw (F : Type) := (ℕ × ℕ × ℕ) × Grid F × Grid Bool × Grid Bool

namespace Batch
variable {F : Type} (x : Batch F)

def raw : Raw F := ((x.n,x.q,x.b),x.X,x.v,x.L)
def time := timeline x.v x.n x.b
def which := event x.time x.n
def on (t : ℕ) := tab false t (fun i => decide (x.which i ≠ 0))
def masks (t : ℕ) := tab (fun _ => false) t (fun i => x.L (x.which i-1))
def board (t : ℕ) : Board F := ⟨x.q,t,x.X,x.on t,x.masks t⟩

theorem sorted : Ordered x.v x.b x.n x.time := ordered _ _ _

theorem at_index {j t : ℕ} (h : j < x.n) (ht : x.time j < t) :
    (x.board t).Asks (x.time j) ∧ (x.board t).label (x.time j) = x.L j := by
  have e : x.which (x.time j) = j+1 := event_at x.sorted.inj h
  simp [board,Board.Asks,on,masks,ht,e]

theorem index_of {k t : ℕ} (h : (x.board t).Asks k) : ∃ j < x.n, x.time j = k := by
  have u : k < t := h.1
  have r : x.on t k = true := h.2
  rw [on,tab_in _ _ u] at r
  exact event_hit (m:=x.time) (n:=x.n) (k:=k) (of_decide_eq_true r)

def variation (i j : ℕ) : Finset (Fin x.q) :=
  univ.filter (fun z => x.L i z.val ≠ x.L j z.val)

variable [Field F]

def A := block x.q x.q x.X
def set (i : ℕ) := ids x.q (x.L i)

structure Valid : Prop where
  npos : 0 < x.n
  qpos : 0 < x.q
  bpos : 0 < x.b
  alt : NR53.Skew.Alt x.A
  query : ∀ i < x.n, Query x.A (x.set i)
  change : ∀ i < x.n, ∀ j < x.n, (x.variation i j).card ≤ 2 * dist x.v x.b i j

variable {x} {t : ℕ}

theorem Valid.lipschitz (h : x.Valid) : (x.board t).Lipschitz := by
  intro i j hi hj le
  obtain ⟨r,hr,rfl⟩ := x.index_of hi
  obtain ⟨s,hs,rfl⟩ := x.index_of hj
  have q : (x.board t).changeSet (x.time r) (x.time s) = x.variation r s := by
    unfold Board.changeSet
    rw [(x.at_index hr (show x.time r < t from hi.1)).2,
        (x.at_index hs (show x.time s < t from hj.1)).2]
    rfl
  rw [q]
  have := x.sorted.lipschitz r hr s hs le
  exact (h.change r hr s hs).trans (Nat.mul_le_mul_left _ (by omega))

theorem Valid.board_valid (h : x.Valid) (fit : x.q ≤ 8*t+2) :
    (x.board t).Valid := by
  refine ⟨h.qpos,fit,h.alt,?_,fun _ _ e => h.lipschitz.variation e⟩
  intro k hk
  obtain ⟨j,hj,rfl⟩ := x.index_of hk
  unfold Board.set
  rw [(x.at_index hj (show x.time j < t from hk.1)).2]
  exact h.query j hj

variable (x)

def unroll (Y : Grid F) := rectangle x.q x.n (fun i j => Y i (x.time j))

def Correct (Z : Grid F) := ∀ j < x.n,
  Line F (padded x.A (x.set j)) (fun i => Z i.val j)

variable {x}

theorem recover {Y : Grid F} (len : length x.v x.b x.n < t)
    (h : (x.board t).Correct Y) : x.Correct (x.unroll Y) := by
  intro j hj
  have ht : x.time j < t := lt_of_le_of_lt (x.sorted.bound _ hj) len
  obtain ⟨ask,lab⟩ := x.at_index hj ht
  have u := h _ ask
  unfold Board.set at u
  rw [lab] at u
  simp only [unroll,rectangle_in _ (Fin.isLt _) hj]
  exact u

end Batch
end NR15.Tier.Compare
