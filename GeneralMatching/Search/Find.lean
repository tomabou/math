import GeneralMatching.Search.ContactCode

/-! 探索の停止と、得られた二本の道の長さによる実行費用の上界。 -/
namespace GM.Search
open Finset
noncomputable section
open WM WM.Machine

open WM.Machine.Code
variable {A : Type} {read : A × ℕ → Option Slab}

abbrev Query (A : Type) := (ℕ × ℕ) × A × ℕ × ℕ

def trace (read : A × ℕ → Option Slab) (n m : ℕ) (x : A) (i j : ℕ) :=
  iterate (meetStep n (fun v => read (x,v))) (2*m+1) (beginAt i,beginAt j)

def find (read : A × ℕ → Option Slab) (n m : ℕ) (x : A) (i j : ℕ) :=
  (trace read n m x i j).elim (fun _ => ((i,[]),j,[])) finish

def hopCost (n L : ℕ) := 2*L + 764*n+1200

namespace P

def tick (p : Code ℝ read) : Code ℝ (fun z : Query A × Duo =>
    meetStep z.1.1.1 (fun v => read (z.1.2.1,v)) z.2) :=
  let a := (arg.fst.snd.fst.pair arg.snd.fst.fst).seq p
  let b := (arg.fst.snd.fst.pair arg.snd.snd.fst).seq p
  (arg.fst.fst.fst.pair (arg.snd.pair (a.pair b))).seq contact

def gas : Code ℝ (fun z : Query A => 2*z.1.2+1) :=
  ((nat 2).binary arg.fst.snd .mulI).binary (atom .oneI) .plusI

def launch : Code ℝ (fun z : Query A => (Search.beginAt z.2.2.1, Search.beginAt z.2.2.2)) :=
  (arg.snd.snd.fst.seq beginAt).pair (arg.snd.snd.snd.seq beginAt)

def trace (p : Code ℝ read) : Code ℝ (fun z : Query A =>
    Search.trace read z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) :=
  loop gas launch (tick p)

def find (p : Code ℝ read) : Code ℝ (fun z : Query A =>
    Search.find read z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) :=
  caseSum (trace p)
    ((arg.fst.snd.snd.fst.pair (atom .nil)).pair (arg.fst.snd.snd.snd.pair (atom .nil)))
    (arg.snd.seq finish)

theorem tick_time (p : Code ℝ read) (n m : ℕ) (x : A) (i j L : ℕ) (w : Duo)
    (a : p.time (x,w.1.1) ≤ L) (b : p.time (x,w.2.1) ≤ L) :
    (tick p).time (((n,m),x,i,j),w)+6 ≤ hopCost n L := by
  have ht := contact_time n w.1 w.2 (read (x,w.1.1)) (read (x,w.2.1))
  rw [Prod.mk.eta] at ht
  unfold tick hopCost; scalar_time; omega

end P

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {m L : ℕ} {x' : A}

theorem trace_spec (p : Code ℝ read) (l : Forest B s) (sm : Peel.Short n B.R)
    (bound : B.R.card ≤ m) (hi : i ∈ light B s) (hj : j ∈ light B s)
    (r : Steers B s (fun v => read (x',v))) (cost : ∀ v ∈ light B s, p.time (x',v) ≤ L) :
    ∃ z, trace read n m x' i j = .inr z ∧ Hit B s i j (finish z) ∧
      (P.trace p).time ((n,m),x',i,j) ≤ hopCost n L*(2*len z+1)+100 := by
  let t := hopCost n L
  have hh := loop_result P.gas P.launch (P.tick p) ((n,m),x',i,j)
    (fun v => Walking B s n i j v.1 v.2) (fun z => Hit B s i j (finish z))
    (leftOver B) (fun v => t*leftOver B v) (fun _ => t*(2*B.R.card)) (fun z => t*(2*len z+1))
    (Walking.init n hi hj) (by simp only [leftOver,traveled,beginAt,List.length_nil]; omega)
  have main : ∀ w : Duo, Walking B s n i j w.1 w.2 →
      Continues (fun v => Walking B s n i j v.1 v.2) (fun z => Hit B s i j (finish z))
        (leftOver B) (fun v => t*leftOver B v) (fun _ => t*(2*B.R.card)) (fun z => t*(2*len z+1))
        w ((P.tick p).time (((n,m),x',i,j),w)) (meetStep n (fun v => read (x',v)) w) := by
    intro w h
    have spec : One B s n i j w (meetStep n (fun v => read (x',v)) w) :=
      h.step l sm (r _ h.left.index) (r _ h.right.index)
    have ct := P.tick_time p n m x' i j L w (cost _ h.left.index) (cost _ h.right.index)
    change _ ≤ t at ct
    have lt : traveled w < 2*B.R.card := h.below l
    cases eq : meetStep n (fun v => read (x',v)) w with
    | inl v =>
      rw [eq] at spec
      obtain ⟨hv,less⟩ := spec
      have rank : leftOver B v + 1 ≤ leftOver B w := by unfold leftOver; omega
      have a := Nat.mul_le_mul_left t rank
      rw [Nat.mul_add,Nat.mul_one] at a
      exact ⟨hv,rank,by dsimp only; omega⟩
    | inr z =>
      rw [eq] at spec
      obtain ⟨hz,size⟩ := spec
      have a := Nat.mul_le_mul_left t
        (show 2*B.R.card+1 ≤ leftOver B w + (2*len z+1) by unfold leftOver; omega)
      rw [Nat.mul_add t _ 1,Nat.mul_one,Nat.mul_add t (leftOver _ _)] at a
      exact ⟨hz,by dsimp only; omega⟩
  obtain ⟨z,e,h,a⟩ := hh main
  refine ⟨z,e,h,?_⟩
  change (P.trace p).time ((n,m),x',i,j) + _ ≤ _ at a
  have ht : P.gas.time ((n,m),x',i,j) + P.launch.time ((n,m),x',i,j) ≤ 90 := by
    unfold P.gas P.launch P.beginAt; scalar_time; rw [nat_time]; omega
  simp only [leftOver,traveled,beginAt,List.length_nil,add_zero,Nat.sub_zero,t] at a
  omega


theorem find_spec (p : Code ℝ read) (l : Forest B s) (sm : Peel.Short n B.R)
    (bound : B.R.card ≤ m) (hi : i ∈ light B s) (hj : j ∈ light B s)
    (r : Steers B s (fun v => read (x',v))) (cost : ∀ v ∈ light B s, p.time (x',v) ≤ L) :
    let z := find read n m x' i j
    Hit B s i j z ∧ (P.find p).time ((n,m),x',i,j) ≤
      (4*L+1600*n+2800)*(len z+1) := by
  obtain ⟨z,e,h,a⟩ := trace_spec p l sm bound hi hj r cost
  dsimp only [find]
  rw [e]
  refine ⟨h,?_⟩
  have := P.finish_time z
  unfold P.find; rw [time_caseSum]; dsimp only
  rw [e]
  scalar_time
  simp only [Sum.elim]
  rw [show len (finish z) = len z by simp [len,finish]]
  unfold hopCost at a
  ring_nf at a ⊢
  omega


end
end GM.Search

