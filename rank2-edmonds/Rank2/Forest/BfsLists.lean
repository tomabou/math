import Rank2.Forest.Connected

/-! Sparse control data. Each enabled slot of the directed edge table
appears once in the adjacency list of its source. The forward and reverse
orientations of a proposed link have separate slots. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

abbrev Cables (m d : ℕ) := Fin d → Bool × Fin m × Fin m
abbrev Pointer (d : ℕ) := Bool × Fin d
abbrev Heads (m d : ℕ) := Fin m → Pointer d
abbrev Next (d : ℕ) := Fin d → Pointer d
abbrev Pending (m d : ℕ) := Fin m → List (Fin d)

def edge (e : Cables m d) (u v : Fin m) : Prop :=
  ∃ i, e i = (true,u,v)

def wire (e : Cables m d) (i : Fin d) (state : Heads m d × Next d) :
    Heads m d × Next d :=
  if (e i).1 then
    let u := (e i).2.1
    (Function.update state.1 u (true,i), Function.update state.2 i (state.1 u))
  else state

def empty (m d : ℕ) [NeZero d] : Heads m d × Next d :=
  (fun _ => (false,0), fun _ => (false,0))

def lists [NeZero d] (e : Cables m d) : Heads m d × Next d :=
  (List.finRange d).foldr (wire e) (empty m d)

/-- A ghost list describes the live portion of a chain of pointers. -/
inductive Chain (n : Next d) : Pointer d → List (Fin d) → Prop
  | nil (i) : Chain n (false,i) []
  | cons {i l} : Chain n (n i) l → Chain n (true,i) (i :: l)

theorem Chain.keep {n : Next d} {p : Pointer d} {l : List (Fin d)}
    (h : Chain n p l) {i : Fin d} (hi : i ∉ l) (r : Pointer d) :
    Chain (Function.update n i r) p l := by
  induction h with
  | nil i => exact .nil i
  | @cons j l h ih =>
    rw [List.mem_cons, not_or] at hi
    obtain ⟨hne,hm⟩ := hi
    apply Chain.cons
    rw [Function.update_of_ne (Ne.symm hne)]
    exact ih hm

theorem Chain.off {n : Next d} {p : Pointer d} {l : List (Fin d)}
    (h : Chain n p l) (hp : p.1 = false) : l = [] := by
  cases h <;> simp_all

theorem Chain.pop {n : Next d} {p : Pointer d} {l : List (Fin d)}
    (h : Chain n p l) (hp : p.1 = true) :
    ∃ a, l = p.2 :: a ∧ Chain n (n p.2) a := by
  cases h with
  | nil => contradiction
  | cons h => exact ⟨_,rfl,h⟩

def remaining (L : Pending m d) := ∑ u, (L u).length

theorem remaining_cons (L : Pending m d) (u : Fin m) (i : Fin d) :
    remaining (Function.update L u (i :: L u)) = remaining L + 1 := by
  unfold remaining
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  conv_rhs =>
    lhs
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  rw [Function.update_self, List.length_cons, ← Nat.add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun v hv => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]

structure Wired (e : Cables m d) (l : List (Fin d)) (z : Heads m d × Next d)
    (L : Pending m d) : Prop where
  chain : ∀ u, Chain z.2 (z.1 u) (L u)
  slots : ∀ u i, i ∈ L u ↔ i ∈ l ∧ (e i).1 = true ∧ (e i).2.1 = u
  bound : remaining L ≤ l.length

theorem wired [NeZero d] (e : Cables m d) (l : List (Fin d)) (hl : l.Nodup) :
    ∃ L, Wired e l (l.foldr (wire e) (empty m d)) L := by
  induction l with
  | nil =>
    refine ⟨fun _ => [], fun _ => .nil _, ?_, ?_⟩
    · simp
    · simp [remaining]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨L,h⟩ := ih hl
    let z := l.foldr (wire e) (empty m d)
    let u := (e i).2.1
    rw [List.foldr_cons,wire]
    cases he : (e i).1 with
    | false =>
      refine ⟨L,h.chain,?_,h.bound.trans (by simp)⟩
      intro v j
      rw [h.slots,List.mem_cons]
      by_cases hj : j = i <;> simp [hj,he]
    | true =>
      refine ⟨Function.update L u (i :: L u),?_,?_,?_⟩
      · change ∀ v, Chain (Function.update z.2 i (z.1 u))
          (Function.update z.1 u (true,i) v) (Function.update L u (i :: L u) v)
        intro v
        have hv : i ∉ L v := fun hm => hi ((h.slots v i).mp hm).1
        by_cases hne : v = u
        · subst v
          rw [Function.update_self,Function.update_self]
          apply Chain.cons
          rw [Function.update_self]
          exact (h.chain _).keep hv _
        · rw [Function.update_of_ne hne,Function.update_of_ne hne]
          exact (h.chain v).keep hv _
      · intro v j
        by_cases hv : v = u
        · subst v
          rw [Function.update_self,List.mem_cons,h.slots,List.mem_cons]
          by_cases hj : j = i <;> simp [hj,he,u]
        · rw [Function.update_of_ne hv,h.slots,List.mem_cons]
          by_cases hj : j = i
          · subst j
            simp [show (e i).2.1 ≠ v from Ne.symm hv, hi]
          · simp [hj]
      · rw [remaining_cons,List.length_cons]
        exact Nat.succ_le_succ h.bound

theorem wiring [NeZero d] (e : Cables m d) :
    ∃ L, Wired e (List.finRange d) (lists e) L :=
  wired _ _ (List.nodup_finRange _)

end Rank2.Forest.Bfs
