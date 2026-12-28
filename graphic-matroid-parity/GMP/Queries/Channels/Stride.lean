import GMP.Queries.Supply.Past

/-!
# Scalar threshold slots, including repetitions

A block of length K is reserved for each of C channels. A zero
length is allowed. The program never divides by zero in a visit.
-/

namespace GMP.Queries.Channels

open GMP.Cost GMP.Structures.Generation
open Anchor (Threshold)
open Supply (freq ith)

variable {C K i c k L : ℕ} {g : ℕ → ℕ → ℕ} {v : Stack.Table}

def cell (K : ℕ) (g : ℕ → ℕ → ℕ) (i : ℕ) :=
  (i/K,g (i/K) (i%K))

theorem cell_at (g : ℕ → ℕ → ℕ) (c : ℕ) (h : k < K) :
    cell K g (c*K+k) = (c,g c k) := by
  rw [cell,Keys.Index.addr_read h,Nat.add_comm, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem upper {n a b : ℕ} {f : ℕ → ℕ}
    (g : ∀ i < n, f i = c → a ≤ i ∧ i < b) :
    (freq f n).count c ≤ min n b - a := by
  induction n with
  | zero => simp [Supply.freq]
  | succ n ih =>
    have prev := ih (fun i hi => g i (by omega))
    rw [Supply.freq_succ,Multiset.count_add,Multiset.count_singleton]
    split
    · next e =>
        have x := g n n.lt_succ_self (by first | exact e | exact e.symm)
        omega
    · omega

structure ArrayOf (v : Stack.Table) (C K : ℕ) (g : ℕ → ℕ → ℕ) : Prop where
  length : v.1 = C*K
  values : Reads v.2 (C*K) (cell K g)

theorem ArrayOf.get (t : ArrayOf v C K g) (h : i < v.1) : ith v i = cell K g i :=
  t.values.get (0,0) i (t.length ▸ h)

theorem ArrayOf.mem (t : ArrayOf v C K g) (hc : c < C) (hk : k < K) :
    (c,g c k) ∈ Stack.records v v.1 := by
  have i : c*K+k < C*K := by
    have e := Nat.mul_le_mul_right K hc
    rw [Nat.succ_mul] at e
    omega
  have x := (t.length.symm ▸ i : c*K+k < v.1)
  exact GMP.Structures.Mutations.collect_mem.mpr ⟨_,x,(t.get x).trans (cell_at g _ hk)⟩

theorem ArrayOf.fits (t : ArrayOf v C K g) :
    Stack.Fits C (fun _ => K) (Stack.records v v.1) := by
  constructor
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := GMP.Structures.Mutations.collect_mem.mp hr
    change (ith v i).1 < _
    rw [t.get hi]
    exact (Keys.split_bound (show i < C*K from t.length ▸ hi)).1
  · intro c hc
    change _ ≤ K
    rw [Supply.counts]
    have a : ∀ i < v.1, (ith v i).1 = c → c*K ≤ i ∧ i < (c+1)*K := by
      intro i hi
      rw [t.get hi]
      change i/K = c → _
      have hk := (Keys.split_bound (show i < C*K from t.length ▸ hi)).2
      intro e
      rw [← e]
      exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)⟩
    refine le_trans (upper (f := fun i => (ith v i).1) a) ?_
    rw [Nat.succ_mul]
    omega

theorem ArrayOf.range (t : ArrayOf v C K g) (ok : ∀ c < C, ∀ i < K, g c i < L)
    (j : ℕ) (hj : j < v.1) : (ith v j).2 < L := by
  rw [t.get hj]
  have s := Keys.split_bound (show j < C*K from t.length ▸ hj)
  exact ok _ s.1 _ s.2

end GMP.Queries.Channels
