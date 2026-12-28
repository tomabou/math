import GMP.Time.Search.Finish

/-!
# Checked calls for exact probes and long augmentations

The two callers use the same round-bounded search. A probe converts
the actual odd length to one more than its round index and discards
the path table. The terminal call supplies a vertex-count bound and
uses the returned tag to charge the shorter successful execution.
-/

namespace GMP.Search.Calls

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input Names Routes
open GMP.Outer GMP.Driver GMP.Time

abbrev Service := Routine Bit (ℕ × Board) Reply

variable (P : Service)

def probe (z : ℕ × Board) : Run Packet :=
  Cost.bind (Cost.div z.1 2) fun k =>
  Cost.bind (Cost.add k 1) fun limit =>
  Cost.bind (P.run (limit,z.2)) fun out =>
  ret (out.1,out.2.2.1)

def terminal (b : Board) : Run Packet :=
  Cost.bind (Cost.div b.1.1 2) fun limit =>
  Cost.bind (P.run (limit,b)) finish

theorem probe_checked : Checked Bit (probe P) := by certify_cost [P.checked]
theorem terminal_checked : Checked Bit (terminal P) := by certify_cost [P.checked,finish_checked]

def probeCode : Code (ℕ × Board) Packet := ⟨probe P,probe_checked P⟩
def nextCode : Code Board Packet := ⟨terminal P,terminal_checked P⟩

theorem probe_eq (k : ℕ) (b : Board) :
    let u := P.run (k+1,b)
    (probeCode P).run (Driver.dist k,b) = ((u.1.1,u.1.2.2.1),u.2+5) := by
  simp only [probeCode,probe,Cost.bind,Cost.div,Cost.add,ret,Driver.dist,
    show (2*k+1)/2 = k by omega]
  congr 1
  omega

theorem next_eq (b : Board) :
    let u := P.run (b.1.1/2,b)
    (nextCode P).run b = ((finish u.1).1,u.2+(finish u.1).2+3) := by
  simp only [nextCode,terminal,Cost.bind,Cost.div]
  congr 1
  omega

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {C : ℝ}

structure Solves (P : Service) (G : Instance (Fin n) (Fin m)) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  vertices : 0 < n
  labels : 0 < m
  reduced : n ≤ 4*m
  run : ∀ s, Independent G.matrix s → ∀ k ≤ n+1,
    let z := P.run (k,board G s)
    Agrees G s k z.1 ∧ (z.2 : ℝ) ≤ C * search n m (elapsed k z.1.2.2)

theorem search_mono {i j : ℕ} (h : i ≤ j) : search n m i ≤ search n m j := by
  unfold search
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (by exact_mod_cast h)) (scale_nonneg _ _))

theorem m_search (hn : 0 < n) (ℓ : ℕ) : (m : ℝ) ≤ search n m ℓ := by
  have a := scale_nonneg n (1/4)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (W_one hn)).trans
    (le_add_of_nonneg_right (by positivity))

namespace Solves

variable {P} (h : Solves P G C)
include h

theorem probe (range : Short n k) (hs : Lower G.matrix s (Driver.dist k)) :
    let call := (probeCode P).run (Driver.dist k,board G s)
    call.1.1 = board G s ∧ (call.1.2 = true ↔ Hit G.matrix k s) ∧
      (call.2 : ℝ) ≤ (C+800) * search n m (Driver.dist k) := by
  have lim : k+1 ≤ n+1 := by
    have length := range.2
    have := Nat.sqrt_le_self n
    unfold Driver.dist at length
    omega
  obtain ⟨a,cost⟩ := h.run s hs.feasible (k+1) lim
  have len : k+1 ≤ Driver.dist k := by unfold Driver.dist; omega
  have b := cost.trans (mul_le_mul_of_nonneg_left
    (search_mono ((a.elapsed_le hs.feasible).trans len)) h.nonnegative)
  rw [probe_eq]
  refine ⟨a.hold,?_,?_⟩
  · rw [a.probe]
    exact check_spec hs
  · dsimp only
    push_cast
    linarith only [b,one_search h.vertices h.labels (Driver.dist k)]

theorem terminal (hs : Independent G.matrix s) :
    let call := (nextCode P).run (board G s)
    ∃ r, NextSpec G.matrix s r ∧ call.1 = response G s r ∧
      (call.2 : ℝ) ≤ (C+800) * search n m (spanLength n s r) := by
  obtain ⟨a,cost⟩ := h.run s hs (n/2) (by omega)
  obtain ⟨out,work⟩ := a.finish hs
  have b := cost.trans (mul_le_mul_of_nonneg_left (search_mono (a.span hs)) h.nonnegative)
  let ℓ := spanLength n s (GMP.Search.next G.matrix s)
  have cm : (m : ℝ) ≤ search n m ℓ := m_search h.vertices _
  have cn : (n : ℝ) ≤ 4*m := by exact_mod_cast h.reduced
  have unit := one_search h.vertices h.labels ℓ
  rw [next_eq]
  refine ⟨GMP.Search.next G.matrix s,GMP.Search.spec _ s hs,out,?_⟩
  change (↑((P.run (n/2,board G s)).2 + (finish (P.run (n/2,board G s)).1).2 + 3) : ℝ) ≤
    (C+800) * search n m ℓ
  have overhead := Nat.cast_le (α := ℝ) |>.mpr work
  unfold Tree.capacity at overhead
  push_cast at overhead ⊢
  change _ ≤ C * search n m ℓ at b
  linarith only [overhead,b,cm,cn,unit]

end Solves
end GMP.Search.Calls

