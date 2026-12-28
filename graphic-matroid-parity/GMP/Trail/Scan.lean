import GMP.Trail.Records

/-!
# Correctness and accounting for the single pass over codes
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

def key (s : Source) (i : ℕ) := (packet (s,i)).1

structure Distinct (s : Source) : Prop where
  bound : ∀ i < s.1.size, key s i < s.1.size
  unique : ∀ i < s.1.size, ∀ j < s.1.size, key s i ≠ 0 → key s i = key s j → i = j

structure Stored (s : Source) (p : Bank) (n : ℕ) : Prop where
  size : p.size = s.1.size
  empty : slot p 0 = (0,0,0,0)
  entry : ∀ i < n, key s i ≠ 0 → slot p (key s i) = (packet (s,i)).2

def baseRows (s : Source) : Bank := Array.replicate s.1.size (0,0,0,0)

theorem start_rows (s : Source) : Stored s (baseRows s) 0 := by
  refine ⟨Array.size_replicate,?_,by simp⟩
  rw [slot,baseRows,Array.getElem?_replicate]
  split <;> rfl

theorem Stored.update (h : Stored s p i) (ok : Distinct s) (lt : i < s.1.size) :
    Stored s (fillOne (s,p) i) (i+1) := by
  change Stored s (if key s i = 0 then p else p.setIfInBounds (key s i) (packet (s,i)).2) _
  split
  next zero =>
    refine ⟨h.size,h.empty,fun j bound nz => h.entry j ?_ nz⟩
    exact (Nat.lt_succ_iff.mp bound).lt_of_ne (fun eq => nz (eq.symm ▸ zero))
  next live =>
    refine ⟨by rw [Array.size_setIfInBounds,h.size],?_,?_⟩
    · rw [slot,Array.getElem?_setIfInBounds_ne live]
      exact h.empty
    intro j before nz
    rcases (Nat.lt_succ_iff.mp before).eq_or_lt with rfl|lo
    · rw [slot,Array.getElem?_setIfInBounds_self,h.size,ite_eq_left (ok.bound j lt)]
      rfl
    have ne : key s i ≠ key s j := fun eq =>
      lo.ne' (ok.unique i lt j (lo.trans lt) live eq)
    rw [slot,Array.getElem?_setIfInBounds_ne ne]
    exact h.entry _ lo nz

def beginAt (s : Source) (n : ℕ) : Run (ℕ × Work) :=
  Cost.loop n (fun i (w : ℕ × Work) => Cost.frame writeOne (w.1,i,w.2))
    (s.1.size,s,baseRows s)

theorem begin_step (s : Source) (n : ℕ) :
    let w := beginAt s n
    let x := writeOne (n,w.1.2)
    beginAt s (n+1) = ((w.1.1,x.1),w.2+x.2+2) := by
  unfold beginAt
  rw [Cost.loop_succ]
  rfl

theorem scan_bound (rate : ∀ a, (packet_code.run a).2 ≤ b) (ok : Distinct s) (le : i ≤ s.1.size) :
    let w := beginAt s i
    w.1.2.1 = s ∧ Stored s w.1.2.2 i ∧ w.2 ≤ 1+(b+6)*i := by
  induction i with
  | zero => exact ⟨rfl,start_rows s,by simp [beginAt,Cost.loop,Cost.loopFrom]⟩
  | succ i ih =>
    obtain ⟨eq,a,c⟩ := ih (Nat.le_of_succ_le le)
    rw [begin_step]
    simp only [write_spec,eq,Nat.mul_succ]
    refine ⟨trivial,?_,?_⟩
    · have h : (beginAt s i).1.2 = (s,(beginAt s i).1.2.2) := Prod.ext eq rfl
      rw [h]
      exact a.update ok le
    have := rate (s,i)
    split <;> omega

end GMP.Trail
