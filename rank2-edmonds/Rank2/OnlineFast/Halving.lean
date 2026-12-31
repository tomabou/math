import Rank2.Fast.Dilation
import Rank2.Auto.Continuation
import Rank2.Auto.Emit

/-! Binary recursion on a known power of two. The width itself is the
only running parameter. Splitting and checking for a leaf take a
bounded number of elementary index operations. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
universe u
variable {n : ℕ}

theorem single : Dyad 1 := ⟨0,rfl⟩

theorem parts (hn : Dyad n) (e : n ≠ 1) : Dyad (n/2) ∧ 2*(n/2)=n := by
  obtain ⟨t,rfl⟩ := hn
  cases t with
  | zero => exact (e rfl).elim
  | succ t =>
    rw [pow_succ',Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨⟨t,rfl⟩,rfl⟩

section
variable {R : (n : ℕ) → Dyad n → Sort u}

def reindex {n m : ℕ} {hn : Dyad n} {hm : Dyad m} (h : n=m) (r : R n hn) :
    R m hm := by subst m;exact r

def bisect (z : Unit → R 1 single) (s : ∀ i hi, (Unit → R i hi) → R (2*i) hi.twice)
    (n : ℕ) (hn : Dyad n) : R n hn :=
  if e : n=1 then reindex e.symm (z ()) else
  have hs := parts hn e
  reindex hs.2 (s (n/2) hs.1 (fun _ => bisect z s (n/2) hs.1))
termination_by n
decreasing_by have := hn.pos; omega

theorem bisect_one (z : Unit → R 1 single)
    (s : ∀ i hi, (Unit → R i hi) → R (2*i) hi.twice) :
    bisect z s 1 single = z () := by rw [bisect,dite_eq_left rfl];rfl

theorem bisect_two (z : Unit → R 1 single)
    (s : ∀ i hi, (Unit → R i hi) → R (2*i) hi.twice) (hn : Dyad n) :
    bisect z s (2*n) hn.twice = s n hn (fun _ => bisect z s n hn) := by
  have h : 2*n ≠ 1 := by omega
  rw [bisect,dite_eq_right h]
  have hr (m : ℕ) (hm : Dyad m) (he : 2*m=2*n) :
      reindex (R:=R) (hm:=hn.twice) he (s m hm fun _ => bisect z s m hm) =
        s n hn (fun _ => bisect z s n hn) := by
    have : m=n := by omega
    subst m
    rfl
  exact hr _ _ _

end

end Rank2.OnlineFast
