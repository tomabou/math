import Rank2.OnlineBatch.Scans
import Rank2.Forest.ThinSpeed
import Rank2.Auto.Emit
import Rank2.Online.Descend
import Rank2.OnlineMatrix.Rate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [DecidableEq J] {φ : T → J} {p : T → Code A Flag} {q : Finset J → Code A B}

/-- Direct branching on each row of a panel, recording a fresh column
index in the continuation. A zero-length table calls the continuation once. -/
def walk (φ : T → J) (p : T → Code A Flag) (q : Finset J → Code A B) :
    List T → Finset J → Code A B
  | [],s => q s
  | i::l,s => .cond (p i) (walk φ p q l (insert (φ i) s)) (walk φ p q l s)

variable [DecidableEq T] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {S : Finset T} {Y : B K} {h : ℕ}

omit [DecidableEq T] in
theorem walk_paid (l : List T) (s : Finset J) :
    AtLeast (walk φ p q l s) l.length := by
  induction l generalizing s with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    rw [walk,List.length_cons]
    apply AtLeast.weaken (AtLeast.cond (ih _) (ih _) (AtLeast.none _))
    omega

theorem walk_meets (hp : ∀ i, Large.Tests (p i) (height g) x (i ∈ S) w 0) (l : List T)
    (s : Finset J)
    (hq : Meets ((q (s ∪ ((l.toFinset ∩ S).image φ))).run (height g) x) Y b h) :
    Meets ((walk φ p q l s).run (height g) x) Y (l.length*(w+1)+b) h := by
  induction l generalizing s with
  | nil => simpa [walk] using hq
  | cons i l ih =>
    rw [walk,List.length_cons,Nat.succ_mul]
    by_cases hi : i ∈ S
    · have he : s ∪ (((i::l).toFinset ∩ S).image φ) =
          insert (φ i) s ∪ ((l.toFinset ∩ S).image φ) := by
        ext j
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_image,
          Finset.mem_inter,List.mem_toFinset,List.mem_cons]
        grind
      rw [he] at hq
      have ht := ih _ hq
      apply Meets.weaken (cond_meets ((hp i).yes hi) (by simpa using ht))
      · omega
      · omega
    have he : (i::l).toFinset ∩ S = l.toFinset ∩ S := by
      ext j; simp;grind
    rw [he] at hq
    have ht := ih _ hq
    apply Meets.weaken (cond_meets ((hp i).no hi) (by simpa using ht))
    · omega
    · omega

end Rank2.OnlineThin

