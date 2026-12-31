import Rank2.OnlineThin.Grant

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {L : Type} [DecidableEq J] {φ : T → J} {p : T → Code A Flag} {q : Finset J → Select A L}

/-- Direct branching on each row of a panel, recording a fresh column
index in the continuation. A zero-length table calls the continuation once. -/
def filterBy (φ : T → J) (p : T → Code A Flag) (q : Finset J → Select A L) :
    List T → Finset J → Select A L
  | [],s => q s
  | i::l,s => .branch (p i) (filterBy φ p q l (insert (φ i) s)) (filterBy φ p q l s)

variable [DecidableEq T] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {S : Finset T} {Y : L → Prop} {h : ℕ}

theorem filterBy_meets (hp : ∀ i, Large.Tests (p i) (height g) x (i ∈ S) w 0) (l : List T)
    (s : Finset J)
    (hq : Selects g (q (s ∪ ((l.toFinset ∩ S).image φ))) x Y b h) :
    Selects g (filterBy φ p q l s) x Y (l.length*(w+1)+b) h := by
  induction l generalizing s with
  | nil => simpa [filterBy] using hq
  | cons i l ih =>
    rw [filterBy,List.length_cons,Nat.succ_mul]
    by_cases hi : i ∈ S
    · have he : s ∪ (((i::l).toFinset ∩ S).image φ) =
          insert (φ i) s ∪ ((l.toFinset ∩ S).image φ) := by
        ext j
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_image,
          Finset.mem_inter,List.mem_toFinset,List.mem_cons]
        grind
      rw [he] at hq
      have ht := ih _ hq
      apply Selects.weaken (Selects.branch ((hp i).yes hi) (by simpa using ht))
      · omega
      · omega
    have he : (i::l).toFinset ∩ S = l.toFinset ∩ S := by
      ext j; simp;grind
    rw [he] at hq
    have ht := ih _ hq
    apply Selects.weaken (Selects.branch ((hp i).no hi) (by simpa using ht))
    · omega
    · omega

@[macro_inline] def relabel {R : Type} {view : R → L} {p r : Select A L}
    (e : FF' p view c b) (h : p = r) : FF' r view c b :=
  h ▸ e

@[macro_inline] def filterFF {R : Type} {view : R → L} (f : T → J) (hf : Function.Injective f)
    (e : ∀ i, EC (p i) c a) (endRun : ∀ s, FF' (q s) view c b)
    (hc : a+b+1 ≤ c) (l : List T) (hl : l.Nodup) :
    FF' (filterBy f p q l ∅) view c b :=
  descendList (P:=fun l => l.Nodup → ∀ s, (∀ i ∈ l, f i ∉ s) → FF' (filterBy f p q l s) view c b)
    (fun _ _ s _ => by rw [filterBy]; exact endRun s)
    (fun i l ih hl s hs => by
      obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
      have ht := hs i List.mem_cons_self
      have hu (j : T) (hj : j ∈ l) := hs j (List.mem_cons_of_mem _ hj)
      rw [filterBy]
      refine FF'.mono (FF'.branch (e i) (b:=b) (b':=b) (fun _ => ?_)
        (fun _ => ih () h s hu) (by omega)) le_rfl (Nat.zero_le _)
      refine relabel (ih () h (Finset.cons (f i) s ht) ?_) ?_
      · intro j hj
        rw [Finset.cons_eq_insert,Finset.mem_insert]
        exact fun he => he.elim (fun hh => hi (hf hh ▸ hj)) (hu j hj)
      · rw [Finset.cons_eq_insert]) l hl ∅ (by simp)


end Rank2.OnlineThin

