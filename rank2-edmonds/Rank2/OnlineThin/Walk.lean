import Rank2.OnlineThin.Pick

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [DecidableEq J] {φ : T → J} {p : T → Code A Flag} {q : Finset J → Code A B}

/-- The elements of the input list are distinct. Thus insertion is a
single cons, including in the actual interpreter. -/
@[macro_inline] def walkEC (f : T → J) (hf : Function.Injective f)
    (e : ∀ i, EC (p i) c a) (endRun : ∀ s, EC (q s) c b)
    (hc : a+b+1 ≤ c) (l : List T) (hl : l.Nodup) :
    EC (walk f p q l ∅) c b :=
  descendList (P:=fun l => l.Nodup → ∀ s, (∀ i ∈ l, f i ∉ s) → EC (walk f p q l s) c b)
    (fun _ _ s _ => by rw [walk]; exact endRun s)
    (fun i l ih hl s hs => by
      obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
      have ht := hs i List.mem_cons_self
      have hu (j : T) (hj : j ∈ l) := hs j (List.mem_cons_of_mem _ hj)
      rw [walk]
      refine EC.up (EC.cond (e i) (b:=b) (d:=b) (fun _ => ?_)
        (fun _ => ih () h s hu) (by omega)) (Nat.zero_le _)
      refine (ih () h (Finset.cons (f i) s ht) ?_).adjust ?_
      · intro j hj
        rw [Finset.cons_eq_insert,Finset.mem_insert]
        exact fun he => he.elim (fun hh => hi (hf hh ▸ hj)) (hu j hj)
      · rw [Finset.cons_eq_insert]) l hl ∅ (by simp)

end Rank2.OnlineThin

