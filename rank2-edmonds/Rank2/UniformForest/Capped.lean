import Rank2.UniformForest.Road
import Rank2.OnlineLocal.Range

/-! Capped filter over the physical root numbers. The vector is
created once, then marked on the way back from the recursive calls.
The predicate is assumed to be a constant-time array lookup and
three tests (see Ports.eligible). -/
set_option autoImplicit false
namespace Rank2.UniformForest.Queue.Capped
open UniformDense OnlineLocal Online
variable {n : ℕ} {e : Fin n → Bool}

abbrev Bits (n : ℕ) := Vector Bool n

def Cost (n s : ℕ) := n+16+s*128

structure Plan (e : Fin n → Bool) (l : List (Fin n)) where
  run : ℕ → Run (Bits n)
  ok : ∀ k, Post (run k) (Cost n l.length) 0
    (fun v => ∀ i, v.get i = true ↔ i ∈ (l.filter e).take k)

def done (n : ℕ) (e : Fin n → Bool) : Plan e [] where
  run _ := .step (Vector.replicate n false) (n+16)
  ok _ := by
    refine ⟨?_,le_rfl,le_rfl⟩
    intro i
    simp [Run.step,Vector.get]

def add (i : Fin n) (t : Run (Bits n)) : Run (Bits n) :=
  ⟨t.val.set i.val true i.isLt,t.work+128,t.peak⟩

theorem added (i j : Fin n) (t : Run (Bits n)) :
    (add i t).val.get j = true ↔ j=i ∨ t.val.get j = true := by
  change (t.val.set i.val true i.isLt).get j = true ↔ _
  rw [get_write]
  by_cases he : i=j <;> simp [he,Ne.symm]

def head (i : Fin n) (l : Guard (List (Fin n))) (t : Unit → Plan e l.spec) :
    Plan e (i::l.spec) where
  run k := if e i then
      if k=0 then .step (Vector.replicate n false) (n+16)
      else add i ((t ()).run (k-1))
    else
      let r := (t ()).run k
      ⟨r.val,r.work+128,r.peak⟩
  ok k := by
    simp only [List.length_cons,Cost,Nat.succ_mul]
    split
    · next hi =>
      split
      · next hk =>
        refine ⟨?_,?_,le_rfl⟩
        · intro j
          simp [Run.step,Vector.get,hk]
        · change n+16 ≤ _
          omega
      · next hk =>
        have ht := (t ()).ok (k-1)
        refine ⟨?_,?_,ht.peak⟩
        · intro j
          rw [added,ht.val]
          cases k with
          | zero => contradiction
          | succ k => simp [hi]
        · have h := ht.work
          unfold Cost at h
          unfold add
          dsimp
          omega
    · next hi =>
      have ht := (t ()).ok k
      refine ⟨?_,?_,ht.peak⟩
      · intro j
        simp [ht.val,hi]
      · have h := ht.work
        unfold Cost at h
        dsimp
        omega

def scan (e : Fin n → Bool) : Plan e (List.finRange n) :=
  rangeLoop n (P:=Plan e) (fun _ => done n e) head

end Rank2.UniformForest.Queue.Capped
