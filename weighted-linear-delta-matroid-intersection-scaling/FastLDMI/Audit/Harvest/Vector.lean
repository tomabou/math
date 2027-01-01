import FastLDMI.Audit.Harvest.Core
import FastLDMI.Global.Concrete.Vector

namespace FastLDMI.Audit.HarvestTrace
open Steps Pulse.Consecutive
noncomputable section

variable {A B : Type}

/-- One linked-list pass. The cursor and the new cells are returned
together. The linked list is not rescanned to supply the later bound. -/
def copy : List A → ℕ → (ℕ → Option A) → Evaluation (Sheet A)
  | [],n,x => ⟨⟨n,x⟩,[.branch,.load,.load,.jump]⟩
  | a::as,n,x =>
    let r := copy as (n+1) (Function.update x n (some a))
    ⟨r.value,[.branch,.fetch,.fetch,.load,.store,.index,.jump] ++ r.events⟩

theorem copy_ok (l : List A) (n : ℕ) (x : ℕ → Option A) :
    (copy l n x).Emits (write l n x).value (write l n x).cost := by
  induction l generalizing n x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨v,t⟩ := ih (n+1) (Function.update x n (some a))
    rw [copy,write]
    exact ⟨v,by simp only [List.length_append,List.length_cons,List.length_nil,t]⟩

theorem copied (l : List A) :
    let t := copy l 0 (fun _ => none)
    t.events.length = (Pulse.vector l).time ∧ t.value.next = l.length ∧
      ∀ i : Fin l.length, t.value.cell i.val = some ((Pulse.vector l).val i) := by
  have u := copy_ok l 0 (fun _ => none)
  simp only [u.1,u.2]
  exact Pulse.Consecutive.exact l (fun _ => none)

def cells (b : Sheet A) (ok : ∀ i : Fin b.next, (b.cell i.val).isSome) :
    Fin b.next → A := fun i => (b.cell i.val).get (ok i)

/-- The release continuation receives the cursor as its actual size.
Only the type of the returned row needs a conversion, made with the
proof that every cell below the final cursor has been written. -/
def resume {f : ∀ n, (Fin n → A) → Pulse B} (v : ∀ n x, Replay (f n x))
    (t : Evaluation (Sheet A)) (ok : ∀ i : Fin t.value.next, (t.value.cell i.val).isSome) :
    Evaluation B :=
  let q := (v t.value.next (cells t.value ok)).act
  ⟨q.value,t.events ++ [.store] ++ q.events⟩

theorem resume_ok {f : ∀ n, (Fin n → A) → Pulse B} (v : ∀ n x, Replay (f n x))
    (t : Evaluation (Sheet A)) (ok : ∀ i : Fin t.value.next, (t.value.cell i.val).isSome)
    {n : ℕ} (a : Fin n → A) (h : t.value.next = n)
    (u : ∀ i : Fin n, t.value.cell i.val = some (a i)) :
    (resume v t ok).Emits (f n a).val (t.events.length + 1 + (f n a).time) := by
  subst n
  have e : cells t.value ok = a := by
    funext i
    apply Option.some.inj
    rw [cells,Option.some_get,u]
  constructor <;> simp only [resume,List.length_append,List.length_cons,List.length_nil]
  · rw [e,(v _ a).ok.1]
  · rw [e,(v _ a).ok.2]

def vector (l : List A) {f : ∀ n, (Fin n → A) → Pulse B} (v : ∀ n x, Replay (f n x)) :
    Replay (Pulse.vector l >>= f l.length) := by
  let t := copy l 0 (fun _ => none)
  have z := copied l
  have a : t.value.next = l.length := z.2.1
  have p : ∀ i : Fin t.value.next, (t.value.cell i.val).isSome := by
    rw [a]
    intro i
    change ((copy l 0 (fun _ => none)).value.cell i.val).isSome
    rw [z.2.2 i]; rfl
  refine ⟨resume v t p,?_⟩
  have h := resume_ok v t p (Pulse.vector l).val a z.2.2
  have e : t.events.length = (Pulse.vector l).time := z.1
  rw [e] at h
  exact h

end
end FastLDMI.Audit.HarvestTrace
