import GMP.Compact.Measured

/-!
# Suspending exactly at the general continuation

The compressed graph can be much smaller than the input.
On a miss the observer keeps the map back to the original labels.
Resumption appends the remaining events without redoing any pass.
-/

namespace GMP.Compact

open Execution Shortcut

abbrev Saved := Array ℕ × GMP.Input
abbrev Result := Answer ⊕ Saved

def delay (events : List Event) {X : Type} (z : Log X) : Log X :=
  (z.1,events ++ z.2)

def suspend (back : Array ℕ → Answer → Log Answer) (ids : Array ℕ)
    (r : Log Shortcut.Outcome) : Log Result :=
  match r.1 with
  | .inl bits => post (join (bits,r.2) (back ids)) Sum.inl
  | .inr y => (.inr (ids,y),r.2)

def resume (back : Array ℕ → Answer → Log Answer) (p : GraphicCode)
    (r : Log Result) : Log Answer :=
  match r.1 with
  | .inl a => (a,r.2)
  | .inr (ids,y) => delay r.2 (join (p.eval y) (back ids))

variable (back : Array ℕ → Answer → Log Answer) (p : GraphicCode)

theorem resume_final (r : Log Answer) :
    resume back p (post r Sum.inl) = r := rfl

theorem resume_suspend (ids : Array ℕ) (r : Log Shortcut.Outcome) :
    resume back p (suspend back ids r) = join (Shortcut.finish p r) (back ids) := by
  rcases r with ⟨a | y,es⟩
  · rfl
  simp only [suspend,resume,delay,join,Shortcut.finish,List.append_assoc]

theorem resume_delay (events : List Event) (r : Log Result) :
    resume back p (delay events r) = delay events (resume back p r) := by
  rcases r with ⟨a | ⟨i,y⟩,es⟩
  · rfl
  simp only [resume,delay,List.append_assoc]

theorem resume_join {X : Type} (x : Log X) (k : X → Log Result) :
    resume back p (join x k) = join x (fun v => resume back p (k v)) := by
  rw [join,join]
  generalize k x.1 = r
  rcases r with ⟨a | ⟨i,y⟩,es⟩
  · rfl
  simp only [resume,delay,List.append_assoc,List.cons_append]

theorem resume_choose (b : Log Bool) (l r : Unit → Log Result) :
    resume back p (choose b l r) =
      choose b (fun _ => resume back p (l ())) (fun _ => resume back p (r ())) := by
  have carry (z : Log Result) :
      resume back p (z.1,b.2 ++ .guard :: z.2) =
      ((resume back p z).1,b.2 ++ .guard :: (resume back p z).2) := by
    rcases z with ⟨a | ⟨i,y⟩,es⟩
    · rfl
    simp only [resume,delay,List.append_assoc,List.cons_append]
  cases c : b.1
  · simpa only [choose,c,Bool.false_eq_true,ite_false] using carry (r ())
  · simpa only [choose,c,ite_true] using carry (l ())

end GMP.Compact
