import FastLDMI.Audit.Matoya.Cursor
import FastLDMI.Audit.Matoya.Fits

/-!
# Realizing the table and scan reports by physical cursor steps

The output trace of a table is independent of any old contents in the
destination block. This includes a block of length zero.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck.Address
variable {d : Axis I} {step : I → Report K B → Prop} {P : I → Execution B → Prop}
    {Q : B → I → Execution B → Prop} {body : B → I → Report K B → Prop}
    {m m' : Buffer B} {t : Report K Unit} {r : Report K B} {v : I → B}
    {b : B} {l : List I} {j n : ℕ}

variable {L : ℕ}

theorem fill (ok : ∀ i a, P i a → ∃ r, step i r ∧ r.erase = a ∧ r.Fits L)
    {u : Execution Unit} (w : Writes P v l u) (e : Aligned d l j n) :
    ∃ t : Report K Unit, t.erase = u ∧ t.Fits L ∧
      ∀ m, ∃ m', Fill d step n j m m' t ∧ ∀ i ∈ l, m' (d.address i) = some (v i) := by
  induction l generalizing j u with
  | nil =>
    rw [Writes] at w
    rw [w,e.nil]
    exact ⟨.stop j (),rfl,Report.stop_fits j (),fun m => ⟨m,.done _,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨z,c,o⟩ := e.more
    rw [Writes] at w
    obtain ⟨a,t,g,b,r,rfl⟩ := w
    obtain ⟨p,q,rfl,h⟩ := ok i a g
    obtain ⟨t',rfl,u,v'⟩ := ih r o
    refine ⟨.write j n p t',Report.erase_write ..,h.write u _ _,fun m => ?_⟩
    obtain ⟨dest,f,s⟩ := v' (Function.update m j (some p.value))
    refine ⟨dest,.more z c q f,?_⟩
    intro i' x
    rcases List.mem_cons.mp x with rfl|y
    · rw [c,f.before (Nat.lt_succ_self _),Function.update_self,b]
      rfl
    · exact s _ y

theorem materialize (ok : ∀ i a, P i a → ∃ r, step i r ∧ r.erase = a ∧ r.Fits L)
    {k : LoopBound d} {D : Dimensions} {h : Report K ℕ} (e : HeaderStep D k h)
    {u : Execution Unit} (w : Writes P v k.indices u) :
    ∃ t, Materialized d step h.value v t ∧ t.erase = u ∧ t.Fits L := by
  obtain ⟨t,a,b,x⟩ := fill ok w (aligned e)
  refine ⟨t,?_,a,b⟩
  intro m
  obtain ⟨m',f,g⟩ := x m
  exact ⟨m',f,fun i => g i (by rw [k.full]; exact d.contains _)⟩

theorem fold (ok : ∀ b i a, Q b i a → ∃ r, body b i r ∧ r.erase = a ∧ r.Fits L)
    {u : Execution B} (w : Visits Q l b u) (e : Aligned d l j n) :
    ∃ r, Fold d body n j b r ∧ r.erase = u ∧ r.Fits L := by
  induction l generalizing j b u with
  | nil =>
    rw [Visits] at w
    rw [w,e.nil]
    exact ⟨_,.done _,rfl,Report.stop_fits _ _⟩
  | cons i l ih =>
    obtain ⟨z,c,o⟩ := e.more
    rw [Visits] at w
    obtain ⟨a,t,g,r,rfl⟩ := w
    obtain ⟨p,q,rfl,h⟩ := ok b i a g
    obtain ⟨t',f,rfl,u⟩ := ih r o
    exact ⟨_,.more z c q f,Report.erase_next ..,h.next u _ _⟩

end FastLDMI.Audit.Matoya
