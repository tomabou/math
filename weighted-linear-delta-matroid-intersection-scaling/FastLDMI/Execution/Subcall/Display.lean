import FastLDMI.Execution.Subcall.Detail

/-! # Tracing every block, including adjacent invocations of the same service -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {e : Boundary.Op m i K} {t : Boundary.Stream m i K} {l : List Token}
  {w : List CallTree.Piece}

inductive Display (b : Book p) : Boundary.Stream m i K → List Token → Prop
  | nil : Display b [] []
  | cons {e t k l} (h : Detail b e k) (r : Display b t l) : Display b (e::t) (k ++ l)

theorem build (b : Book p) {t : Boundary.Stream m i K}
    (h : ∀ j ∈ t.filterMap Boundary.call, CallTree.Service p j.op) :
    ∃ l, Display b t l := by
  induction t with
  | nil => exact ⟨_,.nil⟩
  | cons x t ih =>
    obtain ⟨_,a⟩ := detail b x (fun j u => h j (List.mem_filterMap.mpr ⟨x,List.mem_cons_self,u⟩))
    obtain ⟨_,d⟩ := ih (fun j u => h j (by
      obtain ⟨y,v,k⟩ := List.mem_filterMap.mp u
      exact List.mem_filterMap.mpr ⟨y,List.mem_cons_of_mem _ v,k⟩))
    exact ⟨_,.cons a d⟩

theorem Display.clock (h : Display b t l) :
    Subcalls.clock l = Boundary.total p t := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [clock_append,a.clock,ih]
    rfl

theorem Display.external (h : Display b t l) :
    l.filterMap Token.external = t.filterMap Boundary.basic := by
  induction h with
  | nil => rfl
  | @cons e t k l a _ ih =>
    rw [List.filterMap_append,a.external,ih,List.filterMap_cons]
    cases Boundary.basic e <;> rfl

theorem Display.segment (h : Display b t l) {j : CallTree.Job} (mem : Boundary.Op.service j ∈ t) :
    ∃ a r z, b.Receipt j r ∧ l = a ++ r.map token ++ z := by
  induction h with
  | nil => cases mem
  | @cons e t k l g _ ih =>
    rcases List.mem_cons.mp mem with eq | inTail
    · subst e
      obtain ⟨r,u,v⟩ := g.service
      exact ⟨[],r,l,u,by rw [v,List.nil_append]⟩
    · obtain ⟨a,r,z,u,v⟩ := ih inTail
      exact ⟨k++a,r,z,u,by rw [v];simp only [List.append_assoc]⟩

end
end FastLDMI.Subcalls
