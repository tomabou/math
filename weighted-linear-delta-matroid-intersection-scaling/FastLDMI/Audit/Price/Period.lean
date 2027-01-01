import FastLDMI.Audit.Price.Movement

/-! # Projection of loop bodies and their data-dependent branches -/

namespace FastLDMI.Audit.Price
open Numeric Numeric.Dispatch CallTree Global.Raw
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 3400

variable {I K X Y : Type} {t m : ℕ} {E : Engine t m I K X} {G : Engine t m I K Y}
  {out : X → Y} {safe : X → Prop} {x y u v : Node t m X}
  {i j : Log E} {z : Zone} {P : Mask m} {r : Route m}
  {k : Choice} {w : Window} {d : Fin m → ℕ} {ind : Bool} {c : Option ℕ}
  (g : Maps E G out safe)

theorem send_stage (s : safe x.raw) (p : Stage E w x y r i) :
    Sends g i (Stage G w (lower out x) (lower out y) r) := by
  cases p with
  | go a b =>
    obtain ⟨_,e,h⟩ := send_search g a
    obtain ⟨_,u,t⟩ := send_after g b
    have f := (g.search a.erase).2
    rw [after_out,← g.next s f,← after_out] at u
    refine ⟨_,.go e u,?_⟩
    simp only [cmd_append,cmd_operations,List.nil_append,List.append_nil,h,t,List.map_append]

theorem send_loop (s : safe x.raw) (p : Loop E w x y r i) :
    Sends g i (Loop G w (lower out x) (lower out y) r) := by
  induction p with
  | stop a d =>
    obtain ⟨_,e,h⟩ := send_stage g s a
    exact ⟨_,.stop e d,by simp only [cmd_append,routeTest,cmd_instructions,List.append_nil,h]⟩
  | next a _ ih =>
    obtain ⟨_,e,h⟩ := send_stage g s a
    obtain ⟨_,u,t⟩ := ih (g.stage s a.erase).2
    refine ⟨_,.next e u,?_⟩
    simp only [cmd_append,routeTest,cmd_instructions,List.append_nil,h,t,List.map_append]

theorem send_opening (s : safe x.raw) (p : Opening E x y i) :
    Sends g i (Opening G (lower out x) (lower out y)) := by
  cases p with
  | plain low r =>
    rw [enter_out,←g.window s,←enter_out] at low
    refine ⟨_,.plain low (g.call r).1,?_⟩
    simp only [cmd_append,cmd_operations,cmd_issue,List.nil_append,List.map_cons,List.map_nil]
    rfl
  | marked high r a =>
    rw [enter_out,←g.window s,←enter_out] at high
    refine ⟨_,.marked high (g.call r).1 (g.call a).1,?_⟩
    simp only [cmd_append,cmd_operations,cmd_issue,List.nil_append,List.map_append,
      List.map_cons,List.map_nil]
    rfl

theorem send_finish (p : Finish E r x y i) :
    Sends g i (Finish G r (lower out x) (lower out y)) := by
  cases p with
  | cut a =>
    refine ⟨_,.cut (g.call a).1,?_⟩
    simp only [cmd_append,cmd_issue,routeTest,cmd_instructions,List.append_nil,List.map_cons,
      List.map_nil]
    rfl
  | special a v =>
    obtain ⟨_,e,h⟩ := send_individual g v
    refine ⟨_,.special (g.call a).1 e,?_⟩
    simp only [cmd_append,cmd_issue,routeTest,cmd_instructions,List.append_nil,List.map_append,
      List.map_cons,List.map_nil,h]
    rfl

end FastLDMI.Audit.Price
