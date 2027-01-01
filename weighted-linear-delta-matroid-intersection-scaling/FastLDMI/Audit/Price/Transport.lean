import FastLDMI.Audit.Price.Period

/-! # A command-by-command projection of a full digit -/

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

theorem send_epoch (s : safe x.raw) (p : Epoch E x y i) :
    Sends g i (Epoch G (lower out x) (lower out y)) := by
  cases p with
  | go a b c =>
    obtain ⟨_,e,h⟩ := send_opening g s a
    obtain ⟨_,u,t⟩ := send_loop g (g.opening s a.erase).2 b
    obtain ⟨_,v,l⟩ := send_finish g c
    rw [enter_out,←g.window s,←enter_out] at u
    exact ⟨_,.go e u v,by simp only [cmd_append,h,t,l,List.map_append]⟩

theorem send_rounds (s : safe x.raw) (p : Rounds E x y i) :
    Sends g i (Rounds G (lower out x) (lower out y)) := by
  induction p with
  | done x d =>
    rw [count_out,←g.count s,←count_out] at d
    refine ⟨_,.done _ d,?_⟩
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append,List.map_nil]
  | more d a _ ih =>
    obtain ⟨_,e,h⟩ := send_epoch g s a
    obtain ⟨_,u,t⟩ := ih (g.epoch s a.erase).2
    rw [count_out,←g.count s,←count_out] at d
    refine ⟨_,.more d e u,?_⟩
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append,h,t,List.map_append]

theorem send_digit (s : safe x.raw) (p : Digit E x y i) :
    Sends g i (Digit G (lower out x) (lower out y)) := by
  cases p with
  | go a b =>
    obtain ⟨_,e,h⟩ := send_align g s a
    obtain ⟨_,u,t⟩ := send_rounds g (g.align s a.erase).2 b
    exact ⟨_,.go e u,by simp only [cmd_append,h,t,List.map_append]⟩

end FastLDMI.Audit.Price
