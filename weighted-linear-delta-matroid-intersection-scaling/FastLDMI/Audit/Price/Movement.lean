import FastLDMI.Audit.Price.Command

/-! # Correspondence of physical moves and choice commands -/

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

theorem send_common (p : CallTree.Common E z P x y i) :
    Sends g i (CallTree.Common G z P (lower out x) (lower out y)) := by
  cases p with
  | go a b c =>
    obtain ⟨_,e,h⟩ := send_trial g a
    obtain ⟨_,f,j⟩ := send_up g b
    obtain ⟨_,r,k⟩ := send_align g (g.up b.erase).2 c
    exact ⟨_,.go e f r,by simp only [cmd_append,h,j,k,List.map_append]⟩

theorem send_individual (p : Individual E P x y i) :
    Sends g i (Individual G P (lower out x) (lower out y)) := by
  cases p with
  | go a b r c =>
    obtain ⟨_,e,h⟩ := send_ask g a
    obtain ⟨_,f,j⟩ := send_up g b
    obtain ⟨_,u,k⟩ := send_align g (g.call r).2 c
    refine ⟨_,.go e f (g.call r).1 u,?_⟩
    simp only [cmd_append,h,j,k,cmd_issue,List.map_append,List.map_cons,List.map_nil]
    rfl

theorem send_search (p : Search E z x y i) :
    Sends g i (Search G z (lower out x) (lower out y)) := by
  cases p with
  | go a b =>
    obtain ⟨_,e,h⟩ := send_align g (g.call a).2 b
    refine ⟨_,.go (g.call a).1 e,?_⟩
    simp only [searchPre,cmd_append,cmd_instructions,cmd_issue,h,List.nil_append,List.map_append,
      List.map_cons,List.map_nil]
    rfl

include g in
theorem via_select (s : safe x.raw) :
    (CallTree.select G (lower out x)).value = (CallTree.select E x).value := by
  rw [select_out,select_out,g.pick s]

theorem send_pick (p : Pick E z x y r i) :
    Sends g i (Pick G z (lower out x) (lower out y) r) := by
  cases p with
  | @special x v a run tag =>
    have h := via_select g (x:=⟨x.tree,v⟩) (g.call run).2
    rw [←h] at tag ⊢
    refine ⟨_,.special (g.call run).1 tag,?_⟩
    simp only [choiceLog,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.append_nil,
      List.map_cons,List.map_nil]
    rfl
  | @common x v a y b run tag t =>
    have h := via_select g (x:=⟨x.tree,v⟩) (g.call run).2
    obtain ⟨_,e,u⟩ := send_common g t
    rw [←h] at tag e
    refine ⟨_,.common (g.call run).1 tag e,?_⟩
    simp only [choiceLog,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.append_nil,
      List.map_cons,List.map_nil,u,List.map_append]
    rfl

theorem send_after (p : After E z x k y r i) :
    Sends g i (After G z (lower out x) k (lower out y) r) := by
  cases p with
  | cut => exact ⟨_,.cut,by simp only [pairTransfer,cmd_instructions,List.map_nil]⟩
  | retry => exact ⟨_,.retry,by simp only [pairTransfer,cmd_instructions,List.map_nil]⟩
  | choose a =>
    obtain ⟨_,e,u⟩ := send_pick g a
    exact ⟨_,.choose e,u⟩

end FastLDMI.Audit.Price
