import FastLDMI.PriceHistory

/-! # Exact erasure of commands in a guarded machine -/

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

def send (d : Command E) : Command G :=
  ⟨lower out d.source,d.request,out d.result,d.ticks,(g.call d.run).1⟩

theorem same {b e : Command G} (x : b.source = e.source) (r : b.request = e.request)
    (y : b.result = e.result) (t : b.ticks = e.ticks) : b = e := by
  cases b
  cases e
  dsimp only at x r y t
  subst_vars
  rfl

def Sends (i : Log E) (f : Log G → Prop) : Prop :=
  ∃ j, f j ∧ commands j = (commands i).map (send g)

theorem send_align (s : safe x.raw) (p : Align E x y i) :
    Sends g i (Align G (lower out x) (lower out y)) := by
  cases p with
  | @go x y a r =>
    have e : (norm G (lower out x)).value = (norm E x).value := by
      rw [norm_out,g.normalize s,norm_out]
    have q := (g.call r).1
    rw [← e] at q
    have h : lower out (Node.mk (norm E x).value y) =
        Node.mk (norm G (lower out x)).value (out y) := by rw [e];rfl
    rw [h]
    refine ⟨_,.go q,?_⟩
    simp only [alignPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,
      List.nil_append,List.map_cons,List.map_nil]
    exact congrArg (fun v => [v]) (same rfl (congrArg Request.align e) rfl rfl)

theorem send_ask (p : Ask E P ind c x y d i) :
    Sends g i (Ask G P ind c (lower out x) (lower out y) d) := by
  cases p with
  | @go _ h _ r =>
    rw [←g.answer h]
    refine ⟨_,.go (g.call r).1,?_⟩
    simp only [askPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.nil_append,
      List.map_cons,List.map_nil]
    rfl

theorem send_up (p : Up E P ind d x y i) :
    Sends g i (Up G P ind d (lower out x) (lower out y)) := by
  cases p with
  | go r =>
    refine ⟨_,.go (g.call r).1,?_⟩
    simp only [upPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.nil_append,
      List.map_cons,List.map_nil]
    rfl

theorem send_trial (p : Trial E z P x y d i) :
    Sends g i (Trial G z P (lower out x) (lower out y) d) := by
  cases p with
  | unit x u =>
    refine ⟨_,.unit _ u,?_⟩
    simp only [initialCheck,cmd_append,cmd_instructions,cmd_operations,List.nil_append,List.map_nil]
  | small l c a =>
    obtain ⟨_,v,m⟩ := send_ask g a
    refine ⟨_,.small l c v,?_⟩
    simp only [lowCheck,cmd_append,cmd_instructions,List.nil_append,m]
  | medium l c r a =>
    obtain ⟨_,v,m⟩ := send_ask g a
    refine ⟨_,.medium l c (g.call r).1 v,?_⟩
    simp only [lowCheck,cmd_append,cmd_instructions,cmd_issue,List.nil_append,m,List.map_append,
      List.map_cons,List.map_nil]
    rfl

end FastLDMI.Audit.Price
