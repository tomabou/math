import FastLDMI.PriceHistory

/-! # Width replies and the subsequent additions, command by command

The input widths, result increments and endpoint additions below are
read from the very command in the logged execution. -/

namespace FastLDMI.Audit.Price
open Numeric Numeric.Dispatch CallTree
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 3300

variable {I K X : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock} {l : Dual.Limits}
  {i j : Log E} {z : Zone} {P : Mask m} {r : Route m}
  {k : Choice} {w : Window} {d : Fin m → ℕ} {ind : Bool} {c : Option ℕ}

def Cap (b : ℕ) (v : Option ℕ) := ∀ u, v = some u → u ≤ b

theorem budget (h : t ≤ E.n) (x : Node t m X) :
    Cap (E.n+1) (E.window x).zone.cap := by
  rw [Engine.window_eq E x h]
  intro u a
  simp only [Zone.make,Zone.cap] at a
  split at a
  · cases a; omega
  split at a
  · cases a
    unfold Zone.span
    exact Nat.succ_le_succ ((Nat.div_le_self ..).trans (Nat.sub_le ..))
  cases a

theorem incident (x : Node t m X) (z : Cap (E.n+1) c) (s : x.tree.lengthSum ≤ l.length)
    (j : Fin m) :
    Cap (max l.length (E.n+1)) ((ceilings x c).value j) := by
  intro u v
  rw [ceilings_out] at v
  rcases (x.tree.least_limit c (List.finRange m) j).hit u v with b | ⟨e,_,b,rfl⟩
  · exact (z u b).trans (le_max_right ..)
  have h : x.tree.len e ≤ x.tree.lengthSum :=
    Finset.single_le_sum (f:=x.tree.len) (fun _ _ => Nat.zero_le _)
      ((x.tree.mem_incident j e).mp b).1
  exact h.trans (s.trans (le_max_left ..))

def Legal (l : Dual.Limits) (a : Command E) : Prop :=
  match a.request with
  | .prepare L => L ≤ E.n+1
  | .width _ _ lim => Dual.WidthBound l (E.views.answer a.result) ∧
      ∀ j, Cap (max l.length (E.n+1)) (lim j)
  | .raise _ _ d δ =>
      δ = (Engine.results a.source d).out.2 ∧ Dual.Shift l E a.source d a.target
  | _ => True

def Listed (l : Dual.Limits) (i : Log E) : Prop :=
  ∀ a ∈ commands i, Legal l a

theorem cat (u : Listed l i) (v : Listed l j) : Listed l (i ++ j) := by
  intro c mem
  rw [cmd_append,List.mem_append] at mem
  exact mem.elim (u c) (v c)

theorem empty (h : commands i = []) : Listed l i := by
  intro c u
  simp only [h,List.not_mem_nil] at u

theorem listed {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) (h : Legal l (actual r)) : Listed l (issue r) := by
  intro a p
  rw [cmd_issue,List.mem_singleton] at p
  subst a
  exact h

theorem alignment (h : Align E x y i) : Listed l i := by
  cases h with
  | go p =>
    refine cat (empty ?_) (listed p trivial)
    simp only [alignPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem request (h : Ask E P ind c x y d i) (p : Dual.WidthBound l d)
    (q : Cap (E.n+1) c) (s : y.tree.lengthSum ≤ l.length) : Listed l i := by
  cases h with
  | @go x _ _ a =>
    refine cat (empty ?_) (listed a ⟨p,incident (E:=E) x q s⟩)
    simp only [askPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem trial (h : Trial E z P x y d i) (p : Dual.WidthBound l d)
    (q : Cap (E.n+1) z.cap) (s : y.tree.lengthSum ≤ l.length) : Listed l i := by
  cases h with
  | unit =>
    apply empty
    simp only [initialCheck,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
  | small _ _ a =>
    exact cat (empty (cmd_instructions ..)) (request a p (by intro _ b; cases b) s)
  | medium _ eq prep a =>
    exact cat (cat (empty (cmd_instructions ..)) (listed prep (q _ eq)))
      (request a p (by rw [←eq]; exact q) s)

theorem raise (h : Up E P ind d x y i) (s : Dual.Shift l E x d y) : Listed l i := by
  cases h with
  | go q =>
    refine cat (empty ?_) (listed q ?_)
    · simp only [upPre,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
    exact ⟨congrArg Prod.snd (move_out ..),s⟩

theorem search (h : Search E z x y i) : Listed l i := by
  cases h with
  | go p g =>
    refine cat (cat (empty (cmd_instructions ..)) (listed p ?_)) (alignment g)
    cases h : z.high <;> simp [Legal,actual,Engine.searchRequest,h]

end FastLDMI.Audit.Price
