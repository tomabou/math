import FastLDMI.Audit.Price.Trial

/-! # Every computed trial is consumed by a bounded move -/

namespace FastLDMI.Audit.Price
open Numeric Numeric.Dispatch CallTree
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 3300

variable {I K X : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock} {l : Dual.Limits}
  {i j : Log E} {z : Zone} {P : Mask m} {r : Route m}
  {k : Choice} {w : Window} {d : Fin m → ℕ} {ind : Bool} {c : Option ℕ}

theorem common (s : Dual.CommonRun l E z P x y a) (h : Cap (E.n+1) z.cap) :
    ∃ i, CallTree.Common E z P x y i ∧ Listed l i := by
  cases s with
  | go test up al b _ =>
    obtain ⟨_,p,_⟩ := Trial.exists test
    obtain ⟨_,q,_⟩ := Up.exists up
    obtain ⟨_,r,_⟩ := Align.exists al
    exact ⟨_,.go p q r,cat (cat (trial p b.width h b.before.safe.length) (raise q b)) (alignment r)⟩

theorem individual (s : Dual.IndividualRun l E P x y a) :
    ∃ i, Individual E P x y i ∧ Listed l i := by
  cases s with
  | go test up mx al b _ _ =>
    obtain ⟨_,p,_⟩ := Ask.exists test
    obtain ⟨_,q,_⟩ := Up.exists up
    obtain ⟨_,r,_⟩ := Align.exists al
    exact ⟨_,.go p q mx r,cat (cat (cat (request p b.width (by intro _ e; cases e) b.before.safe.length) (raise q b))
      (listed mx trivial)) (alignment r)⟩

theorem choice {R : X} {n : ℕ} (u : E.call x .sizes R n) :
    Listed l (issue u ++ choiceLog E ⟨x.tree,R⟩) := by
  refine cat (listed u trivial) (empty ?_)
  simp only [choiceLog,cmd_append,cmd_instructions,cmd_operations,List.nil_append]

theorem action (s : Dual.AfterRun l E z x k y r a) (h : Cap (E.n+1) z.cap) :
    ∃ i, After E z x k y r i ∧ Listed l i := by
  cases s with
  | cut => exact ⟨_,.cut,empty (cmd_instructions ..)⟩
  | retry => exact ⟨_,.retry,empty (cmd_instructions ..)⟩
  | special p tag _ =>
    rw [←select_out] at tag ⊢
    exact ⟨_,.choose (.special p tag),choice p⟩
  | common p tag _ run =>
    rw [←select_out] at tag run
    obtain ⟨_,go,e⟩ := common run h
    exact ⟨_,.choose (.common p tag go),cat (choice p) e⟩

theorem period (s : Dual.StageRun l E w x y r a) (b : Cap (E.n+1) w.zone.cap) :
    ∃ i, Stage E w x y r i ∧ Listed l i := by
  cases s with
  | go _ p _ q =>
    obtain ⟨_,g,_⟩ := Search.exists p
    rw [←after_out] at q
    obtain ⟨_,h,u⟩ := action q b
    exact ⟨_,.go g h,cat (cat (cat (empty (cmd_operations ..)) (search g))
      (empty (cmd_operations ..))) u⟩

theorem interval (s : Dual.LoopRun l E w x y r a) (b : Cap (E.n+1) w.zone.cap) :
    ∃ i, Loop E w x y r i ∧ Listed l i := by
  induction s with
  | stop p d =>
    obtain ⟨_,g,u⟩ := period p b
    exact ⟨_,.stop g d,cat u (empty (cmd_instructions ..))⟩
  | next p _ ih =>
    obtain ⟨_,g,u⟩ := period p b
    obtain ⟨_,h,v⟩ := ih
    exact ⟨_,.next g h,cat (cat u (empty (cmd_instructions ..))) v⟩

end FastLDMI.Audit.Price
