import WLMI.ThreadBits.Stack

/-! # An invariant on the step and on the saved frames suffices at every recursion depth -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.ThreadBits
open History LV Model Height
open Twin (tree draw Link Joint)
variable {K X Y Z D : Type} [Field K] [DecidableEq K]
  {C : Machine K} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {p : Jet K X Y} {q : Jet K Y Z} {k t a b : ℕ} {x : V}

variable {E : Link D D} {u : X} {d : D} {f : X → Y} {g : D × Y → Y}
    {P : X → Prop} {S : D → Prop} {step : Jet K X ((X × D) ⊕ Y)}

theorem JTrace.nest (L : Laws C) (restore : Jet K (D × Y) Y) (B : Build K f b)
    (hp : Joint C.link I (Twin.sum (Twin.pair I E) J) step step)
    (hr : Joint C.link (Twin.pair E J) J restore restore)
    (hf : Twin.Program C.link I J B.program B.program)
    (hs : Flow.Maps step P (Flow.Next P S))
    (ha : ∀ x, P x → JTrace C k step (I.repr x))
    (ht : ∀ x, P x → C.safe k (tree B.program) (I.repr x))
    (hb : ∀ d, S d → ∀ y, JTrace C k restore (.prod (E.repr d) (J.repr y)))
    (m : ℕ) (hu : P u) :
    JTrace C k (Jet.nest step restore B m) (I.repr u) := by
  induction m generalizing u with
  | zero => exact JTrace.plain B (ht _ hu)
  | succ m ih =>
    rw [Jet.nest]
    apply JTrace.link L hp (ha _ hu)
    intro v
    have hh := hs u hu v
    cases e : Flow.out step u v with
    | inr y => exact JTrace.back_stop L restore _ (x:=J.repr y)
    | inl z =>
      rcases z with ⟨w,d⟩
      rw [e,Flow.Next] at hh
      have hq := Twin.Proofs.WLMI.LV.Jet.nest C.link I J E step step hp restore restore hr B B hf m
      exact JTrace.back L hq restore (ih hh.1) (fun _ => hb d hh.2 _)


theorem JTrace.many (L : Laws C) (A : Build K g a) (B : Build K f b)
    (hp : Joint C.link I (Twin.sum (Twin.pair I E) J) step step)
    (hr : Twin.Program C.link (Twin.pair E J) J A.program A.program)
    (hf : Twin.Program C.link I J B.program B.program)
    (hs : Flow.Maps step P (Flow.Next P S))
    (ha : ∀ x, P x → JTrace C k step (I.repr x))
    (ht : ∀ x, P x → C.safe k (tree B.program) (I.repr x))
    (hb : ∀ d, S d → ∀ y, C.safe k (tree A.program) (.prod (E.repr d) (J.repr y)))
    (m : ℕ) (hu : P u) :
    JTrace C k (Jet.many step A B m) (I.repr u) := by
  induction m generalizing u with
  | zero => exact JTrace.plain B (ht _ hu)
  | succ m ih =>
    rw [Jet.many]
    apply JTrace.link L hp (ha _ hu)
    intro v
    have hh := hs u hu v
    cases e : Flow.out step u v with
    | inr y => exact JTrace.after_stop L A _ (x:=J.repr y)
    | inl z =>
      rcases z with ⟨w,d⟩
      rw [e,Flow.Next] at hh
      have hq := Twin.Proofs.WLMI.LV.Jet.many C.link I J E step step hp A A hr B B hf m
      exact JTrace.after L hq A (ih hh.1) (fun _ => hb d hh.2 _)


end WLMI.ThreadBits
