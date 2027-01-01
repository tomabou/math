import FastLDMI.Audit.Epoch.Mail

/-! Each layer has a fixed pointer annotation on an outgoing message.
Delivery through a layer replaces a pending tag with its new incoming tag.
The controller, not the annotation, determines the result and the charge. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

def received (A : I → I → K) (X : Type) : Signal I (Mail X I K) where
  valid C y h := h.1 = none ∧ Open A C h.2 y.y
  grow e p := ⟨p.1,p.2.more e⟩

def Resident (_A : I → I → K) (a : Signal I P) :=
  ∀ {C x t}, a.valid C x t → (∀ i, t.1 = some i ∨ t.2 = some i → i ∈ C)

omit [LinearOrder I] [Field K] [DecidableEq K] [Fintype I] in
theorem resident_plain : Resident A (plain I P) := by
  intro C x t h i
  change t = (none,none) at h
  rw [h]
  simp

omit [LinearOrder X] [Fintype X] [LinearOrder I] [Field K] [DecidableEq K] [Fintype I] in
theorem resident_received : Resident A (received A X) := by
  intro C x t h i e
  rcases e with e|e
  · rw [h.1] at e;contradiction
  exact (h.2 i e).1

/-- The readable stock is fixed for the duration of one delivery. -/
def Permit (C E : Finset I) : {P Q R : Type} → {p : Driver I P Q R} →
    Controller w p → R → Prop
  | _,_,_,_,.regular _ _,_ => w.stock ⊆ C
  | _,_,_,_,.credit,s => Granted w C E s

structure Rule (k : Controller w p) (a : Signal I P) (b : Signal I Q) where
  queue : Finset I → Finset I → R → Tag I → Prop
  send : R → Tag I → Q → Tag I
  grow : ∀ {C E F G s z}, C ⊆ F → E ⊆ G → queue C E s z → queue F G s z
  gate : ∀ {C E s z}, queue C E s z → Permit C E k s
  take : ∀ {C E s z g x t}, C ⊆ E → queue C E s z → p s = .need g →
    a.valid C x t → queue C E (g x) t
  give : ∀ {C E s z e r}, C ⊆ E → queue C E s z → p s = .give e r →
    queue C (e.bill.stock E) r (localTag I) ∧
    ∀ y, e.message = some y → b.valid (e.bill.stock E) y (send s z y)

omit [Fintype I] in
theorem enlarged (C : Finset I) (e : Pulse I Q) : C ⊆ e.bill.stock C :=
  subset_union_left

omit [Fintype I] [Fintype X] in
theorem empty_gate (u : w.stock = ∅) (op : Compiled w n p) (h : n ≤ 59000) :
    Permit C E (.regular op h) s := by
  change w.stock ⊆ C
  rw [u]
  exact empty_subset _

def independent (a : Signal I P) (b : Signal I Q) (op : Compiled w n p)
    (h : n ≤ 59000) (u : w.stock = ∅) (_ : Resident w.matrix a)
    (o : ∀ C y, b.valid C y (localTag I)) :
    Rule (.regular op h) a b where
  queue _ _ _ _ := True
  send _ _ _ := localTag I
  grow _ _ _ := trivial
  gate _ := empty_gate u _ _
  take _ _ _ _ := trivial
  give _ _ _ := ⟨trivial,fun y _ => o _ y⟩

def creditRule (w : Zone I X K) : Rule (w:=w) .credit (cleared w) (deferred w) where
  queue C E r _ := Granted w C E r
  send r _ := posted r
  grow x y z := z.grow x y
  gate h := h
  take _ v z u := v.read z u.2
  give l h v := ⟨h.give v,fun _ x => (deferred w).grow (enlarged _ _) (h.sent l v x)⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
