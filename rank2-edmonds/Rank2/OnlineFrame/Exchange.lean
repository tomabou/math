import Rank2.Forest.TurnBanks
import Rank2.OnlineFrame.Padding

/-! Constant-time inverse map and fresh-row test. Logical embeddings
may use a choice inverse. The execution only checks the old owner bit. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T)

def fromOld (i : s.Next) : Bool :=
  Sum.elim (fun k => s.old (s.e k)) (fun _ => false) i.val

theorem old_iff (i : s.Next) : i ∈ Set.range s.keep ↔ fromOld s i = true := by
  constructor
  · rintro ⟨k,rfl⟩
    exact k.property
  rintro h
  rcases i with ⟨i|t,hi⟩
  · exact ⟨⟨i,h⟩,rfl⟩
  exact (Bool.false_ne_true h).elim

def inverse (i : s.Next) : s.Past ⊕ s.Fresh :=
  match i with
  | ⟨Sum.inl k, h⟩ =>
    if a : s.old (s.e k) = true then .inl ⟨k,a⟩
    else .inr ⟨⟨.inl k,h⟩,fun b => a ((old_iff _ _).mp b)⟩
  | ⟨Sum.inr t,h⟩ => .inr ⟨⟨.inr t,h⟩,fun b =>
    Bool.false_ne_true ((old_iff _ _).mp b)⟩

def forward : s.Past ⊕ s.Fresh → s.Next :=
  Sum.elim (fun i => ⟨.inl i.val,s.keeps _ i.property⟩) Subtype.val

theorem forward_eq (i : s.Past ⊕ s.Fresh) : forward s i = s.exchange i := by
  cases i <;> rfl

theorem inverse_ok (i : s.Next) : forward s (inverse s i) = i := by
  rcases i with ⟨i|t,hi⟩
  · simp only [inverse]
    split <;> rfl
  rfl

def move : s.Past ⊕ s.Fresh ≃ s.Next where
  toFun := forward s
  invFun := inverse s
  right_inv := inverse_ok s
  left_inv := by
    intro i
    apply s.exchange.injective
    rw [← forward_eq, inverse_ok, forward_eq]

theorem move_eq : move s = s.exchange := Equiv.ext (forward_eq s)

end Rank2.OnlineFrame
