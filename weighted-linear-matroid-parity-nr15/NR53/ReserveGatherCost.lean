import NR53.ReserveGather

/-! A bounded Boolean test and two elementary array accesses suffice at each filter iteration. The directory test is charged proportional to its search depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}

theorem fixed_blank : Fixed F (fun _ : X => blank) :=
  fixed_nil.pair (Fixed.bit false).empty

theorem paid_gather {f : I → ℕ → Bool} {V : I → ℝ}
    (a : Paid F x J₁ T) (d : Paid F x D T)
    (h : Budget T) (v : Budget V) (b : ∀ i, ((D i).1:ℝ)*V i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (x j.1,j.2)) (fun j => f j.1 j.2) (fun j => V j.1)) :
    Paid F x (fun i => gather (f i) (J₁ i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun i u j => if f i j then enter u j else u) h v d a b
  let J := I × Shelf × ℕ
  have p := Paid.input (F:=F) (T:=fun j : J => V j.1)
    (a:=fun j : J => (x j.1,j.2.1,j.2.2))
  have y := (p.fst.pair p.snd.snd).seq (g.pull fun j : J => (j.1,j.2.2))
  exact (y.pair p.snd).thenFixed (Fixed.left.branch
    (fixed_enter Fixed.right.fst Fixed.right.snd) Fixed.right.fst) (fun j => v j.1)

theorem paid_clear (w : Paid F x W T) (k : Paid F x K T) (d : Paid F x D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ)*((K i:ℝ)+1) ≤ T i) :
    Paid F x (fun i => gather (dormant (W i) (K i)) blank (D i)) T := by
  apply (w.pair (k.pair d)).seq
  refine paid_gather (f:=fun i => dormant (W i) (K i))
    (x:=fun i => (W i,K i,D i)) (D:=D) (J₁:=fun _ => blank) (V:=fun i => (K i:ℝ)+1)
    (fixed_blank.paid _ h) Paid.input.snd.snd h (fun _ => by simp) b ?_
  exact paid_dormant Paid.input.fst.fst Paid.input.fst.snd.fst Paid.input.snd
    (fun _ => by simp) (fun _ => by simp)

end NR53.Reserve
