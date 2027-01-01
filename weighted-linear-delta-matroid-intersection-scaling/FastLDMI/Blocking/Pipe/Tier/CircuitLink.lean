import FastLDMI.Blocking.Pipe.Tier.CircuitEmit

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]


def link (a b : X) (n : ℕ) (s : Table q I K) : Result (Table q I K × Unit) :=
  chain (fetch a s) fun i s =>
  chain (fetch b s) fun j s =>
  chain (combine i n s) fun k s =>
  chain (combine k j s) fun l s => write a b l s

theorem Stores.link (h : Stores R s b₀) (a b : X) (u : Mask R s.pad n U) :
    Run R s (b₀.link a b U) (trivialOut I) (Wire.link a b n s) 9 := by
  unfold Wire.link
  refine (h.fetch a).chain (m:=7) ?_
  intro s₁ i e₁ h₁ mi
  refine (h₁.fetch b).chain (m:=5) ?_
  intro s₂ j e₂ h₂ mj
  refine (h₂.combine (Mask.grow mi e₂) (u.grow (e₁.trans e₂))).chain (m:=3) ?_
  intro s₃ k e₃ h₃ mk
  refine (h₃.combine mk (Mask.grow mj e₃)).chain (m:=1) ?_
  intro s₄ l e₄ h₄ ml
  exact h₄.write a b ml

def attach (a b e : X) (s : Table q I K) : Result (Table q I K × Unit) :=
  chain (fetch e s) fun i s => link a b i s

theorem Stores.attach (h : Stores R s b₀) (a b e : X) :
    Run R s (b₀.link a b (b₀.hold e)) (trivialOut I) (Wire.attach a b e s) 11 := by
  unfold Wire.attach
  refine (h.fetch e).chain (m:=9) ?_
  intro s₁ i e₁ h₁ mi
  exact h₁.link a b mi

def add (a : X) (x : I → K) (s : Table q I K) : Result (Table q I K × Unit) :=
  let r := Directory.introduce q s.names.table a false
  ⟨({s with names := ⟨r.value,(s.names.good.introduce a false).funded⟩,used := insert a s.used,val := Function.update s.val a x, mask := Function.update s.mask a (.ref 0)},()),
    fields 5 + callWith 3 + r.cost + formNode 1 + storeFields 4 + produce 2⟩

theorem Stores.add (h : Stores R s b₀) (a : X) (x : I → K) :
    Run R s (b₀.add a x) (trivialOut I) (Wire.add a x s) 1 := by
  have t := s.names.good.introduce a false
  have e := t.value
  have l := t.cost
  refine ⟨.refl _,⟨?_,?_,?_,?_⟩,trivial,Nat.le_succ _,
    by simp only [Wire.add,Registry.credit,rate];scalar_charges⟩
  · change _ = Function.update s.names.key a a at e
    rw [h.key] at e
    exact e
  · simp only [Wire.add,Memo.add,h.used]
  · simp only [Wire.add,Memo.add,h.val]
  intro j
  simp only [Wire.add,Memo.add,Function.update_apply]
  split
  · exact .ref (.zero ..)
  exact h.mask _


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
