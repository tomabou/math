import FastLDMI.Blocking.Pipe.Deposit

/-! Named comparison requests and lazy activation of their two inputs. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}
omit [Fintype I]

structure Packet (I X K : Type) where
  a : X
  b : X
  x : I → K
  y : I → K

variable {j : Packet I X K}

def Packet.start (j : Packet I X K) (s : Tape X I K Y) :=
  (s.admit j.a j.x).admit j.b j.y

def Packet.names (j : Packet I X K) (F : Finset X) := insert j.b (insert j.a F)

def Packet.supply (j : Packet I X K) (t : Lane.Tree I) : Argument I X K :=
  ⟨j.x,j.y,j.a,j.b,t⟩

structure Admissible (c : Machine I X) (S L : Finset I) (F : Finset X)
    (s : Tape X I K Y) (j : Packet I X K) : Prop where
  ownA : Outside c j.a
  ownB : Outside c j.b
  licenseA : Licensed c (L \ S) F j.a
  licenseB : Licensed c (L \ S) F j.b
  valA : Consistent L s j.a j.x
  valB : Consistent L (s.admit j.a j.x) j.b j.y

theorem Packet.static :
    (j.start s₀).child = s₀.child ∧ (j.start s₀).listed = s₀.listed ∧
    (j.start s₀).spare = s₀.spare := by
  simp only [start,Tape.admit_same.1,Tape.admit_same.2.1,Tape.admit_same.2.2,and_self]

theorem Packet.enlarges : F ⊆ j.names F := (subset_insert ..).trans (subset_insert ..)

theorem Packet.left : j.a ∈ j.names F := mem_insert_of_mem (mem_insert_self ..)

theorem Packet.right : j.b ∈ j.names F := mem_insert_self ..

theorem Admissible.activate (u : Ready A S L c okay s₀)
    (a : Admissible c S L F s₀ j) :
    Ready A S L c okay (j.start s₀) ∧ Stage s₀ (j.start s₀) 0 ∧
    Names (j.start s₀).book j.a j.x ∧ Names (j.start s₀).book j.b j.y := by
  obtain ⟨v,t,x⟩ := u.admit a.valA
  obtain ⟨w,p,y⟩ := v.admit a.valB
  exact ⟨w,t.chain p,p.names x,y⟩

theorem Admissible.deposit (u : Ready A S L c okay s₀)
    (a : Admissible c S L F s₀ j) (h : F ⊆ s₀.book.used) :
    Deposit c m s₀ F (j.start s₀) (j.names F) := by
  have z := Memo.deposit (m:=m) u a.valA h
  exact z.chain (Memo.deposit (u.admit a.valA).1 a.valB z.used)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
