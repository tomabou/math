import FastLDMI.Blocking.Pipe.Cart

/-! The receiver accumulates only column tags received on its input channel. This restriction applies even to the speculative continuation. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

def expand (F : Finset I) : Option I → Finset I
  | none => F
  | some k => insert k F

def invoice (c : Machine I X) (T : Finset I) (a : X) : Option I :=
  rowTable c.ord (fun i => if i ∈ T then some i else none) (fun _ => none) a

def preA (c : Machine I X) (T : Finset I) : Cargo I (Chit I X K) → Option I
  | (.item j _,_) => invoice c T j.a
  | _ => none

def preB (c : Machine I X) (T : Finset I) : Cargo I (Chit I X K) → Option I
  | (.item j _,_) => invoice c T j.b
  | _ => none

def grant (c : Machine I X) (T F : Finset I) (z : Cargo I (Chit I X K)) :=
  expand (expand (expand F z.2) (preA c T z)) (preB c T z)

def certify (T : Finset I) (φ : I → I) : Cargo I (Chit I X K) → Chit I X K
  | (.fork k,t) => if k ∈ T ∧ t = some (φ k) then .fork k else .leaf
  | _ => .leaf

def screened (T : Finset I) (s : Cursor I X K) (z : Cargo I (Chit I X K)) :=
  match s with
  | .read q _ | .swallow q _ _ _ => certify T q.φ z
  | _ => z.1

abbrev CargoB (I X K : Type) := Driver I (Cargo I (Chit I X K)) (Mail X I K)
  (Finset I × Cursor I X K)

def dropB (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X) :
    CargoB I X K :=
  fun s => match followB mode (restricted s.1 A) S L c s.2 with
  | .give e t => .give e (s.1,t)
  | .need f => .need fun z => (grant c (L \ S) s.1 z,f (screened (L \ S) s.2 z))

def honest (T : Finset I) : Chit I X K → Prop
  | .item _ _ => False
  | .leaf => True
  | .fork k => k ∈ T

theorem certify_honest (w : honest T tk) : certify T φ (tk,toll φ tk) = tk := by
  cases tk with
  | item => exact False.elim w
  | leaf => rfl
  | fork k =>
    have x : k ∈ T := w
    simp [certify,toll,x]

theorem screened_honest (h : Clear T φ F₀ src) (w : honest T tk) :
    screened T src (tk,toll φ tk) = tk := by
  cases src with
  | read q _ =>
    rw [screened,show q.φ = φ from h.1]
    exact certify_honest w
  | swallow q _ _ _ =>
    rw [screened,show q.φ = φ from h.1.1]
    exact certify_honest w
  | _ => rfl

theorem supplied (h : honest T tk) :
    F₀ ⊆ grant c T F₀ (tk,toll φ tk) ∧ Attached T φ (grant c T F₀ (tk,toll φ tk)) tk := by
  cases tk with
  | item => exact False.elim h
  | leaf => exact ⟨Subset.refl _,trivial⟩
  | fork => exact ⟨subset_insert _ _,h,mem_insert_self _ _⟩

theorem honest_word (w : tree.visited ⊆ T) (r : tk ∈ word X K tree) : honest T tk := by
  induction tree with
  | leaf => simp [word] at r;subst tk;trivial
  | fork k a b ih jh =>
    simp only [word,List.cons_append,List.mem_cons,List.mem_append] at r
    rcases r with r|r|r
    · subst tk;exact w (mem_insert_self _ _)
    · exact ih (Subset.trans subset_union_left
        (Subset.trans (subset_insert _ _) w)) r
    exact jh (Subset.trans subset_union_right
      (Subset.trans (subset_insert _ _) w)) r

theorem Screened.honest (z : Screened tree sz hit R) (w : tree.visited ⊆ T) :
    ∀ tk ∈ sz, honest T tk :=
  fun _ r => honest_word w (z.prior.subset r)

theorem drop_need (h : Clear (L \ S) φ F₀ src)
    (e : followB mode A S L c src = .need get) :
    dropB mode A S L c (F₀,src) =
      .need fun z => (grant c (L \ S) F₀ z,get (screened (L \ S) src z)) := by
  simp [dropB,Clear.local (mode:=mode) (A:=A) (c:=c) h,e]

theorem drop_give (h : Clear (L \ S) φ F₀ src)
    (e : followB mode A S L c src = .give ep dst) :
    dropB mode A S L c (F₀,src) = .give ep (F₀,dst) := by
  simp [dropB,Clear.local (mode:=mode) (A:=A) (c:=c) h,e]

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
