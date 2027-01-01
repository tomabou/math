import FastLDMI.Blocking.Pipe.WarmBranch

/-! Descent, return and postprocessing preserve the funded reference invariant, including every suspended ancestor of the current vector. -/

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

variable {z : Cargo I (Chit I X K)}

variable {cold cool thin : X → Option I} {G₀ G₁ : Finset I}
    {key key' : Option I} {pile : List (Option I)}

theorem sheltered_after (v : Vault c T A m cold) (a : Shelf c T F₀ cold trail)
    (y : Watch T H A F₀ (afterB A T c φ m U trail)) :
    Sheltered c T A F₀ G₀ cold [] (afterB A T c φ m U trail) := by
  cases trail with
  | stop => exact ⟨v,rfl⟩
  | first f k u h => exact ⟨v,⟨Hot.child a.1 v y,a.1,a.2⟩,rfl⟩
  | second f k u W h => exact ⟨v.repay,⟨a.1,a.2⟩,rfl⟩

theorem sheltered_pop (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (h : Available T T (cold e)) (k : Stacked c T A F₀ G₀ hook pile) :
    Sheltered c T A F₀ G₀ cold pile (unwound parent m skip e hook) := by
  cases hook with
  | stop =>
    have p : pile = [] := k
    subst pile;exact sheltered_exit v a
  | resume b t x u =>
    cases pile with
    | nil => exact False.elim k
    | cons => exact ⟨v.tie,a,h,k⟩
  | tie => exact ⟨v.tie,a,h,k⟩

def descendBits (c : Machine I X) (A : I → I → K) (cold : X → Option I)
    (m : ActiveTape X I K) (e : X) (x : I → K) (ps : List (Option I)) :=
  let δ := c.deck m e
  match δ.scan m.book (weak c A x (ps.headD none)) with
  | none => ps.tail
  | some i => cold (δ.which m.book i) :: ps

theorem sheltered_descent (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (h : Available T T (cold e)) (t : Delayed c T A F₀ G₀ tag x key)
    (k : Stacked c T A F₀ G₀ hook pile) (g : Scheme T c.H c.base A)
    (r : descent c parent m skip e tag x hook = .give ep dst) :
    Sheltered c T A F₀ (expand G₀ ep.column) cold
      (descendBits c A cold m e x (key::pile)) dst := by
  unfold descent at r
  unfold descendBits
  dsimp only [List.headD_cons]
  rw [t.scan g]
  cases w : (c.deck m e).scan m.book x with
  | none =>
    simp only [w] at r
    cases r
    exact ⟨v.commit,a,h,k⟩
  | some i =>
    simp only [w] at r
    cases r
    exact ⟨v,a,h,v.descend g w,t.more (subset_insert ..),k.more (subset_insert ..)⟩

def metadata (c : Machine I X) (L : Finset I) (A : I → I → K)
    (cold : X → Option I) (ps : List (Option I)) :
    Cursor I X K → (X → Option I) × List (Option I)
  | .start q m => (cold,chosenBits c cold m q.face.left (q.face.right c))
  | .branch q m k => (branchBits A cold m k q.face,[])
  | .bottom q m => (bottomBits L cold c q m,[])
  | .flat q m a b => flatBits L c cold m a b
  | .walk _ m _ e _ x _ => (cold,descendBits c A cold m e x ps)
  | _ => (cold,ps)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
