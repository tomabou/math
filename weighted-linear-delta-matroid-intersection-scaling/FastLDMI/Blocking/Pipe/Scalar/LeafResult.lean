import FastLDMI.Blocking.Pipe.Scalar.ProxyResult

/-! An empty screened lane charges its right mask. Every other leaf explicitly restores the flat question, including any fresh left name. -/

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

namespace Scalar
variable [Fintype X] {w : Zone I X K}
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {events : List (StageEvent I (Chit I X K) (Mail X I K) (Cursor I X K))}
    {word₀ word₁ word₂ : List (Mail X I K)}
variable {r₀ r₁ r₂ : Reply I K} {path path' : PathLog I X K}
    {flat : FlatLog I X K} {duel duel' : DuelLog I X K}
    {sides : Sides I}
theorem leaf_stitch (h : Clean c q₀ parent.face.left (parent.face.right c))
    (l : Stitch mode A S L c (bottomB L c parent (trim q₀)) dst []
      q₀.child.log o₁ hit st) :
    Stitch mode A S L c (.start parent (trim q₀)) dst [.leaf] q₀.child.log o₁ hit
      (.beginAt parent.face.left (parent.face.right c) .clear ::
        wipeOut c L (trim q₀) parent.face :: st) := by
  have g := Stitch.emit (src:=.bottom parent (trim q₀)) (ep:=pause) rfl l
  have k := Stitch.input (src:=.read parent (trim q₀)) (tk:=.leaf)
    (get:=dig parent (trim q₀)) rfl g
  exact clean_input h k

theorem empty_log (h : Clean c q₀ j₀.name (j₀.peer c)) (w : j₀.tree = .leaf)
    (z : j₀.test c L = none) :
    Recovers mode A S L c sink ψ (j₀.left,j₀.right) ⟨φ,Face.job j₀,trail⟩ q₀ j₀.tree
      (j₀.seal S L c ψ (j₀.empty q₀)) := by
  let u : TaskB I X K := ⟨φ,Face.job j₀,trail⟩
  change Recovers mode A S L c sink ψ (j₀.left,j₀.right) u q₀ j₀.tree
    (sealAt (L \ S) ψ c u (j₀.left,j₀.right) j₀.tree (j₀.empty q₀))
  rw [w]
  have k : bottomB L c u (trim q₀) = .confirm u (trim q₀) ∅ := by
    simp only [u,bottomB,Face.job,Job.test] at z ⊢
    rw [if_pos z]
  have y : wipeOut c L (trim q₀) u.face = .empty := by
    simp only [u,wipeOut,Face.job,Job.test] at z ⊢
    rw [if_pos z]
  have d := leaf_stitch (mode:=mode) (A:=A) (S:=S) (L:=L) (parent:=u)
    (dst:=.confirm u (trim q₀) ∅) (o₁:=q₀.child.log) (st:=[]) (hit:=false) h
    (by rw [k];exact Stitch.stay)
  rw [y] at d
  exact recover (duel:=.empty j₀.name (j₀.peer c)) trivial rfl rfl .empty Screened.leaf d

theorem flat_job_log (h : Clean c q₀ j₀.name (j₀.peer c)) (w : j₀.tree = .leaf)
    (z : j₀.test c L ≠ none) (e₀ : q₀.spare = e :: μ)
    (v : FlatRun c L (logged sink) (j₀.wipe q₀ e μ) e (j₀.peer c) q₁ ans R tree) :
    Recovers mode A S L c sink ψ (j₀.left,j₀.right) ⟨φ,Face.job j₀,trail⟩ q₀ j₀.tree
      (j₀.seal S L c ψ (j₀.returned c q₁ ans R tree)) := by
  let u : TaskB I X K := ⟨φ,Face.job j₀,trail⟩
  have l : (trim q₀).spare = e::μ := e₀
  obtain ⟨d,a,g,f,r,k⟩ := flat_log (A:=A) (S:=S) v u mode
  have b : wins (j₀.returned c q₁ ans R tree).reply = ans.isSome := by cases ans <;> rfl
  unfold Job.test at z
  have y : wipeOut c L (trim q₀) u.face = .wipe (some (e,j₀.lane.screen)) := by
    simp only [u,wipeOut,Face.job,if_neg z,l,List.headD_cons]
  have q : bottomB L c u (trim q₀) =
      orientB c u (trim (j₀.wipe q₀ e μ)) e (j₀.peer c) := by
    simp only [u,bottomB,Face.job,if_neg z,l,List.headD_cons,List.tail_cons,
      Job.wipe,trim_write,Job.peer]
  change Recovers mode A S L c sink ψ (j₀.left,j₀.right) u q₀ j₀.tree
    (sealAt (L \ S) ψ c u (j₀.left,j₀.right) j₀.tree (j₀.returned c q₁ ans R tree))
  rw [w]
  refine recover (duel:=.flat j₀.name (j₀.peer c) (some (e,j₀.lane.screen)) d)
    (sz:=[.leaf]) a (g.trans b.symm) ?_ r Screened.leaf ?_
  · change d.eval L c.ord (insertFresh q₀.book (some (e,j₀.lane.screen))) = _ at f
    rw [DuelLog.eval,f];rfl
  rw [b]
  rw [← q] at k
  have o := leaf_stitch (q₀:=q₀) (parent:=u) h k
  rw [y] at o
  exact o

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
