import GeneralMatching.Driver.Spec
import GeneralMatching.Walk.AncestorsCode

/-! 同じ根の内部になった予約は時計を進めずに削除する。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


def discard (E : Context) (X : State) (e : ℕ) : Driver.Next :=
  let p := X.2.1.2
  let q := Priority.put E.1.1 p.2.1 e none
  .inl (X.1,(X.2.1.1,p.1,q,p.2.2),X.2.2)

namespace P
open WM.Machine WM.Machine.Code

def discard : Code ℝ (fun x : Input × ℕ => Walk.discard x.1.1 x.1.2 x.2) :=
  let a := arg.fst.snd
  let p := a.snd.fst.snd
  let q := (arg.fst.fst.fst.fst.pair (p.snd.fst.pair (arg.snd.pair (atom .none)))).seq Priority.P.put
  (a.fst.pair ((a.snd.fst.fst.pair (p.fst.pair (q.pair p.snd.snd))).pair a.snd.snd)).inl

theorem discard_time (E : Context) (X : State) (e : ℕ) :
    discard.time ((E,X),e) ≤ 300*square E.1.1 := by
  have := Priority.P.put_time E.1.1 e X.2.1.2.2.1 none
  have := square_le E.1.1
  unfold discard; scalar_time; omega

end P

theorem discard_spec (u : Resources E G) (h : Good E G d X M)
    (st : Stale E.1.1 M.F G X.2.1.2.2.1 (τ,.inr e)) :
    Driver.StepOk E G d X M (discard E X e) 1 := by
  obtain ⟨a,o,values,f,service,cover⟩ := h.funds
  obtain ⟨p,c,v⟩ := st.drop (e:=e) rfl service.present cover u.small
  refine ⟨M,⟨h.toFoundation,a,o,values,f,⟨service.sync,p,service.booked⟩,c⟩,?_⟩
  simp only [rank,units]
  omega

def Due (E : Context) (G : Network) (X : State) (M : World) (x : Notice) :=
  Stale E.1.1 M.F G X.2.1.2.2.1 x ∨
    Event M.F G M.s M.y X.1.1 x ∧ Safe M.F G M.y M.s (x.1-X.1.1)

def earliest (X : State) := soon X.2.1.2.2.1 X.2.1.2.2.2

theorem Good.next (h : Good E G d X M) (u : Resources E G) (pos : 0 < d) :
    ∃ x, earliest X = some x ∧ Due E G X M x := by
  obtain ⟨a,o,_,f,service,cover⟩ := h.funds
  exact cover.next service.present service.booked o h.scene h.ready.sm pos u.pairs

namespace P
open WM.Machine WM.Machine.Code

def earliest : Code ℝ Walk.earliest :=
  let a := arg.snd.fst.snd.snd
  ((a.fst.seq Trie.P.summary).pair (a.snd.seq Trie.P.summary)).seq Priority.P.best

theorem earliest_time (X : State) : earliest.time X ≤ 110 := by
  have := Trie.P.summary_time (W:=ℝ) X.2.1.2.2.1
  have := Trie.P.summary_time (W:=ℝ) X.2.1.2.2.2
  have := Priority.P.best_time (Trie.summary X.2.1.2.2.1) (Trie.summary X.2.1.2.2.2)
  unfold earliest; scalar_time; omega

end P
end
end GM.Walk
