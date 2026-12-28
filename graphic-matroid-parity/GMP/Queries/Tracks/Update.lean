import GMP.Queries.Tracks.Ledger

/-!
# Starting the history and extending it by a simultaneous change
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

namespace Ledger

variable {l : Ledger G} {ids : Array ℕ}

theorem start {f : Finset (Fin m)} {rows : Array Tree.Row} (h : Tree.Chart G f rows)
    (small : room n m ≤ 2^bits) (Q : ℕ) :
    let z := History.init (GMP.encode G) rows bits
    (∃ l : Ledger G, l.time = 0 ∧ l.tree 0 = chartOn rows ∧ l.Present Q bits z.1) ∧
      z.2 ≤ 108+174*n+232*m := by
  obtain ⟨⟨rot,r,e⟩,time⟩ := init_spec h small Q
  let l : Ledger G :=
    ⟨0,rot,fun _ => chartOn rows,r,by
      intro i hi
      have eq : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact e.now⟩
  exact ⟨⟨l,rfl,rfl,e⟩,time⟩

theorem Present.step (h : Present l Q bits D) (tree : Spanning (n+1) (2*m+n) (home G) s)
    (ed : Edits (2*m+n) (l.tree l.time) s ids)
    (few : 2*ids.size+1 ≤ Q) (fit : (l.time+1)*Q ≤ 2^bits) :
    let z := History.append D ids
    (∃ l' : Ledger G, Goes l l' ids ∧ l'.tree l'.time = s ∧ Present l' Q bits z.1) ∧
      z.2 + credit bits Q (l.time+1) bits ≤
        appendCost bits Q ids.size + credit bits Q l.time bits := by
  obtain ⟨⟨a,snap,agree⟩,fee⟩ := Snapshot.append_spec h tree ed few fit
  let base : ℕ → ℕ → Bool := fun i => if i ≤ l.time then l.tree i else s
  have endval : base (l.time+1) = s := ite_eq_right (by omega)
  have old (i) (hi : i ≤ l.time) : base i = l.tree i := ite_eq_left hi
  have real : ∀ i ≤ l.time+1, Realizes G (base i) l.rot (a i) := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rw [endval]
      exact snap.now
    · have before := Nat.le_of_lt_succ hi
      rw [old _ before,agree _ before]
      exact l.real _ before
  let l' : Ledger G := ⟨l.time+1,l.rot,base,a,real⟩
  have eq : l'.tree l'.time = s := endval
  have goes : Goes l l' ids := ⟨rfl,rfl,old,agree,by rw [eq]; exact ed⟩
  exact ⟨⟨l',goes,eq,by unfold Present; rw [eq]; exact snap⟩,fee⟩

end Ledger
end GMP.Queries.Tracks
