import FastLDMI.Window.Work.Commit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

def moveKey (d : Desk V K) (m : V → V) (fromKey toKey j : V) :=
  (⟨some (if d.tag m j = fromKey then toKey else d.tag m j),
    steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,
      .read,.jump,.read,.write,.write]⟩ : Result (Option V))

def merge (d : Desk V K) (m : V → V) (v : Index V) (i j : V) :=
  let a := d.tag m i
  let b := d.tag m j
  let r := v.fill none (d.moveKey m a b)
  (⟨{d with owner := r.value,kind := Function.update d.kind b Kind.full},r.cost+
      steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.write,
        .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.write,
        .read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.write,.write,
        .read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Desk V K))

omit [Fintype V] [DecidableEq V] in
theorem Cache.merge (a : Cache g s R) [DecidableEq V] (v : s.active j) :
    Cache g (s.merge i j) R := by
  refine ⟨fun h r o => a.sleep h r (State.merge_off o),?_⟩
  intro h x
  change g (if s.tag h = s.tag i then s.tag j else s.tag h) =
    some (s.first (if s.tag h = s.tag i then s.tag j else s.tag h))
  by_cases k : s.tag h = s.tag i
  · rw [if_pos k]; exact a.active _ v
  rw [if_neg k]
  by_cases t : s.tag h = s.tag j
  · rw [t]; exact a.active _ v
  have w : s.active h := by simpa [State.merge,State.join,State.active,State.mode,k,t] using x
  exact a.active _ w

theorem Plays.merge (u : d.Plays D s R p) (w : s.Valid M) (v : Index V) (x : s.active j) :
    (d.merge D.hub v i j).value.Plays D (s.merge i j) R p ∧
    (d.merge D.hub v i j).cost ≤ 23*v.len+50 := by
  obtain ⟨a,b⟩ := v.fill_spec none (d.moveKey D.hub (s.tag i) (s.tag j))
    (fun h => some ((s.merge i j).tag h))
    (by intro h; simp [moveKey,u.owner,State.merge,State.join])
    (n := 16) (fun _ => le_rfl)
  simp only [Desk.merge,u.owner,a,steps,List.length_cons,List.length_nil]
  refine ⟨⟨?_,?_,u.stamp,u.side,u.coeff,u.memo.merge x,u.last,u.tape.congr rfl⟩,by omega⟩
  · intro h
    simp [tag,leader,State.merge,State.join,w.shape.star]
  funext h
  simp [u.kind,Function.update_apply,State.merge,State.join]

omit [Field K] in
theorem lower (x : s.tag i ≠ s.tag j) : (s.merge i j).groups.card < s.groups.card := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    simp only [State.merge,State.join]
    split
    · exact mem_image_of_mem _ (mem_univ j)
    exact mem_image_of_mem _ (mem_univ z)
  intro bad
  obtain ⟨z,_,t⟩ := mem_image.mp (bad (show s.tag i ∈ s.groups from
    mem_image_of_mem _ (mem_univ i)))
  simp only [State.merge,State.join] at t
  split at t
  · exact x t.symm
  contradiction

end Desk

end
end FastLDMI.Gliding
