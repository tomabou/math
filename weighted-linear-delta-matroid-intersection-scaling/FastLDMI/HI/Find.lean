import FastLDMI.HI.Seek

/-!
# Testing individual rows

A result tagged inl selects an unseen real pair, one tagged inr
selects an earlier label in the complementary interval. The normal
case includes equal levels at the center of an even round.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

abbrev Choice (T I R : Type) := V T I R × (I ⊕ V T I R)

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] {B : Board T I R K} {d n lo : ℕ}
    {D : Directory (V T I R)} {u v c i : V T I R} {k : I} {axis : Axis I}

namespace Board

def orient (B : Board T I R K) (u : V T I R) (k : I) : V T I R × V T I R :=
  if B.matrix u (fst k) = 0 then (snd k,fst k) else (fst k,snd k)

def unvisited (B : Board T I R K) (u : V T I R) (k : I) : Option (I ⊕ V T I R) :=
  if k ∈ B.seen then none
  else if B.matrix u (fst k) = 0 ∧ B.matrix u (snd k) = 0 then none else some (inl k)

def probe (B : Board T I R K) (u : V T I R) (D : Directory (V T I R)) (t : ℕ) :
    Option (I ⊕ V T I R) :=
  match D.lookup t with
  | none => none
  | some v =>
    if t < B.rank u ∧ B.owner u ≠ B.owner v ∧ B.matrix u v ≠ 0 then some (inr v) else none

def row (B : Board T I R K) (d : ℕ) (axis : Axis I) (D : Directory (V T I R))
    (u : V T I R) : Option (I ⊕ V T I R) :=
  if 2 * B.level u + 1 = d then seek (B.unvisited u) axis.indices
  else if B.level u ≤ d then
    let m := d - B.level u
    seek (B.probe u D) (interval (D.low m) (D.high m))
  else none

def slot (B : Board T I R K) (d : ℕ) (axis : Axis I) (D : Directory (V T I R))
    (r : ℕ) : Option (Choice T I R) :=
  match D.lookup r with
  | none => none
  | some u => if u ∈ B.assigned then (B.row d axis D u).map (fun v => (u,v)) else none

def test (B : Board T I R K) (d lo : ℕ) (axis : Axis I) (D : Directory (V T I R))
    (size : ℕ) : Option (Choice T I R) :=
  seek (B.slot d axis D) (interval lo size)

omit [DecidableEq T] [DecidableEq R] in
theorem unvisited_none (m : B.unvisited u k = none) (n : k ∉ B.seen) :
    B.matrix u (fst k) = 0 ∧ B.matrix u (snd k) = 0 := by
  simpa [unvisited,n] using m

omit [DecidableEq T] [DecidableEq R] in
theorem unvisited_some {z : I ⊕ V T I R} (m : B.unvisited u k = some z) :
    z = inl k ∧ k ∉ B.seen ∧
      (((B.orient u k).1 = fst k ∧ (B.orient u k).2 = snd k) ∨
       ((B.orient u k).1 = snd k ∧ (B.orient u k).2 = fst k)) ∧
      Edge B.matrix u (B.orient u k).1 := by
  by_cases off : B.matrix u (fst k) = 0
  · simp [unvisited,off] at m
    simp [orient,off,Edge,m.1,m.2.1,m.2.2.symm]
  simp [unvisited,off] at m
  simp [orient,off,Edge,m.1,m.2.symm]

theorem probe_none (atV : D.lookup (B.rank v) = some v)
    (m : B.probe u D (B.rank v) = none)
    (lt : B.rank v < B.rank u) (ne : B.owner u ≠ B.owner v) : B.matrix u v = 0 := by
  simpa [probe,atV,lt,ne] using m

theorem probe_some {z : I ⊕ V T I R} (m : B.probe u D n = some z) :
    ∃ v, z = inr v ∧ D.lookup n = some v ∧ n < B.rank u ∧
      B.owner u ≠ B.owner v ∧ Edge B.matrix u v := by
  unfold probe at m
  split at m
  · contradiction
  rename_i v eq
  split at m
  · exact ⟨v,(Option.some.inj m).symm,eq,‹_›⟩
  contradiction

end Board

variable [Fintype T] [Fintype I] [Fintype R]
namespace Indexed
variable (idx : Indexed B D)
include idx

theorem quiet (fr : Forest B d) (hu : u ∈ B.assigned) (hv : v ∈ B.assigned)
    (lt : B.rank v < B.rank u) (sum : B.level u + B.level v = d)
    (ne : B.owner u ≠ B.owner v) (h : B.row d axis D u = none) : B.matrix u v = 0 := by
  have le := fr.order _ hv _ hu lt.le
  rw [Board.row,if_neg (show 2*B.level u+1 ≠ d by omega),if_pos (show B.level u ≤ d by omega)] at h
  have band := (idx.band v (d-B.level u)).mpr ⟨hv,by omega⟩
  exact Board.probe_none (idx.lookup _) (seek_none h _ (interval_mem.mpr band)) lt ne

theorem row_spec (fr : Forest B d) (w : Window B d (B.rank u)) (hu : u ∈ B.assigned)
    {z : I ⊕ V T I R} (h : B.row d axis D u = some z) :
    match z with
    | inl k => Visit B d k u (B.orient u k).1 (B.orient u k).2
    | inr v => Encounter B d u v := by
  rw [Board.row] at h
  split at h
  · rename_i odd
    obtain ⟨k,_,m,_⟩ := seek_some h
    obtain ⟨rfl,n,side,edge⟩ := Board.unvisited_some m
    exact w.visit fr idx.small hu n side odd edge
  split at h
  · rename_i bound
    obtain ⟨t,lo,hi,hit,prev⟩ := interval_pick h
    obtain ⟨v,rfl,atV,lt,ne,edge⟩ := Board.probe_some hit
    have rank := idx.find (hi.trans_le (idx.upper _)) atV
    subst t
    obtain ⟨hv,lev⟩ := (idx.band _ _).mp ⟨lo,hi⟩
    refine w.encounter fr hu hv lt ne edge (by omega) ?_
    intro i lab prior sum diff
    have b := (idx.band i (d-B.level u)).mpr ⟨lab,by omega⟩
    exact Board.probe_none (idx.lookup _) (prev _ b.1 prior) (prior.trans lt) diff
  contradiction

end Indexed
end FastLDMI.HI
