import FastLDMI.Hunt.Groups

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

def left (s : State V K) (C : Finset V) := (C ∩ s.todo).card
def coins (D : Data V K) (C : Finset V) (h : V) (s : State V K) (l : List V) :=
  let L := small D C h
  l.length + (2*visits D s C + 1)*(C.card+1) + left s C*(L.card+1) + left s L*(C.card+1)

theorem View.coins (w : View s t) (D : Data V K) (C : Finset V) (h : V) (l : List V) :
    coins D C h s l = coins D C h t l := by
  simp only [Hunt.coins,w.visits,left,State.todo,w.stamp]

theorem coins_init (D : Data V K) (C : Finset V) (h : V) (l : List V) (e : l.length = C.card) :
    coins D C h (initial D) l ≤ 8 * (C.card+1) * ((small D C h).card+1) := by
  let L := small D C h
  have a := start_visits D C h
  have b (J) : left (initial D) J ≤ J.card := card_le_card inter_subset_left
  simp only [coins,e]
  nlinarith only [Nat.mul_le_mul_right (C.card+1) a,
    Nat.mul_le_mul_right (L.card+1) (b C),Nat.mul_le_mul_right (C.card+1) (b L),
    Nat.zero_le (C.card*L.card),Nat.zero_le L.card,Nat.zero_le C.card]

variable {l l' : List V}

theorem coins_exit (D : Data V K) (C : Finset V) (h : V) (s : State V K) :
    C.card+1 ≤ coins D C h s [] := by
  simp only [coins,List.length_nil,Nat.add_mul,one_mul]; omega

theorem coins_restart (h : V) (z : t.stamp = s.stamp) (y : visits D t C < visits D s C)
    (e : l'.length = C.card) (l : List V) :
    C.card+1 + coins D C h t l' ≤ coins D C h s l := by
  have b (J) : left t J = left s J := by simp only [left,State.todo,z]
  simp only [coins,e,b]
  have := Nat.mul_le_mul_right (C.card+1) (show 2*visits D t C+1+2 ≤ 2*visits D s C+1 by omega)
  rw [Nat.add_mul _ 2] at this
  omega

theorem left_mono (D : Data V K) (s : State V K) (i : V) (C : Finset V) :
    C ∩ (s.commit D i).todo ⊆ C ∩ s.todo := by
  intro j m
  obtain ⟨p,y⟩ := mem_inter.mp m
  have a := (mem_filter.mp y).2
  by_cases n : j = i
  · subst j; rw [State.stamp_new] at a; omega
  · rw [State.stamp_old n] at a
    exact mem_inter.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,a⟩⟩

theorem left_lt (x : s.waits D i) (m : i ∈ C) : left (s.commit D i) C < left s C := by
  refine card_lt_card ⟨left_mono D s i C,?_⟩
  intro bad
  have p := (mem_filter.mp (mem_inter.mp (bad (mem_inter.mpr
    ⟨m,mem_filter.mpr ⟨mem_univ _,x.1⟩⟩))).2).2
  rw [State.stamp_new] at p; omega

def spanCost (D : Data V K) (C : Finset V) (h i : V) :=
  if D.hub i = h then (small D C h).card+1 else C.card+1

theorem coins_commit (h : V) (x : s.waits D i) (m : i ∈ C) (l : List V) :
    spanCost D C h i + coins D C h (s.commit D i) l ≤ coins D C h s (i::l) := by
  let L := small D C h
  have a := Nat.mul_le_mul_right (L.card+1) (Nat.succ_le_of_lt (left_lt x m))
  rw [Nat.succ_mul] at a
  have b : left (s.commit D i) L ≤ left s L := card_le_card (left_mono _ _ _ _)
  have y : visits D (s.commit D i) C = visits D s C := rfl
  simp only [coins,y,List.length_cons,spanCost]
  split
  · have := Nat.mul_le_mul_right (C.card+1) b
    dsimp [L] at this a; omega
  · rename_i n
    have p : i ∈ L := mem_filter.mpr ⟨m,n⟩
    have z := Nat.mul_le_mul_right (C.card+1) (Nat.succ_le_of_lt (left_lt x p))
    rw [Nat.succ_mul] at z
    dsimp [L] at z a; omega

theorem span_le (D : Data V K) (C : Finset V) (h i : V) :
    spanCost D C h i ≤ C.card+1 := by
  unfold spanCost; split
  · exact Nat.add_le_add_right (card_filter_le _ _) _
  · exact le_rfl


end
end FastLDMI.Hunt
