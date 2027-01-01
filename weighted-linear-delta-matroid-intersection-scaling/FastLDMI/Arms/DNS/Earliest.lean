import FastLDMI.Arms.DNS.Levels
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Equal depth of the exposed rows

Descending parent links from any finite member of a proposed side
reaches a first edge leaving the side. All exposed rows meet the same
external columns by rank one. Consequently no finite member of the side
can have smaller depth than an exposed row.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}


def Chosen (B : Matrix V V K) (F : V → Stamp V) (i : V) :=
  (F i).seen = true ∧ B i (F i).parent ≠ 0

theorem earliest (g : Levels h B s root F) (a : Alt B) (z : LowSide h B s root F u)
    (q : i ∈ u) (y : Boundary B s u i) (p : j ∈ u) (e : (F j).seen = true) :
    (F i).depth ≤ (F j).depth := by
  have step (n : ℕ) (j : V) (p : j ∈ u) (e : (F j).seen = true) (r : (F j).depth = n) :
      (F i).depth ≤ n := by
    induction n generalizing j with
    | zero =>
      have w := (g.parent _ (z.1.proper.1 p) e (z.2.1 _ p)).2.2.1
      omega
    | succ n ih =>
      obtain ⟨v,w,h',edge⟩ := g.parent _ (z.1.proper.1 p) e (z.2.1 _ p)
      by_cases f : (F j).parent ∈ u
      · exact Nat.le_succ_of_le (ih _ f w (by omega))
      have b : B j (F j).parent ≠ 0 :=
        edge.2.resolve_left (fun r => f (z.1.whole _ p _ r.symm))
      obtain ⟨r',t,m⟩ := z.1.split
      have v' := shared m p q y (mem_sdiff.mpr ⟨v,f⟩) b
      have t' := g.follows _ v w _ (z.1.proper.1 q) ((Near.nonzero a v').symm a)
      have y := t'.2
      omega
  exact step _ j p e rfl

theorem first_out (g : Levels h B s root F) (a : Alt B) (z : LowSide h B s root F u)
    (q : i ∈ u) (y : Boundary B s u i) (p : j ∈ u) (e : (F j).seen = true)
    (r : (F j).depth ≤ (F i).depth) : (F j).parent ∈ s \ u := by
  obtain ⟨v,w,h',_⟩ := g.parent _ (z.1.proper.1 p) e (z.2.1 _ p)
  refine mem_sdiff.mpr ⟨v,fun t => ?_⟩
  have b := earliest g a z q y t w
  omega

theorem first_chosen (g : Levels h B s root F) (a : Alt B) (z : LowSide h B s root F u)
    (q : i ∈ u) (y : Boundary B s u i) : Chosen B F i := by
  have m := z.2.2 _ q y
  have u := first_out g a z q y q m le_rfl
  have p := g.parent _ (z.1.proper.1 q) m (z.2.1 _ q)
  exact ⟨m,p.2.2.2.2.resolve_left
    (fun d => (mem_sdiff.mp u).2 (z.1.whole _ q _ d.symm))⟩

theorem fixed_ratio (g : Levels h B s root F) (a : Alt B) (z : LowSide h B s root F u)
    (p : i ∈ u) (q : j ∈ u) (m : Chosen B F j) (r : (F i).depth = (F j).depth) :
    ∀ x ∈ s \ u, B i x = B i (F j).parent / B j (F j).parent * B j x := by
  by_cases y : Boundary B s u j
  · have t := first_out g a z q y q m.1 le_rfl
    obtain ⟨f,v,w⟩ := z.1.split
    obtain ⟨c,u⟩ := sameOutside w p q y
    intro x a
    rw [u _ t,mul_div_cancel_right₀ _ m.2,u _ a]
  have e : ¬ Boundary B s u i := by
    intro d
    have v := first_out g a z p d q m.1 r.ge
    exact y ⟨_,v,m.2⟩
  intro x h
  have w : B i x = 0 := by by_contra v;exact e ⟨_,h,v⟩
  have f : B j x = 0 := by by_contra v;exact y ⟨_,h,v⟩
  rw [w,f,mul_zero]

end FastLDMI.Arms.DNS
