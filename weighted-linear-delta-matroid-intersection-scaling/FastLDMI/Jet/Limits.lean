import FastLDMI.Jet.Publish

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


theorem edges (p : Band V K → Bool)
    (g : ∀ z k, p (item s h q a z k) → k < m) :
    ((publish s h q a l D).filter p).length ≤ (m-l) + min D.length m := by
  induction D generalizing l with
  | nil => simp [publish]
  | cons z D ih =>
    rw [publish,List.filter_cons,List.length_cons]
    have x := ih (l:=l+1)
    split
    · next e =>
      have := g _ _ e
      rw [List.length_cons]
      omega
    omega

theorem buckets :
    ((publish s h q a l D).filter fun w => w.bucket == L).length ≤ 4*L := by
  refine (edges _ (m:=2*L) ?_).trans (by omega)
  intro z k e
  rw [beq_iff_eq,(item_fields _ _ _ _ _ _).1] at e
  rw [←e]
  exact (size_ok k).2.2.1

theorem end_items :
    ((publish s h q a l D).filter fun w => !w.priority).length ≤ 2 := by
  refine (edges _ (m:=1) ?_).trans (by omega)
  intro z k e
  rw [item] at e
  split at e
  · next b => exact Nat.lt_one_iff.mpr b.1
  contradiction

def touches (s : Slots V) (q : V → ℤ) (i : V) (w : Band V K) :=
  w.priority && w.contains s q i

theorem middle (e : touches s q i (item s h q a z l)) :
    s.height z.stop ≤ s.height i ∧ s.height i ≤ s.height z.start := by
  simp only [touches,Band.contains,item] at e
  split at e <;> simp at e
  exact e

theorem depth_one (e : Line s q u J D) :
    ((publish s h q a l D).filter (touches s q i)).length ≤ 1 := by
  induction D generalizing l with
  | nil => simp [publish]
  | cons z D ih =>
    rw [publish,List.filter_cons]
    split
    · next t =>
      suffices (publish s h q a (l+1) D).filter (touches s q i) = [] by simp [this]
      refine List.filter_eq_nil_iff.mpr ?_
      intro w k a'
      obtain ⟨P,x,T,j,rfl⟩ := place k
      have d := ((List.pairwise_cons.mp e.order).1 x (by rw [j];simp)).1
      exact (not_lt.mpr ((middle t).1.trans (middle a').2)) d
    exact ih (e.sub (List.sublist_cons_self _ _))

theorem depth (e : Line s q u J D) :
    ((publish s h q a l D).filter fun w => w.contains s q i).length ≤ 3 := by
  suffices ∀ (Z : List (Band V K)), (Z.filter fun w => w.contains s q i).length ≤
      (Z.filter (touches s q i)).length + (Z.filter fun w => !w.priority).length from
    (this _).trans (Nat.add_le_add (depth_one e) end_items)
  intro Z
  induction Z with
  | nil => simp
  | cons z Z ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    simp only [touches] at *
    by_cases a : z.priority <;> by_cases b : z.contains s q i <;> simp [a,b] <;> omega


end
end FastLDMI.Jet
