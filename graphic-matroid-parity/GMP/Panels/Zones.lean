import GMP.Panels.Volume

/-!
# The one-time reserve for selected positions

A position can still own a reserve when some of its units have
already been removed by the R1 rule. We keep the entire reserve
until the last admissible copy disappears.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry Finset

variable {R : Type} {n h : ℕ} {b c : Book} {order : Order n} {x y : Fin n}
  {N : Names n R} {B : Board R} {p z : Positions (Fin n)}

def zone (b : Book) (order : Order n) (x : Fin n) := orbit b x (order x)

structure Partition (b : Book) (order : Order n) : Prop where
  own : ∀ x, x ∈ zone b order x
  count : ∀ x, extent b x ≤ (zone b order x).card
  same : ∀ x y, y ∈ zone b order x →
    zone b order y = zone b order x ∧ extent b y = extent b x

theorem Chosen.zone (choice : Chosen b x (order x) y) : y ∈ Commit.zone b order x := by
  unfold Chosen at choice
  unfold Commit.zone orbit
  split_ifs with e
  · rw [ite_eq_left e] at choice
    exact mem_singleton.mpr choice
  · rw [ite_eq_right e] at choice
    exact List.mem_toFinset.mpr (List.mem_filter.mp choice).1

theorem Corridor.width (ok : Corridor N B h b order p h z) (groups : Partition b order) :
    Commit.width b (sequenceOf p h) = Commit.width b (sequenceOf z h) := by
  rw [width_segment,width_segment]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases e : d = 0
  · subst d
    rw [sizePair,sizePair,ok.roots]
  obtain ⟨l,r⟩ := ok.below d (by omega) (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [Nat.zero_add,sizePair,sizePair,(groups.same _ _ l.zone).2,(groups.same _ _ r.zone).2]

def wallet (b : Book) (order : Order n) :=
  (univ.filter (fun x : Fin n => allowed b.2 x.val = true)).biUnion (zone b order)

theorem mem_wallet : x ∈ wallet b order ↔
    ∃ y : Fin n, allowed b.2 y.val = true ∧ x ∈ zone b order y := by
  simp [wallet]

theorem wallet_le (b : Book) (order : Order n) : (wallet b order).card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ (wallet b order)

theorem Partition.near (groups : Partition b order)
    (here : x ∈ zone b order y) : y ∈ zone b order x := by
  rw [(groups.same _ _ here).1]
  exact groups.own _

theorem Partition.far (groups : Partition b order)
    (away : y ∉ zone b order x) : Disjoint (zone b order x) (zone b order y) := by
  apply disjoint_left.mpr
  intro z hz hy
  have eq := (groups.same _ _ hz).1.symm.trans (groups.same _ _ hy).1
  rw [eq] at away
  exact away (groups.own y)

end GMP.Panels.Commit
