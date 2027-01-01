import GeneralMatching.Peeling.Paths

/-! 判定結果の意味。成功なら A に接しない辺は列挙した奇閉路の辺だけとなる。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}

structure Split (g : Ends) (n : ℕ) (E : Nodes) (z : Record) (A B H : Nodes) : Prop where
  chosen : Selected g E n z.1 A B
  guard : Covered g A (E\H)
  separate : Disjoint (seen g H) (A∪B)
  sub : H ⊆ E
  pure : Packing g H z.2

variable {s : Board} {z : Record}

theorem process (table : Stored g n E s) (p : Packing g R q)
    (sel : Selected g E n z.1 A B)
    (cov : Covered g A (E\(H∪R))) (sub : H∪R ⊆ E)
    (part : Packing g H z.2) (sep : Disjoint (seen g H) (A∪B))
    (miss : Disjoint (seen g R) B) (away : Disjoint (seen g R) (seen g H)) :
    ∃ U V W, Split g n E (q.foldl (checkRing n s) z) U V W := by
  induction p generalizing H A B z with
  | nil =>
    rw [union_empty] at cov sub
    exact ⟨_,_,_,⟨sel,cov,sep,sub,part⟩⟩
  | @cons l q R cycle dis tail ih =>
    rw [seen_union,ring_seen cycle,disjoint_union_left] at miss away
    have se : pathE l ⊆ E := subset_union_left.trans (subset_union_right.trans sub)
    have hv : pathV l ⊆ seen g E := (ring_seen cycle) ▸ sub_seen se
    have sm : Short n (pathV l) := fun _ h => table.vertices _ (hv h)
    have found := findA_spec sel sm
    rw [List.foldl_cons,checkRing]
    cases f : findA n z.1 l with
    | none =>
      rw [f] at found
      have eq : (pathE l ∪ H)∪R = H ∪ (pathE l ∪ R) := by rw [union_comm _ H,union_assoc]
      have sep' : Disjoint (seen g (pathE l ∪ H)) (A∪B) := by
        rw [seen_union,ring_seen cycle,disjoint_union_left]
        exact ⟨disjoint_union_right.mpr ⟨found,miss.1⟩,sep⟩
      have away' : Disjoint (seen g R) (seen g (pathE l ∪ H)) := by
        rw [seen_union,ring_seen cycle,disjoint_union_right]; exact ⟨dis.symm,away.2⟩
      exact ih (z:=(z.1,l::z.2)) sel (eq.symm ▸ cov) (eq.symm ▸ sub) (.cons cycle away.1 part)
        sep' miss.2 away'
    | some i =>
      rw [f] at found
      obtain ⟨hi,ha⟩ := (show i ∈ pathV l ∧ i ∈ A from found)
      obtain ⟨X,Y,h,left,_,bd,bl⟩ := pick_ring table sel cycle se hi ha miss.1
      have sep' := Disjoint.mono_right bd (disjoint_union_right.mpr ⟨away.1.symm,sep⟩)
      have bound : Y ⊆ pathV l ∪ B := by
        intro v hy
        rcases mem_union.mp (bd (mem_union_right _ hy)) with a|a
        · exact mem_union_left _ a
        exact mem_union_right _ ((mem_union.mp a).resolve_left
          (fun u => disjoint_left.mp h.apart (left u) hy))
      have miss' := Disjoint.mono_right bound (disjoint_union_right.mpr ⟨dis.symm,miss.2⟩)
      refine ih (z:=(_,z.2)) h ?_ ((union_subset_union Subset.rfl subset_union_right).trans sub)
        part sep' miss' away.2
      intro e he
      by_cases hm : e ∈ pathE l
      · exact bl _ hm
      apply cov.mono left
      simp only [mem_sdiff,mem_union] at he ⊢
      tauto

def bounded (n : ℕ) (s : Board) (i : ℕ) := decide ((WM.Near.Peel.read n s.1 i).1 ≤ 2)

def ok (n : ℕ) (s : Board) (w : List Item) :=
  w.all fun p => bounded n s p.2.1 && bounded n s p.2.2

def test (n : ℕ) (w : List Item) (a : First) : Option Record :=
  if ok n a.1 w then
    (outcome (walk n a.1 w)).elim none (fun q => some (splitRings n (load n w) a.2 q))
  else none

def compute (n : ℕ) (w : List Item) := test n w (strip n w)

def Output (g : Ends) (E : Nodes) (n : ℕ) (z : Option Record) : Prop :=
  z.elim (¬Independent g E) fun y => Independent g E ∧ ∃ A B H, Split g n E y A B H

variable {w : List Item} {a : First}

theorem bounded_iff (table : Stored g n R s) (hi : i < 2^n) :
    bounded n s i ↔ deg g R i ≤ 2 := by simp [bounded,table.data _ hi,stat]

theorem ok_iff (ft : Fit g n E) (c : Catalog E (row g) w)
    (h : FirstInv g E n a R A B) (no : ∀ i ∈ seen g R, deg g R i ≠ 1) :
    ok n a.1 w ↔ Regular g R := by
  rw [ok,List.all_eq_true]
  constructor
  · intro v i hi
    have u := pos.mpr hi
    have l := no i hi
    obtain ⟨e,he,hj⟩ := mem_seen.mp hi
    have pair := Bool.and_eq_true _ _ |>.mp (v _ (c.get (h.sub he)))
    have lim := (bounded_iff h.table (ft.vertices _ (sub_seen h.sub hi))).mp
    have : deg g R i ≤ 2 := lim (by
      rcases hj with rfl|rfl
      · exact pair.1
      · exact pair.2)
    omega
  · intro reg p hp
    have lim (i) (hi : i ∈ seen g E) : bounded n a.1 i := by
      rw [bounded_iff h.table (ft.vertices _ hi)]
      by_cases t : i ∈ seen g R
      · exact (reg i t).le
      have := mt pos.mp t; omega
    obtain ⟨e,he,rfl⟩ := c.mem.mp hp
    exact (Bool.and_eq_true ..).mpr ⟨lim _ (seen_left he),lim _ (seen_right he)⟩

theorem test_spec (ft : Fit g n E) (c : Catalog E (row g) w)
    (h : FirstInv g E n a R A B) (no : ∀ i ∈ seen g R, deg g R i ≠ 1) :
    Output g E n (test n w a) := by
  unfold test
  split
  · next yes =>
    have reg := (ok_iff ft c h no).mp yes
    have result := run h.table reg w ((card_le_card h.sub).trans_eq c.length.symm)
    cases eq : outcome (walk n a.1 w) with
    | none =>
      rw [eq] at result
      exact fun ind => (show ¬Independent g R from result) (h.same.mp ind)
    | some q =>
      rw [eq] at result
      have p : Packing g R q := result
      refine ⟨h.same.mpr p.independent,?_⟩
      exact process (stored_load ft c) p (z:=(a.2,[])) h.picked
        (by simpa using h.guard) (by simpa using h.sub) .nil (by simp [seen])
        h.free (by simp [seen])
  · next no' =>
    exact fun ind => no' ((ok_iff ft c h no).mpr
      (regular_of_independent h.table.clean (h.same.mp ind) no))

theorem compute_spec (ft : Fit g n E) (c : Catalog E (row g) w) :
    Output g E n (compute n w) := by
  obtain ⟨_,_,_,h,no⟩ := strip_steps ft w (first_start ft c) (.inl c.length.ge)
  exact test_spec ft c h no

end
end GM.Peel
