import GeneralMatching.Progress.Success

/-!
記録の独立性検査。次数一の点の辺を除去し、残った点の次数を調べる。
独立なグラフでは孤立点を除いた残りの次数はすべて二。
-/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}

abbrev Item := ℕ × ℕ × ℕ
def row (g : Ends) (e : ℕ) : Item := (e,g.a e,g.b e)

def incident (g : Ends) (E : Nodes) (i : ℕ) : Nodes :=
  E.filter fun e => g.a e = i ∨ g.b e = i
def deg (g : Ends) (E : Nodes) (i : ℕ) := (incident g E i).card
def stat (g : Ends) (E : Nodes) (i : ℕ) :=
  (deg g E i, ∑ e ∈ incident g E i, e)
def seen (g : Ends) (E : Nodes) := E.image g.a ∪ E.image g.b

def Regular (g : Ends) (E : Nodes) := ∀ i ∈ seen g E, deg g E i = 2
def Short (n : ℕ) (E : Nodes) := ∀ i ∈ E, i < 2^n

@[simp] theorem mem_inc : e ∈ incident g E i ↔ e ∈ E ∧ g.atVertex e i := mem_filter

@[simp] theorem mem_seen : i ∈ seen g E ↔ ∃ e ∈ E, g.atVertex e i := by
  simp only [seen,Ends.atVertex,mem_union,mem_image]
  aesop

theorem seen_left (he : e ∈ E) : g.a e ∈ seen g E :=
  mem_seen.mpr ⟨_,he,.inl rfl⟩

theorem seen_right (he : e ∈ E) : g.b e ∈ seen g E :=
  mem_seen.mpr ⟨_,he,.inr rfl⟩

theorem within : Within g (seen g E) E := fun _ he => ⟨seen_left he,seen_right he⟩

theorem sub_seen (sub : S ⊆ E) : seen g S ⊆ seen g E :=
  union_subset_union (image_mono _ sub) (image_mono _ sub)

theorem seen_sub (h : Within g V E) : seen g E ⊆ V := by
  intro i hi
  obtain ⟨e,he,ha|hb⟩ := mem_seen.mp hi
  · exact ha ▸ (h e he).1
  · exact hb ▸ (h e he).2

theorem open_edge (h : Loopless g E) (he : e ∈ E) (a : g.joins i e j) : i ≠ j :=
  a.out (h _ he)

theorem pos : 0 < deg g E i ↔ i ∈ seen g E := by
  rw [deg,card_pos,mem_seen]
  exact ⟨fun ⟨e,he⟩ => ⟨_,mem_inc.mp he⟩,fun ⟨e,he⟩ => ⟨e,mem_inc.mpr he⟩⟩

theorem sum_units (S : Nodes) : (∑ _ ∈ S, (1:ℕ)) = S.card := by simp

theorem handshake (h : Loopless g E) : ∑ i ∈ seen g E, deg g E i = 2*E.card := by
  have eq (i) : deg g E i =
      ∑ e ∈ E, ((if g.a e = i then 1 else 0) + (if g.b e = i then 1 else 0)) := by
    rw [deg,incident,←sum_units]
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    have ne := h e he
    unfold Ends.out at ne
    split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => eq i),sum_comm]
  calc
    _ = ∑ _ ∈ E, 2 := sum_congr rfl fun e he => by
      rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos (seen_left he),if_pos (seen_right he)]
    _ = _ := by simp [Nat.mul_comm]

theorem regular_of_independent (h : Loopless g E) (ok : Independent g E)
    (no : ∀ i ∈ seen g E, deg g E i ≠ 1) : Regular g E := by
  have low (i) (hi : i ∈ seen g E) : 2 ≤ deg g E i := by
    have := pos.mpr hi; have := no i hi; omega
  have high := ok.card within
  have eq : (∑ _ ∈ seen g E, 2) = ∑ i ∈ seen g E, deg g E i := by
    refine le_antisymm (sum_le_sum low) ?_
    rw [handshake h]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 high
  exact fun _ hi => ((sum_eq_sum_iff_of_le low).mp eq _ hi).symm

theorem inc_insert (g : Ends) (E : Nodes) (e i : ℕ) :
    incident g (insert e E) i =
      if g.a e = i ∨ g.b e = i then insert e (incident g E i) else incident g E i :=
  filter_insert ..

theorem deg_erase (he : e ∈ E) (i : ℕ) :
    deg g E i = deg g (E.erase e) i + if g.a e = i ∨ g.b e = i then 1 else 0 := by
  have eq := inc_insert g (E.erase e) e i
  rw [insert_erase he] at eq
  have hn : e ∉ incident g (E.erase e) i := fun h => notMem_erase _ _ (mem_inc.mp h).1
  rw [deg,deg,eq]
  split <;> simp [hn]

theorem degree_one (h : deg g E i = 1) :
    ∃ e ∈ E, g.atVertex e i ∧ (stat g E i).2 = e ∧ i ∉ seen g (E.erase e) := by
  obtain ⟨e,eq⟩ := card_eq_one.mp h
  have a := mem_inc.mp (show e ∈ incident g E i by rw [eq]; exact mem_singleton_self _)
  refine ⟨e,a.1,a.2,by rw [stat,eq]; simp,?_⟩
  intro hi
  obtain ⟨b,hb,r⟩ := mem_seen.mp hi
  have ins := mem_inc.mpr ⟨(mem_erase.mp hb).2,r⟩
  rw [eq] at ins
  exact (mem_erase.mp hb).1 (mem_singleton.mp ins)

end
end GM.Peel
