import GMP.Time.Search.Mutual

/-!
# Interpreting a local partition

If every join so far used an edge whose ends are equivalent, every
connected pair is equivalent. This holds both for the global block
partition and for another copy of the local partition.
-/

namespace GMP.Search.MergeTree

variable {T : MergeTree} {t s x y z a : ℕ} {u v : Cell}

theorem Connected.mono (h : T.Connected t x y) (le : t ≤ s) : T.Connected s x y := by
  rcases h with eq | ⟨v,hv,hx,hy,hd⟩
  · exact .inl eq
  exact .inr ⟨v,hv,hx,hy,hd.trans le⟩

theorem Connected.symm (h : T.Connected t x y) : T.Connected t y x := by
  rcases h with eq | ⟨v,hv,hx,hy,hd⟩
  · exact .inl eq.symm
  exact .inr ⟨v,hv,hy,hx,hd⟩

theorem contains_later (ht : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (uy : u.Contains y) (vy : v.Contains y) (d : u.date ≤ v.date)
    (ux : u.Contains x) : v.Contains x := by
  rcases nested ht hu hv uy vy d with rfl | nest
  · exact ux
  have b := bounds ht hv
  have axis := nest.axes ⟨b.2.1,b.2.2.1⟩
  exact ⟨axis.1.trans ux.1,ux.2.trans_le axis.2⟩

theorem Connected.trans (h : T.Connected t x y) (ht : T.Valid)
    (g : T.Connected t y z) : T.Connected t x z := by
  rcases h with rfl | ⟨u,hu,ux,uy,du⟩
  · exact g
  rcases g with rfl | ⟨v,hv,vy,vz,dv⟩
  · exact .inr ⟨u,hu,ux,uy,du⟩
  rcases le_total u.date v.date with le | le
  · exact .inr ⟨v,hv,contains_later ht hu hv uy vy le ux,vz,dv⟩
  exact .inr ⟨u,hu,ux,contains_later ht hv hu vy uy le vz,du⟩

theorem equivalence (ht : T.Valid) (t : ℕ) : Equivalence (T.Connected t) :=
  ⟨fun _ => .inl rfl,fun h => h.symm,fun h g => h.trans ht g⟩

theorem cells_count (T : MergeTree) (a : ℕ) : (T.cells a).card + 1 ≤ T.count := by
  induction T generalizing a with
  | leaf => simp [cells,count]
  | join t l r ihl ihr =>
    rw [cells,count]
    have h := Finset.card_insert_le
      (⟨a,a+l.count,a+(l.count+r.count),t⟩ : Cell) (l.cells a ∪ r.cells (a+l.count))
    have := Finset.card_union_le (l.cells a) (r.cells (a+l.count))
    have := ihl a
    have := ihr (a+l.count)
    omega

variable {R : ℕ → ℕ → Prop}

private theorem root_related (eq : Equivalence R)
    (bridge : ∀ v ∈ T.cells a, ∃ i j, v.Cross i j ∧ R i j)
    (hx : a ≤ x ∧ x < a + T.count) (hy : a ≤ y ∧ y < a + T.count) : R x y := by
  induction T generalizing a x y with
  | leaf =>
    rw [count] at hx hy
    exact (show x = y by omega) ▸ eq.refl _
  | join t l r ihl ihr =>
    rw [cells] at bridge
    rw [count] at hx hy
    have left := fun {x y} =>
      ihl (x := x) (y := y) (a := a)
        (fun v hv => bridge v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)))
    have right := fun {x y} =>
      ihr (x := x) (y := y) (a := a+l.count)
        (fun v hv => bridge v (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))
    obtain ⟨i,j,cross,link⟩ := bridge _ (Finset.mem_insert_self _ _)
    simp only [Cell.Cross,Cell.Contains] at cross
    have mid : ∀ x y, a ≤ x → x < a+l.count → a+l.count ≤ y → y < a+(l.count+r.count) →
        R x y := by
      intro x y lo lx ly hi
      rcases cross.2.2 with h | h
      · exact eq.trans (left (x := x) (y := i) (by omega) (by omega))
          (eq.trans link (right (x := j) (y := y) (by omega) (by omega)))
      exact eq.trans (left (x := x) (y := j) (by omega) (by omega))
        (eq.trans (eq.symm link) (right (x := i) (y := y) (by omega) (by omega)))
    by_cases lx : x < a+l.count
    · by_cases ly : y < a+l.count
      · exact left ⟨hx.1,lx⟩ ⟨hy.1,ly⟩
      exact mid x y hx.1 lx (le_of_not_gt ly) hy.2
    by_cases ly : y < a+l.count
    · exact eq.symm (mid y x hy.1 ly (le_of_not_gt lx) hx.2)
    exact right (x := x) (y := y) (by omega) (by omega)


theorem related (ht : T.Valid) (eq : Equivalence R)
    (bridge : ∀ v ∈ T.cells a, v.date ≤ t → ∃ i j, v.Cross i j ∧ R i j)
    (hu : u ∈ T.cells a) (hd : u.date ≤ t)
    (hx : u.Contains x) (hy : u.Contains y) : R x y := by
  induction T generalizing a with
  | leaf => simp [cells] at hu
  | join date l r ihl ihr =>
    rw [cells,Finset.mem_insert,Finset.mem_union] at hu
    rcases hu with rfl | hu | hu
    · exact root_related (T := .join date l r) (a := a) eq
        (fun v hv => bridge v hv ((bounds ht hv).2.2.2.2.trans hd)) hx hy
    · exact ihl ht.1
        (fun v hv => bridge v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))) hu
    exact ihr ht.2.1
      (fun v hv => bridge v (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))) hu

/-- Every connected pair is related once all bridges up to the query
time are related. -/
theorem Connected.closure (h : T.Connected t x y) (ht : T.Valid) (eq : Equivalence R)
    (bridge : ∀ v ∈ T.cells 0, v.date ≤ t → ∃ i j, v.Cross i j ∧ R i j) : R x y := by
  rcases h with rfl | ⟨u,hu,hx,hy,hd⟩
  · exact eq.refl _
  exact related ht eq bridge hu hd hx hy

end GMP.Search.MergeTree
