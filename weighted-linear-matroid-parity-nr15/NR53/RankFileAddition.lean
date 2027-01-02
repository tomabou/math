import NR53.RankFileRead
import NR53.RankFileAnchor

/-! Each old axis retains its permanent name. The two live subsets reflect the side of the newly inserted coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}

theorem handle_same (z : i ≠ x) :
    handle (add H t x.val bit q) i = handle t i := by
  exact store_other _ _ (show i.val ≠ x.val from fun e => z (Fin.ext e))

theorem handle_add (x : Fin n) :
    handle (add H t x.val bit q) x = t.1.2 := store_same ..

theorem subset_add (l : x ∉ A) (b : Bool) :
    subsetAt (add H t x.val (σ x) q) (insert x A) σ b =
      plusOne (subsetAt t A σ b) t.1.2 (decide (σ x = b)) := by
  have e : (A.filter fun i => σ i = b).image (handle (add H t x.val (σ x) q)) =
      subsetAt t A σ b :=
    image_congr fun i u => handle_same (fun r => l (r ▸ (mem_filter.mp u).1))
  conv_lhs => rw [subsetAt,filter_insert]
  by_cases h : σ x = b
  · rw [ite_eq_left h,image_insert,e,handle_add,plusOne,ite_eq_left (decide_eq_true h)]
  rw [ite_eq_right h,e,plusOne,ite_eq_right (mt of_decide_eq_true h)]

/-! The live subset indices and the name maps after insertion. -/
def Grown (H : ℕ) (t : Book) (x : Fin n) (σ : Fin n → Bool) (q : Anchor) :=
  add H t x.val (σ x) q

theorem grow_view (l : x ∉ A)
    (v : Holds H (insert t.1.2 (range t.1.2)) U
      (plusOne (subsetAt t A σ true) t.1.2 (rowBit (σ x)).1)
      (plusOne (subsetAt t A σ false) t.1.2 (rowBit (σ x)).2.1)
      (plusOne ∅ t.1.2 (rowBit (σ x)).2.2)
      (insertAt H t.1.1 (point t q) t.1.2 (rowBit (σ x)))) :
    let u := Grown H t x σ q
    Holds H (range u.1.2) U (subsetAt u (insert x A) σ true)
      (subsetAt u (insert x A) σ false) ∅ u.1.1 := by
  dsimp only [Grown]
  rw [subset_add l,subset_add l]
  have w : (add H t x.val (σ x) q).1.2 = t.1.2+1 := rfl
  rw [w,range_add_one]
  cases h : σ x <;> rw [h] at v <;> exact v

theorem Shows.grow_valid (d : Shows H S t σ A ρ) (l : x ∉ A)
    (b : Bool) (q : Anchor) (r : i ∈ insert x A) :
    handle (add H t x.val b q) i ∈ range (add H t x.val b q).1.2 ∧
      (add H t x.val b q).2.2 (handle (add H t x.val b q) i) = i.val := by
  rcases mem_insert.mp r with rfl|m
  · rw [handle_add]
    exact ⟨mem_range.mpr (Nat.lt_succ_self _),store_same ..⟩
  rw [handle_same (show i ≠ x from fun z => l (z ▸ m))]
  have u := mem_range.mp (d.valid i m)
  exact ⟨mem_range.mpr (u.trans (Nat.lt_succ_self _)),(store_other _ _ u.ne).trans (d.name i m)⟩

/-! The right-end marker and both sides of the live cut have the prescribed order after rebalancing. -/
theorem grow_reverse {G : Panel} (v : Stored H (insert t.1.2 (range t.1.2)) U G.1)
    (e : Extends (range t.1.2) t.1.1 G a t.1.2) (r : u ∈ range t.1.2) :
    loc G t.1.2 < loc G u ↔ a ≤ loc t.1.1 u := by
  have y : loc G t.1.2 ≠ loc G u := fun m => (mem_range.mp r).ne
    (v.links.qinj (mem_insert_of_mem r) (mem_insert_self ..) m.symm)
  rw [lt_iff_le_and_ne,and_iff_left y,← not_lt,e.cut u r,not_lt]

theorem Shows.grow_stop (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : Gap A ρ x q)
    (v : Stored H (insert t.1.2 (range t.1.2)) U (Grown H t x σ q).1.1.1)
    (e : Extends (range t.1.2) t.1.1 (Grown H t x σ q).1.1 (point t q) t.1.2)
    (m : i ∈ insert x A) :
    key (Grown H t x σ q) i < tail (Grown H t x σ q) := by
  have z := mem_range.mpr d.count
  unfold key tail
  rcases mem_insert.mp m with rfl|u
  · rw [Grown,handle_add]
    exact (grow_reverse v e z).mpr (d.gap g).1
  rw [Grown,handle_same (show i ≠ x from fun y => l (y ▸ u))]
  exact (e.old _ (d.valid i u) _ z).mpr (d.stop i u)

theorem Shows.grow_order (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : Gap A ρ x q) (z : Set.InjOn ρ (insert x A : Finset (Fin n)))
    (v : Stored H (insert t.1.2 (range t.1.2)) U (Grown H t x σ q).1.1.1)
    (e : Extends (range t.1.2) t.1.1 (Grown H t x σ q).1.1 (point t q) t.1.2)
    (m : i ∈ insert x A) (r : y ∈ insert x A) :
    key (Grown H t x σ q) i < key (Grown H t x σ q) y ↔ ρ i < ρ y := by
  have a₀ := (d.gap g).2.2
  have a₁ (j : Fin n) (u : j ∈ A) : j ≠ x := fun h => l (h ▸ u)
  unfold key Grown
  rcases mem_insert.mp m with rfl|u <;> rcases mem_insert.mp r with rfl|w
  · simp
  · rw [handle_add,handle_same (a₁ y w)]
    refine (grow_reverse v e (d.valid _ w)).trans ?_
    have t₀ := not_congr (a₀ y w)
    rw [not_lt,not_lt] at t₀
    have ne : ρ i ≠ ρ y := fun h => a₁ y w (z (mem_insert_of_mem w) (mem_insert_self ..) h.symm)
    exact t₀.trans (lt_iff_le_and_ne.trans (and_iff_left ne)).symm
  · rw [handle_add,handle_same (a₁ i u)]
    exact (e.cut _ (d.valid _ u)).trans (a₀ i u)
  rw [handle_same (a₁ i u),handle_same (a₁ y w)]
  exact (e.old _ (d.valid _ u) _ (d.valid _ w)).trans (d.order i u y w)

/-! Insertion before a live anchor, including the complete sort and addressing invariants. -/
theorem Shows.add (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : Gap A ρ x q) (z : Set.InjOn ρ (insert x A : Finset (Fin n))) (v : t.1.2 < limit H) :
    ∃ U, Shows H U (Grown H t x σ q) σ (insert x A) ρ ∧
      effort H t.1.1 (point t q) + prepay H U ≤ perInsert H + prepay H S := by
  obtain ⟨U,f,e,w⟩ := d.view.insert (by rwa [card_range])
    (d.gap g).2.1 (u:=t.1.2) (by simp) (rowBit (σ x))
  exact ⟨U,⟨Nat.succ_pos _,grow_view l f,
    fun _ r => (d.grow_valid l _ _ r).1,fun _ r => (d.grow_valid l _ _ r).2,
    fun _ r => d.grow_stop l g f.file e r,fun _ r _ m => d.grow_order l g z f.file e r m⟩,w⟩

end NR53.OrderTree.Log
