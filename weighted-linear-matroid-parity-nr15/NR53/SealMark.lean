import NR53.RankEditCost
import NR53.RankEditTrace
import NR53.RankFileAddition

/-! A written position survives deletion as an order marker. The scratch address is outside the physical axis range. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {μ : Fin n → ℕ} {l : Fin n} {w : ℕ}

def prime (t : Book) (n u : ℕ) : Book :=
  (t.1,store t.2.1 n u,t.2.2)

def mount (H : ℕ) (t : Book) (n i : ℕ) (b : Bool) (u : ℕ) :=
  add H (prime t n u) i b (true,n)

theorem prime_handle (i : Fin n) : handle (prime t n u) i = handle t i :=
  store_other _ _ (ne_of_lt i.isLt)

theorem prime_point (t : Book) (n u : ℕ) :
    point (prime t n u) (true,n) = loc t.1.1 u := by
  simp [point,prime,store_same]

theorem Shows.primed (d : Shows H S t σ A ρ) (u : ℕ) :
    Shows H S (prime t n u) σ A ρ := by
  have y (b) : subsetAt (prime t n u) A σ b = subsetAt t A σ b :=
    image_congr fun _ _ => prime_handle _
  refine ⟨d.count,?_,fun i h => by rw [prime_handle]; exact d.valid i h,
    fun i h => by rw [prime_handle]; exact d.name i h,?_,?_⟩
  · rw [y,y]; exact d.view
  · intro i h; unfold key; rw [prime_handle]; exact d.stop i h
  · intro i h j l; unfold key; rw [prime_handle,prime_handle]; exact d.order i h j l

structure Marked (H : ℕ) (S : Finset ℕ) (t : Book) (σ : Fin n → Bool)
    (E : Finset (Fin n)) (ρ μ : Fin n → ℕ) (A : Finset (Fin n)) (τ : Fin n → ℕ) : Prop where
  live : Shows H S t σ A τ
  valid : ∀ j ∈ E, μ j ∈ range t.1.2
  stop : ∀ j ∈ E, loc t.1.1 (μ j) < tail t
  old : ∀ i ∈ E, ∀ j ∈ E, loc t.1.1 (μ i) < loc t.1.1 (μ j) ↔ ρ i < ρ j
  cut : ∀ i ∈ A, ∀ j ∈ E, key t i < loc t.1.1 (μ j) ↔ τ i < ρ j

theorem Shows.keep_marks (d : Shows H S t σ E ρ) :
    Marked H S t σ E ρ (handle t) E ρ :=
  ⟨d,d.valid,d.stop,d.order,d.order⟩

theorem Marked.erase (d : Marked H S t σ E ρ μ A τ) (h : x ∈ A) :
    Marked H S (remove H t x.val) σ E ρ μ (A.erase x) τ :=
  ⟨d.live.erase h,d.valid,d.stop,d.old,fun _ e => d.cut _ (mem_erase.mp e).2⟩

theorem Marked.change (d : Marked H S t σ E ρ μ A τ)
    {υ : Fin n → ℕ} (e : ∀ i ∈ A, τ i = υ i) :
    Marked H S t σ E ρ μ A υ :=
  ⟨d.live.restrict_order fun _ h _ p => by rw [e _ h,e _ p],d.valid,d.stop,d.old,
    fun _ h _ r => by rw [← e _ h]; exact d.cut _ h _ r⟩

/-! The cut for an insertion can refer to an inactive handle. No current axis with that handle is needed. -/
theorem Shows.cut_stop (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : point t q ≤ tail t ∧ ∀ i ∈ A, key t i < point t q ↔ ρ i < ρ x)
    (v : Stored H (insert t.1.2 (range t.1.2)) U (Grown H t x σ q).1.1.1)
    (e : Extends (range t.1.2) t.1.1 (Grown H t x σ q).1.1 (point t q) t.1.2)
    (m : i ∈ insert x A) :
    key (Grown H t x σ q) i < tail (Grown H t x σ q) := by
  have z := mem_range.mpr d.count
  unfold key tail
  rcases mem_insert.mp m with rfl|u
  · rw [Grown,handle_add]
    exact (grow_reverse v e z).mpr g.1
  rw [Grown,handle_same (show i ≠ x from fun y => l (y ▸ u))]
  exact (e.old _ (d.valid i u) _ z).mpr (d.stop i u)

theorem Shows.cut_order (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : point t q ≤ tail t ∧ ∀ i ∈ A, key t i < point t q ↔ ρ i < ρ x) (z : Set.InjOn ρ (insert x A : Finset (Fin n)))
    (v : Stored H (insert t.1.2 (range t.1.2)) U (Grown H t x σ q).1.1.1)
    (e : Extends (range t.1.2) t.1.1 (Grown H t x σ q).1.1 (point t q) t.1.2)
    (m : i ∈ insert x A) (r : y ∈ insert x A) :
    key (Grown H t x σ q) i < key (Grown H t x σ q) y ↔ ρ i < ρ y := by
  have a₀ := g.2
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

/-! An insertion charges the actual rebalancing work against the order-tree potential, including at a retired marker. -/
theorem Shows.insert_cut (d : Shows H S t σ A ρ) (l : x ∉ A)
    (g : point t q ≤ tail t ∧ ∀ i ∈ A, key t i < point t q ↔ ρ i < ρ x)
    (z : Set.InjOn ρ (insert x A : Finset (Fin n))) (v : t.1.2 < limit H) :
    ∃ U, Shows H U (Grown H t x σ q) σ (insert x A) ρ ∧
      Extends (range t.1.2) t.1.1 (Grown H t x σ q).1.1 (point t q) t.1.2 ∧
      effort H t.1.1 (point t q) + prepay H U ≤ perInsert H + prepay H S := by
  obtain ⟨U,f,e,w⟩ := d.view.insert (by rwa [card_range])
    (g.1.trans_lt (d.view.file.small (mem_range.mpr d.count)))
    (u:=t.1.2) (by simp) (rowBit (σ x))
  exact ⟨U,⟨Nat.succ_pos _,grow_view l f,
    fun _ r => (d.grow_valid l _ _ r).1,fun _ r => (d.grow_valid l _ _ r).2,
    fun _ r => d.cut_stop l g f.file e r,fun _ r _ m => d.cut_order l g z f.file e r m⟩,e,w⟩

theorem Marked.press (d : Marked H S t σ E ρ μ A τ)
    (h : x ∉ A) (m : l ∈ E)
    (p : ∀ i ∈ A, τ i < ρ l ↔ τ i < τ x)
    (z : Set.InjOn τ (insert x A : Finset (Fin n))) (v : t.1.2 < limit H) :
    let t' := mount H t n x.val (σ x) (μ l)
    ∃ U, Shows H U t' σ (insert x A) τ ∧
      Extends (range t.1.2) t.1.1 t'.1.1 (loc t.1.1 (μ l)) t.1.2 ∧
      effort H t.1.1 (loc t.1.1 (μ l)) + prepay H U ≤ perInsert H + prepay H S := by
  have r : point (prime t n (μ l)) (true,n) ≤ tail (prime t n (μ l)) ∧
      ∀ i ∈ A, key (prime t n (μ l)) i < point (prime t n (μ l)) (true,n) ↔ τ i < τ x := by
    rw [prime_point]
    refine ⟨(d.stop l m).le,fun i e => ?_⟩
    unfold key
    rw [prime_handle]
    exact (d.cut _ e _ m).trans (p _ e)
  have a := (d.live.primed (μ l)).insert_cut h r z v
  rw [prime_point] at a
  exact a

/-! Rebalancing preserves every original boundary, including boundaries whose axes were subsequently renamed. -/
theorem Marked.keep (d : Marked H S t σ E ρ μ A τ)
    (h : x ∉ A) (m : l ∈ E)
    (p : ∀ i ∈ A, τ i < ρ l ↔ τ i < τ x)
    (q : ∀ i ∈ E, ρ l ≤ ρ i ↔ τ x < ρ i)
    (z : Set.InjOn τ (insert x A : Finset (Fin n))) (v : t.1.2 < limit H) :
    let t' := mount H t n x.val (σ x) (μ l)
    ∃ U, Marked H U t' σ E ρ μ (insert x A) τ ∧
      effort H t.1.1 (loc t.1.1 (μ l)) + prepay H U ≤ perInsert H + prepay H S := by
  let g := mount H t n x.val (σ x) (μ l)
  obtain ⟨U,a,f,r⟩ := d.press h m p z v
  have e : g.1.2 = t.1.2 + 1 := rfl
  have s : Stored H (insert t.1.2 (range t.1.2)) U g.1.1.1 := by
    rw [← range_add_one,← e]; exact a.view.file
  refine ⟨U,⟨a,?_,?_,?_,?_⟩,r⟩
  · intro i y; rw [show (mount H t n x.val (σ x) (μ l)).1.2 = t.1.2+1 from rfl]
    exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (d.valid i y)))
  · exact fun i y => (f.old _ (d.valid _ y) _ (mem_range.mpr d.live.count)).mpr (d.stop i y)
  · exact fun i y j w => (f.old _ (d.valid _ y) _ (d.valid _ w)).trans (d.old i y j w)
  intro i y j w
  rcases mem_insert.mp y with rfl|b
  · unfold key mount
    rw [handle_add]
    refine (grow_reverse s f (d.valid _ w)).trans ?_
    rw [← not_lt,d.old _ w _ m,not_lt,q _ w]
  unfold key mount
  rw [handle_same (show i ≠ x from fun e => h (e ▸ b)),prime_handle]
  exact (f.old _ (d.live.valid _ b) _ (d.valid _ w)).trans (d.cut _ b _ w)

end NR53.OrderTree.Log
