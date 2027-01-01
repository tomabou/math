import FastLDMI.HI.Finish

/-!
# A single rank-ordered scan for each round

When 2*level(u)+1 equals the current round, row u scans the unseen
pairs. All subsequent rows can inspect a complementary level. A
mutation restarts the scan at the current row, never at an earlier
row. The window states precisely which contacts may still be present.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d lo : ℕ}
    {e a i j x y c f g u v : V T I R} {H P Q X : Finset (V T I R)}
    {L : Ledger (V T I R)} {k : I}

structure Window (B : Board T I R K) (d lo : ℕ) : Prop where
  cross : ∀ i ∈ B.assigned, ∀ j ∈ B.assigned, B.owner i ≠ B.owner j →
    Edge B.matrix i j → d ≤ B.level i + B.level j ∧
    (B.level i + B.level j = d → lo ≤ max (B.rank i) (B.rank j))
  unseen : ∀ i ∈ B.assigned, ∀ j ∉ B.known, Edge B.matrix i j →
    d ≤ 2 * B.level i + 1 ∧ (2 * B.level i + 1 = d → lo ≤ B.rank i)

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Window.start (B : Board T I R K) : Window B 0 0 :=
  ⟨fun _ _ _ _ _ _ => ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩,
    fun _ _ _ _ _ => ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Finished.next (h : Finished B d) : Window B (d+1) 0 :=
  ⟨fun _ a _ b c e => ⟨h.cross _ a _ b c e,fun _ => Nat.zero_le _⟩,
    fun _ a _ b e => ⟨Nat.succ_le_succ (h.unseen _ a _ b e),fun _ => Nat.zero_le _⟩⟩

variable [Fintype I] [Fintype R]
omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Window.finish (h : Window B d (Fintype.card (V T I R)))
    (small : ∀ x, B.rank x < Fintype.card (V T I R)) : Finished B d := by
  constructor
  · intro i hi j hj ne hit
    obtain ⟨a,b⟩ := h.cross _ hi _ hj ne hit
    have := small i
    have := small j
    omega
  intro i hi j hj hit
  obtain ⟨a,b⟩ := h.unseen _ hi _ hj hit
  have := small i
  omega

theorem Window.visit (w : Window B d (B.rank c)) (fr : Forest B d)
    (small : ∀ x, B.rank x < Fintype.card (V T I R))
    (live : c ∈ B.assigned) (unseen : k ∉ B.seen)
    (side : (g = fst k ∧ u = snd k) ∨ (g = snd k ∧ u = fst k))
    (odd : 2 * B.level c + 1 = d) (edge : Edge B.matrix c g) :
    Visit B d k c g u := by
  have pg : g ∉ B.known ∧ u ∉ B.known := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Board.known,unseen]
  have act : c ∈ B.active := by
    by_contra no
    exact pg.1 (B.mem_block.mp (fr.quiet _ live no _ edge)).1
  refine ⟨fr,small,act,unseen,side,odd.symm,edge,?_⟩
  intro j lab touched
  have bound : d ≤ 2*B.level j+1 ∧ (2*B.level j+1 = d → B.rank c ≤ B.rank j) :=
    touched.elim (w.unseen _ lab _ pg.1) (w.unseen _ lab _ pg.2)
  by_contra! lt
  have low := fr.order _ lab _ live lt.le
  exact lt.not_ge (bound.2 (by omega))

omit [Fintype I] [Fintype R] in
theorem Window.encounter (w : Window B d (B.rank u)) (fr : Forest B d)
    (left : u ∈ B.assigned) (right : v ∈ B.assigned) (lt : B.rank v < B.rank u)
    (ne : B.owner u ≠ B.owner v) (edge : Edge B.matrix u v)
    (total : B.level u + B.level v = d)
    (first : ∀ i ∈ B.assigned, B.rank i < B.rank v → B.level u + B.level i = d →
      B.owner u ≠ B.owner i → B.matrix u i = 0) : Encounter B d u v := by
  refine ⟨fr.inactive _ left _ edge ne,fr.inactive _ right _ (fr.alt.flip edge) ne.symm,
    edge,ne,total,?_⟩
  intro i j diff hit l r
  have hi : i ∈ B.assigned := by
    by_contra n; exact (fr.later _ left _ n).not_ge l
  have hj : j ∈ B.assigned := by
    by_contra n; exact (fr.later _ right _ n).not_ge r
  have k := w.cross _ hi _ hj diff hit
  have a := fr.order _ hi _ left l
  have b := fr.order _ hj _ right r
  have eq : B.level i + B.level j = d := by omega
  have le := k.2 eq
  have one := fr.ranks (show B.rank i = B.rank u by omega)
  subst i
  exact ⟨rfl,fr.ranks (le_antisymm r (le_of_not_gt
    fun z => hit (first _ hj z eq diff)))⟩

end FastLDMI.HI
