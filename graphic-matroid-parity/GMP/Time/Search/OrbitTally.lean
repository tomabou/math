import GMP.Time.Search.OrbitMatched

/-!
# The actual reservation count on every prefix
-/

namespace GMP.Search.Orbit

open Mini

open Finset

open Classical in
noncomputable def pairs (k : ℕ) (R : Rel) :=
  (range k ×ˢ range k).filter (fun e => R e.1 e.2)

noncomputable def tally (k : ℕ) (R : Rel) := (pairs k R).card

variable {p : Line} {k i j : ℕ} {R : Rel}

theorem mem_pairs : (i,j) ∈ pairs k R ↔ i < k ∧ j < k ∧ R i j := by
  simp [pairs,and_assoc]

theorem zero_tally (k : ℕ) : tally k (fun _ _ => False) = 0 := by
  simp [tally,pairs]

theorem increment (u : i < k) (v : j < k) (n : ¬ R i j) :
    tally k (stampR R i j) = tally k R + 1 := by
  have eq : pairs k (stampR R i j) = insert (i,j) (pairs k R) := by
    ext ⟨x,y⟩
    rw [mem_pairs,mem_insert,mem_pairs]
    constructor
    · rintro ⟨a,d,h|⟨rfl,rfl⟩⟩
      · exact .inr ⟨a,d,h⟩
      exact .inl rfl
    rintro (eq|⟨a,d,h⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨u,v,.inr ⟨rfl,rfl⟩⟩
    exact ⟨a,d,.inl h⟩
  have off : (i,j) ∉ pairs k R := fun h => n (mem_pairs.mp h).2.2
  unfold tally
  rw [eq,card_insert_of_notMem off]

theorem Table.bound (b : Table p k) (old : ∀ i < k, ∀ j < k, R i j → b.sold i j) :
    tally k R ≤ 3 * (k * (Nat.log 2 k + 1)) := by
  by_cases hk : k = 0
  · simp [hk,tally,pairs]
  obtain ⟨T,f,l⟩ := layout p (Nat.pos_of_ne_zero hk)
  let log := (l.graph b).log (fun _ => True) p.last
  have sub : pairs k R ⊆ log.image (fun e => (f e.x,f e.y)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,v⟩ := mem_pairs.mp h
    obtain ⟨e,z,a,d⟩ := l.reserved b (old _ hx _ hy v)
    exact mem_image.mpr ⟨e,z,Prod.ext a d⟩
  have count := (l.graph b).log_bound (fun _ => True) p.last
  rw [l.size] at count
  exact (card_le_card sub).trans (card_image_le.trans count)

end GMP.Search.Orbit

