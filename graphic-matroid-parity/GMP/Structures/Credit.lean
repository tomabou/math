import GMP.Structures.Mutations

/-!
# Credit carried between bounded updates

The ghost index k is a reserve, in elementary operations, for later work.
It is never read by a program. Each rule must pay for the cost of the
actual run AND for the next reserve. In particular it is permissible to
charge an insertion for a bounded number of future scans of that row.
-/

namespace GMP.Structures.Mutations

open GMP.Cost

variable {A S : Type}

abbrev Account (A S : Type) := S → Multiset A → ℕ → Prop

structure Funded (p : Handler A S) (L : Multiset A → Prop)
    (R : Account A S) (price : ℕ) : Prop where
  smaller : ∀ {x y}, y ≤ x → L x → L y
  change : ∀ {s x y c k}, R s x k → L x → L y → Toggle c x y →
    ∃ j, R (p (s,c)).1 y j ∧ (p (s,c)).2 + j ≤ price + k

def free (R : S → Multiset A → Prop) : Account A S :=
  fun s x _ => R s x

variable {p : Handler A S} {L : Multiset A → Prop} {R : Account A S} {c k : ℕ}

theorem Supports.funded {V : S → Multiset A → Prop} (a : Supports p L V c) :
    Funded p L (free V) c := by
  refine ⟨a.smaller,?_⟩
  intro s x y q k u h l e
  have z := a.change u h l e
  exact ⟨0,z.1,by omega⟩

theorem Funded.weaken (a : Funded p L R c) (h : c ≤ k) : Funded p L R k := by
  refine ⟨a.smaller,?_⟩
  intro s x y q d u i l e
  obtain ⟨j,r,t⟩ := a.change u i l e
  exact ⟨j,r,by omega⟩

end GMP.Structures.Mutations
