import GMP.Time.Search.MiniPrepass
import GMP.Time.Search.MiniFollow
import GMP.Time.Search.Ledger

/-!
# Turning the observed partition history into a binary union tree
-/

namespace GMP.Search.Orbit

open Mini

abbrev SetOf := Finset ℕ

/- Time is an analysis clock. It includes each change of partition
and can also have ticks on which there is no union. -/
structure Line where
  last : ℕ
  atTime : ℕ → Rel
  born : ℕ → ℕ
  zero : ∀ x y, atTime 0 x y → x = y
  equiv : ∀ t ≤ last, Equivalence (atTime t)
  move : ∀ t < last, atTime (t+1) = atTime t ∨
    ∃ x y, atTime (t+1) = joinR (atTime t) x y
  active : ∀ t ≤ last, ∀ i j, atTime t i j → i ≠ j → born i ≤ t
  cap : ∀ i, born i ≤ last+1

namespace Line

def full (p : Line) (t : ℕ) (s : SetOf) :=
  ∀ i ∈ s, ∀ j ∈ s, p.atTime t i j

variable {p : Line} {t u x y : ℕ} {s : SetOf}

theorem mono (p : Line) (le : t ≤ u) (h : u ≤ p.last) :
    Local.Included (p.atTime t) (p.atTime u) := by
  induction u,le using Nat.le_induction with
  | base => exact .refl _
  | succ u le ih =>
    have m := ih (Nat.le_of_succ_le h)
    rcases p.move u h with eq|⟨a,b,eq⟩
    · rw [eq]
      exact m
    rw [eq]
    exact fun _ _ q => .inl (m _ _ q)

theorem full.subset (f : p.full t s) {a : SetOf} (sub : a ⊆ s) :
    p.full t a := fun _ i _ j => f _ (sub i) _ (sub j)

theorem binary (p : Line) (h : t < p.last) (f : p.full (t+1) s)
    (e : x ∈ s) (d : y ∈ s) (n : ¬ p.atTime t x y) :
    ∀ z ∈ s, p.atTime t x z ∨ p.atTime t y z := by
  have r := p.equiv t h.le
  rcases p.move t h with q|⟨i,j,q⟩
  · have g := f _ e _ d
    exact (n (q ▸ g)).elim
  have v := f _ e _ d
  rw [q] at v
  intro z hz
  have g := f _ e _ hz
  rw [q] at g
  rcases g with u|⟨a,b⟩|⟨a,b⟩
  · exact .inl u
  · rcases v with v|⟨_,b'⟩|⟨c,_⟩
    · exact (n v).elim
    · exact .inr (r.trans (r.symm b') b)
    exact .inl (r.trans c b)
  rcases v with v|⟨c,_⟩|⟨_,b'⟩
  · exact (n v).elim
  · exact .inl (r.trans c b)
  exact .inr (r.trans (r.symm b') b)

theorem first_link (p : Line) (h : 1 < s.card) :
    ∃ t ≤ p.last, (t < p.last → p.full (t+1) s) ∧ ¬ p.full t s := by
  classical
  have ex : ∃ t, t = p.last+1 ∨ p.full t s := ⟨_,.inl rfl⟩
  have le : Nat.find ex ≤ p.last+1 := Nat.find_min' ex (.inl rfl)
  have found := Nat.find_spec ex
  cases d : Nat.find ex with
  | zero =>
    obtain ⟨x,a,y,b,n⟩ := Finset.one_lt_card.mp h
    rw [d] at found
    exact (n (p.zero _ _ ((found.resolve_left (by omega)) _ a _ b))).elim
  | succ t =>
    rw [d] at found
    exact ⟨t,by omega,fun q => found.resolve_left (by omega),fun f =>
      Nat.find_min ex (show t < Nat.find ex by omega) (.inr f)⟩

end Line

end GMP.Search.Orbit

