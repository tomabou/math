import GMP.Time.Search.MiniGate

/-!
# First active edge under two scalar orders
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def anyR (k : ℕ) (R : Rel) := ∃ x < k, ∃ y < k, R x y

def By (k : ℕ) (H : Rel) (v : Values) (P : Pred) :=
  ∀ i < k, ∀ j < k, P i → P j → (H i j ↔ v i < v j)

def row (k : ℕ) (R : Rel) (x : ℕ) := ∃ y < k, R x y
def col (k : ℕ) (R : Rel) (y : ℕ) := ∃ x < k, R x y

variable {k : ℕ} {R H L S : Rel} {v w : Values} {A B : Pred} {o : Choice}

theorem By.weaken (u : By k H v A) (f : ∀ i < k, B i → A i) : By k H v B :=
  fun _ p _ q a b => u _ p _ q (f _ p a) (f _ q b)

theorem byKey {n : ℕ} (z : Entries Sample) (ok : ∀ i < k, A i → i < n) :
    By k (relate orderKey n z) (key ∘ z) A := by
  intro i hi j hj a b
  exact ⟨fun p => p.2.2,fun p => ⟨ok _ hi a,ok _ hj b,p⟩⟩

theorem By.least (u : By k H v A) (a : ∃ i < k, A i) :
    ∃ i < k, A i ∧ ∀ j < k, A j → ¬ H j i := by
  classical
  have ex : ∃ m, ∃ i < k, A i ∧ v i = m := by
    obtain ⟨i,hi,g⟩ := a
    exact ⟨v i,i,hi,g,rfl⟩
  obtain ⟨i,hi,ok,eq⟩ := Nat.find_spec ex
  refine ⟨i,hi,ok,fun j hj q r => ?_⟩
  have h := (u _ hj _ hi q ok).mp r
  rw [eq] at h
  exact Nat.find_min ex h ⟨j,hj,q,rfl⟩

theorem anyR.earliest (ex : anyR k R) (h : By k H v (row k R)) (l : By k L w (col k R)) :
    anyR k (earliest k R H L) := by
  obtain ⟨i,hi,r,least⟩ := h.least ex
  have s := l.weaken (B := R i) (fun _ _ q => ⟨i,hi,q⟩)
  obtain ⟨j,hj,p,first⟩ := s.least r
  exact ⟨i,hi,j,hj,⟨p,first⟩,fun x hx y hy g => least _ hx ⟨y,hy,g⟩⟩

theorem earliest.mutual {i j : ℕ} (p : earliest k R H L i j) (hj : j < k) :
    mutualR k R H L i j := ⟨p.1,p.1.1,fun _ hx g => p.2 _ hx _ hj g⟩

theorem Picks.emptyFirst (p : Picks k (earliest k R H L) o) (no : o.1 = false)
    (h : By k H v (row k R)) (l : By k L w (col k R)) : ¬ anyR k R := by
  intro g
  obtain ⟨i,hi,j,hj,q⟩ := g.earliest h l
  exact p.2 no _ hi _ hj q

end GMP.Search.Mini

