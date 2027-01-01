import FastLDMI.Repair.Marked

/-!
# Bounding the overlap of closed price intervals

At a fixed integral price, use the three levels below, equal and above.
A positive integral climb across that price advances the level, even
if the price is an endpoint. Each unit of descent can undo at most
one level. Only two coordinates have to be followed between exceptions.
-/
open Finset
namespace FastLDMI.Repair

def meter (p x : ℤ) := min 2 (max 0 (x-p+1))
def covers (p x y : ℤ) := if x ≤ p ∧ p ≤ y then (1:ℤ) else 0

theorem meter_range (p x : ℤ) : 0 ≤ meter p x ∧ meter p x ≤ 2 := by
  unfold meter
  omega

theorem advance_meter {x y : ℤ} (p : ℤ) (h : x < y) :
    meter p x + covers p x y ≤ meter p y := by
  unfold meter covers
  split <;> omega

theorem descent_meter (p x y : ℤ) :
    meter p x ≤ meter p y + max 0 (x-y) := by
  unfold meter
  omega

def mass (p : ℤ) (x : ℤ × ℤ) := meter p x.1 + meter p x.2

theorem mass_range (p : ℤ) (x : ℤ × ℤ) : 0 ≤ mass p x ∧ mass p x ≤ 4 := by
  have := meter_range p x.1
  have := meter_range p x.2
  unfold mass
  omega

structure Climb where
  first : ℤ
  last : ℤ
  other : ℤ
  strict : first < last

/-- The unordered pair may swap its two labels without cost. -/
inductive Transfer (x y : ℤ × ℤ) (a : ℕ) : Prop
  | same (h : max 0 (x.1-y.1) + max 0 (x.2-y.2) ≤ a)
  | flip (h : max 0 (x.1-y.2) + max 0 (x.2-y.1) ≤ a)

theorem Transfer.rate {x y : ℤ × ℤ} {a : ℕ} (h : Transfer x y a) (p : ℤ) :
    mass p x ≤ mass p y + (a : ℤ) := by
  unfold mass
  cases h with
  | same u =>
    have := descent_meter p x.1 y.1
    have := descent_meter p x.2 y.2
    omega
  | flip u =>
    have := descent_meter p x.1 y.2
    have := descent_meter p x.2 y.1
    omega

def Tracks (x y : ℤ × ℤ) (v : Climb) (budget : ℕ) :=
  ∃ l r : ℕ, l+r ≤ budget ∧ Transfer x (v.first,v.other) l ∧
    Transfer (v.last,v.other) y r

theorem Tracks.paid {x y : ℤ × ℤ} {v : Climb} {b : ℕ} (h : Tracks x y v b) (p : ℤ) :
    mass p x + covers p v.first v.last ≤ mass p y + (b:ℤ) := by
  obtain ⟨l,r,u,s,t⟩ := h
  have f := s.rate p
  have g := t.rate p
  have m := advance_meter p v.strict
  simp only [mass] at f g ⊢
  omega

variable {k : ℕ} {x : ℕ → ℤ × ℤ} {w : Fin k → Climb} {b : Fin k → ℕ} {E : Finset (Fin k)}

theorem overlap_step (p : ℤ) (i : Fin k) (h : i ∉ E → Tracks (x i) (x (i.val+1)) (w i) (b i)) :
    mass p (x i) + covers p (w i).first (w i).last ≤
      mass p (x (i.val+1)) + (b i:ℤ) + (if i ∈ E then 5 else 0) := by
  by_cases e : i ∈ E
  · rw [if_pos e]
    have := mass_range p (x i)
    have := mass_range p (x (i.val+1))
    unfold covers
    split <;> omega
  rw [if_neg e,add_zero]
  exact (h e).paid _

theorem telescope (z : ℕ → ℤ) (k : ℕ) :
    (∑ i : Fin k, (z (i.val+1) - z i)) = z k - z 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    omega

theorem overlap (p : ℤ)
    (h : ∀ i : Fin k, i ∉ E → Tracks (x i) (x (i.val+1)) (w i) (b i)) :
    (univ.filter fun i => (w i).first ≤ p ∧ p ≤ (w i).last).card ≤
      4 + (∑ i, b i) + 5*E.card := by
  have a (i : Fin k) : covers p (w i).first (w i).last ≤
      (mass p (x (i.val+1)) - mass p (x i)) + (b i:ℤ) + (if i ∈ E then 5 else 0) := by
    have := overlap_step p i (h i)
    omega
  have u := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [sum_add_distrib,sum_add_distrib,telescope (fun j => mass p (x j))] at u
  have e : (∑ i : Fin k, if i ∈ E then (5:ℤ) else 0) = 5*(E.card:ℤ) := by
    rw [← sum_filter]
    simp [mul_comm]
  have m : (∑ i : Fin k, covers p (w i).first (w i).last) =
      ((univ.filter fun i => (w i).first ≤ p ∧ p ≤ (w i).last).card:ℤ) := by
    unfold covers
    rw [← sum_filter]
    simp
  rw [e,m,← Nat.cast_sum] at u
  have := mass_range p (x k)
  have := mass_range p (x 0)
  omega

end FastLDMI.Repair
