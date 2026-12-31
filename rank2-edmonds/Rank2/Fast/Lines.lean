import Rank2.Fast.Cell

/-! Avoid the hyperplanes of all nonzero rows of a rectangular table.
At column j every already nonzero partial sum must stay nonzero, and
every first nonzero entry must become active. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Rows
open Code

abbrev Input (d u v : ℕ) := Both (Point d) (Table (Fin u) (Point v))
abbrev State (d u v : ℕ) := Both (Input d u v) (Both (Point v) (Point u))
abbrev Temp (d u v : ℕ) := Both (State d u v) Scalar

def form (a b : K) (i : Fin 2) := if i.val = 0 then a else b
def lines (A : Fin u → Fin v → K) (s : Fin u → K) (j : Fin v) (i : Fin u) :=
  form (s i) (A i j)

theorem form_value (a b x : K) : value (form a b) x = a+b*x := by
  simp [value,form,Fin.sum_univ_two]

theorem survives {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : ∃ y, value (form a b) y ≠ 0 := by
  by_cases he : a = 0
  · exact ⟨1,by simp [form_value,he,h.resolve_left (not_not.mpr he)]⟩
  · exact ⟨0,by simp [form_value,he]⟩

def offer (d u : ℕ) (j : Fin v) : Code (State d u v) (Input d u 2) :=
  .pair (.seq .fst .fst) (.tab fun i => .tab fun k =>
    if k.val = 0 then atIdx (.seq .snd .snd) i else get (.seq .fst .snd) i j)

def fill (d u : ℕ) (j : Fin v) : Code (Temp d u v) (State d u v) :=
  .pair (.seq .fst .fst) (.pair
    (.write (.seq .fst (.seq .snd .fst)) (.addr j) .snd)
    (.tab fun i => .add (atIdx (.seq .fst (.seq .snd .snd)) i)
      (.mul (get (.seq .fst (.seq .fst .snd)) i j) .snd)))

def advance (q : Avoid d u 1) (j : Fin v) : Code (State d u v) (State d u v) :=
  ((offer d u j).seq q).keep (fill d u j)

variable [DecidableEq K] {z : Fin d → K} {A : Fin u → Fin v → K}
    {s : Fin u → K} {x : Fin v → K} {y : K}

theorem offer_ok (g : Gauge K) (z : Fin d → K) (A : Fin u → Fin v → K)
    (x : Fin v → K) (s : Fin u → K) (j : Fin v) :
    Meets ((offer d u j).run (height g) ((z,A),x,s)) (z,lines A s j) (u*14) 0 := by
  let a : State d u v K := ((z,A),x,s)
  have h₀ : Meets ((.seq .fst .fst : Code (State d u v) _).run (height g) a) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he (i : Fin u) (k : Fin 2) :
      Meets (((if k.val = 0 then atIdx (.seq .snd .snd) i else get (.seq .fst .snd) i j) :
        Code (State d u v) Scalar).run (height g) a) (lines A s j i k) 4 0 := by
    unfold lines form
    split
    · exact ⟨rfl,by exact (show 2 ≤ 4 by decide),le_rfl⟩
    · exact ⟨rfl,le_rfl,le_rfl⟩
  have hr := pair_meets h₀ (Code.tab_meets fun i => Code.tab_meets (he i))
  simp only [Fintype.card_fin,zero_add] at hr
  exact hr

theorem fill_ok (z : Fin d → K) (x : Fin v → K) (j : Fin v)
    (ha : ∀ i j, height g (A i j) ≤ h) (hs : Stage.Bounded g t s) (hy : height g y ≤ b) :
    let r := fun i => s i+A i j*y
    Meets ((fill d u j).run (height g) (((z,A),x,s),y)) ((z,A),Function.update x j y,r)
      (2+u*10) (t+(h+b+5)) ∧ Stage.Bounded g (t+(h+b+5)) r := by
  let a : Temp d u v K := (((z,A),x,s),y)
  have h₀ : Meets ((.seq .fst .fst : Code (Temp d u v) _).run (height g) a)
      (z,A) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.write (.seq .fst (.seq .snd .fst)) (.addr j) .snd :
      Code (Temp d u v) _).run (height g) a)
      (Function.update x j y) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ (i : Fin u) : Cell g (atIdx (.seq .fst (.seq .snd .snd)) i) a (s i) 2 t :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hs i⟩
  have h₃ (i : Fin u) : Cell g (get (.seq .fst (.seq .fst .snd)) i j) a (A i j) 4 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha i j⟩
  have h₄ : Cell g .snd a y 0 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy⟩
  have hl := Cell.vector fun i => (h₂ i).add ((h₃ i).mul h₄)
  exact ⟨(pair_meets h₀ (pair_meets h₁ hl.1)).weaken (by omega) (by omega),hl.2.mono (by omega)⟩

end Rows
end Rank2.Fast

