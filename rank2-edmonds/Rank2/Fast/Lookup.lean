import Rank2.Fast.Multi

/-! A short-circuit nonzero-entry search, and replacing zero
polynomials by a unit before multiplying the constraints. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

abbrev Result (n : ℕ) := Both Flag (Addr (Fin n))

def scan (r : Fin n) : List (Fin n) → Code (Point n) (Result n)
  | [] => .pair (.flag false) (.addr r)
  | i::l => .cond (.isZero (atIdx .arg i)) (scan r l) (.pair (.flag true) (.addr i))

def seek (r : Fin n) := scan r (List.finRange n)

variable [DecidableEq K] {a : Fin n → K}

theorem scan_ok (g : Gauge K) (a : Fin n → K) (r : Fin n) (l : List (Fin n)) :
    ∃ (b : Bool) (i : Fin n), Meets ((scan r l).run (height g) a) (b,i) (4*l.length+2) 0 ∧
      (b = true → a i ≠ 0) ∧ (b = false → ∀ j ∈ l, a j = 0) := by
  induction l with
  | nil => exact ⟨false,r,⟨rfl,le_rfl,le_rfl⟩,by simp,by simp⟩
  | cons i l ih =>
    have ht : Meets ((.isZero (atIdx .arg i) : Code (Point n) _).run
        (height g) a) (decide (a i = 0)) 3 0 := ⟨rfl,le_rfl,le_rfl⟩
    rw [scan,List.length_cons]
    by_cases he : a i = 0
    · obtain ⟨b,j,hj,h₁,h₂⟩ := ih
      simp only [he,decide_true] at ht
      refine ⟨b,j,(cond_meets (w' := 4*l.length+2) (b' := 0) ht ?_).weaken ?_ ?_,h₁,?_⟩
      · exact hj
      · omega
      · omega
      · intro hb u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact he
        · exact h₂ hb u hu
    · simp only [decide_eq_false he] at ht
      refine ⟨true,i,(cond_meets (w' := 2) (b' := 0) ht ?_).weaken ?_ ?_,fun _ => he,by simp⟩
      · exact (show Meets ((.pair (.flag true) (.addr i) : Code (Point n) _).run
          (height g) a) (true,i) 2 0 from ⟨rfl,le_rfl,le_rfl⟩)
      · omega
      · omega

theorem seek_ok (g : Gauge K) (a : Fin n → K) (r : Fin n) :
    ∃ (b : Bool) (i : Fin n), Meets ((seek r).run (height g) a) (b,i) (4*n+2) 0 ∧
      (b = true → a i ≠ 0) ∧ (b = false → ∀ j, a j = 0) := by
  obtain ⟨b,i,hw,h₁,h₂⟩ := scan_ok g a r (List.finRange n)
  rw [List.length_finRange] at hw
  exact ⟨b,i,hw,h₁,fun h j => h₂ h j (List.mem_finRange j)⟩

def constOne (A : Wire) (n : ℕ) : Code A (Point n) :=
  .tab fun i => .lit (decide (i.val = 0))

theorem constOne_ok {A : Wire} (g : Gauge K) (x : A K) (n : ℕ) :
    Meets ((constOne A n).run (height g) x) (vec n (1 : K[X])) (n*3) 2 := by
  have he (i : Fin n) : Meets
      ((.lit (decide (i.val = 0)) : Code A _).run (height g) x)
      (vec n (1 : K[X]) i) 1 2 := by
    by_cases hi : i.val = 0
    · simpa [vec,hi] using (Cell.one g (A := A) x).1
    · simpa [vec,hi,coeff_one] using (Cell.zero g (A := A) x).1
  simpa only [constOne,Fintype.card_fin] using Code.tab_meets he

def clean (n : ℕ) : Code (Point (n+1)) (Point (n+1)) :=
  (seek 0).keep (.cond (.seq .snd .fst) .fst (constOne _ _))

def cleaned (a : Fin n → K) : Fin n → K :=
  by classical exact if ∀ i, a i = 0 then vec n (1 : K[X]) else a

theorem clean_ok (g : Gauge K) (a : Fin (n+1) → K) :
    Meets ((clean n).run (height g) a) (cleaned a) (7*(n+1)+3) 2 := by
  obtain ⟨b,i,hs,h₁,h₂⟩ := seek_ok g a 0
  let A := Both (Point (n+1)) (Result (n+1))
  let x : A K := (a,b,i)
  have ht : Meets ((.seq .snd .fst : Code A _).run (height g) x) b 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold clean
  refine (keep_meets hs (cond_meets (w' := (n+1)*3) (b' := 2) ht ?_)).weaken
    (by omega) (by omega)
  cases b
  · rw [cleaned,ite_eq_left (h₂ rfl)]
    exact constOne_ok _ _ _
  · simp only [↓reduceIte]
    rw [cleaned,ite_eq_right (fun he => h₁ rfl (he i))]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

end Rank2.Fast

