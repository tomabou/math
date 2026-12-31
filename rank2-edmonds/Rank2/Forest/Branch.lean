import Rank2.Forest.Scalar

/-!
# Finite control with charged tests

A branch may specialize all later static index maps to the finite result
of a search. The search itself is explicit program syntax, and the same
execution supplies its postcondition, cost and maximum scalar height.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {I : Type} {A B C : Wire} {K : Type} [Field K] [DecidableEq K]
    {w v h b n u : ℕ} {x : A K} {g : Gauge K} {P Q : B K → Prop}
    {c : Code A B}

/-- A postcondition with joint resource bounds. -/
def Runs (g : Gauge K) (c : Code A B) (x : A K) (P : B K → Prop) (w h : ℕ) :=
  ∃ y, Meets (c.run (height g) x) y w h ∧ P y

theorem Runs.weaken (hc : Runs g c x P w h) (hw : w ≤ v) (hh : h ≤ b) :
    Runs g c x P v b := by
  obtain ⟨y,hy,hp⟩ := hc
  exact ⟨y,hy.weaken hw hh,hp⟩

theorem Runs.change (hc : Runs g c x P w h) (he : ∀ y, P y → Q y) :
    Runs g c x Q w h := by
  obtain ⟨y,hy,hp⟩ := hc
  exact ⟨y,hy,he _ hp⟩

theorem Runs.after {d : Code A C} {z : C K} {next : Code (Both A C) B}
    (hd : Meets (d.run (height g) x) z w h)
    (hc : Runs g next (x,z) P v b) :
    Runs g (.keep d next) x P (w+v) (max h b) := by
  obtain ⟨y,hy,hp⟩ := hc
  exact ⟨y,keep_meets hd hy,hp⟩
theorem Runs.bind {d : Code A C} {R : C K → Prop} {next : Code (Both A C) B}
    (hd : Runs g d x R w h) (hc : ∀ z, R z → Runs g next (x,z) P v b) :
    Runs g (.keep d next) x P (w+v) (max h b) := by
  obtain ⟨z,hz,hr⟩ := hd
  exact Runs.after hz (hc z hr)

theorem Runs.cond {test : Code A Flag} {e : Bool} {f : Bool → Code A B}
    (ht : Meets (test.run (height g) x) e w h) (hf : Runs g (f e) x P v b) :
    Runs g (.cond test (f true) (f false)) x P (w+1+v) (max h b) := by
  obtain ⟨y,hy,hp⟩ := hf
  have he : (if e then f true else f false) = f e := by cases e <;> rfl
  rw [Nat.add_assoc]
  exact ⟨y,cond_meets ht (by rw [he]; exact hy),hp⟩

theorem Runs.zero {test : Code A Scalar} {z : K}
    {yes no : Code A B} (ht : Gives g test x z w h)
    (hy : z = 0 → Runs g yes x P v b)
    (hn : z ≠ 0 → Runs g no x P v b) :
    Runs g (.cond (.isZero test) yes no) x P (w+2+v) (max h b) := by
  have hc : Runs g (if decide (z=0) then yes else no) x P v b := by
    by_cases hz : z = 0
    · simpa [hz] using hy hz
    · simpa [hz] using hn hz
  exact Runs.cond (f := fun e => if e then yes else no) ht.test hc

namespace Branch
def first (t : I → Code A Flag) (k : Option I → Code A B) : List I → Code A B
  | [] => k none
  | i::l => .cond (t i) (k (some i)) (first t k l)

def Found (f : I → Bool) : Option I → Prop
  | some i => f i = true
  | none => ∀ i, f i = false

variable {f : I → Bool} {t : I → Code A Flag} {k : Option I → Code A B}

theorem first_runs (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hyes : ∀ i, f i = true → Runs g (k (some i)) x P v b)
    (l : List I)
    (hno : (∀ i ∈ l, f i = false) → Runs g (k none) x P v b) :
    Runs g (first t k l) x P (l.length*(w+1)+v) (max h b) := by
  induction l with
  | nil =>
    exact (hno (by simp)).weaken (by simp) (le_max_right ..)
  | cons i l ih =>
    have hc : Runs g (if f i then k (some i) else first t k l) x P
        (l.length*(w+1)+v) (max h b) := by
      cases he : f i
      · exact ih (fun hh => hno (by simpa [he] using hh))
      · exact (hyes i he).weaken (Nat.le_add_left ..) (le_max_right ..)
    rw [first,List.length_cons,Nat.succ_mul]
    exact (Runs.cond (f := fun z => if z then k (some i) else first t k l)
      (ht i) hc).weaken (by omega) (by omega)
variable [Fintype I]

def seek (t : I → Code A Flag) (k : Option I → Code A B) :=
  first t k Finset.univ.toList

theorem seek_runs (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hk : ∀ i, Found f i → Runs g (k i) x P v b) :
    Runs g (seek t k) x P (Fintype.card I*(w+1)+v) (max h b) := by
  simpa only [seek,Finset.length_toList,Finset.card_univ] using
    first_runs ht (fun i => hk (some i)) Finset.univ.toList
      (fun hn => hk none (fun i => hn i (by simp)))

def nz (t : Code A Scalar) := Code.cond (.isZero t) (.flag false) (.flag true)

theorem nz_meets {c : Code A Scalar} {z : K} (hc : Gives g c x z w h) :
    Meets ((nz c).run (height g) x) (decide (z ≠ 0)) (w+3) h := by
  have hh : Meets ((if decide (z=0) then Code.flag false else Code.flag true).run
      (height g) x) (decide (z ≠ 0)) 1 0 := by
    by_cases hz : z = 0 <;> simp [hz,Meets,run,step]
  exact (cond_meets hc.test hh).weaken (by omega) (by omega)

end Branch
end Rank2.Forest
