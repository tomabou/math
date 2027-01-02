import NR53.PeelLicense

/-! The collector initializes masks to false outside the physical width, and the two filtering passes preserve that invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}

variable {mp : Mem (ℕ × F × F)} {q : Fin n → F × F} {p₀ : Mem ℤ}
  {z : State F}

def Padded (n : ℕ) (t : Replace.Packet F) :=
  ∀ k < t.1, ∀ i, n ≤ i → (fetch t k).1.2.2.2.2 i = false

theorem Padded.add (p : Padded n t) (v : k ≤ t.1) (b : ∀ i, n ≤ i → x.1.2.2.2.2 i = false)
    (m : ℕ) : Padded n (put m t k x) := by
  intro j l i g
  change j < k+1 at l
  by_cases z : j = k
  · subst j;simpa only [fetch,put,store_same] using b i g
  simpa only [fetch,put,store_other _ _ z] using p j (by omega) i g

theorem Padded.update (p : Padded n t) (b : ∀ i, n ≤ i → x.1.2.2.2.2 i = false) :
    Padded n (Reduce.update n x t) := by
  rw [Reduce.update]
  split
  next l =>
    have e := of_decide_eq_true l
    split
    · exact p.add (x:=overlay n x (fetch t (t.1-1))) (Nat.sub_le _ 1) (p (t.1-1) (by omega)) _
    exact p.add le_rfl b _
  exact p.add le_rfl b _

theorem Padded.pack (p : Padded n t) : Padded n (Reduce.pack n t) := by
  suffices ∀ k ≤ t.1, Padded n (scanTo n t k) from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ j h => False.elim (Nat.not_lt_zero j h)
  | succ k ih =>
    intro y
    exact (ih (Nat.le_of_succ_le y)).update (p k y)

theorem Padded.finish (p : Padded n t) (q : Mem ℤ) : Padded n (Peel.finish n t q).1 := by
  suffices ∀ k ≤ t.1, Padded n (walk n t q (marks n t) k).1 from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ j h => False.elim (Nat.not_lt_zero j h)
  | succ k ih =>
    intro y
    have a := ih (Nat.le_of_succ_le y)
    change Padded n (action n (fetch t k) (marks n t k) (walk n t q (marks n t) k)).1
    rw [action]
    split
    · exact a
    exact a.add le_rfl (p _ y) _

theorem Padded.clean (p : Padded n t) (x : Tableau F) :
    Padded n (Peel.clean n x t).2 := p.pack.finish _

open Phys Phys.Reader

theorem Padded.push (p : Padded n t) (z : Roll.Layer F) (r : z.1.1.1 = n) :
    Padded n (Collect.push z t) := by
  apply p.add (x:=Collect.line z (Roll.pivot z)) (k:=t.1) le_rfl _ t.2.1.1
  intro i y
  simp only [Collect.line,Collect.area,tab_out _ _ (r.trans_le y)]

theorem Padded.collect (p : Padded n t) (z : Roll.Layer F) (r : z.1.1.1 = n) (e : ℕ) :
    Padded n (Collect.walk e z t).1 := by
  induction e generalizing z t with
  | zero => exact p
  | succ e ih =>
    cases q : Roll.pending z
    · rw [Collect.done q];exact p
    rw [Collect.step q]
    exact ih ((ih p (Collect.kids z) r).push z r) (Collect.tail z) r

theorem initial_pad (z : Depot F) : Padded z.1.1.1.1.1 (initialArchive z) :=
  Padded.collect (t:=Collect.start (unroll z)) (fun j h => False.elim (Nat.not_lt_zero j h))
    (unroll z) rfl _

end NR53.Branched.Reduce.Peel
