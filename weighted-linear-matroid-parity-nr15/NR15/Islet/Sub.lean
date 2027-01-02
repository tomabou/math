import NR15.Islet.Copy

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


theorem winner {u v : ℕ → ℤ} {r s : ℕ → Bool}
    (t : ∀ i < k, r i = s i) (w : ∀ i < k, r i → u i = v i) :
    largest r u k = largest s v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p := ih (fun i h => t i (by omega)) (fun i h => w i (by omega))
    change prefer r u k (largest r u k) = prefer s v k (largest s v k)
    have h : largest r u k < k+1 := by have := largest_bound r u k; omega
    rw [← p,prefer,prefer,← t _ h,← t _ (Nat.lt_succ_self k)]
    split
    next g =>
      split
      next b => rw [w _ h b,w _ (Nat.lt_succ_self _) g]
      rfl
    rfl

theorem Copy.same (g : Closed x f) (c : Copy x f a d)
    (t : live x f i) (h : ℕ) :
    Front.lookup (cut x f h) d i = Front.lookup x a i := by
  have y := g.pivot t
  change d.2.2 (slot d.2.1 (names x f h i)) = _
  rw [names_same t,slot,c.pointers _ y]
  exact c.groups _ (c.ready.pointer _ y)

theorem Copy.eligible (g : Closed x f) (c : Copy x f a d) (p : i < x.1.1) (h : ℕ) :
    Front.eligible (cut x f h) d i = Front.eligible x a i := by
  by_cases t : live x f i
  · simp only [Front.eligible,c.entries i t,c.same g t h]
    change (_ && _ && if _ then _ else decide (i = names x f h i)) = _
    rw [names_same t]
  have y := silent p t
  simp [Front.eligible,c.dormant _ p y,c.ready.sleeping g p y,zeroCard]

def sub (z : Front.Job F) (f : Mem Bool) (h : ℕ) (d : Desk F) : Front.Job F :=
  ((cut z.1.1 f h,d),z.2)

structure WithCut (z : Front.Job F) (f : Mem Bool) (d : Desk F) : Prop extends Working z f where
  copy : Copy z.1.1 f z.1.2 d

namespace WithCut
variable (s : WithCut z f d)
include s

theorem old (h : ℕ) (p : live z.1.1 f i) :
    atOld (sub z f h d) i = atOld z i := s.copy.same s.openAt p h

theorem cell (h : ℕ) (p : live z.1.1 f i) :
    book (sub z f h d) i = book z i := by
  change post (cut z.1.1 f h) d (point z) i = post z.1.1 z.1.2 (point z) i
  rw [post,s.copy.same s.openAt s.here,post]
  by_cases q : i = point z
  · rw [q,store_same,store_same]; rfl
  rw [store_other _ _ q,store_other _ _ q,s.copy.entries _ p]

theorem pulse (h : ℕ) : signal (sub z f h d) = signal z := by
  have e : origin (sub z f h d) = origin z :=
    by unfold origin; change (point z,(book (sub z f h d) (point z)).2) = _; rw [s.cell h s.here]
  rw [signal,e]
  rfl

theorem contact (h : ℕ) (p : i < z.1.1.1.1) :
    collides (sub z f h d) i = collides z i := by
  by_cases t : live z.1.1 f i
  · simp only [collides,key,s.pulse,s.cell h t,s.old h t,
      show Front.point (sub z f h d) = Front.point z from rfl,s.old h s.here];rfl
  have y := silent p t
  have e : book (sub z f h d) i = (true,0,0) := by
    rw [book,post,store_other _ _ (show i ≠ point (sub z f h d) from s.toWorking.sep p y)]
    exact s.copy.dormant _ p y
  simp [collides,e,s.pulse,s.toWorking.muted p y,s.toWorking.empty p y]
end WithCut


end NR15.Islet
