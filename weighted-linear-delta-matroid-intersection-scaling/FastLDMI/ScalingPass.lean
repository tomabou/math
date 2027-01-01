import FastLDMI.ScalingStart

/-!
# One terminating script from the two digit routines

The invariant sees the signed binary prefix, not a copy of the input
weights. The only hypotheses about the inner algorithm are its executions
on a sign digit and on a single binary refinement of a valid prior state.
-/

namespace FastLDMI.Scaling

open Task (Under)

variable {X S : Type} {m n k W T : Nat} {P : Routines X S m}
  {x : X} {l : Int} {I : (Fin m → Int) → S → Prop}

def incoming (x : X) (l : Int) (b : Fin m → Int) : Arg X m :=
  (x, l, fun i => price (b i) l)

def Follows (b b' : Fin m → Int) : Prop :=
  ∀ i, b' i = 2 * b i ∨ b' i = 2 * b i + 1

/-- The local proof obligations. The bound T includes the construction of
a digit instance and a solution of that instance from the given state. -/
structure DigitLaw (P : Routines X S m) (x : X) (l : Int)
    (I : (Fin m → Int) → S → Prop) (T : Nat) : Prop where
  initial (b : Fin m → Int) (h : ∀ i, b i = -1 ∨ b i = 0) :
    ∃ s, I b s ∧ Under P.first (incoming x l b) s T
  carry (b b' : Fin m → Int) (s : S) (hs : I b s) (h : Follows b b') :
    ∃ t, I b' t ∧ Under P.next (incoming x l b', s) t T

namespace Driver

def heads (p : Fin m → Digit) := fun i => (p i).1

def packed (x : X) (l : Int) (k : Nat) (p : Fin m → Digit) (s : S) : Stage X S m :=
  (((x,l),power k,p),s)

def complete (a : Fin m → Int) : Fin m → Digit := fun i => (a i,0)

def sharpen (p : Fin m → Digit) (k : Nat) := fun i => refineDigit (power k) (p i)

theorem boot_run (law : DigitLaw P x l I T) (a : Fin m → Int) (k : Nat) :
    ∃ s, I (heads (signs a k)) s ∧
      Under (boot P) ((x,l),power k,signs a k) (packed x l k (signs a k) s)
        (21 + 36*m + T) := by
  obtain ⟨s,hs,u⟩ := law.initial (heads (signs a k)) (fun i => signDigits _ _)
  have p := (argumentCode X m).done ((x,l),power k,signs a k)
  refine ⟨s,hs,?_⟩
  exact (p.seq u).save.mono (by rw [argument_bound]; omega)

theorem advance_eq (x : X) (l : Int) (k : Nat) (p : Fin m → Digit) (s : S) :
    advanceStage (packed x l (k+1) p s) = packed x l k (sharpen p k) s := by
  simp only [advanceStage, packed, power_half]
  rfl

theorem advance_run (law : DigitLaw P x l I T) (k : Nat) {s : S}
    {p : Fin m → Digit} (hs : I (heads p) s) :
    ∃ t, I (heads (sharpen p k)) t ∧
      Under (advance P) (packed x l (k+1) p s) (packed x l k (sharpen p k) t)
        (73 + 150*m + T) := by
  obtain ⟨t,ht,u⟩ := law.carry _ (heads (sharpen p k)) _ hs (fun i => refined _ _)
  have a := (advanceStageCode X S m).done (packed x l (k+1) p s)
  rw [advance_eq] at a
  have b := (nextArgCode X S m).done (packed x l k (sharpen p k) s)
  have c := (forgetCode X S m).done (packed x l k (sharpen p k) s,t)
  refine ⟨t,ht,?_⟩
  exact ((a.seq (b.seq u).save).seq c).mono (by
    rw [advanceStage_bound, nextArg_bound, forget_bound]
    omega)

theorem digit_run (law : DigitLaw P x l I T) (k : Nat)
    {s : S} {a : Fin m → Int} {p : Fin m → Digit} (hs : I (heads p) s)
    (h : ∀ i, Represents (a i) (power k) (p i)) :
    ∃ t, I a t ∧ Under (digitLoop P) (packed x l k p s)
      (packed x l 0 (complete a) t) (13 + (86+150*m+T)*k) := by
  unfold digitLoop
  induction k generalizing p s with
  | zero =>
    have eq : p = complete a := funext (fun i => (h i).last)
    subst p
    refine ⟨s,hs,?_⟩
    exact (Under.stop (refiningCode X S m) (advance P)
      (x:=packed x l 0 (complete a) s) (by simp [refining,packed])).mono (by simp)
  | succ k ih =>
    obtain ⟨t,ht,u⟩ := advance_run law k hs
    have h' : ∀ i, Represents (a i) (power k) (sharpen p k i) := by
      intro i
      have e := h i
      rw [power_next] at e
      exact e.refine
    obtain ⟨r,hr,v⟩ := ih ht h'
    have go : refining (packed x l (k+1) p s) = true := by
      have e := power_pos k
      simp only [refining,packed,power_next,decide_eq_true_eq]
      omega
    refine ⟨r,hr,?_⟩
    exact (Under.step go u v).mono (by rw [refining_bound,Nat.mul_succ _ k]; omega)

private theorem pass_budget (T h : Nat) (hb : k ≤ h) (hn : 0 < n) (hm : m ≤ n) :
    123 + 44 * bits n + 35*m + (28 + 57*m + (22+55*m)*(h+1)) + 1 +
      (21+36*m+T) + 1 + (13 + (86+150*m+T)*k) + 1 + 1 + 1 ≤
      (h+1) * (T+1024*n) := by
  have a := Nat.mul_le_mul_left (86+150*m+T) hb
  have b := Nat.mul_le_mul_left h hm
  have c := Nat.mul_le_mul_left h hn
  have d := bits_le hn
  grind

/-- Termination, correctness under the invariant, and time in a *single*
finite execution, including reads, writes and terminal loop tests. -/
theorem pass (law : DigitLaw P x (reset n) I T) (hn : 0 < n) (hm : m ≤ n)
    (c : Fin m → Int) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    ∃ s, I (amplified n c) s ∧ Under (solve P) (x,n,c) s
      ((horizon n W+1) * (T+1024*n)) := by
  have a := prep_run x c hn
  have fits : ∀ i, Fits (amplified n c i) (power (horizon n W)) :=
    fun i => fits_horizon (amplified_bound (hc i))
  obtain ⟨k,hk,good,b⟩ := place_run x (reset n) (amplified n c) fits
  obtain ⟨s,hs,d⟩ := boot_run law (amplified n c) k
  obtain ⟨t,ht,e⟩ := digit_run law k (a:=amplified n c) (p:=signs (amplified n c) k) hs
    (fun i => sign_correct (good i))
  have f := (finishCode X S m).done (packed x (reset n) 0 (complete (amplified n c)) t)
  refine ⟨t,ht,?_⟩
  have u := (((a.seq b).seq d).seq e).seq f
  rw [finish_bound] at u
  exact u.mono (pass_budget T (horizon n W) hk hn hm)

theorem unique_pass (det : P.Deterministic) (law : DigitLaw P x (reset n) I T)
    (hn : 0 < n) (hm : m ≤ n) (c : Fin m → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    ∃ s t, (∀ y u, solve P (x,n,c) y u ↔ y = s ∧ u = t) ∧
       I (amplified n c) s ∧ t ≤ (horizon n W+1) * (T+1024*n) := by
  obtain ⟨s,hs,t,r,ht⟩ := pass law hn hm c hc
  refine ⟨s,t,?_,hs,ht⟩
  intro y u
  exact ⟨fun v => deterministic det v r, by rintro ⟨rfl,rfl⟩; exact r⟩

end Driver
end FastLDMI.Scaling
