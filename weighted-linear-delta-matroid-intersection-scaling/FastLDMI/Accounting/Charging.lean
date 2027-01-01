import FastLDMI.Accounting.Marked

/-!
  Integer accounting of the doubling schedule (D29--D31).
  A cap is r² or 2r². We bill two r per invocation to dominate sqrt(cap).
  No square roots, real asymptotics or rounding conventions enter the proof.
-/

namespace LDMI.Check

structure Cap where
  root : Nat
  odd : Bool
  pos : 0 < root

def start : Cap := ⟨1,false,by decide⟩
def Cap.goal (c : Cap) : Nat :=
  if c.odd then 2*c.root^2 else c.root^2
def Cap.up (c : Cap) : Cap :=
  if c.odd then ⟨2*c.root,false,by have := c.pos; omega⟩
  else ⟨c.root,true,c.pos⟩
def Cap.bank (c : Cap) : Nat :=
  if c.odd then 3*c.root else 2*c.root

namespace Cap

variable (c : Cap)
theorem double : c.up.goal = 2*c.goal := by
  cases c with
  | mk r o _ => cases o <;> simp [up,goal] <;> grind

theorem bank_up : c.up.bank = c.root + c.bank := by
  cases c with
  | mk r o _ => cases o <;> simp [up,bank] <;> omega

theorem small : c.root ^ 2 ≤ c.goal := by
  simp only [goal]
  split <;> omega

theorem cover : c.goal ≤ (2*c.root)^2 := by
  have h : (2*c.root)^2 = 4*c.root^2 := by grind
  simp only [goal]
  split <;> omega

theorem bank_le : c.bank ≤ 3*c.root := by
  simp only [bank]
  split <;> omega


theorem pos_goal : 0 < c.goal :=
  Nat.lt_of_lt_of_le (Nat.pow_pos c.pos) c.small
end Cap

/-- Values aggregated up to the next price move. The first entry records
how much can be charged by the preceding short success. -/
structure Report where
  first : Nat
  flips : Nat
  gains : Nat
  units : Nat
  calls : Nat

def stop (r : Nat) : Report := ⟨0,0,0,r,r⟩
def addStep (c : Cap) (k g : Nat) (t : Report) : Report :=
  ⟨k,k+t.flips,g+t.gains,c.root+t.units,1+t.calls⟩

def lastTry (c : Cap) : Report := ⟨0,0,0,c.root,1⟩

/-- A zero-gain failure ends the price and has zero physical flips.
A successful trial below the cap either ends (with an optional failure
at cap one), or is followed by another success, subject to D29. -/
inductive Schedule (M : Nat) : Cap → Report → Prop
  | empty (c) : Schedule M c (stop 0)
  | fail (c) : Schedule M c (lastTry c)
  | full {c : Cap} {tail} (k) (more : Schedule M c.up tail) :
      Schedule M c (addStep c k c.goal tail)
  | finish {c : Cap} (k g z : Nat) (hz : z ≤ 1) :
      Schedule M c (addStep c k g (stop z))
  | reset {c : Cap} {tail : Report} (k g : Nat)
      (cost : M*c.root ≤ k+tail.first) (more : Schedule M start tail) :
      Schedule M c (addStep c k g tail)


theorem unit_count {M c t} (h : Schedule M c t) : t.calls ≤ t.units := by
  induction h with
  | empty => simp [stop]
  | fail c => exact c.pos
  | full | finish | reset =>
    simp only [stop,addStep]
    apply Nat.add_le_add (Cap.pos _)
    first | assumption | exact Nat.le_refl _

private theorem prod_le_sq (a b : Nat) : a*b ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h | h
  · have := Nat.mul_le_mul_right b h
    grind
  · have := Nat.mul_le_mul_left a h
    grind

/-- At the end of a run the capacity can be charged to the gains and
one term in a dyadic bound for the harmonic sum. -/
private theorem last_bound (d M : Nat) (c : Cap) :
    d*M*(c.bank+c.root+1) + 5*d^2 ≤
        5*(d*M+M^2+d^2*c.goal) := by
  have h : (c.root-1)^2+1 ≤ c.goal := by
    have hr := c.pos
    have e : c.root = c.root-1+1 := by omega
    have k : c.root^2 = (c.root-1)^2+2*(c.root-1)+1 := by
      calc
        _ = (c.root-1+1)^2 := congrArg (fun z : Nat => z^2) e
        _ = _ := by grind
    have := c.small
    omega
  have hh := Nat.mul_le_mul_left (d^2) h
  have hm := prod_le_sq (d*(c.root-1)) M

  have hk : c.bank+c.root+1 ≤ 5+5*(c.root-1) := by
    have := c.pos
    have := c.bank_le
    omega
  have hb := Nat.mul_le_mul_left (d*M) hk
  grind


theorem price_bound {M : Nat} {c : Cap} {t : Report} (d : Nat)
    (run : Schedule M c t) :
    d*M*(c.bank+t.units) + 5*d^2 + 4*d*t.first ≤
      5*(d*M+M^2+d^2*(c.goal+t.gains)) + 8*d*t.flips := by
  induction run with
  | empty c =>
    have := last_bound d M c
    simp only [stop]
    grind
  | fail c =>
    have := last_bound d M c
    simp only [lastTry]
    grind
  | finish k g z hz =>
    rename_i c
    have := last_bound d M c
    have := Nat.mul_le_mul_left (d*M) hz
    simp only [addStep,stop]
    grind
  | @full c t k _ ih =>
    rw [c.double,c.bank_up] at ih
    simp only [addStep]
    grind
  | @reset c t k g h _ ih =>
    have lo := Nat.mul_le_mul_left (4*d) h
    have hi := Nat.mul_le_mul_left (d*M) c.bank_le
    have ho := Nat.mul_le_mul_left (d^2) c.pos_goal
    have hg : start.goal = 1 := rfl
    have hb : start.bank = 2 := rfl
    rw [hg,hb] at ih
    simp only [addStep]
    grind


theorem at_price {M : Nat} {t : Report} (d : Nat)
    (run : Schedule M start t) :
    d*M*t.units ≤ 5*(d*M+M^2+d^2*t.gains)+8*d*t.flips := by
  have h := price_bound d run
  have hg : start.goal = 1 := rfl
  have hb : start.bank = 2 := rfl
  rw [hg,hb] at h
  grind

def tally (f : Report → Nat) (xs : List Report) := (xs.map f).sum

def exposure (j : Nat) : List Report → Nat
  | [] => 0
  | r :: rs => j*r.gains + exposure (j+1) rs

def Good (M : Nat) (xs : List Report) := ∀ t ∈ xs, Schedule M start t

@[simp] theorem tally_nil (f : Report → Nat) : tally f [] = 0 := by
  simp [tally]

@[simp] theorem tally_cons (f : Report → Nat) (t : Report) (ts : List Report) :
    tally f (t::ts) = f t + tally f ts := by
  simp [tally]

@[simp] theorem tally_append (f : Report → Nat) (xs ys : List Report) :
    tally f (xs++ys) = tally f xs + tally f ys := by
  simp [tally]

theorem exposure_append (j : Nat) (xs ys : List Report) :
    exposure j (xs++ys) = exposure j xs + exposure (j+xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [exposure]
  | cons x xs ih =>
    simp only [List.cons_append,exposure,ih,List.length_cons]
    rw [show j+1+xs.length = j+(xs.length+1) by omega]
    omega


private theorem sum_price {M d j : Nat} {xs : List Report}
    (good : Good M xs) (size : d ≤ j) :
    d*M*tally Report.units xs ≤
      5*(xs.length*(d*M+M^2)+d*exposure j xs)+8*d*tally Report.flips xs := by
  induction xs generalizing j with
  | nil => simp [exposure]
  | cons t ts ih =>
    have h := at_price d (good _ (List.mem_cons_self ..))
    have i := ih (j:=j+1) (fun u hu => good u (List.mem_cons_of_mem _ hu)) (by omega)
    have f := Nat.mul_le_mul_left (d*t.gains) size
    simp only [List.length_cons,tally_cons,exposure]
    grind

theorem price_bucket {M d : Nat} {xs : List Report}
    (good : Good M xs) (pos : 0 < d) (len : xs.length ≤ d) :
    M*tally Report.units xs ≤
      5*(xs.length*M+M^2+exposure d xs)+8*tally Report.flips xs := by
  have h := sum_price good (Nat.le_refl d)
  have z := Nat.mul_le_mul_right (M^2) len
  apply Nat.le_of_mul_le_mul_left _ pos
  grind

theorem tally_calls {M : Nat} {xs : List Report} (good : Good M xs) :
    tally Report.calls xs ≤ tally Report.units xs := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    rw [tally_cons,tally_cons]
    exact Nat.add_le_add (unit_count (good _ (List.mem_cons_self ..)))
       (ih (fun u hu => good u (List.mem_cons_of_mem _ hu)))


theorem dyadic {M d : Nat} {xs : List Report} (levels : Nat)
    (good : Good M xs) (pos : 0 < d)
    (len : xs.length + d ≤ d * 2^levels) :
    M*tally Report.units xs ≤
        5*(xs.length*M+levels*M^2+exposure d xs)+8*tally Report.flips xs := by
  induction levels generalizing xs d with
  | zero =>
    simp at len
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hx]
  | succ k ih =>
    by_cases short : xs.length ≤ d
    · have h := price_bucket good pos short
      grind
    let a := xs.take d
    let b := xs.drop d
    have split : a++b = xs := List.take_append_drop _ _
    have lenA : a.length = d := by simp [a,Nat.min_eq_left (by omega : d ≤ xs.length)]
    have lenAB : a.length+b.length = xs.length := by
      simpa using congrArg List.length split
    have lenB : b.length + (d+d) ≤ (d+d) * 2^k := by
      rw [Nat.pow_succ] at len
      have : (d+d)*2^k = d*(2^k*2) := by grind
      omega
    have hab : Good M (a++b) := by rw [split]; exact good
    have gA : Good M a := fun u hu => hab u (List.mem_append_left _ hu)
    have gB : Good M b := fun u hu => hab u (List.mem_append_right _ hu)
    have ha := price_bucket gA pos (by omega)
    have hb := ih gB (by omega) lenB
    rw [← split,tally_append,tally_append,exposure_append,List.length_append,lenA]
    rw [lenA] at ha
    grind


theorem all_prices {M : Nat} {xs : List Report} (levels : Nat)
    (good : Good M xs) (len : xs.length + 1 ≤ 2^levels) :
    M*tally Report.units xs ≤
       5*(xs.length*M+levels*M^2+exposure 1 xs)+8*tally Report.flips xs := by
  exact dyadic levels good (d:=1) (by decide) (by simpa using len)

end LDMI.Check

