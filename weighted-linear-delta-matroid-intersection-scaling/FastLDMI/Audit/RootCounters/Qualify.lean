import FastLDMI.Audit.RootCounters.Cells

/-! Exact trace for the branch used on each row of the compressed-root
selector. The result and control depend solely on the returned scalars. -/

namespace FastLDMI.RootCounters
open Steps.Arithmetic

variable {N g b : ℕ}

def choice (u : Bool) (N g b : ℕ) : Calc Bool :=
  next (product 4 N) fun x =>
  next (enter (powerRun x 7)) fun h =>
  next (enter (powerRun g 40)) fun w =>
  next (less h w) fun r =>
  next (enter (product b b)) fun y =>
  next (enter (product N g)) fun m =>
  next (atMost y m) fun i =>
  next (enter (product y g)) fun s =>
  next (enter (product N N)) fun n =>
  next (atMost s n) fun j =>
  next (both i j) fun t =>
  next (both r t) fun a =>
  both u a

theorem qualify_eq (u : Bool) (N g b : ℕ) :
    post (choice u N g b) = Platter.qualify u N g b := by
  apply realize
  unfold choice Platter.qualify
  rw [entered]
  apply joined (times ..);intro x
  apply joined (counted ..);intro h
  apply joined (counted ..);intro w
  apply joined (strict ..);intro r
  apply joined (times ..);intro y
  apply joined (times ..);intro m
  apply joined (weak ..);intro i
  apply joined (times ..);intro s
  apply joined (times ..);intro n
  apply joined (weak ..);intro j
  apply joined (together ..);intro t
  apply joined (together ..);intro a
  exact together ..

theorem operations (u : Bool) (N g b : ℕ) :
    (enter (choice u N g b)).record.length = 345 := by
  have k : (Platter.qualify u N g b).time = 345 := by
    simp only [Platter.qualify,Platter.times,Pulse.bind_time,Pulse.ref_time,Pulse.invoke_time,
      MM.Bank.repeated_eq,Pulse.both,Pulse.lt,Pulse.le,Pulse.test_time,ite_self]
  rw [← qualify_eq] at k
  change (choice u N g b).record.length + 1 = _
  rw [Nat.add_comm]
  exact k

theorem enter_value {A : Type} (a : Calc A) : (enter a).value = a.value := rfl
theorem product_value (a b : ℕ) : (product a b).value = a*b := rfl

def cap (N : ℕ) := 40 + (4*N)^40

/-- All operands are polynomial in the root dimension. This includes
every multiplication before a potentially unsuccessful comparison. -/
theorem in_range (u : Bool) (p : 0 < N) (a : g ≤ 4*N) (c : b ≤ N) :
    Within (cap N) (enter (choice u N g b)).record := by
  let M := 4*N
  have pm : 0 < M := by unfold M; omega
  have n : N ≤ M := by unfold M; omega
  have bn : b ≤ M := c.trans n
  have t : 40 ≤ cap N := Nat.le_add_right _ _
  have top : M^40 ≤ cap N := Nat.le_add_left _ _
  have bound (k : ℕ) (h : k ≤ 40) : M^k ≤ cap N :=
    (Nat.pow_le_pow_right pm h).trans top
  have m : M ≤ cap N := (Nat.le_self_pow (by decide : 40 ≠ 0) _).trans top
  have pair {r s : ℕ} (l : r ≤ M) (q : s ≤ M) : r*s ≤ M^2 := by
    rw [sq]; exact Nat.mul_le_mul l q
  have b₂ := (pair bn bn).trans (bound 2 (by decide))
  have g₂ := (pair n a).trans (bound 2 (by decide))
  have n₂ := (pair n n).trans (bound 2 (by decide))
  have b₃ : b*b*g ≤ cap N := by
    apply le_trans _ (bound 3 (by decide))
    rw [pow_succ]
    exact Nat.mul_le_mul (pair bn bn) a
  have s : g^40 ≤ cap N := (Nat.pow_le_pow_left a 40).trans top
  have j := n.trans m
  have l := bn.trans m
  have k := a.trans m
  simp only [choice,within_enter,within_next,enter_value,product_value,power_value]
  exact ⟨product_within (by omega) j m,
    power_within pm le_rfl (by decide : 7 ≤ 40) t top,
    power_within pm a le_rfl t top,
    less_within (bound 7 (by decide)) s,
    product_within l l b₂,
    product_within j k g₂,
    atMost_within b₂ g₂,
    product_within b₂ k b₃,
    product_within j j n₂,
    atMost_within b₃ n₂,
    both_within _ _, both_within _ _, both_within _ _⟩

end FastLDMI.RootCounters
