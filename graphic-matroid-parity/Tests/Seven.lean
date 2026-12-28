import GMP.Capped.Adapter

/-!
# Length seven with a retained quota of two

The connected restart example has 99 vertices and 57 pairs.
Six copies of the nineteen-vertex example have 114 vertices and 90
pairs. The length policy uses the vertex count. Both inputs use J3
at length seven and the adapter retains the bisection result.

The last theorem also checks the cost of a two-table phase given the
four outcomes returned by a backend. It makes no assumption about how
a backend breaks ties inside a table.
-/

namespace GMP.Seven

/-- Four short phases in either case. The third has length seven. -/
theorem layers :
    Outer.count 99 = (4,94) ∧ Outer.count 114 = (4,107) ∧
    Outer.lengthAt 2 = (7,3) ∧ Outer.fuel 99 = (50,3) ∧ Outer.fuel 114 = (58,3) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem blocks {a n i j u v : ℕ} (t : ℕ)
    (hn : 0 < n) (h : a^i ≤ n^j) (eq : i*t = u) (le : j*t ≤ v) :
    a^u ≤ n^v := by
  have q := Nat.pow_le_pow_left h t
  rw [← pow_mul,← pow_mul,eq] at q
  exact q.trans (Nat.pow_le_pow_right hn le)

variable {n : ℕ} (hn : n = 99 ∨ n = 114)
include hn

/-- Raise a small inequality to the fortieth power. -/
theorem third_power : 7^2000 ≤ n^999 := by
  have block : (7 : ℕ)^50 ≤ n^24 :=
    (by decide : (7 : ℕ)^50 ≤ 99^24).trans (Nat.pow_le_pow_left (by omega) 24)
  exact blocks 40 (by omega) block (by decide) (by decide)

theorem thresholds :
    Outer.within 1 8 n 7 = (false,17) ∧
    Outer.within 3 13 n 7 = (false,25) ∧
    Outer.within 999 2000 n 7 = (true,73) := by
  have hi : n ≤ 114 := by omega
  have a : ¬ 7^8 ≤ n^1 :=
    not_le_of_gt ((Nat.pow_le_pow_left hi 1).trans_lt (by decide))
  have b : ¬ 7^13 ≤ n^3 :=
    not_le_of_gt ((Nat.pow_le_pow_left hi 3).trans_lt (by decide))
  simp only [Outer.within_eq,a,b,third_power hn,decide_true,decide_false]
  norm_num [Outer.ticks]

/-- Both sizes accept two and reject three. -/
theorem cutoff (x : ℕ) : x^160 * 7^64 ≤ n^63 ↔ x ≤ 2 := by
  constructor
  · intro accepted
    by_contra large
    have no : (114 : ℕ)^63 < 3^160 * 7^64 := by decide
    have lo := Nat.mul_le_mul_right (7^64) (Nat.pow_le_pow_left (show 3 ≤ x by omega) 160)
    exact no.not_ge (lo.trans (accepted.trans (Nat.pow_le_pow_left (by omega) 63)))
  intro h
  have yes : (2 : ℕ)^160 * 7^64 ≤ 99^63 := by decide
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 160)).trans
    (yes.trans (Nat.pow_le_pow_left (by omega) 63))

theorem rounded : Policy.rounded n 7 160 = 2 :=
  Policy.rounded_eq (by omega) (cutoff hn)

theorem probe (x : ℕ) : Outer.quotaTest 160 n 7 x = (decide (x ≤ 2),66) := by
  simp only [Outer.quotaTest_eq,cutoff hn]
  norm_num [Outer.ticks]

/-- The seven probes are 50, 25, 12, 6, 3, 1, 2 at size 99 and
57, 28, 14, 7, 3, 1, 2 at size 114. -/
theorem bisection : Outer.bisect n (Outer.quotaTest 160 n 7) = (2,543) := by
  rw [show Outer.quotaTest 160 n 7 = fun x => (decide (x ≤ 2),66) from funext (probe hn)]
  rcases hn with rfl | rfl <;> rfl

theorem configured : Outer.configure n 7 = ((7,2,2,false),665) := by
  obtain ⟨a,b,c⟩ := thresholds hn
  simp only [Outer.configure,Cost.branch,a,b,c,Bool.false_eq_true,ite_false,ite_true,
    Outer.intermediate,bisection hn,Cost.bind]
  rfl

theorem parameters : Outer.params n 7 = (7,2,2,false) :=
  (Outer.configure_spec (by omega : 0 < n) (by decide : 0 < 7)).1.symm.trans
    (congrArg Prod.fst (configured hn))

theorem third : Capped.third n 7 := by
  rw [Capped.third,parameters hn]

theorem range :
    Time.scale n (3/13) < (7 : ℝ) ∧ (7 : ℝ) ≤ Time.scale n Time.cutoff :=
  (Capped.third_iff (by omega : 0 < n) (ℓ := 7)).mp (third hn)

theorem original : Policy.limit n 7 = 2 :=
  congrArg (fun a : Outer.Params => a.2.1) (parameters hn)

theorem retained : Capped.limit n 7 = 2 := by
  rw [Capped.limit,ite_eq_left (third hn),original hn]
  rcases hn with rfl | rfl <;> rfl

theorem quota :
    Policy.limit n 7 = 2 ∧ Capped.cap n 3 = 2 ∧
    Capped.limit n 7 * 7^2 ≤ n ∧ n < 3*7^2 := by
  refine ⟨original hn,retained hn,?_⟩
  rw [retained hn]
  omega

variable (s : Outer.Board) (h : s.1.1 = n)
include h

theorem chosen : Capped.choose ((Outer.configure n 7).1,s) = (2,8) := by
  simp only [Capped.choose,configured hn,h]
  rcases hn with rfl | rfl <;> rfl

/-- The phase pays for length, configuration, fuel and three assignments. -/
theorem phase (p : Outer.Backend) :
    let z := Outer.visits (Capped.wrap p) (7,2,2,false) (n/2+1) s
    Outer.phase (Capped.wrap p) 2 s = (z.1,z.2+674) := by
  simp only [Outer.phase,h,layers.2.2.1,configured hn,
    show Outer.fuel n = (n/2+1,3) from rfl,Cost.bind]
  exact Prod.ext rfl (by dsimp only; omega)

/-- The table still pays for the adapter and its assignment. -/
theorem table (p : Outer.Backend) :
    let z := p.table.run ((7,2,2,false),s)
    (Capped.wrap p).table.run ((7,2,2,false),s) = (z.1,z.2+9) := by
  have cost := chosen hn s h
  rw [configured hn] at cost
  simp only [Capped.wrap,Capped.table,Cost.bind,cost,Capped.adjust]
  exact Prod.ext rfl (by dsimp only; omega)

theorem exhausted (p : Outer.Backend) {w u : Outer.Board} {a b : ℕ} {r : Bool}
    (done : p.table.run ((7,2,2,false),s) = ((w,false),a))
    (test : p.probe.run (7,w) = ((u,r),b)) :
    Outer.visit (Capped.wrap p) (7,2,2,false) s = ((u,!r),a+b+14) := by
  have eq : (Capped.wrap p).probe = p.probe := rfl
  simp only [Outer.visit,table hn s h p,done,Cost.bind,Outer.afterTable,
    Cost.branch,Cost.ret,Bool.false_eq_true,ite_false,eq,test,Cost.neg]
  exact Prod.ext rfl (by dsimp only; omega)

/-- A positive probe after exhaustion starts another table at the same
length. A negative probe on the second exhaustion ends the phase.
The fixed cost is 674 plus 17 to continue and 16 to stop. -/
theorem restart (p : Outer.Backend) {w u y v : Outer.Board} {a b c d : ℕ}
    (hu : u.1.1 = n)
    (first : p.table.run ((7,2,2,false),s) = ((w,false),a))
    (again : p.probe.run (7,w) = ((u,true),b))
    (second : p.table.run ((7,2,2,false),u) = ((y,false),c))
    (stop : p.probe.run (7,y) = ((v,false),d)) :
    Outer.phase (Capped.wrap p) 2 s = (v,a+b+c+d+707) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n/2+1 = k+2 := ⟨n/2-1,by omega⟩
  rw [phase hn s h p,hk]
  simp only [Outer.visits,Cost.repeatUntil,Cost.untilFrom,
    exhausted hn s h p first again,exhausted hn u hu p second stop,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  exact Prod.ext rfl (by dsimp only; omega)

end GMP.Seven
