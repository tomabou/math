import LDMI.Denominator

/-! The two passes of §8.3. A single ascending and a single descending
loop over the fixed labels suffice. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {x y i j k h b : V} {S P : Finset V} {l : V → ℕ} {n : ℕ}
  {c : V → V} {u : Wide V K W} {B : Mat V K}
set_option linter.unusedSectionVars false

def outStep (w : Sweep V) (base : V) (f : Frame V) (l : V → ℕ) (n : ℕ)
    (r : State V K W) :=
  let b := w.get l base n
  if b ∈ r.d.cuts then r.outRow f b else r
def inStep (w : Sweep V) (base : V) (f : Frame V) (l : V → ℕ) (n : ℕ)
    (r : State V K W) :=
  let b := w.get l base n
  if b ∈ r.d.cuts then r.inRow f b else r

def State.repair (r : State V K W) (w : Sweep V) (base : V) (f : Frame V) (l : V → ℕ) :=
  descend (inStep w base f l) (Fintype.card V)
    (ascend (outStep w base f l) r (Fintype.card V))

structure Pass (I : Problem V K W) (S : Finset V) (l : V → ℕ) (r : State V K W) : Prop
    extends Raw I r where
  order : Schedule r.d l
  seeds : Sprigs I r
  roots : r.S.card + 2 = S.card

structure OutPass (I : Problem V K W) (S : Finset V) (l : V → ℕ) (n : ℕ)
    (r : State V K W) : Prop extends Pass I S l r where
  tips : ∀ k ∈ r.d.cuts, l k < n → TipClean I r k
  minor : ∀ j ≥ n, Reg r.A (I.f.aux (r.d.pref l j))

structure InPass (I : Problem V K W) (S : Finset V) (l : V → ℕ) (n : ℕ)
    (r : State V K W) : Prop extends Pass I S l r where
  tips : ∀ k ∈ r.d.cuts, TipClean I r k
  buds : ∀ k ∈ r.d.cuts, n ≤ l k → BudClean I r k

structure Repaired (I : Problem V K W) (S : Finset V) (r : State V K W) : Prop where
  ordinary : Ordinary I r
  stock : Stock I r
  pos : ∀ k ∈ r.d.cuts, 0 < r.d.q k
  roots : r.S.card + 2 = S.card

theorem OutPass.step (a : OutPass I S l n r) (w : Sweep V) (base : V)
    (hn : n < Fintype.card V) : OutPass I S l (n+1) (outStep w base I.f l n r) := by
  let b := w.get l base n
  have e : l b = n := a.order.get w base hn
  have unique : ∀ k, l k = n → k = b := fun _ h => a.order.inj (h.trans e.symm)
  simp only [outStep]
  split
  next hb =>
    change b ∈ r.d.cuts at hb
    have key := a.minor (n+1) (Nat.le_succ n)
    rw [a.order.pref_step e hb,← e] at key
    have edge := a.denominator a.order hb (Subset.refl _) (by
      intro k hk
      obtain ⟨q,p⟩ := Dual.mem_pref.mp hk
      exact a.tips _ q (p.trans_eq e)) key
    have m := a.out_mix hb
    refine ⟨⟨m.raw,a.order,m.sprigs a.seeds,a.roots⟩,?_,?_⟩
    · intro k hk lt
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with t|t
      · rw [unique k t]; exact a.out_clean hb edge
      exact a.out_earlier (a.tips k hk t) hk hb a.order (t.trans_eq e.symm)
    intro j hj
    have m0 : b ∈ r.d.pref l j := Dual.mem_pref.mpr ⟨hb,by omega⟩
    exact (a.minor _ (Nat.le_trans (Nat.le_succ _) hj)).shear_mem a.alt
      (I.f.aux_bud m0) m.fix
  next hb =>
    refine ⟨a.toPass,?_,fun j hj => a.minor _ ((Nat.le_succ _).trans hj)⟩
    intro k hk lt
    apply a.tips _ hk
    have t : l k ≠ n := fun q => hb (show b ∈ r.d.cuts by rwa [← unique k q])
    omega

theorem OutPass.next (a : OutPass I S l (Fintype.card V) r) :
    InPass I S l (Fintype.card V) r :=
  ⟨a.toPass,fun k hk => a.tips k hk (a.order.bound k),fun k _ m =>
    False.elim ((a.order.bound k).not_ge m)⟩

theorem InPass.step (a : InPass I S l (n+1) r) (w : Sweep V) (base : V)
    (hn : n < Fintype.card V) : InPass I S l n (inStep w base I.f l n r) := by
  let b := w.get l base n
  have e : l b = n := a.order.get w base hn
  have unique : ∀ k, l k = n → k = b := fun _ h => a.order.inj (h.trans e.symm)
  simp only [inStep]
  split
  next hb =>
    change b ∈ r.d.cuts at hb
    have m := a.in_mix hb
    have tip := a.tips b hb
    refine ⟨⟨m.raw,a.order,m.sprigs a.seeds,a.roots⟩,
      fun _ hk => a.in_tip (a.tips _ hk) tip hk hb,?_⟩
    intro k hk le
    rcases le.eq_or_lt with t|t
    · rw [unique k t.symm]; exact a.in_clean hb tip
    intro i hi n0
    have lt := e.trans_lt t
    have q := a.in_off hb tip (a.bud_live hk) (a.order.off a.lam hk hb lt).1
      (fun h => lt.ne (congrArg l h.symm)) i
    exact q.trans (a.buds _ hk t i hi n0)
  next hb =>
    refine ⟨a.toPass,a.tips,?_⟩
    intro k hk le
    apply a.buds _ hk
    have t : l k ≠ n := fun q => hb (show b ∈ r.d.cuts by rwa [← unique k q])
    omega

theorem InPass.finish (a : InPass I S l 0 r) : Repaired I S r := by
  have g := a.ordinary ⟨fun _ hk => (a.tips _ hk).edge,fun _ hk => (a.tips _ hk).zero,
    fun _ hk => a.buds _ hk (Nat.zero_le _)⟩
  exact ⟨g,a.seeds.stock g a.rich,a.pos,a.roots⟩

theorem OutPass.run (a : OutPass I S l 0 r) (w : Sweep V) (base : V) :
    Repaired I S (r.repair w base I.f l) := by
  have o := ascend_ok (R := OutPass I S l) (step := outStep w base I.f l)
    (N := Fintype.card V) (fun _ hn _ g => g.step w base hn) a
  exact InPass.finish (descend_ok (R := InPass I S l) (step := inStep w base I.f l)
    (fun _ hn _ g => g.step w base hn) o.next)

theorem Shift.repair (a : Shift I r P c l u B) (w : Sweep V) (base : V) :
    Repaired I r.S ((r.shift I.f c P u B).repair w base I.f l) :=
  OutPass.run ⟨⟨a.raw,a.schedule,a.sprigs,a.two_less⟩,fun _ _ h =>
    False.elim (Nat.not_lt_zero _ h),fun _ _ => a.initial_segments _⟩ w base

end LDMI
