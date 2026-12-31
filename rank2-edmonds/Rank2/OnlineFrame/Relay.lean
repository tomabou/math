import Rank2.Online.Prepare
import Rank2.UniformForest.Retain

/-! Account for a loop edge from the guaranteed work of the iteration
which precedes it. No factor depending on the number of rotations enters
the coefficient of the logical work. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open UniformForest
universe u v
variable {U : Type u} {W : Type v} {V : U → Wire} {Y : W → Wire}
  {α β : Type} {view : α → U} {out : β → W}
  {p : Flow A V} {q : ∀ i, Flow (V i) Y} {n d : ℕ}

def Paid (p : Flow A V) (n : ℕ) :=
  ∀ (D B : Wire) (no : Code D B) (k : ∀ i, Code (Both D (V i)) B),
    AtLeast (p D B no k) n

namespace Paid

theorem trace {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {x : A K} {w t : ℕ} {r : Outcome V K}
    (hp : Paid p n) (hr : Trace h p x w t r) : n ≤ w := by
  have he := hp UnitW UnitW .arg (fun _ => .fst) h ((),x)
  rw [hr] at he
  cases r <;> exact he

theorem bind (hp : Paid p n) (q : ∀ i, Flow (V i) Y) : Paid (p.bind q) n :=
  fun D B no k => hp D B no (fun i => q i D B no k)

theorem save (hp : Paid p n) (e : Code A B) : Paid (p.save e) n := by
  intro D W no k
  unfold Flow.save
  exact AtLeast.weaken (AtLeast.seq (AtLeast.none _) (hp _ _ _ _)) (by omega)

theorem after {f : Code B A} (u : AtLeast f n) (p : Flow A V) :
    Paid (Flow.after f p) n := by
  intro D W no k
  exact AtLeast.weaken (AtLeast.seq
    (AtLeast.pair (AtLeast.none _) (AtLeast.seq (AtLeast.none _) u)) (AtLeast.none _)) (by omega)

end Paid

theorem join {N w z v x : ℕ} (h : Credit N c a w x)
    (g : Credit (N+w) (c+d) b z v) (hn : n ≤ w) (ha : a+1 ≤ d*n) :
    Credit N (c+d) b (w+z) (x+v+16) := by
  have hu := (h.charge (show 16 ≤ 16384 by decide)).absorb (d:=d) (b:=0) hn (by omega)
  have hs := hu.plus g
  rw [Nat.zero_add] at hs
  exact hs.extend le_rfl le_rfl (by omega)

/-- Charge one bounded loop body, and execute its physical successor lazily. -/
@[macro_inline] def relay (e : FF' p view c a) (hp : Paid p n)
    (k : ∀ z, FF' (q (view z)) out (c+d) b) (ha : a+1 ≤ d*n) :
    FF' (p.bind q) out (c+d) b where
  run h x := chain (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v

  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hr hw =>
      simp only [chain,hv,Run.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hr.failure q)
        ((hw.charge (show 16 ≤ 16384 by decide)).absorb (hp.trace hr) (by omega))
    | @send w z v a hv hr hs hw =>
      simp only [chain,hv]
      cases (k z).ok h hs with
      | fail ht hq hh => exact .fail ht (hr.bind hq) (join hw hh (hp.trace hr) ha)
      | send ht hq hu hh =>
        exact .send ht (hr.bind hq) (hu.mono (by omega)) (join hw hh (hp.trace hr) ha)
  same := by
    intro K _ _ h g x
    apply (e.same h g x).chain
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v

end Rank2.OnlineFrame
