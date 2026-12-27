import WLMI.ThreadBits.Laws
import WLMI.BodyHeight.RealTrace
import WLMI.SetupHeight.GateMachine

/-! # Growth of ordinary real outputs in a completed command

The initial numerical condition is on real registers alone.  Gate runtime
data and the representation of every field element are real-free.  The
local charge condition can be the same as in the surrounding field proof.
-/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight WeightBits Model
open Twin (Link tree)
open PivotBits.TraceCheck (OK)
variable {K X Y : Type} [Field K] [DecidableEq K] {k q w : ℕ}

structure Ledger (C : Machine K) (k q w : ℕ) : Prop where
  speed : 0 < w
  scalar : ∀ {D b} (x : K), RealLeaves D b (C.link.repr x)
  run : ∀ {X Y : Type} {I : Link X X} {J : Link Y Y} {c : Cmd K X Y},
    Twin.Program C.link I J c c → ∀ x (s : WeightBits.State q),
    C.safe k (tree c) (I.repr x) → RealLeaves s.den s.bound (I.repr x) →
    ∃ t : WeightBits.State q, Ext s (w * (c.run x).2) t ∧
      RealLeaves t.den t.bound (J.repr (c.run x).1)

namespace Ledger

def paid (k : ℕ) : History.Policy (WeightBits.State k) := { real_policy k with
  Safe o x := charge o x ≤ 2^k
  step := by
    intro s o x hx hs
    apply (real_policy k).step hx
    change RealGuard k o x
    have ht : RealLeaves s.den s.bound x := hx
    intro hn
    cases o <;> simp only [WeightBits.Guard,charge,min_le_iff] at hs ⊢ <;> try exact True.intro
    case nmul => exact False.elim (hn rfl)
    case rtimes =>
      exact hs.imp (real_bound ((Args.fst ht).weight (RealAt.zero ..)))
        (real_bound ((Args.snd ht).weight (RealAt.zero ..)))
    case rinv => exact real_bound (ht.weight (RealAt.zero ..)) hs }

theorem paid_static (k : ℕ) (t : Twin.Tree) : History.Static (paid k) t := by
  induction t <;> simp_all [History.Static,paid,real_policy]

theorem carry {I : Link X X} {J : Link Y Y} {c : Cmd ℚ X Y}
    (h : Twin.Program (Twin.base (@Eq ℚ)) I J c c) (x : X) (s : WeightBits.State k)
    (ok : OK k (tree c) (I.repr x)) (hx : RealLeaves s.den s.bound (I.repr x)) :
    ∃ t : WeightBits.State k, Ext s (c.run x).2 t ∧
      RealLeaves t.den t.bound (J.repr (c.run x).1) := by
  have g : (paid k).Good s (I.repr x) := hx
  obtain ⟨u,hu,_,ho⟩ := (preserve (c:=tree c) (paid_static k _) g).collect ok
  have he := h.erased x
  refine ⟨u,Ext.more hu ?_,?_⟩
  · apply (Journal.length_le _).trans
    rw [erase_observe,he]
    exact le_rfl
  · change RealLeaves u.den u.bound (observe (tree c) (I.repr x)).erase.eval.1 at ho
    rw [erase_observe,he] at ho
    exact ho

theorem native (k : ℕ) : Ledger nativeMachine k k 1 := by
  constructor
  · exact Nat.zero_lt_one
  · intro D b x
    change RealLeaves _ _ (Twin.includeScalar ℚ ℚ x)
    rw [Twin.includeScalar_self]
    exact .field
  intro X Y I J c h x s ok hx
  rw [Nat.one_mul]
  exact carry h x s ok hx

theorem threaded {R : Runtime K} (H : Checks R)
    (scalar : ∀ {D b} (x : K), RealLeaves D b (R.link.repr x))
    (data : ∀ {D b}, RealLeaves D b R.load) (k : ℕ) :
    Ledger H.machine k (H.fee k) (pace R.U) := by
  constructor
  · unfold pace; positivity
  · exact scalar
  intro X Y I J c h x s ok hx
  have ht := (H.actual c _).mp ok
  obtain ⟨u,hu,ho⟩ := carry (h.thread R.paired R.U) (R.z,x) s ht (.prod data hx)
  have hv := Cmd.thread_run R.spec c x
  rw [Cmd.wrap_run] at hv
  have he := congrArg Prod.fst hv
  have ht' := congrArg Prod.snd hv
  change ((Cmd.thread R.s R.U c).run (R.z,x)).1 = (c.run x).1 at he
  change 2 + ((Cmd.thread R.s R.U c).run (R.z,x)).2 = pace R.U * (c.run x).2 at ht'
  rw [he] at ho
  exact ⟨u,hu.more (by omega),ho⟩

end Ledger
end WLMI.ThreadBits
