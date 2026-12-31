import Rank2.OnlineLocal.Forest
import Rank2.OnlineLocal.Offset

/-! Prefix accounting for a dependent continuation. Only successful
returns must make progress. A failing dispatch terminates a whole scan
and therefore receives the fixed overhead exactly once. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
  {p : Flow A V} {q : ∀ i, Flow (V i) W} {a b c d r : ℕ}

def Needs (p : Flow A V) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) {N : ℕ}
    {x : Storage A K} {y : A K}, Rep N A x y →
    ∀ (D B : Wire) (no : Code D B) (k : ∀ i, Code (Both D (V i)) B) (z : D K),
      1 ≤ (no.run h z).work → 1 ≤ ((p D B no k).run h (z,y)).work

namespace Needs

theorem fail : Needs (Flow.fail (A:=A) (V:=V)) := by
  intro K _ _ h N x y hx D B no k z hn
  simpa only [Flow.fail,Code.run,Run.bind,Run.pure,Nat.zero_add] using hn

theorem bind (hp : Needs p) (q : ∀ i, Flow (V i) W) : Needs (p.bind q) := by
  intro K _ _ h N x y hx D B no k z hn
  exact hp K h hx D B no (fun i => q i D B no k) z hn

theorem after {e : Code A B} (he : EC.Pays e 1) (p : Flow B V) :
    Needs (Flow.after e p) := by
  intro K _ _ h N x y hx D B no k z hn
  simp only [Flow.after,Code.run,Run.bind,Run.pure,Nat.zero_add]
  exact (he K h y).trans (Nat.le_add_right ..)

theorem before {e : Code B A} (he : EC e c a) (hp : Needs p) :
    Needs (Flow.after e p) := by
  intro K _ _ h N x y hx D B no k z hn
  simp only [Flow.after,Code.run,Run.bind,Run.pure,Nat.zero_add]
  exact (hp K h (he.ok h hx).rep D B no k z hn).trans (Nat.le_add_left ..)

theorem retain (hp : Needs p) : Needs p.retain := by
  intro K _ _ h N x y hx D B no k z hn
  simp only [Flow.retain,Flow.save,Code.run,Run.bind,Run.pure,Nat.zero_add]
  apply hp K h hx
  simpa only [Code.run,Run.bind,Run.pure,Nat.zero_add] using hn

theorem following {α β : Type} {f : Large.Flow A B α} {view : β → α}
    (e : EF' f view c a) {q : α → Flow B W}
    (hq : ∀ i, Needs (q (view i))) : Needs ((Local.takeFlow f).bind q) := by
  intro K _ _ h N x y hx D B no k z hn
  obtain ⟨v,w,ht,hr,hw⟩ := e.ok h hx
  unfold Flow.bind Local.takeFlow
  rw [ht z (fun i => q i D B no k)]
  exact (hq _ K h hr D B no k z hn).trans (Nat.le_add_left ..)

theorem sent {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {N w b : ℕ} {x : Storage A K} {y : A K} {i : I} {z : V i K}
    (hp : Needs p) (hx : Rep N A x y) (ht : UniformForest.Trace h p y w b (.send i z)) :
    1 ≤ w := by
  have hu := hp K h hx Flag Flag (.flag true) (fun _ => .fst) false le_rfl
  rw [ht] at hu
  exact hu

end Needs

namespace FF'
variable {α β : Type} {view : α → I} {next : β → J}

@[macro_inline] def offset (e : FF' p view d a)
    (k : ∀ z, FF' (q (view z)) next c r) (hw : Needs p)
    (hc : d+a+r+1 ≤ c+b) (hd : d ≤ c) (hb : a+1 ≤ b) :
    FF' (p.bind q) next c b where
  run h x := chain (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hp hu =>
      simp only [chain,hv,Run.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hp.failure q) ((hu.charge (show 16 ≤ 16384 by decide)).mono hd hb)
    | @send w z v u hv hp hr hu =>
      have ht := hw.sent hx hp
      simp only [chain,hv]
      cases (k z).ok h hr with
      | fail hv' hq hg => exact .fail hv' (hp.bind hq) (hu.offset hg ht hc hd)
      | send hv' hq hs hg =>
        exact .send hv' (hp.bind hq) (hs.mono (by omega)) (hu.offset hg ht hc hd)
  same := by
    intro K _ _ h g x
    apply (e.same h g x).chain
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v

end FF'
end Rank2.Online
