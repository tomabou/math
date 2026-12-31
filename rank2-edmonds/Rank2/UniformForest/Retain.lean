import Rank2.UniformForest.Finish
import Rank2.Forest.Retain

/-! Keep a register bundle across a dependent branch. The saved
bundle and the old state are immutable handles. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {i : I} {a : A K} {y : V i K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


def Outcome.saved (x : D K) : Outcome V K → Outcome (fun i => Both D (V i)) K
  | .fail => .fail
  | .send i y => .send i (x,y)

theorem Trace.save {r : Outcome V K} (e : Code A D) (hp : Trace h p a w b r) :
    Trace h (p.save e) a ((e.run h a).work+w) (max (e.run h a).peak b)
      (r.saved (e.run h a).val) := by
  intro U B no k x
  let l := fun i : I => Code.seq
    (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (Both U D) (V i)) (Both U (Both D (V i)))) (k i)
  have hv := hp (Both U D) B (.seq .fst no) l (x,(e.run h a).val)
  simp only [Flow.save,Code.run,Run.bind,Run.pure,zero_add,add_zero,
    Nat.zero_max,Nat.max_zero]
  unfold l at hv
  rw [hv]
  cases r <;> simp only [Outcome.saved,Outcome.follow,prefixCost,Code.run,Run.bind,
    Run.pure,zero_add,add_zero,Nat.zero_max,Nat.max_zero,add_assoc,max_assoc]

end Rank2.UniformForest

namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}

namespace FF'

@[macro_inline] def save {r : Code A D} (e : FF' p view c b') (u : EC r c b) :
    FF' (p.save r) view c (b+b'+2) where
  run h x := chain (u.run h x) fun y =>
    let t := e.run h x
    ⟨t.val.map (fun z => ⟨z.1,y,z.2⟩),t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hu := u.ok h hx
    cases e.ok h hx with
    | fail hv hp hw =>
      simp only [chain,hv,Option.map_none,hu.peak]
      exact .fail rfl (hp.save r) (hu.paid.join (hw.charge (show 16 ≤ 16384 by decide))
        (by omega) (by decide) |>.mono le_rfl (by omega))
    | @send w z v a hv hp hr hw =>
      simp only [chain,hv,Option.map_some,hu.peak]
      exact .send rfl (hp.save r)
        ((hu.rep.mono (by omega)).pair (hr.mono (by omega)))
        ((hu.paid.join (hw.charge (show 16 ≤ 16384 by decide))
          (by omega) (by decide)).mono le_rfl (by omega))
  same := by
    intro K _ _ h g x
    apply (u.same h g x).chain
    intro y
    simp only [Same,(e.same h g x).1,(e.same h g x).2,and_self]

@[macro_inline] def retain (e : FF' p view c b) :
    FF' p.retain view c (1+b+2) := e.save EC.arg

end FF'
end Rank2.Online
