import Rank2.UniformForest.Retain

/-! A certified precomputation on discrete controls. A forced thunk
costs a constant plus the actual work of obtaining the intermediate
record. The result is erased only from the specification, not the run. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Run
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {i : I} {a : A K} {y : V i K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


namespace Trace

private theorem rest (r : Outcome V K) (h : K → ℕ) :
    (r.follow h (Code.flag (A:=UnitW) false) (fun _ => Code.flag true) ()).work = 1 := by
  cases r <;> rfl

theorem work {r s : Outcome V K} (hr : Trace h p a w t r) (hs : Trace h p a w' t' s) :
    w = w' := by
  have he := congrArg Run.work ((hr UnitW Flag (.flag false) (fun _ => .flag true) ()).symm.trans
    (hs UnitW Flag (.flag false) (fun _ => .flag true) ()))
  simp only [prefixCost,rest,Nat.add_right_cancel_iff] at he
  exact he

end Trace

def MinWork (p : Flow A V) (n : ℕ) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {a : A K} {w b : ℕ}
    {r : Outcome V K}, Trace h p a w b r → n ≤ w

end Rank2.UniformForest

set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}

variable {n : ℕ}

theorem Credit.inject {j : ℕ} (hw : Credit N c b w t) (hm : n ≤ w)
    (hj : j ≤ 16384*(n+1)) :
    Credit N (c+1) (b+1) w (j+t) := by
  unfold Credit
  have hx := rate_large (N+w)
  have he : (c+1)*w+(b+1) = (w+1)+(c*w+b) := by rw [Nat.succ_mul];omega
  rw [he,Nat.add_mul]
  exact Nat.add_le_add (hj.trans (by
    rw [Nat.mul_comm 16384]
    exact Nat.mul_le_mul (Nat.add_le_add_right hm 1) hx)) hw

namespace FF'

@[macro_inline] def setup {β : Type} (q : Run β)
    (hq : q.work+8 ≤ 16384*(n+1)) (ht : q.peak = 0)
    (hp : UniformForest.MinWork p n)
    (e : (a : β) → a = q.val → FF' p view c b) :
    FF' p view (c+1) (b+1) where
  run h x :=
    let t := (e q.val rfl).run h x
    ⟨t.val,q.work+8+t.work,max q.peak t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases (e q.val rfl).ok h hx with
    | fail he hv hw =>
      exact .fail he (by simp only [ht,Nat.zero_max];exact hv) (hw.inject (hp hv) hq)
    | send he hv hr hw =>
      exact .send he (by simp only [ht,Nat.zero_max];exact hv) hr (hw.inject (hp hv) hq)
  same := by
    intro K _ _ h g x
    have hs := (e q.val rfl).same h g x
    exact ⟨hs.1,congrArg (q.work+8+·) hs.2⟩

end FF'
end Rank2.Online
