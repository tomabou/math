import Rank2.OnlineBatch.Slots

/-! Execute each continuation once and install its compact label during
the return sweep. The threaded wire state travels in the forward direction. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J X α K : Type} {A : Wire} {a c N : ℕ}
variable [Fintype I]

namespace Slots

@[macro_inline] def install (i : I) (u : Run (J × X)) (v : Run (Slots I J × X)) :
    Run (Slots I J × X) :=
  let t := assign v.val.1 i u.val.1
  ⟨(t.val,v.val.2),u.work+v.work+(t.work+64),max u.peak v.peak⟩

@[macro_inline] def fill (d : Slots I J) (f : I → X → Run (J × X)) (l : List I) :
    X → Run (Slots I J × X) :=
  descendList (P:=fun _ : List I => X → Run (Slots I J × X))
    (fun _ x => .step (d,x) 8)
    (fun i _ next x =>
      let t := f i x
      install i t (next () t.val.2)) l

theorem fill_nil (d : Slots I J) (f : I → X → Run (J × X)) (x : X) :
    fill d f [] x = .step (d,x) 8 := rfl

theorem fill_cons (d : Slots I J) (f : I → X → Run (J × X)) (x : X)
    (i : I) (l : List I) :
    fill d f (i::l) x = install i (f i x) (fill d f l (f i x).val.2) := rfl

theorem fill_same (d : Slots I J) {f g : I → X → Run (J × X)}
    (h : ∀ i x, Same (f i x) (g i x)) (l : List I) (x : X) :
    Same (fill d f l x) (fill d g l x) := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [fill_cons,Same,install,(h i x).1,(h i x).2,(ih _).1,(ih _).2,and_self]

theorem fill_sum {u v s r t M : ℕ} (hu : u ≤ (c*r+a)*M)
    (hv : v ≤ (c*t+1)*M) (hs : s ≤ M) (hc : a+1 ≤ c) :
    u+v+s ≤ (c*(r+(t+1))+1)*M := by
  have h := Nat.add_le_add (Nat.add_le_add hu hv)
    (show s ≤ 1*M by simpa only [Nat.one_mul])
  rw [← Nat.add_mul,← Nat.add_mul] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Nat.mul_add,Nat.mul_succ]
  omega

variable [DecidableEq I] [Field K] [DecidableEq K]
    {p : I → Flow A A α} {f : J → α} {x : Storage A K} {y : A K}

theorem fill_ok (d : Slots I J) (e : ∀ i, EF' (p i) f c a)
    (hc : a+1 ≤ c) (l : List I) (h : K → ℕ) (hx : Rep N A x y) :
    let t := fill d (fun i => (e i).run h) l x
    ∃ z w, Trace (Flow.array p (view f d) l) h y z (view f t.val.1) w t.peak ∧
      Rep (N+w) A t.val.2 z ∧ l.length ≤ w ∧
      ∀ M, N+w ≤ M → Fintype.card I ≤ M → t.work ≤ (c*w+1)*rate M := by
  induction l generalizing N x y with
  | nil =>
    refine ⟨y,0,Trace.ret _ _ _,hx,le_rfl,?_⟩
    intro M _ _
    rw [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact (show 8 ≤ 16384 by decide).trans (rate_large M)
  | cons i l ih =>
    obtain ⟨r,u,ht,hr,hw⟩ := (e i).ok h hx
    obtain ⟨s,v,hg,hs,hv,hb⟩ := ih hr
    rw [Flow.array,fill_cons]
    refine ⟨s,u+(v+1),?_,hs.mono (by omega),by rw [List.length_cons];omega,?_⟩
    · simp only [install,view_assign]
      rw [← Nat.max_zero (fill d (fun i => (e i).run h) l ((e i).run h x).val.2).peak]
      exact ht.bind (hg.bind (Trace.note (.addr i) _ _ _))
    · intro M h₁ h₂
      have hp := hw.trans (Nat.mul_le_mul_left _ (rate_mono (show N+u ≤ M by omega)))
      exact fill_sum hp (hb M (by omega) h₂) (assign_work _ _ _ h₂) hc

end Slots
end Rank2.Online
