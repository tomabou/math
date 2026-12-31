import Rank2.OnlineBatch.Routing

/-! A forward sweep of disjoint cells. A read of the current cell pays
for the bookkeeping in the online implementation. -/
set_option autoImplicit false
namespace Rank2.Online.Slots
open Large
variable {I J X α K : Type} {A : Wire} {a c N : ℕ}
variable [Fintype I]

@[macro_inline] def roll (f : I → X → Run (J × X)) (l : List I) :
    Slots I J → X → Run (Slots I J × X) :=
  descendList (P:=fun _ : List I => Slots I J → X → Run (Slots I J × X))
    (fun _ d x => .step (d,x) 8)
    (fun i _ next d x =>
      let t := f i x
      let k := assign d i t.val.1
      let u := next () k.val t.val.2
      ⟨u.val,t.work+u.work+(k.work+64),max t.peak u.peak⟩) l

theorem roll_cons (f : I → X → Run (J × X)) (x : X) (d : Slots I J)
    (i : I) (l : List I) :
    roll f (i::l) d x =
      let t := f i x
      let k := assign d i t.val.1
      let u := roll f l k.val t.val.2
      ⟨u.val,t.work+u.work+(k.work+64),max t.peak u.peak⟩ := rfl

theorem roll_same {f g : I → X → Run (J × X)}
    (h : ∀ i x, Same (f i x) (g i x)) (l : List I) (d : Slots I J) (x : X) :
    Same (roll f l d x) (roll g l d x) := by
  induction l generalizing d x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [roll_cons,Same,(h i x).1,(h i x).2,(ih _ _).1,(ih _ _).2,and_self]

theorem roll_sum {u v s r t M : ℕ} (hu : u ≤ (c*r+a)*M)
    (hv : v ≤ ((c+(a+1))*t+1)*M) (hs : s ≤ M) (hr : 1 ≤ r) :
    u+v+s ≤ ((c+(a+1))*(r+t)+1)*M := by
  have h := Nat.add_le_add (Nat.add_le_add hu hv)
    (show s ≤ 1*M by simpa only [Nat.one_mul])
  rw [← Nat.add_mul,← Nat.add_mul] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Nat.mul_add,Nat.add_mul c (a+1) r]
  have ha : a+1 ≤ (a+1)*r := Nat.le_mul_of_pos_right _ hr
  omega

variable [DecidableEq I] [Field K] [DecidableEq K]
    {p : I → Flow A A α} {f : J → α} {x : Storage A K} {y : A K}

def queue (p : I → Flow A A α) : List I → (I → α) → Flow A A (I → α)
  | [],z => .ret z
  | i::l,z => (p i).bind fun j => queue p l (Function.update z i j)

omit [Fintype I] in
theorem queue_eq (v : List I → (I → α) → Flow A A (I → α))
    (h : ∀ z,v [] z = .ret z)
    (g : ∀ i l z, v (i::l) z = (p i).bind fun j => v l (Function.update z i j))
    (l : List I) (z : I → α) : v l z = queue p l z := by
  induction l generalizing z with
  | nil => rw [queue,h]
  | cons i l ih => simp only [queue,g,ih]

theorem roll_ok (e : ∀ i, EF' (p i) f c a) (hp : ∀ i, AtLeast (p i).finish 1)
    (l : List I) (d : Slots I J) (h : K → ℕ) (hx : Rep N A x y) :
    let t := roll (fun i => (e i).run h) l d x
    ∃ z w, Trace (queue p l (view f d)) h y z (view f t.val.1) w t.peak ∧
      Rep (N+w) A t.val.2 z ∧ l.length ≤ w ∧
      ∀ M, N+w ≤ M → Fintype.card I ≤ M → t.work ≤ ((c+(a+1))*w+1)*rate M := by
  induction l generalizing d N x y with
  | nil =>
    refine ⟨y,0,Trace.ret _ _ _,hx,le_rfl,?_⟩
    intro M _ _
    rw [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact (show 8 ≤ 16384 by decide).trans (rate_large M)
  | cons i l ih =>
    obtain ⟨r,u,ht,hr,hw⟩ := (e i).ok h hx
    have hu := hp i h y
    rw [ht.finish] at hu
    change 1 ≤ u at hu
    obtain ⟨s,v,hg,hs,hv,hb⟩ := ih (assign d i ((e i).run h x).val.1).val hr
    rw [queue,roll_cons]
    refine ⟨s,u+v,?_,hs.mono (by omega),by rw [List.length_cons];omega,?_⟩
    · rw [view_assign] at hg
      exact ht.bind hg
    · intro M h₁ h₂
      have h₃ := hw.trans (Nat.mul_le_mul_left _ (rate_mono (show N+u ≤ M by omega)))
      exact roll_sum h₃ (hb M (by omega) h₂) (assign_work _ _ _ h₂) hu

end Rank2.Online.Slots
