import Rank2.Online.Flow
import Rank2.OnlineLocal.Metadata

/-! Charge metadata computation in implementations of arithmetic
commands. The value of the computation can be used in the command
or in its label. Its scalar peak has to be zero. -/
set_option autoImplicit false
namespace Rank2.Online
open Large OnlineLocal

variable {A B C : Wire} {α β I J : Type} {a b c d u v N : ℕ}

theorem Credit.surcharge {w x : ℕ} (h : Credit N c a w x) (hu : u ≤ b) :
    Credit N c (a+b+1) w (x+u+16) := by
  apply Credit.charge _ (by decide)
  unfold Credit at *
  rw [← Nat.add_assoc,Nat.add_mul]
  exact Nat.add_le_add h (hu.trans (Nat.le_mul_of_pos_right _ (by have := rate_large (N+w);omega)))

theorem Credit.transfer {w x : ℕ} (h : Credit N c a w x) (hw : u ≤ w)
    (hc : c ≤ d) (he : a ≤ (d-c)*u+b) : Credit N d b w x := by
  refine h.extend ?_ le_rfl
  have h1 := Nat.mul_le_mul_left (d-c) hw
  rw [Nat.sub_mul d c w] at h1
  have := Nat.mul_le_mul_right w hc
  omega

namespace EC
variable {p q : Code A B}

@[macro_inline] def pad (e : EC p c a) (h : a ≤ b := by decide) : EC p c b := e.mono le_rfl h

@[macro_inline] def relabel (e : EC p c a) (he : p = q) : EC q c a where
  run := e.run
  ok := by rw [←he]; exact e.ok
  same := e.same

@[macro_inline] def charge (r : Run I) (hr : Charge r b) (e : EC p c a) :
    EC p c (a+b+1) where
  run h x := let y := e.run h x; ⟨y.val,y.work+r.work+16,max y.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    exact ⟨he.rep, by simp only [hr.peak, Nat.max_zero,he.peak], he.paid.surcharge hr.work⟩
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

def Pays (p : Code A B) (u : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) (x : A K), u ≤ (p.run h x).work

@[macro_inline] def transfer (e : EC p c a) (hw : Pays p u) (hc : c ≤ d)
    (he : a ≤ (d-c)*u+b) : EC p d b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    exact ⟨ht.rep,ht.peak,ht.paid.transfer (hw K h y) hc he⟩
  same := e.same

end EC

namespace EF'
variable {p q : Flow A B α} {view : I → α} {out : J → β}

@[macro_inline] def pad (e : EF' p view c a) (h : a ≤ b := by decide) :
    EF' p view c b := e.mono le_rfl h

@[macro_inline] def relabel (e : EF' p view c a) (he : p = q) : EF' q view c a where
  run := e.run
  ok := by rw [←he]; exact e.ok
  same := e.same

@[macro_inline] def charge (r : Run J) (hr : Charge r b) (e : EF' p view c a) :
    EF' p view c (a+b+1) where
  run h x := let y := e.run h x; ⟨y.val,y.work+r.work+16,max y.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hm,hw⟩ := e.ok h hx
    exact ⟨z,w,by simp only [hr.peak,Nat.max_zero,ht],hm,hw.surcharge hr.work⟩
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

def Pays (p : Flow A B α) (u : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) (x : A K), u ≤ (p.finish.run h x).work

@[macro_inline] def transfer (e : EF' p view c a) (hw : Pays p u) (hc : c ≤ d)
    (he : a ≤ (d-c)*u+b) : EF' p view d b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hm,hp⟩ := e.ok h hx
    have hh := hw K h y
    rw [ht.finish] at hh
    exact ⟨z,w,ht,hm,hp.transfer hh hc he⟩
  same := e.same

@[macro_inline] def mapRun {f : α → β} (e : EF' p view c a) (g : I → Run J)
    (hg : ∀ i, Charge (g i) b) (he : ∀ i, out (g i).val = f (view i)) :
    EF' (p.map f) out c (a+b+1) where
  run h x :=
    let r := e.run h x
    let y := g r.val.1
    ⟨(y.val,r.val.2),r.work+y.work+16,max r.peak y.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hm,hp⟩ := e.ok h hx
    refine ⟨z,w,?_,hm,hp.surcharge (hg _).work⟩
    simpa only [Flow.map,Nat.add_zero,Nat.max_zero,he,(hg _).peak] using
      (ht.bind (f:=fun i => Flow.ret (f i)) (Trace.ret _ _ _))
  same := fun h h' x => by
    simp only [Same,(e.same h h' x).1,(e.same h h' x).2,and_self]

end EF'

end Rank2.Online
