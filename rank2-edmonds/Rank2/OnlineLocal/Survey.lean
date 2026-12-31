import Rank2.OnlineLocal.Compose
import Rank2.Online.Composite

/-! Account for a control pass over a list already touched by the
source code. The list may be a fixed enumeration of a product, or an
input-dependent sparse set, including the empty set. -/
set_option autoImplicit false
namespace Rank2.Online
open Large OnlineLocal
variable {A B W : Wire} {α I J : Type} {c a b d u v n w N : ℕ}

structure Survey (r : Run I) (n d : ℕ) : Prop where
  work : r.work ≤ d*(n+1)*rate n
  peak : r.peak = 0

theorem Survey.listing (I : Type) [Fintype I] [Address I] [Listing I] :
    Survey (Listing.make (I:=I) ()) (Fintype.card I) (Listing.fee I) := by
  refine ⟨?_,Listing.peak⟩
  have h := Listing.work (I:=I)
  rw [Listing.length] at h
  exact h.trans (listCost_rate le_rfl)

theorem Survey.byCount {r : Run I} (hr : Charge r u) (hu : u ≤ d*(n+1)) :
    Survey r n d :=
  ⟨hr.work.trans (hu.trans (Nat.le_mul_of_pos_right _ (by have := rate_large n;omega))),hr.peak⟩

theorem Credit.survey {r : Run I} (ht : Credit N c b w v)
    (hr : Survey r n d) (hn : n ≤ w) : Credit N (c+d) (b+d+1) w (v+r.work+16) := by
  apply Credit.charge _ (by decide)
  unfold Credit
  rw [Nat.add_mul c d w, show c*w+d*w+(b+d) = c*w+b+d*(w+1) by rw [Nat.mul_succ];omega,
    Nat.add_mul]
  exact Nat.add_le_add ht (hr.work.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn)) (rate_mono (by omega))))

namespace EF'
variable {p : Flow A B α} {view : J → α}

@[macro_inline] def fund (r : Run I) (hr : Survey r n d) (e : EF' p view c b)
    (hp : Pays p n) : EF' p view (c+d) (b+d+1) where
  run h x := let y := e.run h x; ⟨y.val,y.work+r.work+16,max y.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hm,hw⟩ := e.ok h hx
    have hu := hp K h y
    rw [ht.finish] at hu
    exact ⟨z,w,by simp only [hr.peak,Nat.max_zero,ht],hm,hw.survey hr hu⟩
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

end EF'

namespace EC
variable {p : Code A B}

@[macro_inline] def fund (r : Run I) (hr : Survey r n d) (e : EC p c b)
    (hp : Pays p n) : EC p (c+d) (b+d+1) where
  run h x := let y := e.run h x; ⟨y.val,y.work+r.work+16,max y.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    exact ⟨ht.rep, by simp [hr.peak,ht.peak],ht.paid.survey hr (hp K h y)⟩
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

theorem Pays.tab [Fintype I] (f : I → Code A B) : Pays (Code.tab f) (Fintype.card I) := by
  intro K _ _ h x
  rw [Code.run]
  exact card_mass (fun i => ((f i).run h x).work)

theorem Pays.right {q : Code A W} (hp : Pays p n) :
    Pays (Code.pair q p) n := by
  intro K _ _ h x
  have := hp K h x
  simp only [Code.run,Run.bind,Run.pure]
  omega

theorem Pays.seq {q : Code B W} (hp : Pays p n) : Pays (Code.seq p q) n := by
  intro K _ _ h x
  exact (hp K h x).trans (Nat.le_add_right ..)

end EC
end Rank2.Online
