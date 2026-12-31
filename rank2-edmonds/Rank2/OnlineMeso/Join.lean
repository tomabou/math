import Rank2.OnlineMeso.Contract
import Rank2.Meso.Chain
import Rank2.Online.Meter

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}


theorem leading (hx : Credit N c a w u) (hy : Credit (N+w) C b z v)
    (hw : 1 ≤ w) (hc : c+a+1 ≤ C) :
    Credit N C b (w+z) (u+v+16) := by
  have hu : u ≤ (c*w+a)*rate (N+(w+z)) :=
    hx.trans (Nat.mul_le_mul_left _ (rate_mono (by omega)))
  have hv : v ≤ (C*z+b)*rate (N+(w+z)) := by rw [←Nat.add_assoc];exact hy
  have ht : 16 ≤ 1*rate (N+(w+z)) := by
    rw [Nat.one_mul];exact le_trans (by decide) (rate_large _)
  apply (Nat.add_le_add (Nat.add_le_add hu hv) ht).trans
  rw [←Nat.add_mul,←Nat.add_mul,Nat.mul_add C]
  apply Nat.mul_le_mul_right
  have hs := Nat.le_mul_of_pos_right a hw
  have hl := Nat.mul_le_mul_right w hc
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hl
  omega

theorem run_chain [Field K] [DecidableEq K] (f : K → ℕ)
    (x : SearchInput d n p m K) :
    (q.chain r).run f x =
    (q.run f x).bind (fun y => r.run f (x.1,x.2.1,x.2.2.1,y)) := by
  simp only [Stage.chain,Code.run,Run.bind,Run.pure,zero_add,add_zero,
    Nat.max_self,Nat.zero_max]

theorem chain_floor (h : AtLeast q i) : AtLeast (q.chain r) i :=
  AtLeast.keep h (AtLeast.none _)

/-- The paid first stage covers the constant cost of retaining the
input and forwarding a new center. No per-iteration credit accumulates. -/
@[macro_inline] def forward (e : EC q c a) (g : EC r C b)
    (h : AtLeast q 1) (hc : c+a+1 ≤ C) : EC (q.chain r) C b where
  run f x := Online.chain (e.run f x) (fun y => g.run f (x.1,x.2.1,x.2.2.1,y))
  ok := by
    intro K _ _ N f x y hx
    rw [run_chain]
    have he := e.ok f hx
    have h₀ := hx.mono (Nat.le_add_right N (q.run f y).work)
    have hh : Rep (N+(q.run f y).work) (SearchInput d n p m)
        (x.1,x.2.1,x.2.2.1,(e.run f x).val) (y.1,y.2.1,y.2.2.1,(q.run f y).val) :=
      ⟨h₀.1,h₀.2.1,h₀.2.2.1,he.rep⟩
    have hg := g.ok f hh
    refine ⟨hg.rep.mono ?_,congrArg₂ max he.peak hg.peak,
      leading he.paid hg.paid (h f _) hc⟩
    simp only [Run.bind_work,Nat.add_assoc];exact le_rfl
  same := fun f k x => Same.chain (e.same f k x)
    (fun y => g.same f k (x.1,x.2.1,x.2.2.1,y))

@[macro_inline] def sequence (e : EC q c a) (g : EC r c b) :
    EC (q.chain r) c (a+b+32) := by
  unfold Stage.chain
  exact (e.keep ((EC.fst.seq EC.fst).pair
    ((EC.fst.seq (EC.snd.seq EC.fst)).pair
      ((EC.fst.seq (EC.snd.seq (EC.snd.seq EC.fst))).pair EC.snd)) |>.seq g)).mono
      le_rfl (by omega)

end Rank2.OnlineMeso
