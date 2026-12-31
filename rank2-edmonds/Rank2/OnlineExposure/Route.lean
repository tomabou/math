import Rank2.OnlineExposure.Contract
import Rank2.OnlineInner.Root
import Rank2.Internal.AuditCharged

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


/-! A finite control value can be read back from the arithmetic
machine by comparisons. This layer also supplies a direct implementation
over the immutable online storage, including dense copies of complete
tables before they are used as control arrays. -/
def costed (n : ℕ) (t : Run I) : Run I := ⟨t.val,n+t.work,t.peak⟩

@[simp] theorem costed_zero (t : Run I) : costed 0 t = t := by simp [costed]

theorem costed_add (n m : ℕ) (t : Run I) :
    costed n (costed m t) = costed (n+m) t := by simp [costed,Nat.add_assoc]

structure Route (A : Wire) (I : Type) where
  fee : ℕ → ℕ
  value : ∀ {K : Type}, A K → I
  code : ∀ {B D : Wire}, Code B A → (I → Code B D) → Code B D
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {B D : Wire}
    (h : K → ℕ) (x : B K) (p : Code B A) (f : I → Code B D) {y : A K} {w : ℕ},
      p.run h x = Run.step y w →
      (code p f).run h x = costed (fee w) ((f (value y)).run h x)

structure Reader (R : Route A I) where
  get : ∀ {K : Type}, Storage A K → Run I
  ok : ∀ {K : Type} {N : ℕ} {x : Storage A K} {y : A K},
    Rep N A x y → (get x).val = R.value y ∧ (get x).peak = 0 ∧
      (get x).work+128 ≤ R.fee 0*rate N

namespace Route

def pair (r : Route A I) (s : Route B J) : Route (Both A B) (I × J) where
  fee w := r.fee w + s.fee w
  value y := (r.value y.1,s.value y.2)
  code p k := r.code (.seq p .fst) (fun i => s.code (.seq p .snd) (fun j => k (i,j)))
  ok := by
    intro K _ _ U V h x p f y w hp
    have hl : (p.seq .fst).run h x = Run.step y.1 w := by
      simp only [Code.run,hp,Run.bind,Run.step,Run.pure,Nat.add_zero,Nat.max_self]
    have hr : (p.seq .snd).run h x = Run.step y.2 w := by
      simp only [Code.run,hp,Run.bind,Run.step,Run.pure,Nat.add_zero,Nat.max_self]
    rw [r.ok h x _ _ hl,s.ok h x _ _ hr,costed_add]

def bit : Route Flag Bool where
  fee w := w+1
  value b := b
  code p f := .cond p (f true) (f false)
  ok := by
    intro K _ _ U V h x p f y w hp
    dsimp [Flag,Addr] at y
    cases y <;> simp [Code.run,hp,Run.bind,Run.step,costed,Nat.add_assoc]

end Route

namespace Reader

@[macro_inline] def pair {r : Route A I} {s : Route B J} (u : Reader r) (v : Reader s) :
    Reader (r.pair s) where
  get x := Online.join (u.get x.1) (v.get x.2)
  ok := by
    intro K N x y h
    obtain ⟨ha,hb,hc⟩ := u.ok h.1
    obtain ⟨hd,he,hf⟩ := v.ok h.2
    refine ⟨Prod.ext ha hd,by simp [Online.join,hb,he],?_⟩
    dsimp only [Online.join,Route.pair]
    rw [Nat.add_mul]
    omega

def bit : Reader Route.bit where
  get x := Run.step x 8
  ok := by
    intro K N x y h
    exact ⟨h.addr,rfl,by simpa [Run.step,Route.bit] using
      (le_trans (show 8+128 ≤ 16384 by decide) (rate_large N))⟩

end Reader

end Rank2.OnlineExposure
