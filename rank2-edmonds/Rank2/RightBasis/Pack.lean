import Rank2.RightBasis.Pad
import Rank2.RightBasis.Collect
import Rank2.GridCode

/-! Each original factor is a read-only matrix buffer. Transfer a single
handle per factor, sharing one zero buffer on each side for padding. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {n p m d : ℕ} {K : Type} [Field K] {g : Gauge K}

def tabulate {Y : Type} {k : ℕ} (f : Fin k → Run Y) : Run (Fin k → Y) :=
  (collect f).bind fun t => .pure t.get

theorem tabulate_ok {Y : Type} {k w b : ℕ} {f : Fin k → Run Y} {v : Fin k → Y}
    (h : ∀ i, Meets (f i) (v i) w b) :
    Meets (tabulate f) v (2+k*(w+5)) b := by
  have hh := collected h
  simp only [tabulate,Run.bind,Run.pure,Meets,hh.1,add_zero,max_eq_left (Nat.zero_le _)]
  exact ⟨funext fun i => ofFn_at v i,hh.2⟩

def blank (h : K → ℕ) (n p : ℕ) : Run (Fin n → Fin p → K) :=
  tabulate fun _ => tabulate fun _ => Run.step 0 1 (h 0)

theorem blank_ok (g : Gauge K) :
    Meets (blank (height g) n p) 0 (2+n*(2+p*6+5)) 2 := by
  exact tabulate_ok fun _ => tabulate_ok fun _ => ⟨rfl,le_rfl,height_zero g⟩

def layout {Y : Type} (d : ℕ) (u : Book m) (x : Fin m → Y) (zero : Y) : Run (Fin d → Y) :=
  tabulate fun j => if hj : j.val < u.count then
    Run.step (x (u.pick ⟨j.val,hj⟩)) 8
  else Run.step zero 3

theorem layout_ok {Y : Type} [Zero Y] (u : Book m) (x : Fin m → Y) :
    Meets (layout d u x 0) (padPart u x) (2+d*13) 0 := by
  unfold layout
  refine tabulate_ok (w := 8) (fun j => ?_)
  unfold padPart
  split
  · exact ⟨rfl,le_rfl,le_rfl⟩
  · exact ⟨rfl,by change 3 ≤ 8;decide,le_rfl⟩

def pack (h : K → ℕ) (a : Data n p m K) (u : Book m) (d : ℕ) : Run (Data n p d K) :=
  (blank h n 2).bind fun x =>
  (blank h 2 p).bind fun y =>
  (layout d u a.2.1 x).bind fun left =>
  (layout d u a.2.2 y).bind fun right =>
    Run.pure (a.1,left,right)

def packCost (n p d : ℕ) := 22 + 19*n + 12*p + 26*d

theorem pack_ok (g : Gauge K) (a : Data n p m K) (u : Book m) (d : ℕ) :
    Meets (pack (height g) a u d) (pad a u d) (packCost n p d) 2 := by
  unfold pack
  have ht : Meets (Run.pure (pad a u d)) (pad a u d) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ((blank_ok g).bind ((blank_ok g).bind ((layout_ok u a.2.1).bind
    ((layout_ok u a.2.2).bind ht)))).weaken ?_ (by decide)
  unfold packCost
  omega

end Rank2.RightBasis
