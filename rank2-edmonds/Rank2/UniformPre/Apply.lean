import Rank2.UniformPre.Empty

/-! A uniform preprocessing pass. The shape parameter is the least
positive upper bound for the three matrix dimensions.
Both branches use exactly the same final layout. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Compress
open Pencil (base u v)
variable {a : Data n p m K} {x : Stacked K n p m}
    {P : Array2 K p n} [DecidableEq K]

def span (n p m : ℕ) := max 1 (max n (max p (track m)))

theorem span_le (n p m : ℕ) : span n p m ≤ 2*extent n p m := by
  unfold span track extent
  omega

/-- Charge 24 initial steps for the dimension registers, computing
the track length and taking three maxima, testing for an empty
side, selecting the branch, and setting up the first call. -/
def compute (B : Config) (f : K → ℕ) (a : Data n p m K) : Run (ℕ × Storage K m) :=
  tick 24 <| if n=0 ∨ p=0 then blank f m else compress B (span n p m) f a

def run (B : Config) (f : K → ℕ) (a : Data n p m K) : Run (ℕ × Reduced m K) :=
  pass (compute B f a) fun z =>
  pass (deliver f z.2) fun y =>
    .step (z.1,y) 4

def heightCore (C n p m b : ℕ) :=
  let N := span n p m
  if n=0 ∨ p=0 then 2 else prepareH N (allowance C N) (reserve C N) b

def peak (C n p m b : ℕ) := heightCore C n p m b + 5

def computeW (n p m w t : ℕ) :=
  24 + max (blankW m) (compressW (span n p m) w t)

def runW (n p m w t : ℕ) := computeW n p m w t + 4 + (deliverW m + 4 + 4)

theorem Ready.compute_ok (e : Ready B C D s (span n p m)) (ha : Pencil.InputBound g b a) :
    let N := span n p m
    Post (compute B (height g) a) (computeW n p m (price C s N) (price D s N))
      (heightCore C n p m b) (Reduction g (heightCore C n p m b) a) := by
  dsimp only [compute,computeW,heightCore]
  split
  next he => exact ((blank_ok g a he).tick 24).mono (Nat.add_le_add_left (le_max_left ..) _) le_rfl
  next he =>
    have hn : n ≤ span n p m := by unfold span;omega
    have hp : p ≤ span n p m := by unfold span;omega
    have hm : track m ≤ span n p m := by unfold span;omega
    exact ((e.compress_ok hn hp hm ha).tick 24).mono
      (Nat.add_le_add_left (le_max_right ..) _) le_rfl

theorem Ready.run_ok (e : Ready B C D s (span n p m)) (ha : Pencil.InputBound g b a) :
    let N := span n p m
    let h := peak C n p m b
    Post (run B (height g) a) (runW n p m (price C s N) (price D s N)) h
      (fun z => Shifted a z ∧ Pencil.InputBound g h z.2) := by
  dsimp only [run,runW,peak]
  apply link (e.compute_ok ha) (Nat.le_add_right ..)
  intro z hz
  apply link (deliver_ok hz.short) le_rfl
  rintro _ ⟨rfl,hy⟩
  exact ⟨⟨hz.shifted,hy⟩,le_rfl,Nat.zero_le _⟩

theorem run_same (B : Config) (a : Data n p m K) (f h : K → ℕ) :
    (run B f a).val=(run B h a).val ∧ (run B f a).work=(run B h a).work := by
  have ht : Same (compute B f a) (compute B h a) := by
    unfold compute
    apply Same.tick
    split
    · exact blank_same ..
    exact compress_same ..
  have hv : Same (run B f a) (run B h a) := by
    unfold run
    exact ht.pass fun z => (deliver_same z.2 f h).pass fun _ => Same.refl _
  exact ⟨hv.val,hv.work⟩

def Solves (B : Config) (C : ℕ) (D s : ℝ) : Prop :=
  ∀ (n p m : ℕ) (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (a : Data n p m K), Pencil.InputBound g b a →
    let r := run B (height g) a
    Shifted a r.val ∧ (r.work:ℝ) ≤ D*(extent n p m:ℝ)^s ∧
    r.peak ≤ peak C n p m b ∧ Pencil.InputBound g (peak C n p m b) r.val.2

end Rank2.UniformPre
