import FastLDMI.Window.Ferry.Transport

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F t : Finset V} {m : V → V}
  {u θ c l : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {n b d : ℕ} {R : V → Prop}
  {D : Decision V K} {s : Scan.State (H V) K}

variable {E G : Type} {g : V → E} {a : E → E → ℤ} {r : V → ℤ} {h : V → G} {w : G → G → ℤ}

variable {cold : V → Bool}

def height (u : ℤ) (f : V → Bool) (q : V → ℤ) := fun i => if f i then q i + u else q i

def elevate (u : ℤ) (cold : V → Bool) (x : Store V K) :=
  Tier.Weak.set x (height u cold x.q) x.B

def fence (u : ℤ) (i j : Bool) : ℤ := if i = j then 0 else u

theorem safe_height (q : V → ℤ) (s : 0 ≤ u) (f : V → Bool) (i : V) :
    q i ≤ height u f q i := by unfold height;split <;> omega

theorem raised (s : Cache P Y All x L) (g₀ : 0 ≤ u)
    (q : ∀ i, cold i → P.mate i = i) : Cache P Y All (elevate u cold x) L := by
  refine Tier.Weak.reset s ?_ (s.alt (Span.all V)) ?_ ?_
  · intro i k
    exact if_neg (mt (q i) k)
  · intro i j e
    exact by_contra fun z => s.border _ _ trivial trivial z e
  intro i j e
  have g := s.price _ _ trivial trivial e
  rw [Pi.neg_apply]
  have a := safe_height x.q g₀ cold i
  have b := safe_height x.q g₀ cold j
  omega

theorem separated (s : Cache P Y All x L) (g₀ : 0 ≤ u)
    (q : ∀ i, cold i → P.mate i = i) :
    Placed cold (fence u) (elevate u cold x).toBed := by
  refine ⟨fun i => ?_,?_⟩
  · change cold (x.m i) = cold i
    by_cases k : cold i = true
    · rw [s.single trivial (q _ k)]
    by_cases p : cold (x.m i) = true
    · have e := s.isolated trivial (q _ p) (show All i from trivial) (s.fixed i trivial).symm
      rw [←e]
    exact (Bool.eq_false_iff.mpr p).trans (Bool.eq_false_iff.mpr k).symm
  intro i j z
  change x.B i j ≠ 0 at z
  have := s.price _ _ trivial trivial z
  change fence u (cold i) (cold j) ≤ height u cold x.q i + height u cold x.q j
  unfold fence height
  cases cold i <;> cases cold j <;> simp <;> omega

theorem shifted (j₀ : Placed g a x.toBed) (g₀ : 0 ≤ u) :
    Placed g a (elevate u cold x).toBed := by
  refine ⟨j₀.fixed,fun {i j} z => ?_⟩
  exact (j₀.price z).trans (add_le_add (safe_height _ g₀ cold i) (safe_height _ g₀ cold j))

end Ferry

end
end FastLDMI.Gliding
