import Rank2.Forest.BudgetFreeze

/-! The ordinary counters and the logarithmic balance together
evaluate the potential used in the amortized restart test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace BudgetCode
open Bfs.Device
variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {w v a b m : ℕ}
    {p q : Code A Index}

variable {r : ℕ}

theorem size_nodes (Y : Memory m r) : Fintype.card Y.nodes ≤ m :=
  Y.cover.bound.trans (Charge.count_le _)

def support (D : Support m) : Code A Index := bits D

theorem support_ok (g : Gauge K) (x : A K) (D : Support m) :
    Meets ((support D).run (height g) x) (count D) (4*m+1) 0 :=
  bits_ok g x D (Fintype.card_fin m).le

def baseFrom (Y : Memory m r) (D : Support m) : Code A Index :=
  .plus
    (.plus
      (.plus (scale (.minus (.number m) (support Y.forest.active)) 4)
        (scale (bits (fun _ : Y.nodes => true)) 2))
      (bits Y.forest.selected))
    (.minus (.number m) (support D))

def base (Y : Memory m r) : Code A Index := baseFrom Y Y.frozen

theorem base_ok (g : Gauge K) (x : A K) (Y : Memory m r) :
    Meets ((base Y).run (height g) x) (Charge.potential (Y.cover.counts Y.frozen))
      (40*width m) 0 := by
  have hh := bits_ok g x (fun _ : Y.nodes => true) (size_nodes Y)
  rw [show Charge.number (fun _ : Y.nodes => true) = Fintype.card Y.nodes by simp [Charge.number]] at hh
  refine (plus (plus (plus
    (scaled (minus (numeral g x m) (support_ok g x Y.forest.active)) 4) (scaled hh 2))
      (bits_ok g x Y.forest.selected (size_nodes Y)))
    (minus (numeral g x m) (support_ok g x Y.frozen))).weaken ?_ le_rfl
  unfold width
  omega

def scoreFrom (Y : Memory m r) (D : Support m) : Code A Index :=
  .plus (baseFrom Y D) (remainder Y)

def score (Y : Memory m r) : Code A Index := scoreFrom Y Y.frozen

theorem score_ok (g : Gauge K) (x : A K) (Y : Memory m r) :
    Meets ((score Y).run (height g) x) Y.potential (64*width m*levels m) 0 := by
  refine (plus (base_ok g x Y) (remainder_ok g x Y)).weaken ?_ le_rfl
  unfold levels width
  generalize Nat.log 2 (1+m) = k
  ring_nf
  omega

def descentFrom (Y Z : Memory m r) (D : Support m) : Code A Index :=
  .minus (score Y) (scoreFrom Z D)

def descent (Y Z : Memory m r) : Code A Index := descentFrom Y Z Z.frozen

theorem descent_ok (g : Gauge K) (x : A K) (Y Z : Memory m r) :
    Meets ((descent Y Z).run (height g) x) (drop Y Z) (128*width m*levels m+1) 0 :=
  (minus (score_ok g x Y) (score_ok g x Z)).weaken (by ring_nf;omega) le_rfl

end BudgetCode
end Rank2.Forest
