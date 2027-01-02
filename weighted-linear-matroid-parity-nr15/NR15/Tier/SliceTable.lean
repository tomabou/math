import NR15.Tier.SliceSparse
import NR15.Tier.WireCost
/-! Compute both local blocks at the cost of a single wide inverse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n a b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}


variable {I : Type*} {T₀ : I → ℝ}

abbrev Request (F : Type) := (ℕ × ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Rects F

def entry (x : Request F) : Packet F :=
  (x.1,cut x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2)
def leave (x : Request F) (z : Grid F × Grid F) :=
  (spread x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 z.1,
    spread x.1.1 x.1.2.2 x.2.1.2 x.2.1.2 z.2)
def read (x : Request F) := leave x (result (entry x))
def price (x : Request F) := GridOp.bill (1/4) (entry x)

variable (x : I → Request F) (v : ∀ i, 0 < (x i).1.2.1)
include v

theorem budget : Budget (fun i => price (x i)) := by
  intro i
  have a : 0 < k (entry (x i)) := (v i).trans_le (Nat.le_add_left _ _)
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast a) (by norm_num))
    (by exact_mod_cast a.trans_le (Nat.le_add_right _ _))

theorem shape (i : I) (u j : ℕ)
    (q : u ≤ (x i).1.1 + (x i).1.2.1) (t : j ≤ (x i).1.1+(x i).1.2.1+(x i).1.2.2) :
    (u:ℝ) ≤ price (x i) ∧ (j:ℝ) ≤ price (x i) ∧ (u:ℝ)*j ≤ price (x i) := by
  have a : 0 < k (entry (x i)) := (v i).trans_le (Nat.le_add_left _ _)
  exact GridOp.grid a (a.trans_le (Nat.le_add_right _ _))
    (wide_cover a (show 2 ≤ 9/4+(1/4:ℝ) by norm_num)) q t

theorem paid_entry :
    Paid F x (fun i => entry (x i)) (fun i => price (x i)) := by
  have a := Paid.input (F:=F) (a:=x) (T:=fun i => price (x i))
  have r := a.fst.fst
  have d := a.fst.snd.fst
  have c := a.fst.snd.snd
  have l := a.snd.fst.fst
  have u := a.snd.fst.snd
  have s := a.snd.snd
  refine a.fst.pair (Paid.pair ?_ (Paid.pair ?_ (Paid.pair ?_ (Paid.pair ?_ ?_))))
  · exact ((d.pair d).pair ((l.pair l).pair s.fst)).seq (extract _ (budget x v)
      (fun i => shape x v i _ _ (Nat.le_add_left ..) (by dsimp;omega)))
  · exact ((d.pair c).pair ((l.pair u).pair s.snd.fst)).seq (extract _ (budget x v)
      (fun i => shape x v i _ _ (Nat.le_add_left ..) (Nat.le_add_left ..)))
  · exact ((d.pair c).pair ((l.pair u).pair s.snd.snd.fst)).seq (extract _ (budget x v)
      (fun i => shape x v i _ _ (Nat.le_add_left ..) (Nat.le_add_left ..)))
  · exact ((d.pair d).pair ((l.pair l).pair s.snd.snd.snd.fst)).seq (extract _ (budget x v)
      (fun i => shape x v i _ _ (Nat.le_add_left ..) (by dsimp;omega)))
  exact ((r.pair c).pair ((u.pair u).pair s.snd.snd.snd.snd)).seq (extract _ (budget x v)
    (fun i => shape x v i _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)))

theorem paid : Paid F x (fun i => read (x i)) (fun i => price (x i)) := by
  have p := (paid_entry x v).seq (GridOp.cost (fun i => entry (x i)) v (by norm_num : (0:ℝ) < 1/4))
  have a := Paid.input (F:=F) (a:=x) (T:=fun i => price (x i))
  exact (((a.fst.snd.fst.pair a.fst.snd.snd).pair (a.snd.fst.pair p.fst)).seq
    (deposit _ (budget x v) (fun i => shape x v i _ _ (Nat.le_add_left ..) (Nat.le_add_left ..)))).pair
    (((a.fst.fst.pair a.fst.snd.snd).pair ((a.snd.fst.snd.pair a.snd.fst.snd).pair p.snd)).seq
    (deposit _ (budget x v) (fun i => shape x v i _ _ (Nat.le_add_right ..) (Nat.le_add_left ..))))

end NR15.Tier.Wire.Partial
