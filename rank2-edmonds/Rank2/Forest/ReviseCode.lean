import Rank2.Meso.Entry
import Rank2.Forest.Bank
import Rank2.Forest.Enlarge

/-! The arithmetic program for one pair of Sherman–Morrison corrections.
The row product and the divisor are materialized once per table, so
all dense operations are linear in the number of table entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J]
    {A : Wire} {x : A K} {g : Gauge K} {h : ℕ}
    {X : Matrix I Unit K} {V : Matrix Unit I K} {M : Matrix I J K}
    {a : Bank A I Unit} {r : Bank A Unit I} {m : Bank A I J}

def divisorCode (a : Bank A I Unit) (r : Bank A Unit I) : Code A Scalar :=
  .add (.lit true) (Bank.fixed r a () ())

theorem divisor_gives {w : ℕ} (ha : Delivers g a x X w h) (hr : Delivers g r x V w h) :
    Gives g (divisorCode a r) x (divisor X V)
      (Fintype.card I * (2*w+2) + 3) (Fintype.card I * (2*h+5) + 7) := by
  have he := (Gives.one g x).add ((hr.fixed ha) () ())
  rw [show w+(w+1)+1 = 2*w+2 by omega,show h+h+2+3 = 2*h+5 by omega] at he
  exact he.weaken (by omega) (by omega)

abbrev Temp (J : Type) := Both Scalar (Mat Unit J)

def preparation (a : Bank A I Unit) (r : Bank A Unit I) (m : Bank A I J) :
    Code A (Temp J) :=
  .pair (.divide (.lit true) (divisorCode a r)) (matrix (Bank.fixed r m))
def subtable (a : Bank A I Unit) (m : Bank A I J) : Bank (Both A (Temp J)) I J :=
  Bank.sub (Bank.pull .fst m) (Bank.scale (.seq .snd .fst)
    (Bank.outer (Bank.pull .fst a) (Code.get (.seq .snd .snd))))

def reviseCode (a : Bank A I Unit) (r : Bank A Unit I) (m : Bank A I J) :=
  Code.keep (preparation a r m) (matrix (subtable a m))

def prepH (n h : ℕ) := n*(2*h+5)+11
def prepW (n k : ℕ) := n*514+6 + (k*(n*514+3)+2)

theorem prepare_meets (ha : Delivers g a x X 256 h) (hr : Delivers g r x V 256 h)
    (hm : Delivers g m x M 256 h) :
    Meets ((preparation a r m).run (height g) x)
      ((divisor X V)⁻¹, V*M)
      (prepW (Fintype.card I) (Fintype.card J)) (prepH (Fintype.card I) h) ∧
    height g ((divisor X V)⁻¹) ≤ prepH (Fintype.card I) h ∧
    Small g (prepH (Fintype.card I) h) (V*M) := by
  have ht := (Gives.one g x).divide (divisor_gives ha hr)
  rw [one_div] at ht
  have hs := hr.fixed hm
  rw [show h+h+2+3 = 2*h+5 by omega] at hs
  have he := pair_meets ht.meets hs.pack
  simp only [matCost,Fintype.card_unit,one_mul] at he
  refine ⟨he.weaken ?_ ?_,ht.small.trans ?_,hs.small.mono ?_⟩
  all_goals first | exact le_rfl | unfold prepW; ring_nf; omega | unfold prepH; omega
def reviseW (n k : ℕ) := 2000*(n+1)*(k+1)
def reviseH (n h : ℕ) := 2*h + 2*prepH n h + 7

omit [Online.Address I] in
theorem subtable_delivers (ha : Delivers g a x X 256 h)
    (hm : Delivers g m x M 256 h)
    (hz : height g ((divisor X V)⁻¹) ≤ prepH (Fintype.card I) h)
    (hd : Small g (prepH (Fintype.card I) h) (V*M)) :
    Delivers g (subtable a m) (x,(divisor X V)⁻¹,V*M)
      (revise X V M) 520 (reviseH (Fintype.card I) h) := by
  let y : Temp J K := ((divisor X V)⁻¹,V*M)
  have he : Gives g (Code.seq .snd .fst) ((x,y) : Both A (Temp J) K)
      ((divisor X V)⁻¹) 0 (prepH (Fintype.card I) h) :=
    ⟨by simp [y,run,Meets,Run.pure],hz⟩
  have hf : Reads g (Code.seq .snd .snd) ((x,y) : Both A (Temp J) K)
      (V*M) 0 (prepH (Fintype.card I) h) := by
    simp [y,Reads,Meets,run,Run.pure]; rfl
  have hu := (hm.before y).sub (((ha.before y).outer (Delivers.read hf hd)).scale he)
  exact hu.weaken (by omega) (by unfold reviseH; omega)
theorem revise_meets (ha : Delivers g a x X 256 h) (hr : Delivers g r x V 256 h)
    (hm : Delivers g m x M 256 h) :
    Reads g (reviseCode a r m) x (revise X V M)
      (reviseW (Fintype.card I) (Fintype.card J)) (reviseH (Fintype.card I) h) ∧
    Small g (reviseH (Fintype.card I) h) (revise X V M) := by
  obtain ⟨he,hz,hd⟩ := prepare_meets ha hr hm
  have ht := subtable_delivers ha hm hz hd
  refine ⟨(keep_meets he ht.pack).weaken ?_ ?_,ht.small⟩
  · unfold prepW matCost reviseW
    ring_nf
    omega
  · unfold reviseH
    omega

end Rank2.Forest.Frame.Program
