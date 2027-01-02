import NR15.Root.MileageCredit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε : ℝ}

variable {s : Scale N R G ε} {f : Bool} {l H U c m' q' W' : ℕ}

variable {o H' : ℕ}
variable (p : Sizes N R G o m q u b t) (a₀ : Charge R G W m q u d H)
    (e : Scale N R G ε)
variable (g : Post R G q m u H d q' H')
include p a₀ e g

theorem reset_bound :
    (G:ℝ)*resetFee R G o b t (temp R G q m u) ε +
        64*unit N R ε * use R G (credit R G q' H') ≤
      unit N R ε * (70*load R G W +
        64*(use R G (credit R G q H)+use R G (count R G m d))) := by
  have y := p.room
  have z := p.all
  have r : t+1 ≤ N := by omega
  have h : o ≤ N := by omega
  have l := mul_nonneg (unit_nonneg N R ε) (load_nonneg R G W)
  unfold resetFee
  split
  next f =>
    by_cases w : G^8 < R
    · have d₀ : G^5 < R := (Nat.pow_le_pow_right e.rounds (by decide : 5 ≤ 8)).trans_lt w
      have c : temp R G q m u = u := ite_eq_left d₀
      have w₀ : early R G = true := decide_eq_true w
      have k : ¬Short.useLight R G u = true := by
        rw [replace,ite_eq_left w₀,c] at f
        simpa using f
      have x := e.toll_early p.dark r h (Short.Full.first e.pos e.rounds w p.cap k)
      have v := mul_le_mul_of_nonneg_left (load_mono R G (a₀.light w).2.2) (unit_nonneg N R ε)
      simp only [c,w₀,credit,count,ite_eq_left w,use_zero]
      linarith only [x,v]

    have x := mul_le_mul_of_nonneg_left (paid_reset a₀ g (not_lt.mp w) f) (unit_nonneg N R ε)
    have v := mul_le_mul_of_nonneg_left (e.toll_bound p.dark r h (temp R G q m u))
      (Nat.cast_nonneg (α:=ℝ) G)
    rw [show early R G = false from decide_eq_false w]
    linarith only [x,v,l]
  next f =>
    have x := mul_le_mul_of_nonneg_left (paid_hold g f) (unit_nonneg N R ε)
    rw [Nat.cast_zero]
    linarith only [x,l]

theorem total_bound :
    (G:ℝ)*costs R G o m q u b t ε +
        64*unit N R ε * use R G (credit R G q' H') ≤
      unit N R ε * (256*(load R G W + use R G (count R G m d)) +
        64*use R G (credit R G q H)) := by
  have x := build_bound p a₀ e
  have y := reset_bound p a₀ e g
  have b := mul_nonneg (unit_nonneg N R ε) (load_nonneg R G W)
  have a := mul_nonneg (unit_nonneg N R ε) (use_nonneg R G (count R G m d))
  rw [costs,Nat.cast_add]
  linarith only [x,y,a,b]

end NR15.Root.Mileage
