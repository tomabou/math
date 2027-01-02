import NR15.Root.MdHybrid
import NR15.Root.MdCharge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

theorem thinner (a : i ≤ n) (b : c ≤ n) (e : 2*(d+l+1) ≤ h*h) (v : logFactor m ≤ 8*logFactor n)
    (p : 0 < n) : extras i c d l m ≤ bill n h 0 := by
  have w : (n:ℝ)+1 ≤ 2*n := by
    have : (1:ℝ) ≤ n := Nat.one_le_cast.mpr p
    linarith
  have y := logFactor_mono b
  have z : (logFactor m:ℝ) ≤ 8*logFactor n := by exact_mod_cast v
  have r : (i:ℝ)+1 ≤ 2*n := (add_le_add_left (Nat.cast_le.mpr a) _).trans w
  have t : (d:ℝ)+l+1 ≤ (h:ℝ)*h/2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast e
  unfold extras bill
  refine (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 20))
    (add_le_add (Nat.cast_le.mpr b) (mul_le_mul r (add_le_add_left
      (add_le_add (Nat.cast_le.mpr y) z) _) (by positivity) (by positivity)))
    (by positivity) (by positivity)).trans ?_
  rw [Nat.cast_zero,← sub_nonneg]; ring_nf; positivity

open NR15.Flag.Panel
variable {a : ℕ} {δ : ℝ}
theorem fast_grant (e : 0 < δ) (u : OpenInput lit x U)
    (z : Allowance (lit,x) U.length n h D m) :
    Limits h (U.length+2*D) a →
    HybridGrants (δ/2) (lit,x) U.length D m (Press.bill δ h a n) := by
  let y := (passOf (lit,x)).1
  let w := y.shape
  have wa : w.width = x.width := rfl
  have c : w.count ≤ runs #(rowSet x.width lit) U.length := u.result.2
  obtain ⟨π,K,t,_⟩ := u.licensed
  have l : #w.live = U.length := t.live
  have b : slots #(rowSet x.width lit) U.length ≤ h*h := z.rank
  have f : x.width + 2*runs #(rowSet x.width lit) U.length + 1 ≤ n := z.size
  intro lim
  have hh := lim.big
  have room : Press.Room δ h a n := ⟨by omega,lim.outer,by omega,e⟩
  apply hybrid_grants u
  · unfold slots runs at b
    exact (thinner (h:=h) (by omega) z.expand (by omega) z.entries (by omega)).trans (room.canvas lim.outer)
  · have good := (short_pass u z.depth).ground
    refine NR15.Root.Mid.Dense.constrained (w:=w) (D:=D) (ready good.sound good.low) e
      ⟨?_,?_,z.height,z.cap⟩ (by rw [l]) lim
    · change #w.live + 2*w.count + 1 ≤ h*h
      unfold slots at b; omega
    · change w.width+2*w.count+1 ≤ n
      omega

open NR53.Phys.Reader.Collect.Balance

variable {H N M : ι → ℕ} {A : ι → Operand F}
theorem fast_paid (e : 0 < δ) (Y : ι → ℕ) (A : ι → Operand F) (Z : ∀ i, List (Fin (A i).2.width))
    (u : ∀ i, OpenInput (A i).1 (A i).2 (Z i))
    (S : ι → Mem (Front.Pile F)) (D : ι → ℕ)
    (g : ∀ i, Uses (A i).2.width (A i).2.1 (S i))
    (r : ∀ i, Bounded (S i) (A i).2.width (M i))
    (z : ∀ i, Allowance (A i) (Z i).length (N i) (H i) (D i) (M i))
    (v : ∀ i, Limits (H i) ((Z i).length+2*D i) (Y i)) :
    Paid F (fun i => (thin (A i),S i)) (fun i => shortOutput (A i))
      (fun i => Press.bill δ (H i) (Y i) (N i)) :=
  hybrid_piles (by linarith : 0 < δ/2) A Z u S D M g r (fun i => (z i).depth)
    (fun i => fast_grant e (u i) (z i) (v i))



end NR15.Canvas
