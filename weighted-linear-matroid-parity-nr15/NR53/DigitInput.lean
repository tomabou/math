import NR53.Allowance
import NR53.DigitTable

/-! W.0. Uniform preparation for all calls. The logical index counts
completed digits, so frame zero has all costs zero. -/
set_option autoImplicit false
namespace NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

abbrev Bundle (F : Type) := (Input F × ℕ) × Mem (Mem ℤ)

def bundle (x : Active F) : Bundle F :=
  let y := setup x.val
  ((y,count x),truncated y.pairs y.2.2 (count x))

def view (b : Bundle F) (k : ℕ) : Input F :=
  (b.1.1.1,b.1.1.2.1,b.2 (b.1.2-k))

def frame (x : Active F) (k : ℕ) := view (bundle x) k

theorem frame_price (x : Active F) (k : ℕ) :
    (frame x k).weight =
      prefixCost (setup x.val).weight (count x-k) := by
  funext i
  exact truncated_input (setup x.val) _ (Nat.sub_le (count x) k) i

theorem frame_last (x : Active F) :
    (frame x (count x)).weight = (setup x.val).weight := by
  rw [frame_price,Nat.sub_self,prefix_zero]

theorem frame_zero (x : Active F) : (frame x 0).weight = fun _ => 0 := by
  have eq := charges_eq (height x.val) x.val.pairs (capped x.val) x.val.2.2 (high x.val)
  have z := prefix_start (r := height x.val) (bounded_high x.val)
  rw [frame_price,Nat.sub_zero]
  funext j
  obtain ⟨i,rfl⟩ := (number (height x.val) x.val.pairs).surjective j
  change (setup x.val).weight (number _ _ i) / (2:ℤ)^count x = 0
  have e : (setup x.val).weight (number _ _ i) =
      scaled (height x.val) (expense x.val.weight (high x.val)) i := congrFun eq i
  rw [e]
  exact congrFun z i

theorem frame_gap (x : Active F) (k : ℕ) (hk : k < count x)
    (z : Fin (setup x.val).pairs → Bool) (i : Fin (setup x.val).pairs) :
    0 ≤ 4*(frame x (k+1)).weight i - 2*workCost (frame x k).weight z i ∧
    4*(frame x (k+1)).weight i - 2*workCost (frame x k).weight z i ≤ 12 := by
  rw [frame_price,frame_price]
  have e : count x-k = count x-(k+1)+1 := by omega
  rw [e]
  exact digit_bounds _ _ _ _

theorem paid_count (hε : 0 < ε) :
    Paid F Subtype.val count (total (F := F) ε d) := by
  have h := total_budget F hε d
  have u := Fixed.var (F := F) (X := Input F)
  have n := (Fixed.num 2).times u.fst.snd
  have cap := Fixed.by_test (u.fst.fst.lt n) u.fst.fst n
  have sm : Paid F Subtype.val (fun i : Active F => height i.val) (total ε d) :=
    (cap.paid Subtype.val h).congr (fun i => by
      unfold height Input.pairs Input.rows; split <;> omega)
  have H := paid_high (fun i : Active F => i.val) h (fun i =>
    (Nat.cast_le.mpr (show i.val.pairs ≤ width i by unfold width; omega)).trans
      ((covers_width i d hε).trans (part i hε d)))
  exact (sm.pair H).seq ((paid_digits F (fun i : Active F => height i.val)
    (fun i => high i.val)).mono (fun i =>
      le_mul_of_one_le_right (Nat.cast_nonneg _) (budget F hε d i)))

theorem paid_bundle (hε : 0 < ε) :
    Paid F Subtype.val bundle (total (F := F) ε d) := by
  have S := (input_paid (F := F) hε d).mono (fun i => part i hε d)
  have C := paid_count (F := F) (d := d) hε
  have b (x : Active F) : (setup x.val).pairs = x.val.pairs+x.val.pairs+height x.val := rfl
  have pos : ∀ x : Active F, 0 < (setup x.val).pairs := by
    intro i; rw [b]; have := i.property.2; omega
  have rows := paid_truncated F (fun i : Active F => (setup i.val).pairs)
    count (fun i => (setup i.val).2.2) pos count_pos
  apply (S.pair C).pair
  apply ((S.fst.snd.pair S.snd.snd).pair C).seq
  apply rows.grow 2
  intro i
  have a : (setup i.val).pairs ≤ 2*width i := by
    rw [b]; unfold height width; omega
  have u : ((setup i.val).pairs:ℝ) ≤ 2 * allowance ε d i := by
    calc
      _ ≤ 2*(width i:ℝ) := by exact_mod_cast a
      _ ≤ _ := mul_le_mul_of_nonneg_left (covers_width i d hε) (by norm_num)
  unfold total
  rw [Nat.cast_ofNat,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

end NR53.Phase
