import NR53.Frame

/-!
The existing row compression, completion by links, scaling table and
initial marked basis are used unchanged. We charge every one of them
at row exponent 3/2+ε. The subtraction occurs only in old predicates.
-/
set_option autoImplicit false
namespace NR15.Digit
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

theorem exponent_eq (ε : ℝ) : 5/3+(ε-1/6) = 3/2+ε := by ring

section
omit [Field F] [DecidableEq F]

theorem covers_new (x : Active F) (d : ℕ) :
    wideTime ((9:ℝ)/4+ε) x.val.rows (width x) ≤ allowance (ε-1/6) d x := by
  have hr : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property.1
  have hlog : (1:ℝ) ≤ logFactor (size x) := by exact_mod_cast logFactor_pos (size x)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr
    (by linarith : (9:ℝ)/4+ε-1 ≤ 5/3+(ε-1/6))) (Nat.cast_nonneg (width x))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))

theorem covers_new_width (x : Active F) (d : ℕ) (hε : 0 < ε) :
    (width x : ℝ) ≤ allowance (ε-1/6) d x := by
  have a := wide_cover (t := width x) x.property.1 (by linarith : 2 ≤ (9:ℝ)/4+ε)
  have hr : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property.1
  exact (le_mul_of_one_le_left (by positivity) hr).trans (a.trans (covers_new x d))

theorem enough (F : Type) (hε : 0 < ε) (d : ℕ) : Budget (allowance (F := F) (ε-1/6) d) :=
  (Budget.of_nat width_pos).grow (fun i => covers_new_width i d hε)

theorem enough_total (F : Type) (hε : 0 < ε) (d : ℕ) : Budget (total (F := F) (ε-1/6) d) :=
  (Budget.of_nat count_pos).mul (enough F hε d)

theorem part_new (x : Active F) (hε : 0 < ε) (d : ℕ) :
    allowance (ε-1/6) d x ≤ total (ε-1/6) d x :=
  le_mul_of_one_le_left ((enough F hε d).nonneg x) ((Budget.of_nat count_pos) x)


end

theorem prep (hε : 0 < ε) (d : ℕ) :
    Paid F Subtype.val (fun i : Active F => setup i.val) (allowance (ε-1/6) d) :=
  (paid_setup (square_product F ε hε) (by linarith)
    (fun i : Active F => i.val) (fun i => i.property.1) (fun i => i.property.2)).mono
      (fun i => covers_new i d)


theorem prepare_count (hε : 0 < ε) :
    Paid F Subtype.val count (total (F := F) (ε-1/6) d) := by
  have h := enough_total F hε d
  have u := Fixed.var (F := F) (X := Input F)
  have n := (Fixed.num 2).times u.fst.snd
  have cap := Fixed.by_test (u.fst.fst.lt n) u.fst.fst n
  have sm : Paid F Subtype.val (fun i : Active F => height i.val) (total (ε-1/6) d) :=
    (cap.paid Subtype.val h).congr (fun i => by
      unfold height Input.pairs Input.rows; split <;> omega)
  have H := paid_high (fun i : Active F => i.val) h (fun i =>
    (Nat.cast_le.mpr (show i.val.pairs ≤ width i by unfold width; omega)).trans
      ((covers_new_width i d hε).trans (part_new i hε d)))
  exact (sm.pair H).seq ((paid_digits F (fun i : Active F => height i.val)
    (fun i => high i.val)).mono (fun i =>
      le_mul_of_one_le_right (Nat.cast_nonneg _) (enough F hε d i)))

theorem prepare_bundle (hε : 0 < ε) :
    Paid F Subtype.val bundle (total (F := F) (ε-1/6) d) := by
  have S := (prep (F := F) hε d).mono (fun i => part_new i hε d)
  have C := prepare_count (F := F) (d := d) hε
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
  have u : ((setup i.val).pairs:ℝ) ≤ 2 * allowance (ε-1/6) d i := by
    calc
      _ ≤ 2*(width i:ℝ) := by exact_mod_cast a
      _ ≤ _ := mul_le_mul_of_nonneg_left (covers_new_width i d hε) (by norm_num)
  unfold total
  rw [Nat.cast_ofNat,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)


theorem prepare_seed (hε : 0 < ε) :
    Paid F (fun i : Active F => frame i 0) (fun i => seed (frame i 0))
      (allowance (ε-1/6) d) := by
  let a := fun i : Active F => frame i 0
  have h := enough F hε d
  have z := Fixed.var (F := F) (X := Input F)
  have t := Fixed.var (F := F) (X := Input F × ℕ)
  have b := t.fst.fst.snd.dec (t.fst.fst.fst.quot (Fixed.num 2))
  have cell := Fixed.branch (t.snd.lt b) (.bit false) (.bit true)
  have q : Paid F a (fun i => links (a i)) (allowance (ε-1/6) d) := by
    apply Paid.grow _ 2 (by intro i; exact le_rfl)
    let T := fun i => ((2:ℕ):ℝ)*allowance (F := F) (ε-1/6) d i
    have ht : Budget T := h.grow (fun i => le_mul_of_one_le_left (h.nonneg i) (by norm_num))
    apply (Fixed.payTab z.fst.snd (.bit false) cell a ht ?_).congr
    · intro i
      funext j
      simp [links,Input.pairs,Input.rows]
      rfl
    · intro i
      have le : (a i).pairs ≤ 2*width i := by
        change i.val.pairs+i.val.pairs+height i.val ≤ _
        unfold width height; omega
      exact (Nat.cast_le.mpr le).trans (by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (covers_new_width i d hε) (by positivity))
  have tree := (Fixed.num (F := F) (X := Input F) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.bit false).empty.empty.pair (Fixed.num 0).empty))
  exact q.pair (((Fixed.bit false).empty.pair
    (((Fixed.num 0).pair z.snd.fst).pair tree)).paid a h)


end NR15.Digit
