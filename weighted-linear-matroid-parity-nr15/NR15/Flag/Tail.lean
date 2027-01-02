import NR15.Flag.History
import NR15.Flag.Fund
import NR15.Cost.Prefix

/-!
T0 numerical accounting. A common integer scale h simultaneously controls
the cut, the number of disjoint large leaves and the conversion of
area to total movement. The estimate is valid for *any* entry residual s.
-/
set_option autoImplicit false

namespace NR15.Flag.Tail
open NR53 NR53.Snapshot Finset
variable {h m r s q b E g k f Q l a z : ℕ}

theorem tickets_bound (h m : ℕ) : tickets h m ≤ 9*h*logFactor m := by
  have b (i : ℕ) : ((3*h/(i+1):ℕ):ℝ) ≤ (3*(h:ℝ))*(1/(i+1:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (3*h) (i+1)
  have c : (tickets h m:ℝ) ≤ 3*(h:ℝ) * Cost.harm m := by
    rw [tickets,Nat.cast_sum,Cost.harm,mul_sum]
    exact sum_le_sum (fun i _ => b i)
  have t := c.trans (mul_le_mul_of_nonneg_left (Cost.harm_log m) (by positivity))
  rw [show 3*(h:ℝ)*(3*logFactor m) = 9*h*logFactor m by ring] at t
  exact_mod_cast t

theorem log_three (a : m ≤ 3*r) : logFactor m ≤ 3*logFactor r := by
  have p := logFactor_pos r
  have u : m+2 ≤ (r+2)*2*2 := by omega
  have b := Nat.log_mono_right (b:=2) u
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at b
  unfold logFactor at *
  omega

/-- E is the rounding and excess-power allowance at the final cutoff. -/
def scale (r h s E : ℕ) := s + h*(logFactor r + E)

theorem fund_bound (a : m ≤ 3*s) (l : s ≤ r) (u : q*b ≤ h*E) :
    fund h q b m + 15000*h*logFactor r ≤ 15040*scale r h s E := by
  have t := (tickets_bound h m).trans
    (Nat.mul_le_mul_left _ (log_three (r:=r) (by omega)))
  have c := Nat.mul_le_mul_left q (min_le_right m (3*b))
  unfold fund scale
  linarith only [a,t,c,u,Nat.zero_le s,Nat.zero_le (h*logFactor r),Nat.zero_le (h*E)]

theorem scale_log (r h s E : ℕ) : h * logFactor r ≤ scale r h s E :=
  (Nat.mul_le_mul_left h (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

theorem scale_h (r h s E : ℕ) : h ≤ scale r h s E :=
  (Nat.le_mul_of_pos_right _ (logFactor_pos r)).trans (scale_log ..)

/-- The first term records the height of all movements and full-root
searches, including the q surcharge in the last band. The next terms
are per-flip and per-leaf counts, followed by the number of releases and
special motions. The external multiplier n is omitted. -/
def volume (h g k m l z : ℕ) := h*h*g + h*k + h*m + h*h*h*(l+z)

theorem rounds (hh : 0 < h) (v : g ≤ 15040 * scale r h s E)
    (special : z ≤ 96*logFactor r) (events : a ≤ 2*g+z+1)
    (chunks : h*l ≤ a+h*(z+2)) :
    a ≤ 30200 * scale r h s E ∧ h*(l+z) ≤ 31000 * scale r h s E := by
  have e := scale_h r h s E
  have x : h*z ≤ 96*scale r h s E :=
    (Nat.mul_le_mul_left _ special).trans
      ((show h*(96*logFactor r) = 96*(h*logFactor r) by ring).le.trans
        (Nat.mul_le_mul_left _ (scale_log ..)))
  have y := Nat.le_mul_of_pos_left z hh
  rw [mul_add] at chunks
  rw [mul_add]
  omega

theorem volume_bound (hh : 0 < h) (hr : r ≤ h*h)
    (v : g ≤ 15040 * scale r h s E)
    (special : z ≤ 96*logFactor r) (events : a ≤ 2*g+z+1)
    (chunks : h*l ≤ a+h*(z+2))
    (flips : k ≤ r + 2*f*(a + 15000*r*logFactor r) + 4*Q*l)
    (space : Q ≤ f*h*h) (leaves : m ≤ h*a+k) :
    volume h g k m l z ≤ 500000*(f+1)*h*h*scale r h s E := by
  let T := scale r h s E
  let C := h*h*T
  obtain ⟨a₁,a₂⟩ := rounds hh v special events chunks
  have a₃ : h*h*g ≤ 15040*C := by
    exact (Nat.mul_le_mul_left _ v).trans (by unfold C T; apply le_of_eq; ring)
  have a₄ : h*h*a ≤ 30200*C := by
    exact (Nat.mul_le_mul_left _ a₁).trans (by unfold C T; apply le_of_eq; ring)
  have a₅ : h*h*h*(l+z) ≤ 31000*C := by
    rw [mul_assoc (h*h) h]
    exact (Nat.mul_le_mul_left _ a₂).trans (by unfold C T; apply le_of_eq; ring)
  have a₆ : h*r ≤ C :=
    (Nat.mul_le_mul (scale_h ..) hr).trans (by unfold C T; exact (mul_comm ..).le)
  have a₇ : h*a ≤ 30200*C :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right h hh)).trans a₄
  have a₈ : h*r*logFactor r ≤ C := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul (scale_log ..) hr).trans (by unfold C T; exact (mul_comm ..).le)
  have a₉ : h*(a + 15000*r*logFactor r) ≤ 45200*C := by
    linarith only [a₇,a₈]
  have x := Nat.mul_le_mul_left (2*f) a₉
  have y := Nat.mul_le_mul_left f a₅
  have u : h*(4*Q*l) ≤ 4*f*(h*h*h*(l+z)) := by
    have w := Nat.mul_le_mul (Nat.mul_le_mul_left 4 space) (Nat.le_add_right l z)
    exact (Nat.mul_le_mul_left h w).trans (by apply le_of_eq; ring)
  have t : h*k ≤ C + 214400*f*C := by
    linarith only [Nat.mul_le_mul_left h flips,a₆,x,y,u]
  have c := Nat.mul_le_mul_left h leaves
  rw [show 500000*(f+1)*h*h*scale r h s E = 500000*(f+1)*C by unfold C T; ring]
  unfold volume
  linarith only [a₃,a₄,a₅,t,c,Nat.zero_le C,Nat.zero_le (f*C)]

variable {F : Type} [Field F] {p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {U V W : Snapshot r p e} {B C : Counts} {X Y K : Selection p}

/-- The tail may start after many high-band visits. Only the mismatch
at its entry is inherited; the count of earlier visits is immaterial. -/
theorem History.after (hf : 0 < f) (u : Prefix A c U V B)
    (h : History A c f Q V V.chosen W Y C a l k)
    (full : Completed A K ∅) (start : 4*cost c K ≤ U.amount c + 12*r)
    (empty : U.marks = ∅) (small : U.vertices ≤ 2*r) :
    k ≤ r + 2*f*(a + 15000*r*logFactor r) + 4*Q*l := by
  have t := ((chain u h.prefix).w6 full start empty small).1
  simp only [Counts.append] at t
  have s := h.prefix.origin.basis.2
  have z := distance_le V.chosen V.marks
  have m := u.account.marks
  rw [empty,card_empty] at m
  have bnd := Nat.mul_le_mul_left (2*f) (show
      a+C.added+C.removed+B.added ≤ a+15000*r*logFactor r by omega)
  rw [mul_add (2*f) (a+C.added+C.removed)] at bnd
  have n := Nat.le_mul_of_pos_left B.added (show 0 < 2*f by omega)
  have d := h.balance
  omega

/-- Direct connection to the NR53 digit prefix. The history starts at
the tail. The observations at the entry are left untouched. -/
theorem t0 (hf : 0 < f) (hh : 0 < h) (hr : r ≤ h*h) (limit : q*b ≤ h*E)
    (full : Completed A K ∅) (start : 4*cost c K ≤ U.amount c + 12*r)
    (empty : U.marks = ∅) (small : U.vertices ≤ 2*r)
    (prior : Prefix A c U V B)
    (tail : Debit A c h q b V W C g)
    (history : History A c f Q V V.chosen W Y C a l k)
    (size : pending V ≤ 3*V.live.card)
    (events : a ≤ 2*g+(B.append C).special+1)
    (chunks : h*l ≤ a+h*((B.append C).special+2))
    (space : Q ≤ f*h*h) (leaves : m ≤ h*a+k) :
    volume h g k m l (B.append C).special ≤
      500000*(f+1)*h*h*scale r h V.live.card E := by
  have d := tail.width_bound prior hh hr full start empty small
  have v := d.trans (fund_bound size (Cost.card_le_rows V) limit)
  have z := ((chain prior history.prefix).w6 full start empty small).2.1
  exact volume_bound hh hr v z events chunks
    (history.after hf prior full start empty small) space leaves

end NR15.Flag.Tail
