import NR53.WideLabService
import NR53.OrbitPrice
import NR53.TimedReadRelease

/-! Combine the budget of the numerical routine with publication and terminal reads, absorbing uniform constants into the execution coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Wide
open Finset Front Front.Archive
open Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
variable {J : Issuer F} {a : Track F} {z : I → X} {d : Seed F}
  {A : Mem (Event F)} {info : Mem (ℕ × ℕ)}
variable {S : I → Track F} {D : I → Seed F} {R : I → RunData F}
  {L : I → ℕ} {δ : ℝ}
open Cruise.Streaming (Ready)
variable {U : ℕ} {B : I → ℕ} {time : ℕ → ℕ → ℝ} {delay : ℕ → ℕ}

theorem Service.all (s : Service J δ time delay) (u : 0 < δ) :
    Paced F (entry (J:=J)) (fun i => i.val.1.reportAtEnd) (bill time)
      (fun i => delay i.val.2.2) := by
  obtain ⟨C,c⟩ := s.limit
  obtain ⟨K,k⟩ := s.latency
  let M := C+1
  let t := fun i : Instance J => (M:ℝ)*bill time i
  have q (i : Instance J) : bill time i ≤ t i :=
    le_mul_of_one_le_left (zero_le_one.trans (s.budget i.property))
      (Nat.one_le_cast.mpr (Nat.succ_pos _))
  have b (i : Instance J) : i.val.1.drain δ +
      Front.Archive.Wide.charge (record i.val.1 i.val.2.1 (s.data i)) ≤ t i :=
    (c i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
      (zero_le_one.trans (s.budget i.property)))
  have w (i : Instance J) := i.property.selected.toFull
  refine scale_delay (P:=fun i : Instance J => delay i.val.2.2)
    (Q:=fun i => K*delay i.val.2.2) (Paced.grow (T:=t) ?_ M (fun _ => le_rfl)) K
    (fun _ => le_rfl)
  refine report (D:=fun i => i.val.2.1) w u s.correct (fun i => i.property.clean)
    (fun i => i.property.init.toOld) Paced.input ((s.paid.mono q).paced _) ?_ ?_ k
  · intro i
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (b i)
  intro i
  exact (le_add_of_nonneg_left (zero_le_one.trans
    (i.property.selected.toSound.drain_one u))).trans (b i)

theorem Service.run (s : Service J δ time delay) (u : 0 < δ)
    (h : ∀ i, Bounded (S i) J (D i) (B i)) :
    Paced F (fun i => ((S i).launch,D i)) (fun i => (S i).reportAtEnd)
      (fun i => time (S i).high (B i)) (fun i => delay (B i)) :=
  (s.all u).pull (fun i => ⟨(S i,D i,B i),h i⟩)

/-! A width-linear budget for the engine and its last grid. The window is the integer square root of the height, and one logarithmic factor suffices for releasing the grid. -/
section
variable {m e C : ℕ}

def price (δ : ℝ) (e m U : ℕ) :=
  (U:ℝ)*(m:ℝ)^((3:ℝ)/2+δ)*(logFactor U:ℝ)^e

def panelCount (e m U : ℕ) := U*m*m.sqrt*(logFactor U)^e

theorem price_nonneg (δ : ℝ) (e m U : ℕ) : 0 ≤ price δ e m U := by
  unfold price;positivity

theorem panel_floor (e m U : ℕ) (p : 0 < m) : U*m ≤ panelCount e m U :=
  (Nat.le_mul_of_pos_right _ (Ordinary.Route.SquareRoot.pos p)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (logFactor_pos _)))

theorem panel_price (e U : ℕ) (p : 0 < m) (t : 0 ≤ δ) :
    (panelCount e m U:ℝ) ≤ price δ e m U := by
  have h : (0:ℝ) < m := by positivity
  have s : 1 ≤ (m:ℝ)^δ := Real.one_le_rpow (Nat.one_le_cast.mpr p) t
  have r : (m:ℝ)^((3:ℝ)/2+δ) = (m:ℝ)^δ*(Real.sqrt m*m) := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2+δ = δ+(1/2+1) by ring,Real.rpow_add h,
      Real.rpow_add h,Real.rpow_one]
  have y := mul_le_mul_of_nonneg_right (Ordinary.Route.SquareRoot.sqrt_le m) h.le
  have b : (m.sqrt:ℝ)*m ≤ (m:ℝ)^((3:ℝ)/2+δ) :=
    y.trans ((le_mul_of_one_le_left (by positivity) s).trans_eq r.symm)
  unfold panelCount price
  push_cast
  rw [show (U:ℝ)*m*m.sqrt = (U:ℝ)*(m.sqrt*m) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg U))
    (by positivity)

theorem base_price (t : 1 ≤ e) (δ : ℝ) (m U : ℕ) :
    fullRate δ m U 0 ≤ 6 * price δ e m U := by
  have l := Cruise.Streaming.Account.depth_bound U
  have b : (logFactor U:ℝ) ≤ (logFactor U:ℝ)^e :=
    le_self_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (by omega)
  have v : (logFactor (12*U+1):ℝ)+1 ≤ 6*(logFactor U:ℝ)^e :=
    l.trans (mul_le_mul_of_nonneg_left b (by norm_num))
  unfold fullRate price
  rw [Nat.cast_zero,zero_mul,add_zero]
  exact (mul_le_mul_of_nonneg_left v (by positivity)).trans_eq (by ring)

theorem Bounded.drain (h : Bounded a J d U) (t : 1 ≤ e) (p : 0 < δ) :
    a.drain δ ≤ 7986132 * price δ e a.high U := by
  have y := h.selected.toSound
  have b := drain_scale (d:=a.depthLimit) p h.selected h.sparse
  have c := core_storage y p.le
  have r := rate_root y h.count p.le 0
  rw [Nat.cast_zero,zero_mul,add_zero] at r
  have f := full_rate a h.cols h.mass y δ 0
  linarith only [b,c,r,f,base_price t δ a.high U]

/-! The transcript bound absorbs the previous frozen area and path delimiters. Its polynomial extent implies logarithmic lookup latency even for a very wide input. -/
theorem Bounded.panel_width (h : Bounded a J d U) (e : ℕ) :
    a.wide+1 ≤ panelCount e a.high U :=
  h.width.trans ((Nat.le_mul_of_pos_right _ h.positive).trans (panel_floor _ _ _ h.positive))

theorem Bounded.overhead (h : Bounded a J d U) (r : RunData F)
    (w : recordCost r.1 a.stops ≤ C*panelCount e a.high U) :
    Front.Archive.Wide.space (record a d r)+1 ≤ (10005+5*C)*panelCount e a.high U := by
  have v := h.panel_width e
  have u := Nat.mul_le_mul_left 10000 (panel_floor e a.high U h.positive)
  rw [← Nat.mul_assoc] at u
  have f := h.fits.trans u
  change 5*(a.wide+recordCost r.1 a.stops) + Front.Archive.Wide.capacity d + 1 ≤ _
  rw [Nat.add_mul,Nat.mul_assoc 5 C]
  omega

theorem polynomial_panel (p : m ≤ U) (e : ℕ) :
    panelCount e m U ≤ (U+2)^(3+e) := by
  have q := Nat.le_add_right U 2
  have w : m ≤ U+2 := p.trans q
  have r := (Nat.sqrt_le_self m).trans w
  have t : logFactor U ≤ U+2 := Nat.log_le_self _ _
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.mul_le_mul (Nat.mul_le_mul q w) r).trans_eq (by ring))
    (Nat.pow_le_pow_left t e)

theorem logarithmic (h : m+2 ≤ C*(U+2)^(3+e)) :
    logFactor m ≤ (C+2*(3+e))*logFactor U := by
  have t : C ≤ 2^C := (Nat.lt_two_pow_self (n:=C)).le
  have q : U+2 < 2^(logFactor U+1) := Nat.lt_pow_succ_log_self (by decide) _
  have w := Nat.pow_lt_pow_left q (by omega : (3+e:ℕ) ≠ 0)
  have r := h.trans_lt ((Nat.mul_le_mul_right _ t).trans_lt
    (Nat.mul_lt_mul_of_pos_left w (pow_pos (by decide) _)))
  rw [← pow_mul,← pow_add] at r
  have b : logFactor m < C + (logFactor U+1)*(3+e) := Nat.log_lt_of_lt_pow (by omega) r
  have l := logFactor_pos U
  have v := Nat.le_mul_of_pos_right C l
  have y := Nat.mul_le_mul_right (3+e) (show logFactor U+1 ≤ 2*logFactor U by omega)
  exact b.le.trans ((Nat.add_le_add v y).trans_eq (by ring))

theorem Bounded.log_space (h : Bounded a J d U) (r : RunData F)
    (w : recordCost r.1 a.stops ≤ C*panelCount e a.high U) :
    logFactor (Front.Archive.Wide.space (record a d r)) ≤
      (10005+5*C+1+2*(3+e))*logFactor U := by
  apply logarithmic (C:=10005+5*C+1) (e:=e)
  have q := (h.overhead r w).trans (Nat.mul_le_mul_left _ (polynomial_panel h.height e))
  have l : 0 < (U+2)^(3+e) := pow_pos (by omega) _
  rw [Nat.succ_mul]
  omega

/-! The numerical construction and an explicit list-size bound imply the complete interface. All overhead coefficients are uniform over the instance family. -/
def supply (p : 0 < δ) (h : 1 ≤ e) (r : Instance J → RunData F)
    (b : ∀ i, checked i.val.1 (r i))
    (l : Paid F (entry (J:=J)) (fun i => signal i.val.1 (r i)) (bill (price δ e)))
    (w : ∀ i, recordCost (r i).1 i.val.1.stops ≤ C*panelCount e i.val.1.high i.val.2.2) :
    Service J δ (price δ e) logFactor := by
  refine ⟨r,b,l,?_,?_,?_⟩
  · intro m U t _
    rw [Nat.mul_comm]
    exact (Nat.cast_le.mpr (panel_floor _ _ _ t)).trans (panel_price _ _ t p.le)
  · refine ⟨7986132+(10005+5*C),fun i => ?_⟩
    have a := i.property.drain h p
    have y := Nat.cast_le (α:=ℝ) |>.mpr (i.property.overhead _ (w i))
    rw [Nat.cast_mul] at y
    have v := y.trans (mul_le_mul_of_nonneg_left
      (panel_price _ _ i.property.positive p.le) (Nat.cast_nonneg _))
    rw [Nat.cast_add,add_mul,Nat.cast_ofNat]
    exact add_le_add a v
  exact ⟨10005+5*C+1+2*(3+e),fun i => i.property.log_space _ (w i)⟩

theorem Service.test (s : Service J δ time delay) (u : 0 < δ)
    (h : ∀ i, Bounded (S i) J (D i) (B i))
    (q : ∀ i, Extra.Auxiliary (S i).wide (conclude (S i).start) (S i).unload)
    (g : ∀ i, Extra.Space (S i).start (S i).high) (L : I → ℕ) :
    Paced F (fun i => (((S i).launch,(S i).start.1.2.1,L i),D i))
      (fun i => verdict (S i).start (L i))
      (fun i => time (S i).high (B i)) (fun i => delay (B i)) := by
  let f := fun i => (⟨(S i,D i,B i),h i⟩ : Instance J)
  let a := fun i => (((S i).launch,(S i).start.1.2.1,L i),D i)
  obtain ⟨C,c⟩ := s.limit
  let M := C+1
  let t := fun i => (M:ℝ)*time (S i).high (B i)
  have y (i : I) : time (S i).high (B i) ≤ t i :=
    le_mul_of_one_le_left (zero_le_one.trans (s.budget (h i)))
      (Nat.one_le_cast.mpr (Nat.succ_pos _))
  have l (i : I) : (S i).drain δ ≤ t i :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans <|
      (c (f i)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
        (zero_le_one.trans (s.budget (h i))))
  have z := Paid.input (F:=F) (a:=a) (T:=t)
  have v := (z.fst.fst.pair z.snd).seq ((s.paid.pull f).mono y)
  refine Paced.grow (T:=t) ?_ M (fun _ => le_rfl)
  exact trial_read (R:=fun i => s.data (f i)) (fun i => (h i).selected.toFull) u q
    (z.fst.paced _) (v.paced _) l (fun i => ⟨(s.area (h i) (g i)).area.trans (y i)⟩)

end

end NR53.Phys.Uncut.Timeline.Track.Wide
