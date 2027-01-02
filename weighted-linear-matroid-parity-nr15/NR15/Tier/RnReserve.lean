import NR15.Tier.RnBill

/-! Along one branch only exhausted records can displace a leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

def Reserve (a : ℕ) (p : ℤ) (b : ℕ) (q t : ℤ) :=
  0 ≤ t ∧ (a:ℤ) ≤ b+t ∧ |q-p| ≤ max 0 (t-a)

theorem Reserve.trans {a b c : ℕ} {p q u t s : ℤ}
    (x : Reserve a p b q t) (y : Reserve b q c u s) : Reserve a p c u (t+s) := by
  have := abs_sub_le u q p
  unfold Reserve at *
  refine ⟨by omega,by omega,?_⟩
  by_cases h : t < a
  · have e : q = p := sub_eq_zero.mp (abs_eq_zero.mp (by have := abs_nonneg (q-p);omega))
    rw [e] at y
    exact y.2.2.trans (max_le_max le_rfl (by omega))
  exact this.trans ((add_le_add y.2.2 x.2.2).trans (by omega))

theorem Reserve.mono {a b : ℕ} {p q t s : ℤ}
    (x : Reserve a p b q t) (y : t ≤ s) : Reserve a p b q s :=
  ⟨x.1.trans y,x.2.1.trans (by omega),x.2.2.trans (max_le_max le_rfl (by omega))⟩

def Reserved (i : Fin n) (z z' : Cabinet F) (t : ℤ) :=
  Reserve (Repair.length (piles n z i)) (leafPrice n z i)
    (Repair.length (piles n z' i)) (leafPrice n z' i) t

theorem retained (i : Fin n) (g : Guide E) (y : Data F) (h : Fin n → Pile F) (u : ℕ) :
    Repair.length (h i) ≤ Repair.length (Save.record g y h u i) + u := by
  rw [Save.record]
  split
  · have b := length_resize (h i) (longer (h i).1 u)
    unfold longer at *
    split at b <;> simp_all only [↓reduceIte] <;> omega
  rw [Save.update]
  split
  · rw [length_add];omega
  split
  · have := length_resize (h i) ((h i).1-u);omega
  omega

theorem tick_reserve (w : Look A z P₀) (i : Fin n) (y : TrueDepth (piles n z i)) :
    Reserved i z (hopBack z) (elapsed z) := by
  rw [Reserved,Reserve,pop_length w,StepView.quote w,add_sub_cancel_left]
  refine ⟨by omega,by exact_mod_cast retained i w.guide z.1.1.1.1 (piles n z) (elapsed z),?_⟩
  by_cases h : (piles n z i).1 = 0
  · rw [Repair.length,h,y.head.mp h]
    simpa using (shift_in w.guide i (piles n z) (elapsed z))
  rw [Phys.Recording.shift,ite_eq_right (fun w => h w.1),abs_zero];exact le_max_left _ _

theorem walk_reserve {t : ℤ} (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) (i : Fin n)
    (v : ∀ i, TrueDepth (piles n z i)) :
    Reserved i z z' (max 0 (t+leftTime z-d i) - max 0 (t-d i)) := by
  induction j generalizing t D with
  | stop _ e => simp [Reserved,Reserve,e]
  | @step U H _ B A z y P₀ w _ ih =>
    have a₁ : Reserved i z (hopBack z)
        (max 0 (t+elapsed z-d i) - max 0 (t-d i)) := by
      by_cases b : t < d i
      · have v₀ := r.contacts.isolated (r.isolated h m)
        have a : Whole (startHubs A z.1.1) d t := r.linked.whole
        have q := (actual_tight B z.1.1 r.price).dark a v₀ w.guide b
        obtain ⟨p,l⟩ := rests w.guide (i:=i) q z.1.1.1.1 (piles n z) (elapsed z)
        rw [Reserved,Reserve,StepView.quote w,p,add_zero,sub_self,abs_zero,pop_length w,Look.stored,l]
        exact ⟨by omega,by omega,le_max_left _ _⟩
      exact Reserve.mono (tick_reserve w i (v i)) (by omega)
    have a₂ := ih (r.step h m w) (StepView.next_depth w v)
    have u : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    rw [u] at a₂
    exact Reserve.mono (Reserve.trans a₁ a₂) (by omega)
end NR53.Repair.Actual.Middle.Veil
