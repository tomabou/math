import NR53.SpeedCutsRank

/-! On every ordinary axis the actual rate-change command equals the one computed from the two bucket indicators, which involve only passive rates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Phys.BranchOrder
variable {x₀ : Cabinet F} {m d s : ℕ}
open Classical Stages
open Phys.Reader.Collect
open Alarm.Segments

section

include w

omit w in
def profile (x₀ : Cabinet F) (n d : ℕ) (x : Cabinet F) : Mem ℤ :=
  fun i => rateAt (contact x) (undo (chart n x₀) d i)

theorem profile_at (h : Short (chart n x₀) d) (i : Fin n) :
    profile x₀ n d x (BranchOrder.ranks (chart n x₀) d i.val) = w.guide.velocity i := by
  rw [profile,undone h i.isLt]
  exact w.view.speed i

include v
theorem passive_pair (m : ℕ) (e : i ∉ w.unusual v m) :
    Alarm.Segments.action (w.guide.velocity i) (v.guide.velocity i) = Alarm.Segments.action (w.tone m i) (v.tone m i) := by
  rcases w.ordinary_motion v e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b];simp [Alarm.Segments.action]
  rw [a,b]

theorem first_cuts (a : Bands.Ordered n x₀) (b : x₀.1.1.1.1.1.2 ≤ n)
    (z : w.Static x₀) (h : Short (chart n x₀) d) :
    (cuts n (profile x₀ n d x) (profile x₀ n d (hopBack x))).card ≤
      (8*x₀.1.1.1.1.1.2+2)+1+2*(w.unusual v x₀.1.1.1.1.1.2).card := by
  have l := w.static_next v z a
  let r := BranchOrder.ranks (chart n x₀) d
  have c (i) (u : i ∉ w.unusual v x₀.1.1.1.1.1.2) :
      change (profile x₀ n d x) (profile x₀ n d (hopBack x)) (r i.val) =
        Alarm.Segments.action (w.tone x₀.1.1.1.1.1.2 i) (v.tone x₀.1.1.1.1.1.2 i) := by
    unfold change r
    rw [w.profile_at h,v.profile_at h,w.passive_pair v _ u]
  apply rank_bound (n:=n) (p₀:=r) (v:=fun i => w.band x₀ i + v.band x₀ i)
    (BranchOrder.rank_perm h)
  · intro i
    have e₁ := w.band_max x₀ i
    have := v.band_max x₀ i
    omega
  · exact fun _ _ e => Nat.add_le_add (w.band_mono a b z h e) (v.band_mono a b l h e)
  · intro i u
    rw [c i u]
    unfold passive Alarm.Segments.action tone
    split_ifs <;> simp
  intro i u j t y
  have g : w.band x₀ i = w.band x₀ j ∧ v.band x₀ i = v.band x₀ j := by
    rcases le_total (r i.val) (r j.val) with k|k <;>
      have p := w.band_mono a b z h k <;> have q := v.band_mono a b l h k <;> omega
  rw [c i u,c j t,w.tone_eq x₀ g.1,v.tone_eq x₀ g.2]

end

/-! Bound the change commands for both sides, paying the row term only on a strict decrease of the coarse potential. -/
section

include w

omit w in
def rowsAt (x : Cabinet F) := Alarm.frontSpeed (armed x) true

omit w in
def sections (x₀ : Cabinet F) (n d : ℕ) (x : Cabinet F) :=
  (cuts n (profile x₀ n d x) (profile x₀ n d (hopBack x))).card +
  (cuts (x₀.1.1.1.1.1.2+1) (rowsAt x) (rowsAt (hopBack x))).card

def motionFund := (13*x.1.1.1.1.1.2+4)*w.pulseBase + 8*w.dueSum +
    2*(n*(16*x.1.1.1.1.1.2+16)-w.totalAt)

include v
theorem stationary_rates (b : x.1.1.1.1.1.2 = x₀.1.1.1.1.1.2) (c : x₀.1.1.1.1.1.2 ≤ n)
    (h : Short (chart n x₀) d) (z : v.pulseBase = w.pulseBase) :
    sections x₀ n d x ≤ 2 := by
  have t := ((w.pulseBase_step v).2 z).2
  have s (i) (q : i < n) :
      rateAt (contact x) i = rateAt (contact (hopBack x)) i := by
    let y := (⟨i,q⟩ : Fin n)
    exact (w.view.speed y).trans (Eq.trans (by rw [w.guide.speed,v.guide.speed,t])
      (v.view.speed y).symm)
  have a (i) (q : i < n) : profile x₀ n d x i = profile x₀ n d (hopBack x) i :=
    s _ (BranchOrder.inverse h q).1
  have r (i) (q : i < x₀.1.1.1.1.1.2+1) : rowsAt x i = rowsAt (hopBack x) i := by
    change (if true = true ∧ i = x.1.1.1.1.1.2 then -1 else rateAt (contact x) i) =
      (if true = true ∧ i = x.1.1.1.1.1.2 then -1 else rateAt (contact (hopBack x)) i)
    split
    · rfl
    next g =>
      have : i ≠ x.1.1.1.1.1.2 := fun y => g ⟨rfl,y⟩
      exact s _ (by omega)
  exact Nat.add_le_add (Alarm.Segments.flat a) (Alarm.Segments.flat r)

theorem motion_step (a : Bands.Ordered n x₀) (o : Bands.Ordered n x)
    (b : x.1.1.1.1.1.2 = x₀.1.1.1.1.1.2) (c : x₀.1.1.1.1.1.2 ≤ n)
    (z : w.Static x₀) (h : Short (chart n x₀) d) :
    sections x₀ n d x + v.motionFund ≤ w.motionFund + 2 := by
  let m := x₀.1.1.1.1.1.2
  have g := w.unusual_max v o b
  have y := (w.pulseBase_step v).1
  have t : v.totalAt ≤ n*(16*m+16) := by rw [show m=x.1.1.1.1.1.2 from b.symm];exact v.total_bound
  have r : w.totalAt ≤ n*(16*m+16) := by rw [show m=x.1.1.1.1.1.2 from b.symm];exact w.total_bound
  have p := w.pay_hot v o
  have q := w.owed_bound v
  have eq : (hopBack x).1.1.1.1.1.2 = x₀.1.1.1.1.1.2 := b
  rw [motionFund,motionFund,eq,b]
  rcases y.eq_or_lt with e|e
  · have := w.stationary_rates v b c h e
    rw [e];unfold m at *;omega
  have u := Nat.mul_le_mul_left (13*m+4) (show v.pulseBase+1 ≤ w.pulseBase from e)
  rw [Nat.mul_add,Nat.mul_one] at u
  have w₁ := w.first_cuts v a c z h
  have f := Nat.add_le_add w₁ (Alarm.Segments.bounded (n:=m+1) (f:=rowsAt x) (g:=rowsAt (hopBack x)))
  unfold sections
  unfold m at *
  omega

end

end NR53.Front.Look
