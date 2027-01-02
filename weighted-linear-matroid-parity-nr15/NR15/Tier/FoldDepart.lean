import NR15.Tier.FoldSamples
/-! Locate departures once per column, never per entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

def departures (w : Book F) :=
  tab 0 (Level.width w.1) fun j =>
    number (NR53.enumerate (fun q => inFringe w q j) w.2.1)

theorem left_at (h : j ∈ Body p q \ Core p q) :
    departures (book x) j.val = q.val+1 := by
  let f := fun q => inFringe (book x) q j.val
  let v := NR53.enumerate f (Level.directory x).1
  have a : NR53.Lists f (Level.directory x).1 v := enumerate_spec _ _
  obtain ⟨i,m,_⟩ := a.all _ q.isLt ((fringe_iff p q j).mpr h)
  obtain ⟨l,b⟩ := a.valid 0 (by omega)
  let s : Slot x := ⟨_,l⟩
  have u : s = q := fringe_unique ((fringe_iff p s j).mp b) h
  rw [departures,tab_in _ _ (j.isLt.trans_eq (to_width p).symm)]
  change number v = _
  rw [number,ite_eq_right (by omega : v.1 ≠ 0)]
  exact congrArg Nat.succ (congrArg Fin.val u)

theorem leaving (p : Level.Sound n x) (j : Fin n)
    (h : departures (book x) j.val ≠ 0) :
    ∃ q : Slot x, j ∈ Body p q \ Core p q := by
  let f := fun q => inFringe (book x) q j.val
  let v := NR53.enumerate f (Level.directory x).1
  have a : NR53.Lists f (Level.directory x).1 v := enumerate_spec _ _
  rw [departures,tab_in _ _ (j.isLt.trans_eq (to_width p).symm)] at h
  change number v ≠ 0 at h
  have m : v.1 ≠ 0 := fun y => h (by rw [number,ite_eq_left y])
  obtain ⟨l,b⟩ := a.valid 0 (by omega)
  exact ⟨⟨_,l⟩,(fringe_iff p _ j).mp b⟩

def shifts (w : Book F) (h : Mem ℕ) (i j : ℕ) :=
  decide (h j ≠ 0) && inFoot w (h j-1) i

theorem shifts_iff (p : Level.Sound n x) (i j : Fin n) :
    shifts (book x) (departures (book x)) i.val j.val = true ↔
      ∃ q : Slot x, Exits p q i j := by
  simp only [shifts,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨q,h⟩ := leaving p j a
    rw [left_at h,Nat.add_sub_cancel,foot_iff (p:=p)] at b
    exact ⟨q,b,h⟩
  rintro ⟨q,t,u⟩
  rw [left_at u,Nat.add_sub_cancel,foot_iff (p:=p)]
  exact ⟨Nat.succ_ne_zero _,t⟩

def addend (w : Book F) (z : Extras) (Y : Grid F) (q i j : ℕ) :=
  let e := exitAt (z q) j
  if headAt w.2 q < Level.count w.1 then
    flow w.1 i (firstAt w.2 q) e * Y (Level.count w.1+q) j
  else Y i (Level.width w.1+q) * flow w.1 j (firstAt w.2 q) e

def correct (w : Book F) (z : Extras) (h : Mem ℕ) (Y : Grid F) (i j : ℕ) :=
  if j < Level.count w.1 then 0 else
  if shifts w h i j then Y i j + addend w z Y (h j-1) i j else Y i j

def surfaced (w : Book F) (z : Extras) (h : Mem ℕ) (Y : Grid F) :=
  rectangle (Level.count w.1) (Level.width w.1) (correct w z h Y)

def survey (x : Cabinet F) (K : Grid F) :=
  surfaced (book x) (extras (book x)) (departures (book x)) (resultGrid x K)

end Wave
end NR15.Tier.Fold
