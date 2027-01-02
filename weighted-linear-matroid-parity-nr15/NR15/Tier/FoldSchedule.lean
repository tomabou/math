import NR15.Tier.FoldObserve
/-! One masked row or column operation per compressed interval. -/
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

open NR53.PartialMove

def rows (w : Book F) := Level.count w.1 + w.2.1 + 1
def cols (w : Book F) := Level.width w.1 + rows w

def coef (w : Book F) (q : ℕ) : Mem F :=
  tab 0 (Level.width w.1) fun i => if inFoot w q i then
    flow w.1 i (firstAt w.2 q) (lastAt w.2 q+1) else 0

def mask (w : Book F) (q : ℕ) : Mem F :=
  tab 0 (Level.width w.1) fun i => if inFoot w q i then 1 else 0

def makeOp (w : Book F) (q : ℕ) : Op F :=
  if headAt w.2 q < Level.count w.1 then byRow (headAt w.2 q) (coef w q) (mask w q)
  else byCol (headAt w.2 q) (mask w q) (coef w q)

def nullOp (F : Type) [Field F] : Op F := outer (fun _ => 0) (fun _ => 0)
def plan (w : Book F) (J : Mem ℕ) :=
  tab (nullOp F) w.2.1 fun t => makeOp w (J t)
def schedule (x : Cabinet F) := plan (book x) (queue x)

theorem slot_op (q : Slot x) : schedule x (time q) = makeOp (book x) q.val := by
  rw [schedule,plan,tab_in _ _ (show time q < (book x).2.1 from time_bound q),queue_time]

theorem to_width (p : Level.Sound n x) : Level.width (book x).1 = n := p.dim

theorem coef_eq (p : Level.Sound n x) (q : Slot x) (i : Fin n) :
    coef (book x) q.val i.val =
      if i ∈ Core p q then flow x i.val (top q) (bot q+1) else 0 := by
  rw [coef,tab_in _ _ (i.isLt.trans_eq (to_width p).symm),
    show (book x).1 = Uncut.thin x from rfl,thin_flow]
  exact if_congr (foot_iff (p:=p)) rfl rfl

theorem mask_eq (p : Level.Sound n x) (q : Slot x) (i : Fin n) :
    mask (book x) q.val i.val = if i ∈ Core p q then (1:F) else 0 := by
  rw [mask,tab_in _ _ (i.isLt.trans_eq (to_width p).symm)]
  exact if_congr (foot_iff (p:=p)) rfl rfl

theorem op_eq (p : Level.Sound n x) (q : Slot x) :
    makeOp (book x) q.val = if ink x (hub p q) then
      byRow (hub p q).val (coef (book x) q.val) (mask (book x) q.val)
    else byCol (hub p q).val (mask (book x) q.val) (coef (book x) q.val) := rfl

theorem move_eq (p : Level.Sound n x) (q : Slot x) (E : Grid F) (i j : Fin n) :
    change (schedule x (time q)) E i.val j.val =
      if i ∈ Core p q ∧ j ∈ Core p q then
        action p q (bot q+1) (fun v w => E v.val w.val) i j
      else E i.val j.val := by
  rw [slot_op,op_eq p]
  by_cases a : ink x (hub p q) <;> by_cases r : i ∈ Core p q <;>
    by_cases s : j ∈ Core p q <;>
    simp [action,a,r,s,row_eq,col_eq,coef_eq p,mask_eq p]

theorem positive (w : Book F) : 0 < cols w := by unfold cols rows; omega
theorem small (p : Level.Sound n x) (i : Fin n) : i.val < cols (book x) :=
  lt_of_lt_of_le (i.isLt.trans_eq (to_width p).symm) (Nat.le_add_right _ _)

theorem known (p : Level.Sound n x) :
    Known (schedule x) 0 (rows (book x)) (cols (book x)) := by
  intro t _
  rw [zero_add]
  by_cases u : t < (Level.directory x).1
  · obtain ⟨q,rfl⟩ := covers x t u
    rw [slot_op,op_eq p]
    split
    · exact ⟨positive _,small p _⟩
    · exact ⟨small p _,positive _⟩
  rw [schedule,plan,tab_out _ _ (show (book x).2.1 ≤ t from Nat.le_of_not_gt u)]
  exact ⟨positive _,positive _⟩

end Wave
end NR15.Tier.Fold
