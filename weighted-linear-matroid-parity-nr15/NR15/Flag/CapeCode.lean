import NR15.Flag.CapeCount
/-! Locate transferred slots in the new directory. No access to
the old and new forms, or to the semantic injection, is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def safe (w : Book F) (u : Log) (q : ℕ) :=
  let t := firstAt w.2 q
  let i := headAt w.2 q
  decide (0 < t) && decide (u.2 (Level.label w.1 i (t-1)) ≤ t-1)

def linkAt (w z : Book F) (P : Grid ℕ) (u : Log) (q : ℕ) :=
  let t := firstAt w.2 q
  let i := headAt w.2 q
  let j := u.1 i
  let d := Level.depth z.1 j - (Level.depth w.1 i - t)
  if safe w u q then P d j else 0
def links (w z : Book F) (u : Log) :=
  tab 0 w.2.1 (linkAt w z (positions z.2 z.2.1) u)
def backwards (D : Mem ℕ) (n : ℕ) (z : ℕ) :=
  number (NR53.enumerate (fun q => decide (D q = z+1)) n)
def archive (w z : Book F) (u : Log) :=
  tab 0 z.2.1 (backwards (links w z u) w.2.1)

def Complete (_p : Level.Sound n x) := ∀ i : Fin n, Level.extent x i.val = Level.depth x i.val

theorem safe_eq (p : Level.Sound n x) (u : Log) (q : Slot x) :
    safe (book x) u q.val = true ↔ kept p u q := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq]
  simp only [book,thin_label]
  change (0 < top q ∧ u.2 (Level.label x (hub p q).val (top q-1)) ≤ top q-1) ↔ _
  have b := (Nat.sub_le (top q) 1).trans_lt (belongs p le_rfl (depth p q))
  have h := Level.head_eq p (Level.big_depth p ((Level.extent_iff p).mp b))
  rw [kept,alive,and_iff_right b,← h]
  rfl

variable (e₀ : Complete p₀) (e₁ : Complete p₁)
include g₀ a p₀ p₁ e₀ e₁

theorem mapped (v : Lift p₀ p₁ u σ q z) :
    links (book x) (book y) u q.val = z.val+1 := by
  rw [links,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  have s := (safe_eq p₀ u q).mpr v.safe
  have t := a.names _ (v.survives p₀ p₁ g₀ a (home _ _))
  have e : u.1 (hub p₀ q).val = (hub p₁ z).val := t.trans (congrArg Fin.val v.pin.symm)
  have g := v.start.2
  rw [← v.pin,e₀,e₁] at g
  have b := belongs p₀ le_rfl (depth p₀ q)
  rw [e₀] at b
  have j : Level.depth y (hub p₁ z).val - (Level.depth x (hub p₀ q).val - top q) = top z :=
    by omega
  unfold linkAt
  simp only [s,ite_true]
  change positions (Level.directory y) _ (Level.depth y (u.1 (hub p₀ q).val) -
    (Level.depth x (hub p₀ q).val - top q)) (u.1 (hub p₀ q).val) = _
  rw [e,j]
  exact (position_iff p₁ z ..).mpr ⟨rfl,rfl⟩

theorem unhit : links (book x) (book y) u q.val = 0 ↔ ¬kept p₀ u q := by
  constructor
  · intro t h
    obtain ⟨z,l⟩ := relocate p₀ p₁ g₀ a h
    rw [mapped p₀ p₁ g₀ a e₀ e₁ l] at t
    omega
  intro t
  rw [links,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  unfold linkAt
  simp only [safe_eq p₀,ite_eq_right t]

theorem forward : links (book x) (book y) u q.val = z.val+1 ↔ Lift p₀ p₁ u σ q z := by
  refine ⟨fun t => ?_,mapped p₀ p₁ g₀ a e₀ e₁⟩
  have h : kept p₀ u q := by
    by_contra! h
    rw [(unhit p₀ p₁ g₀ a e₀ e₁).mpr h] at t
    omega
  obtain ⟨s,w⟩ := relocate p₀ p₁ g₀ a h
  have m : s = z := Fin.ext (Nat.succ.inj ((mapped p₀ p₁ g₀ a e₀ e₁ w).symm.trans t))
  exact m ▸ w

end NR15.Flag.Aux.Ridge

