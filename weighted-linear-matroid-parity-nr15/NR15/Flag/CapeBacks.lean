import NR15.Flag.CapeCode
/-! Inverse relocation and both chronological cut positions. -/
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

def sideCount (w : Book F) (L D : Mem ℕ) :=
  tab 0 w.2.1 (fun q =>
    (NR53.enumerate (fun r => below w L q r && decide (D r ≠ 0)) w.2.1).1)
abbrev Borders := Mem ℕ × Mem ℕ
def erase (x y : Cabinet F) (u : Log) : Borders :=
  let z := links (book x) (book y) u
  (z,sideCount (book x) (index x).1.2 z)
def create (x y : Cabinet F) (u : Log) : Borders :=
  let z := archive (book x) (book y) u
  (z,sideCount (book y) (index y).1.2 z)

variable (e₀ : Complete p₀) (e₁ : Complete p₁)
include g₀ a p₀ p₁ e₀ e₁

theorem reverse : (create x y u).1 z.val = q.val + 1 ↔ Lift p₀ p₁ u σ q z := by
  let t := fun r => decide ((erase x y u).1 r = z.val+1)
  let D := NR53.enumerate t (Level.directory x).1
  have h : Lists t (Level.directory x).1 D := enumerate_spec .. 
  have f (r : Slot x) : t r.val = true ↔ Lift p₀ p₁ u σ r z :=
    by simp only [t,decide_eq_true_eq];exact forward p₀ p₁ g₀ a e₀ e₁
  change archive _ _ _ _ = _ ↔ _
  rw [archive,tab_in _ _ (show z.val < (book y).2.1 from z.isLt)]
  change number D = _ ↔ _
  rw [NR15.Tier.Fold.number]
  split
  next s =>
    refine iff_of_false (by omega) (fun v => ?_)
    obtain ⟨_,l,_⟩ := h.all _ q.isLt ((f q).mpr v)
    omega
  next s =>
    obtain ⟨l,v⟩ := h.valid 0 (by omega)
    let r : Slot x := ⟨_,l⟩
    have c := (f r).mp v
    exact ⟨fun k => (show r = q from Fin.ext (Nat.succ.inj k)) ▸ c,
      fun w => congrArg Nat.succ (congrArg Fin.val (c.other p₀ p₁ g₀ a w))⟩

theorem absent : (create x y u).1 z.val = 0 ↔ ¬resides p₀ p₁ u σ z := by
  constructor
  · rintro h ⟨q,v⟩
    rw [(reverse p₀ p₁ g₀ a e₀ e₁).mpr v] at h
    omega
  intro h
  let t := fun r => decide ((erase x y u).1 r = z.val+1)
  let D := NR53.enumerate t (Level.directory x).1
  have w : D.1 = 0 := by
    by_contra! m
    obtain ⟨l,v⟩ := (enumerate_spec t (Level.directory x).1).valid 0 (Nat.pos_of_ne_zero m)
    exact h ⟨⟨_,l⟩,(forward p₀ p₁ g₀ a e₀ e₁).mp (of_decide_eq_true v)⟩
  change archive _ _ _ _ = _
  rw [archive,tab_in _ _ (show z.val < (book y).2.1 from z.isLt)]
  change number D = _
  rw [NR15.Tier.Fold.number,ite_eq_left w]

theorem erased (q : Slot x) : (erase x y u).2 q.val = cut p₀ u q := by
  unfold erase sideCount
  simp only [tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro r
  rw [Bool.and_eq_true,decide_eq_true_eq,mem_filter,mem_cone]
  exact and_congr (below_eq p₀ q r) ((not_congr (unhit p₀ p₁ g₀ a e₀ e₁)).trans not_not)

theorem created (z : Slot y) : (create x y u).2 z.val = base p₀ p₁ u σ z := by
  unfold create sideCount
  simp only [tab_in _ _ (show z.val < (book y).2.1 from z.isLt)]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro r
  rw [Bool.and_eq_true,decide_eq_true_eq,mem_filter,mem_cone]
  exact and_congr (below_eq p₁ z r) ((not_congr (absent p₀ p₁ g₀ a e₀ e₁)).trans not_not)

end NR15.Flag.Aux.Ridge

