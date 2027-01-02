import NR15.Frost.Grid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

set_option quotPrecheck false
local notation "mˣ" => Front.climb z
local notation "x₀" => ((Front.climb z,d₀,v) : RowBook F)
local notation "b₀" => (Repair.printed z).1.2
local notation "ρ₀" => (fun i : Fin n => d₀ i.val)

theorem opened (w : Look A z P) (i : Fin n) :
    frozen x₀ i.val = true ↔ Ridge.release w i ∧ d₀ i.val = Ridge.high (crest w) i := by
  rw [frozen,Bool.and_eq_true,decide_eq_true_iff,w.flags,w.pushed]
  rfl

theorem operate (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v) :
    Apply b₀ (crest w) (Ridge.release w) ρ₀ v
      (fun i => (renew x₀).1 i.val) (renew x₀).2 := by
  intro i
  have r : size x₀ = n := w.mid.data.length
  have l : ρ₀ i ≤ Ridge.high (crest w) i := (e i).depth (i:=i) rfl
  have m : (renew x₀).1 i.val = cut x₀ i.val := tab_in _ _ (i.isLt.trans_eq r.symm)
  have g : (renew x₀).2 i.val = line x₀ i.val := tab_in _ _ (i.isLt.trans_eq r.symm)
  have a : cut x₀ i.val = if Ridge.release w i then
      min (d₀ i.val) (Ridge.high (crest w) i - 1) else d₀ i.val := by
    rw [cut]
    dsimp only
    refine if_congr (w.flags i) ?_ rfl
    rw [w.pushed];rfl
  dsimp only at l ⊢
  rw [m,a,g]
  split
  next t =>
    rw [ite_eq_left t.1,t.2,min_eq_right (Nat.sub_le _ _)]
    refine ⟨rfl,?_⟩
    intro q k _
    have y : select x₀ i.val = true := Bool.and_eq_true _ _ |>.mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true q,(w.flags _).mpr t.1⟩,
        (opened (d₀:=d₀) (v:=v) w i).mpr t⟩
    rw [line,ite_eq_left y,tab_in _ _ (k.isLt.trans_eq r.symm)]
    have m : pos x₀ i.val = ((crest w).pin i).val := w.mid.data.hub i
    have s (k : Fin n) : scalar x₀ k.val = factor (crest w).pole k := by
      change (Pile.top (((Front.climb z).2 k.val).2)).2.2.1 = _
      rw [w.pushed];rfl
    simp only [unroll,s,m,undo]
  next t =>
    have y : select x₀ i.val ≠ true := fun u => t
      ((opened (d₀:=d₀) (v:=v) w i).mp ((Bool.and_eq_true _ _).mp u).2)
    rw [line,ite_eq_right y]
    refine ⟨?_,fun _ => rfl⟩
    split
    next u =>
      have j : d₀ i.val ≠ Ridge.high (crest w) i := fun b => t ⟨u,b⟩
      exact min_eq_left (Nat.le_sub_one_of_lt (lt_of_le_of_ne l j))
    rfl


end NR15.Frost
