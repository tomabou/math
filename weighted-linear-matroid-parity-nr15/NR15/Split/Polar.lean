import NR15.Split.Flight
import NR15.Chart.Polar
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

open NR53.Wedge.Spin.Crop
variable {α : Layout p S n} {G : Matrix (Fin n) (Fin n) F} {raw : Chart.MixTable F}

theorem group_peer (b₀ : BasisMove α G) (i j : Fin n) (v : G i j ≠ 0) (h₀ : j ≠ i) :
    j = α.peer i := by
  rcases b₀.group i j v with e|⟨l,b,d,rfl,rfl⟩
  · exact (h₀ e.symm).elim
  rw [Layout.peer_leg]
  have ne : d ≠ b := fun h => h₀ (by rw [h])
  rw [show d = !b by cases d <;> cases b <;> simp_all]

theorem polar_row (b₀ : BasisMove α G) (line : ∀ i, Line raw G i) (i : Fin n) :
    G i = Gauge.byPair α.peer (fun j => (Chart.polar raw j.val).2) i := by
  obtain ⟨j,e,g⟩ := line i
  funext k
  rw [g,Gauge.byPair,Matrix.of_apply]
  unfold Chart.polar
  by_cases eq : j = i
  · subst j
    simp only [e,ite_true,zero_mul,add_zero,add_mul]
  have ne : j.val ≠ i.val := fun r => eq (Fin.ext r)
  simp only [e,ite_eq_right ne]
  by_cases v : G i j = 0
  · rw [g] at v
    simp [axis,Pi.single_apply,ne_eq,eq,Ne.symm eq] at v
    simp [v]
  rw [← group_peer b₀ i j v eq]

theorem fixed_unit (space : c.zone = Set.range α.leg)
    (safe : Block (c.zone \ c.hidden) G) (k : ↥S) :
    G (α.unit k) = axis F (α.unit k) := by
  have no : α.unit k ∉ c.zone := by
    rw [space]
    rintro ⟨i,e⟩
    exact α.apart i k e
  funext j
  rw [safe.outer (.inl (fun h => no h.1))]
  simp [axis,Pi.single_apply,Matrix.one_apply,eq_comm]


end NR15.Stairs
