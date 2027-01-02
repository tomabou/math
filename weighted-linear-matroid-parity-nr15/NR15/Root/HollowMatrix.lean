import NR15.Root.TiltGrant

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q : Finset I}
    {f g x y z p : I → F} {i j k : ℕ} {l : I}
    {P R V E D : Finset ℕ} {A C : Columns F} {a b d c : Col F}
    {u : ↥P → I → F} {v : Transit.Probes P V → I → F}


def table (P V : Finset ℕ) (A : Columns F) (a b : Col F) :=
  (DP.grid P V A a b)ᵀ

def slot (P V : Finset ℕ) (A : Columns F) (a b : Col F) :
    Transit.Probes P V → Col F :=
  Sum.elim (fun j => A j.val) (fun z => if z then a else b)

theorem card_eq (h : (P \ V).card = 2) : Fintype.card ↥P = Fintype.card (Transit.Probes P V) := by
  dsimp only [Transit.Probes]
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool,Fintype.card_coe,
      ← h,card_inter_add_card_sdiff]

theorem pair_table (w : Pair V A a b P) : Half.Inject (table P V A a b) :=
  Half.flip (card_eq w.two).symm ((Half.grid_iff _ _ _ _ _).mp w).2

theorem table_pair (h : (P \ V).card = 2) (w : Half.Inject (table P V A a b)) :
    Pair V A a b P :=
  (Half.grid_iff _ _ _ _ _).mpr ⟨h,by
    simpa only [table,transpose_transpose] using Half.flip (card_eq h) w⟩

theorem table_entry (d : Col F) (g : ↥P → F) (e : ∀ j : ↥P, d j.val = g j)
    (l : Transit.Probes P V) :
    ((table P V A a b)ᵀ *ᵥ g) l = DP.read P d (slot P V A a b l) := by
  rw [DP.read,← sum_attach]
  change ∑ j : ↥P, slot P V A a b l j.val * g j = _
  exact sum_congr rfl fun j _ => by rw [e,mul_comm]

theorem project (h : Pile K Q u v (table P V A a b)) (t : Shift K Q B S x z)
    (q : ∀ l, link K x (v l) = slot P V A a b l i)
    (e : ∀ j : ↥P, d j.val = -mark u z j) :
    Project V A a b P i d := by
  have g (l) : DP.read P d (slot P V A a b l) = slot P V A a b l i := by
    rw [← table_entry d (-mark u z) e,← t.marks h,q l]
  exact ⟨fun j n => g (.inl ⟨j,n⟩),g (.inr true),g (.inr false)⟩

end NR15.Root.Hollow
