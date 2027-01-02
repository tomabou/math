import NR15.Jetty.Held

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000
open Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {H H' : Form F (Fin n → F)} {y z : File F} {vs vs' : Fast.Ranges}
  {bit : ℕ → Bool}
local notation "u₀" => Old.replay τ y H
local notation "u₁" => Old.replay τ z H'
local notation "C" => Logbook.count


variable [NeZero n]

theorem scalar (v : Sparse.Listed n a y vs) (u : k < y.count) (i : Fin n) :
    (item y.tape k i.val).2.2 = Old.delta n y.tape k i := by
  rw [← v.value u]
  simp only [Fast.delta,Fast.peak,File.flags,File.vectors,item]
  by_cases m : i.val = (y.tape.2.1.2 k).1 <;> simp [m]

variable {δ : ℤ}
local notation "B" => Boundaries u₀ u₁ color (File.count y) (File.count z) G (checkpoints (Prod.fst vs)) μ δ
local notation "L" => Lace u₀ u₁ color (File.count y) (File.count z) (checkpoints (Prod.fst vs)) μ δ

theorem steps (h : B) (v : Sparse.Listed n a y vs) (w : Sparse.Listed n a z vs')
    (d : L k l) : Coupled n y.tape z.tape k l := by
  have q := h.paired
  have s := q.same d
  refine ⟨d.old,d.new,d.zone,?_,?_⟩
  · intro i m
    exact ranked (f:=y.tape) (g:=z.tape) q.pairs q.single q.inject d
      (y:=i) (by change i ∈ (u₁).zone l; rw [← d.zone];exact m)
  intro i _
  have m : Fast.peak y k = Fast.peak z l := by
    rw [v.pivot _ d.old, w.pivot _ d.new]
    exact congrArg Fin.val s.1
  exact Prod.ext m (Prod.ext (h.widths d)
    ((scalar v d.old i).trans ((s.2 i).trans (scalar w d.new i).symm)))



def Land (f g : Replace.Packet F) (G : Matrix (Fin n) (Fin n) F)
    (old fresh : Fin n → ℤ) (k : ℕ) :=
  (∃ l, Coupled n f g k l) ∧
  ∀ i ∈ Old.area n f k, old i = fresh i ∧ ∀ j, G i j = (1 : Matrix _ _ F) i j

theorem landed (h : B) (v : Sparse.Listed n a y vs) (w : Sparse.Listed n a z vs')
    (s : Uniform color y.tape vs.1 bit)
    (q : Gap y.tape color μ r k j o i) (b : δ ≤ (r:ℤ)) :
    Land y.tape z.tape G (y.price n 0) (z.price n 0) k := by
  have p : Held u₀ u₀ (checkpoints vs.1) μ δ k := by
    obtain ⟨i,u,t,e,j,g⟩ := held h.old q v s
    exact ⟨i,u,t,e,j,lt_of_le_of_lt (add_le_add_right b _) g⟩
  have a₀ := q.order.trans (q.next.trans q.good)
  obtain ⟨l,d⟩ := (h.paired.old k a₀).mp p
  exact ⟨⟨l,steps h v w d⟩,fun i m => ⟨h.leaf k a₀ p i m, h.paired.fixed d i m⟩⟩

end NR15.Jetty
