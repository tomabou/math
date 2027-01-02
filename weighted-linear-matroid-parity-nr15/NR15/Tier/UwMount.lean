import NR15.Tier.UvMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

namespace Intake
variable {w : Buffer F} {h : ℕ}


variable {ι : Type*} {T₀ : ι → ℝ} {w₀ : ι → Buffer F} {n₀ d₀ h₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {μ₀ : ι → Mem Bool}

abbrev Query (F : Type) := ℕ × Cabinet F × Buffer F

theorem paid_active (b : Budget T₀) (p : ∀ i, (n₀ i:ℝ) ≤ T₀ i) :
    Paid F (fun i => (n₀ i,y₀ i,w₀ i)) (fun i => active (n₀ i) (y₀ i) (w₀ i)) T₀ := by
  let x : ι → Query F := fun i => (n₀ i,y₀ i,w₀ i)
  let s := fun i => selected (y₀ i) (w₀ i)
  have f : Fixed F (fun p : (Query F × ℕ) × Mem Bool =>
      let y := p.1.1.2.1
      let w := p.1.1.2.2
      let i := p.1.2
      if w.1.1.1 i = w.1.1.2 i then p.2 else store p.2 ((Repair.printed y).2.1 i) true) := by
    wireStep
  have a : Paid F x (fun i => s i (n₀ i)) T₀ := by
    apply Paid.loop (s:=s) b (U:=fun _ => 1) (fun _ => le_rfl) 1 (by simpa using p)
      Paid.input.fst ((Fixed.bit false).empty.paid x b)
    exact f.paid _ (fun _ => le_rfl)
  have l : Fixed F (fun x : (Query F × Mem Bool) × ℕ =>
      x.1.2 ((Repair.printed x.1.1.2.1).2.1 x.2)) := by wireStep
  exact (Paid.input.pair a).seq (Fixed.payTab (Fixed.var.fst.fst) (.bit false) l _ b p)

abbrev Basis (F : Type) := (ℕ × ℕ) × (Cabinet F × Buffer F) × Mem Bool

set_option maxHeartbeats 1400000 in
theorem paid_prepared (b : Budget T₀)
    (p : ∀ i, (d₀ i:ℝ) ≤ T₀ i ∧ (n₀ i:ℝ) ≤ T₀ i ∧ (d₀ i:ℝ) * n₀ i ≤ T₀ i) :
    Paid F (fun i => (((n₀ i,d₀ i),h₀ i),y₀ i,w₀ i))
      (fun i => prepared (n₀ i) (d₀ i) (h₀ i) (y₀ i) (active (n₀ i) (y₀ i) (w₀ i)) (w₀ i)) T₀ := by
  let q := fun i => (((n₀ i,d₀ i),h₀ i),y₀ i,w₀ i)
  let y := fun i => active (n₀ i) (y₀ i) (w₀ i)
  let x : ι → Basis F := fun i => ((n₀ i,d₀ i),(y₀ i,w₀ i),y i)
  have n₁ := fun i => (p i).2.1
  have u := Paid.input (F:=F) (a:=q) (T:=T₀)
  have a := (u.fst.fst.fst.pair u.snd).seq (paid_active b n₁)
  have s : Paid F q x T₀ := u.fst.fst.pair (u.snd.pair a)
  have l := Fixed.var (F:=F) (X:=Basis F)
  have e : Fixed F (fun z : (Basis F × ℕ) × ℕ =>
      let i := z.1.2
      let j := z.2
      let m := z.1.1.2.2
      let g := (Repair.printed z.1.1.2.1.1).2.1
      if m i && m j && decide (g i = g j) then z.1.1.2.1.2.2 i j else 0) := by wireStep
  have v := s.seq (Fixed.payRect l.fst.snd l.fst.fst e x b p)
  have k : Fixed F (fun z : Basis F × ℕ => decide (z.2 < z.1.1.2)) := by wireStep
  have c := s.seq (Fixed.payTab l.fst.fst (.bit false) k x b n₁)
  have r : Fixed F (fun z : Basis F × ℕ =>
      if z.1.2.2 z.2 then z.1.2.1.2.1.1.1 z.2 else z.1.2.1.1.1.1.1.2 z.2) := by wireStep
  have t := s.seq (Fixed.payTab l.fst.fst (.int 0) r x b n₁)
  have r' : Fixed F (fun z : Basis F × ℕ =>
      if z.1.2.2 z.2 then z.1.2.1.2.1.1.2 z.2 else z.1.2.1.1.1.1.1.2 z.2) := by wireStep
  have t' := s.seq (Fixed.payTab l.fst.fst (.int 0) r' x b n₁)
  have g : Fixed F (fun z : Basis F × ℕ =>
      if z.1.2.2 z.2 then z.1.2.1.2.1.2.1 z.2 else z.2) := by wireStep
  have j := s.seq (Fixed.payTab l.fst.fst (.num 0) g x b n₁)
  exact u.fst.pair ((u.snd.fst.pair a).pair
    (((u.fst.fst.fst.pair (c.pair v)).pair t).pair (j.pair (u.snd.snd.fst.snd.snd.pair t'))))

end Intake
end NR53.Repair.Actual.Middle.Veil
