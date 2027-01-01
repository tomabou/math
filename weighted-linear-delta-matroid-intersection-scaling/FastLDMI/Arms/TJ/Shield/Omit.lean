import FastLDMI.Arms.TJ.Shield.Check

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K}
    {L A J U : Finset I} {φ ψ : I → I} {v : I → V → K} {d : I → Finset V}
    {l r : List (Label I K)} {w t : Label I K} {ρ η : I → K}
    {F : TF.Book V K l.length} {p : Fin l.length} {y : Cull.Reply I K}

variable [DecidableEq K] {x y : Term I K}

def omitAt (r : List (Label I K)) :
    List (Label I K) → ℕ → Measured (ℕ → Bool)
  | [],_ => ⟨fun _ => false,steps [.read,.jump,.write]⟩
  | w::l,i =>
    let y := omitAt r l (i+1)
    let k := contains w.2.f r
    ⟨Function.update y.result i (!k.result),y.time+k.time+
      steps [.read,.jump,.read,.add,.jump,.read,.read,.read,.jump,.read,.read,.write]⟩

theorem omitAt_get (l r : List (Label I K)) (k : ℕ) (p : Fin l.length) :
    (omitAt r l k).result (k+p.val) = false ↔ Found r (l.get p).2.f := by
  induction l generalizing k with
  | nil => exact Fin.elim0 p
  | cons w l ih =>
    obtain ⟨i,b⟩ := p
    cases i with
    | zero => simp [omitAt,(contains_spec _ _).1]
    | succ i =>
      have a : k+(i+1) = k+1+i := by omega
      simp only [omitAt,Function.update_of_ne (by omega : k+1+i ≠ k),a]
      exact ih (k+1) ⟨i,Nat.lt_of_succ_lt_succ b⟩

theorem omitAt_time (l r : List (Label I K)) (k : ℕ) :
    (omitAt r l k).time ≤ 30*Dag.Work l*(r.length+1)+3 := by
  induction l generalizing k with
  | nil => simp [omitAt,steps,Dag.Work]
  | cons w l ih =>
    specialize ih (k+1)
    have b := (contains_spec w.2.f r).2
    change (omitAt r l (k+1)).time + (contains w.2.f r).time + 12 ≤ _
    rw [show Dag.Work (w::l) = w.2.f.size+1+Dag.Work l by rfl]
    ring_nf at *
    omega

theorem omitAt_audit (z : Cull.Selection (Cull.Allowed U) l r)
    (a : Image D v U) (g : Sheet C v d l F) (b : ∀ i, ∃ r, F.starts r i) :
    Audit D F (omitAt r l 0).result := by
  intro i
  simpa only [Nat.zero_add] using (omitAt_get l r 0 i).trans (find z a g b)

theorem omitAt_cap (z : r.Sublist l) :
    (omitAt r l 0).time ≤ 30*Dag.Work l*(Dag.Work l+1)+3 := by
  apply (omitAt_time ..).trans
  have h := z.length_le.trans (Cull.Pay.short l)
  gcongr

end Shield

end
end FastLDMI.Arms.TJ
