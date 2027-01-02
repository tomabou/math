import NR53.RedstartProvided

/-! Assemble a terminal command directly from the displayed equality graph and original singleton addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary
open Skew Skew.Hubs Wedge Wedge.Recover
open Recovery.Extract Substitute.Pool
variable {δ : ℝ} {k : ℕ}
variable {r p h n : ℕ} {E : Mat F r p} {P : NR53.Prices r h} {w : Fin p → ℤ}
  {s : Answer} {f : Mem ℕ} {x : Data F} {U H : Type} {D : Skew.Family F (Fin n) U}
  {R : Hubs D H} {g : Fin n → Prop} {m : Fin n → Fin n}
  {b : ↥(chosen r s.2) → Fin n}
variable {V : Mem ℤ} {Y : Drive F} {A : Form F (Fin n → F)} {Q : H → Tagged F (Fin n) (Fin p)}
  {cost : Fin p → ℤ} {L : H → Set (Fin p)}
  {z : Region} {a : Mem Pointer} {B : Recovery.Book F} {c : ℕ × ℕ × Bool} {t : ℕ}
variable {M N J D₁ : ℕ} {β : ℝ} {p₀ : Extract.Machine F k δ} {w₀ : H → ℕ}

set_option maxHeartbeats 350000 in
theorem Supplied.ordered [Fintype U] (j : EndGraph R (litData Y) g m)
    (sl : sparse R (litData Y)) (d : Function.Injective R.tip)
    (inj : Function.Injective b) (same : ∀ i, (∃ k, b k = i) ↔ ∃ k, g k ∧ m k = i)
    (row : ∀ i, (b i).val < (litData Y).1.2) (u : ∀ i, f i.val.val = (b i).val)
    (pr : Groups.Prices R (others R g) (evalAt n Y.1.2) (Front.paint n Y) A Q cost L)
    (br : Supplied δ p₀.small β M N D₁ (base (recount n (litData Y)))
      (reg p t Y a B) R (others R g) (evalAt n Y.1.2) (Front.paint n Y) Q w₀)
    (kp : 0 < k) (hs : Allowed (dispatch (orders p t Y a B r s f c)) J) :
    let v := orders p t Y a B r s f c
    let z := p₀.code.run v
    Residual k (dispatch v) p r s R (others R g) b (evalAt n Y.1.2) (Front.paint n Y)
      A Q cost z.1 ∧ issuedCost p₀ β M N D₁ J v z := by
  obtain ⟨h₁,h₂⟩ := assigned j inj same row u
  have l := j.view.length
  subst n
  have v := ready j sl d
  refine Supplied.run (a:=orders p t Y a B r s f c) (p:=p₀) (h:=v) (u:=b)
    br kp hs (shown j h₁) (fun _ => rfl) ?_ pr h₂
  intro (i : Fin (litData Y).1.1)
  change Front.paint _ Y i = sign ((base (litData Y)).row i.val)
  rw [role (x:=litData Y) i]
  rfl

end NR53.Packing
