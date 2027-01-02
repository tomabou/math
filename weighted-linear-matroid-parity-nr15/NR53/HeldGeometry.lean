import NR53.HeldAdaptive
import NR53.PendingEstimate

/-! The caller need only justify the actual held commands. The dummy positions of the projected markers are always legal. For the counting clock even width and congestion are obtained automatically. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}
variable {S : Type}
variable {D : Client F S} {x : Session F S}

def Accepts (D : Client F S) (x : Session F S) :=
  ∀ i < x.1.2.2, Admits (layout D x i) (request D x i)

def Forests (D : Client F S) (x : Session F S) :=
  Hierarchy x.1.1.1 x.1.1.2 (actions D x) x.1.2.2

def Space (x : Session F S) := Room x.1.1.1 x.1.1.2 x.1.2.1

theorem Accepts.legal (u : Accepts D x) (v : Space x) (e : i < x.1.2.2) :
    Legal x.1.1.1 x.1.1.2 (actions D x i) := by
  by_cases g : tag (request D x i) = 0
  · have a := ((u i e).send g).inside
    rw [width,layout_dim] at a
    simpa [Legal,actions,marker,bulk,fst,Windows.Pending.side,g] using a
  · have a := Nat.mul_pos v.pos v.pos
    simp [Legal,actions,marker,bulk,fst,snd,g,a.trans_le v.rows,a.trans_le v.cols]

theorem Accepts.common (u : Accepts D x) (v : Space x) (f : Forests D x)
    (g : ∀ i < x.1.2.2, ∀ j < x.1.2.2, i ≤ j → time (request D x i) ≤ time (request D x j))
    (e : ∀ b o r, r < span x.1.1.1 x.1.1.2 b → ∀ t,
      #(stamps (actions D x) x.1.2.2 b o r t) ≤ c)
    (d : adds (actions D x) x.1.2.2 ≤ x.1.1.1) (y : adds (actions D x) x.1.2.2 ≤ x.1.1.2) :
    LegalRun D x c :=
  ⟨common_schedule v (fun _ e => u.legal v e) f g e d y,u⟩

end NR53.Held.Online
