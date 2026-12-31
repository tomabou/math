import NR53.BookProgram
import NR53.ExtractFit
import NR53.ExtractGain

/-! The lower directory is independent of which virtual support witnesses the root. The selected masks are the only information passed from the ordinary answer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract

section
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U}
open Book Groups
universe u
variable [DecidableEq F]

def Linked (b : Argument F) (z : Region) (R : Hubs D H) (S : Set H)
    (π σ : Fin N → ℤ) (Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))) : Prop :=
  ∃ (J : Type u) (w : Directory F J) (f : ℕ → Option z.H),
    Budgeted b z f ∧ (∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i)) ∧
    (∀ i, Origin w i) ∧ ∃ e : Book.size b = N,
      (show Prop from by
        subst N
        exact Edges w b z f R S π σ Q)

variable  {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}

variable {b : Argument F}

variable {π σ : Fin N → ℤ}
  {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
variable {z : Region} {B : H → Set (Fin (Labels.count b))}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
  {A : Form F (Fin N → F)} {cost : Fin (Labels.count b) → ℤ}

theorem linked {T : Finset U}
    (h : RootFit (sheet b) R S (fixed a y) T (Book.input b).data)
    (t : Typed (sheet b) R S π σ)
    (e : root b = true) (q : ∀ i < Book.size b, (selector b i).1 = 0)
    (p : Groups.Prices R S π σ A Q cost B)
    (l : Linked.{u} b z R S π σ Q) :
    Call.{u} F b z (Groups.Result Q S (fixed a y) π σ A cost) := by
  obtain ⟨J,w,f,r,bt,g,l,v⟩ := l
  subst N
  exact outer h t e q p (lower e r bt g v)

end

/-! An offered ordinary answer is sufficient for the complete physical call, with the very same prescribed singleton set. -/
section
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}
open Book
variable {b : Argument F}
open Groups
variable {π σ : Fin N → ℤ}
  {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
variable [DecidableEq F] {z : Region} {B : H → Set (Fin (Labels.count b))}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
  {A : Form F (Fin N → F)} {cost : Fin (Labels.count b) → ℤ}
universe u

theorem prepare [Fintype U] (t : Table b a m) (h : Allocation R S a ι)
    (v : Loom.Offered a D.B y) (q : Typed (sheet b) R S π σ)
    (e : root b = true) (p : Groups.Prices R S π σ A Q cost B)
    (l : Linked.{u} (feed b y) z R S π σ Q) :
    Call.{u} F (feed b y) z (Groups.Result Q S (fixed a y) π σ A cost) := by
  obtain ⟨T,r⟩ := t.ready h v
  refine linked (T:=T) (a:=a) (y:=y) ?_ ?_ ?_ (fun i _ => selector_feed _) p l
  · rw [sheet_feed,input_feed]; exact r
  · rw [sheet_feed]; exact t.typed_at q
  · rw [root_feed,e]

end

end Extract

end NR53.Recovery
