import NR53.TraceGridRead
import NR53.TraceGridBox

/-! A scalar probe costs one table width. Neither the masked state nor an array extracted from a virtual table can escape through the result. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Panel
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}

section
open Scope
variable {U : Type} {s₀ : Plate F} {r₀' : ℕ} {p : Pane F} {z : Office F} {q : Index}
  {ℓ : I → ℕ} {V : I → Plate F} {A₀ : I → Pane F}

theorem probe {Y : Type} {f : Pane F × U → Y} {a : I → U} (v : Fixed F f)
    (c : Cell F Y) (h : ∀ i, Reflects (V i) (ℓ i) (A₀ i))
    (b : Paid F x (fun i => cutPane (A₀ i)) T) (r : Paid F x V T) (w : Paid F x ℓ T)
    (u : Paid F x a T) (e : ∀ i, (ℓ i:ℝ)+1 ≤ T i) :
    Paid F x (fun i => f (A₀ i,a i)) T := by
  have p := Fixed.var (F:=F) (X:=(Pane F × U) × Grid F)
  have k := ((fixed_loadPane p.fst.fst p.snd).pair p.fst.snd).seq v
  have t := one_cell k c (fun i => (cutPane (A₀ i),a i)) V ℓ
  exact (((b.pair u).pair r).pair w).seq ((t.mono e).congr fun i => by
    dsimp only
    rw [(h i).restore])

theorem score_read (h : ∀ i, Reflects (V i) (ℓ i) (A₀ i))
    (b : Paid F x (fun i => cutPane (A₀ i)) T) (r : Paid F x V T) (w : Paid F x ℓ T)
    (y : Paid F x Y T) (j : Paid F x J T) (e : ∀ i, (ℓ i:ℝ)+1 ≤ T i) :
    Paid F x (fun i => score (A₀ i) (Y i) (J i)) T := by
  have v := Fixed.var (F:=F) (X:=Pane F × Stick F × ℕ)
  exact probe (fixed_score v.fst v.snd.fst v.snd.snd) (.nat 0) h b r w (y.pair j) e

theorem adjust_read (h : ∀ i, Reflects (V i) (ℓ i) (A₀ i))
    (b : Paid F x (fun i => cutPane (A₀ i)) T) (r : Paid F x V T) (w : Paid F x ℓ T)
    (a : Paid F x N T) (j : Paid F x J T) (k : Paid F x K T)
    (e : ∀ i, (ℓ i:ℝ)+1 ≤ T i) :
    Paid F x (fun i => adjust (A₀ i) (N i) (J i) (K i)) T := by
  have v := Fixed.var (F:=F) (X:=Pane F × ℕ × ℕ × ℕ)
  exact probe (fixed_adjust v.fst v.snd.fst v.snd.snd.fst v.snd.snd.snd)
    (.pair (.nat 0) (.pair (.nat 0) (.fld 0))) h b r w (a.pair (j.pair k)) e

/-! One fused candidate and publication. Meter the table only against the true incident degree; parent changes use the cached reply. -/

end

/-! Separate the table parameters from all the states of the ranking loop. -/
section
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}
variable {Cₐ : I → Rulebook F} {G₁ G₂ : I → Cursor F} {g₁ : X → Cursor F}
  {b₃ : X → Rulebook F}
open Scope
variable {ℓ : I → ℕ} {V : I → Plate F} {p : Policy F} {w w' : Queue F}
  {y y' : Foyer F} {z z' : Cursor F} {c : Rulebook F} {d : Ids}
  {a : Mem ℕ} {β l j₀ : ℕ}

def cutStation (s : Station F) : Station F := (cutOffice s.1,s.2)
def cutQueue (w : Queue F) : Queue F := (cutStation w.1,w.2)
def cutCursor (z : Cursor F) : Cursor F := ((z.1.1,cutQueue z.1.2),z.2)

end

end NR53.Reserve.Panel
