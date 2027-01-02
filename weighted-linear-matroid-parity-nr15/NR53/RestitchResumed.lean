import NR53.RestitchFinal
import NR53.RestitchReady
import NR53.RestartLimit
import NR53.RestitchSerial
import NR53.RestartCopy
import NR53.UncutResetResume
import NR53.ResetPriority

/-! Transfer the order tests to the cabinet read by the next move, including dummy pairs outside the real forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
open Packing
variable {y : Package F}
open Front.Look
variable {base : Mem ℕ}

theorem Supports.begin_order (a : Supports A w L J S l τ y α q P₀ A₀ H)
    (h : Restitch.Numbered y.1 n base) (pivot : Bool) (t : ℕ) :
    Begin n (start (convert y).1 0) base pivot t := by
  obtain ⟨f,G,u⟩ := a.full
  obtain ⟨g,Q,b⟩ := a.station h.priority
  have agree (i) (m : i ∈ α.zone) : g i = f i :=
    (b.live m).pin.symm.trans (u.live i).pin
  intro i
  change Marked base pivot t (evalAt n y.1.fees)
    (piles n (start (depot y.1 y.2.1 y.2.2) 0))
    {k | currentPin n (start (convert y).1 0) k = currentPin n (start (convert y).1 0) i}
    (currentPin n (start (convert y).1 0) i)
  have v : currentPin n (start (convert y).1 0) = f :=
    (u.reading (v:=y.2.1) a.marks a.uniform).1
  rw [v,u.price,u.decode]
  by_cases m : f i ∈ α.zone
  · have c : f i ∈ centers g α.zone := ⟨m,(agree _ m).trans (u.fixed i)⟩
    have eq : {l | f l = f i} = Reader.part g (f i) := by
      ext l
      constructor
      · intro r
        have t₀ : l ∈ α.zone := by
          rw [a.area,u.here,show f l = f i from r,← a.area]
          exact m
        exact (agree l t₀).trans r
      exact fun r => (agree l (b.split.closed c r)).symm.trans r
    rw [eq]
    exact h.beginPart (b.part _ c).safe pivot t
  rw [a.area] at m
  apply Marked.empty
  rw [u.external_pile m]
  rfl

theorem Rebuilt.begin_order (a : Rebuilt A w L J S l y)
    (h : Restitch.Numbered y.1 y.1.width base) (pivot : Bool) (t : ℕ) :
    Begin y.1.width (start (convert y).1 0) base pivot t := by
  obtain ⟨n,τ,α,q,P₀,A₀,H,d⟩ := a
  rw [d.size] at h ⊢
  exact d.begin_order h pivot t

end

/-! Pay for the ranking pass, projection and final counting sort, including the degenerate zero-width case. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
open Nested
variable {ι : Type*} {T₀ : ι → ℝ}

abbrev CropInput (F : Type) := ℕ × Shrink F

end

/-! The postorder numbers are computed at the compressed exchange and survive the numerical refill. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Contacts.Remap
variable {S₀ : Table} {σ : ℝ}
open Front.Look

theorem refolded_numbered {U : Copy F} {base : Mem ℕ}
    (h : Restitch.Numbered (clean (package U)).1 (clean (package U)).1.width base) :
    Restitch.Numbered (refolded U S₀).1 (refolded U S₀).1.width base := by
  rw [refolded_eq]
  obtain ⟨ρ,v,r⟩ := h.chosen
  exact ⟨h.num,ρ,keep_ordering v _,r⟩

def rank (y : Sheet F) := serial (sent y)

theorem resumed_order (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) (t : ℕ) :
    let y := sheet r p z v l u x
    Numbering (Window.axes (resume y).1.1) (rank y) ∧
      ∀ pivot, Begin (Window.axes (resume y).1.1) (start (resume y).1.1 0) (rank y) pivot t := by
  let y := sheet r p z v l u x
  have q := pressOK a₀ b₀ c e
  have g := after_press_numbered a₀ c e
  have b : Rebuilt A w L K T u (rejoin (along y)) := Rebuilt.refold
    (U:=copy (sent y)) (S₀:=clips y) g.1 q.clipped.1
  have a := refolded_numbered (U:=copy (sent y)) (S₀:=clips y) g.2.2.2
  exact ⟨a.num,fun pivot => b.begin_order a pivot t⟩

end

end NR53.Branched.Restart
