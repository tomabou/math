import NR15.Root.MdDurable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

open Spin.Fold
open Branched.Reduce
variable {z : Lens F} {I : Finset ℕ} {j t : ℕ} {r : Size} {a : Fin n}
variable {α : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
local notation "κ₀" => (orderTag n (tape z))

theorem copy_has (v : CopyAt κ μ i j) (d : Has κ i α) : Has μ j α := by
  have w := v (π:=fun _ => 0) (p:=fun _ => α.bottom) (χ:=fun _ => 0)
    (U:=LinearEquiv.refl _ _) (a:=α.center) (L:=α.domain) (l:=α.width) (v:=α.values)
    ⟨d.valid,d.area,d.time,d.base,d.pin,d.row⟩
  exact ⟨w.valid,w.area,w.time,w.base,w.pin,w.row⟩

theorem filtered (b : Mem Bool) (l : xs.length ≤ z.depth) (v : Read κ₀ 0 xs) :
    ∃ ys, ys.Sublist xs ∧ ys.length = rank b xs.length ∧
      Read (orderTag n (z.trim b)) 0 ys := by
  induction xs with
  | nil => exact ⟨[],.refl _,rfl,trivial⟩
  | cons a xs ih =>
    rw [List.length_cons] at l
    rw [Read,zero_add] at v
    obtain ⟨ys,q,r,t⟩ := ih (Nat.le_of_succ_le l) v.2
    rw [List.length_cons]
    by_cases h : b xs.length = true
    · refine ⟨a::ys,q.cons_cons _,?_,?_⟩
      · rw [List.length_cons,r,rank_yes b _ h]
      rw [Read,zero_add,r]
      exact ⟨copy_has (trim_copy l h) v.1,t⟩
    exact ⟨ys,q.cons _,r.trans (rank_no b _ h).symm,t⟩

theorem filtered_compact {lit : Mem Bool}
    (h : Phys.Bands.Compact n lit z.tape) (b : Mem Bool) :
    Phys.Bands.Compact n lit (z.trim b) := by
  obtain ⟨L,xs,⟨h,w⟩,m,y⟩ := h
  have p : xs.length = z.depth := h.symm
  obtain ⟨ys,q,r,t⟩ := filtered b p.le w
  rw [p] at r
  exact ⟨L,ys,⟨r.symm,t⟩,m.sub (q.map _),fun a h => y _ ((q.map _).subset h)⟩

theorem Ready.monitored (e : Ready z r c d I θ π τ Q A₀)
    (w : Phys.Bands.Compact n z.bits z.tape) : Organized n z :=
  e.organized fun _ h => (w.live h).2

theorem Ready.wide (e : Ready z r c d I θ π τ Q A₀)
    (w : Phys.Bands.Compact n z.bits z.tape) (g : vertices I) :
    ¬Tiny (tree d I g).zone := by
  have k : Peel.zone n z.tape g.val = (tree d I g).zone :=
    Set.ext fun _ => e.name g.property
  obtain ⟨L,xs,⟨b,m⟩,_,t⟩ := w
  obtain ⟨p,q,h⟩ := Phys.Bands.first_rank m ((e.queries.narrow _ g.property).trans_eq b)
  rw [← k,q.area]
  exact t _ h

theorem Ready.collected (e : Ready z r c d I θ π τ Q A₀)
    (w : Phys.Bands.Compact n z.bits z.tape) :
    Phys.Bands.Compact n z.bits (z.activeTape r) ∧
    Phys.Bands.Compact n z.bits (z.coldTape r) :=
  ⟨filtered_compact w _,filtered_compact w _⟩

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
