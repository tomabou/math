import NR53.RestitchSetup

/-! All non-dummy representatives of the converted cabinet have addresses in the reconstructed stack. No external assignment of positions is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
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
namespace Supports
variable (a : Supports A w L J S l τ y α q P₀ A₀ H)
include a

theorem slots (priority : Restitch.Priority y.1 n) :
    let z := start (convert y).1 0
    Readable (ticket τ)
      (IndexStack.memory (Restitch.rebuild y.1 p y.2.1.1) (small n y.1.rows) (Front.paint n z.1.1))
      z (dummyRow τ) := by
  obtain ⟨f,G,u⟩ := a.full
  obtain ⟨g,Q,b⟩ := a.station priority
  have agree (i) (m : i ∈ α.zone) : g i = f i :=
    (b.live m).pin.symm.trans (u.live i).pin
  intro z j h t
  have y₀ : currentPin n z = f := (u.reading (v:=y.2.1) a.marks a.uniform).1
  rw [y₀] at h
  have w : j ∈ α.zone := by
    rw [a.area,u.active_iff,h]
    exact t
  have c : j ∈ centers g α.zone := ⟨w,(agree j w).trans h⟩
  have e : {i | currentPin n z i = j} = Reader.part g j := by
    rw [y₀]
    ext i
    constructor
    · intro r
      have m : i ∈ α.zone := by
        rw [a.area,u.active_iff,show f i = j from r]
        exact t
      exact (agree i m).trans r
    exact fun r => (agree i (b.split.closed c r)).symm.trans r
  refine ⟨Q j,?_⟩
  rw [e]
  change Badge _ (IndexStack.memory _ _ (Front.paint n (start (depot y.1 y.2.1 y.2.2) 0).1.1))
    (Front.paint n (start (depot y.1 y.2.1 y.2.2) 0).1.1) (evalAt n y.1.fees)
    (piles n (start (depot y.1 y.2.1 y.2.2) 0)) _ _ _
  rw [paint,u.price,u.decode]
  exact (b.part _ c).badge

theorem kept (priority : Restitch.Priority y.1 n) :
    Indexed τ (convert y).1 (Restitch.rebuild y.1 p y.2.1.1) := by
  obtain ⟨f,G,u⟩ := a.full
  have t := (u.slim a.marks a.uniform a.listed).1
  change LeanAt y.1.width (start (convert y).1 0) at t
  rw [a.size] at t
  exact ⟨Restitch.positive _ _ _ _,t,a.sizes.1,a.sizes.2,a.slots priority⟩

theorem resume (priority : Restitch.Priority y.1 n) :
    Branched.Full A w L J S l (convert y) (Restitch.rebuild y.1 p y.2.1.1) :=
  a.indexed (a.kept priority)

end Supports

end NR53.Branched.Restart
