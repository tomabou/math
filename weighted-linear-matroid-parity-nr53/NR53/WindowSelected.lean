import NR53.WindowExit
import NR53.QueryQuote

/-! The committed move starts on the original rectangle with an updated price vector and no trial rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {base : Mem ℕ} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

theorem prepared_start (a : Ready A w J S L z) (u : Stored z v) (l : 0 < M)
    (e : Preferred z base (2*M)) :
    Extra.Prepared (axes z) (start z M) (v,base) := by
  obtain ⟨n,U,H,i,j,D,R,P,f,m,g,c⟩ := a
  have q := u.grid
  have o := u.order
  have b := u.depth
  unfold Preferred axes at e
  unfold anchored at o
  rw [axes,c.length] at q b ⊢
  rw [c.length] at o e
  obtain ⟨A₀,r₀,C₀,m₀,y,x⟩ := q
  rw [(printed c.stack.root.data).1,(printed c.stack.root.data).2] at y
  refine ⟨U,H,i,D,R,P,A₀,r₀,C₀,m₀,c.stacked M,o,⟨?_,b,e⟩,y,⟨?_,x.value⟩⟩
  · change 0 < 2*M;omega
  intro k
  exact (x.source k).trans (c.stack.root.data.input k)

theorem Setup.commit {v : RankedGrid F} (a : Setup x v K₀ N₀ s₀) (l : Bounded x)
    (e : Preferred x.2 v.2 (2*extent x)) :
    Extra.Prepared (axes x.2) (Events.commit x) v := by
  obtain ⟨p,h,A,w,J,S,L,y,k⟩ := a.valid
  let b := uplift x.1.1.1 (order x)
  have z := y.adjust (L':={L with price := fun i => L.price i - (b i.val:ℤ)})
    (b:=b) k (fun _ => rfl)
  exact prepared_start z a.stored.change l.pos (e.change y k)

theorem commit_area (x : Job F) :
    aspect (conclude (Events.commit x)).1.1.1.1 ≤ work x := by
  unfold aspect
  rw [final_dims]
  exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ ((axes x.2:ℝ)+1)*((x.1.1.1:ℝ)+1))).trans (box (plain x)).1

end Window

end NR53.Branched
