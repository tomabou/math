import FastLDMI.Tier.Trial.Applied
import FastLDMI.Tier.Trial.Compile
import FastLDMI.Adapt

/-! # All physical rows in one metered P3 call -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}

def requests (B C ε : ℝ) (N k r u M : ℕ) : Adapt.Mode → ℕ
  | .short => Odd.service B C ε N*N*(k+1+2*M*r)
  | .dense => Odd.service B C ε N*N*((k+1+r)*u)

def cost (B C ε : ℝ) (N m k r u M : ℕ) (mode : Adapt.Mode) :=
  448*(m+1)^2+requests B C ε N k r u M mode

def Tests (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) :=
  ∀ i, ∃ A J b, Applied e F X i A ∧
    Shows (A * graph (restricted e (F i) D) 0) J ∧
    Single (e (F i).item.hub) J b

section
omit [Fintype V]

theorem Tests.lines (a : Tests e F G₀ D₀) : Lines e F G₀ D₀ := by
  intro i
  obtain ⟨_,_,_,w,o,j⟩ := a i
  exact w.kernel (contained _ _ _) o j

theorem Tests.nonzero (a : Tests e F G₀ D₀) (w : Answers e F G₀ D₀ W₀) :
    Adapt.Nonzero W₀ := by
  intro i
  obtain ⟨_,_,_,b,_⟩ := a i
  exact b.nonzero w

variable [DecidableEq K]

def solve (g : Kernels) (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) := do
  let p ← compile e F X D
  let s ← ref g.wide
  let d ← ref g.menu
  let y ← invoke (Odd.forest s d p)
  project e F y

theorem kernel (z : Realizes g ε S₀ T₀ B₀ C₀) (p : Alt (Pending.decode G₀))
    (d : Ordered F) (r : Lines e F G₀ D₀) (w : GridSize m k+2 ≤ N) (a : N ≤ M₀^2)
    (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    let t := questions e F G₀ D₀
    let j := Odd.forest g.wide g.menu t
    t.Gives j.value ∧ j.cost ≤
      requests B₀ C₀ ε N k (D₀.card+(mandatory F k).card) u₀ M₀ mode := by
  have l := covers e F G₀ D₀
  have f := family p d r
  have h : k ≤ N := by unfold GridSize at w; omega
  have c : (Schur.mask (top F D₀)).card = D₀.card+(mandatory F k).card := marks_card .. 
  cases mode with
  | short =>
    have t := Odd.forest_thin z f h w _ l a
    rw [c] at t; exact t
  | dense =>
    have t := Odd.forest_wide z f h w _ l b
    rw [c] at t; exact t

theorem solve_spec (z : Realizes g ε S₀ T₀ B₀ C₀) (p : Alt (Pending.decode G₀))
    (d : Ordered F) (r : Tests e F G₀ D₀) (h : k ≤ m) (w : GridSize m k+2 ≤ N)
    (a : N ≤ M₀^2) (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    let y := solve g e F G₀ D₀
    Answers e F G₀ D₀ y.val ∧
      y.time ≤ cost B₀ C₀ ε N m k (D₀.card+(mandatory F k).card) u₀ M₀ mode := by
  obtain ⟨t,l⟩ := kernel z p d r.lines w a b mode
  simp only [solve,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,compile_val,
    project_val,cost]
  refine ⟨answers p t,?_⟩
  have q := compile_time e F G₀ D₀ h
  have j := project_time e F (Odd.forest g.wide g.menu (questions e F G₀ D₀)).value h
  linarith [show 0 < (m+1)^2 by positivity]

end

end
end FastLDMI.Tier.Trial
