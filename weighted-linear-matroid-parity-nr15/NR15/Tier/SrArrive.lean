import NR15.Tier.SrJourney
import NR53.TieLabQuotes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}

theorem arrive (a : Launch pivot price delay K arm G R z P)
    (h : Joined pivot price delay times color arm K) (j : Walk R z P y)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G (adjusted pivot delay K arm)) M)
    (u : Pulls G M W) (v : Preserves G color (shade n z))
    (b : Seen s z k (adjusted pivot delay K arm) G (center pivot arm) probe) :
    ∃ G' N s' l, Exit pivot price delay K arm color z y A root W N G' ∧
      Seen s' y k (adjusted pivot delay K arm) G' (center pivot arm) probe ∧ Trace s s' l := by
  obtain ⟨G',N,s',l,e,b',c,y',l',b₁,b₂⟩ := walk j a.frame h.separated h.initial q u v b
  rw [zero_add] at e b'
  obtain ⟨k',r⟩ := e.control h.separated h.initial
  obtain ⟨m,n,p,_⟩ := h.outlet k' a.limit b' r
  exact ⟨G',N,s',l,⟨l',c,r,y',n,m,pivot_side h y',a.spent h j,p⟩,b₁,b₂⟩

end NR15.Small.Screen

