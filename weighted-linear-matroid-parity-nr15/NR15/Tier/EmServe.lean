import NR15.Tier.EkInstall
import NR15.Tier.ElLayer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

open Substitute Substitute.Pool Wedge Wedge.Recover Recovery.Labels
variable {n p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
  {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
  {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {Q : H → Tagged F (Fin n) (Fin p)}
  {Z : Region} {d : H → Option Z.H} {b₀ : H → Set (Fin p)} {cost : Fin p → ℤ}
  {ρ z : Fin n → F} {c e : ℤ} {A : Form F (Fin n → F)}
open scoped Classical

variable [Fintype U]

set_option maxHeartbeats 850000 in
theorem Scan.serve (h : Scan R S pin π σ Q ρ Z d key C g w)
    (data : page (route a) = storeSeed (seed n key pin.val C g w l))
    (mass : initial a = Z.m) (lim : p ≤ Z.N) (names : count a = p) (active : branch a = true)
    (q : Query π σ pin {i | R.ofAxis i ∈ S} c e (atN n (route a).2))
    (yes : ∃ T, Wedge.confined R S T ∧ (R.inputRow ρ).success (atN n (route a).2) T)
    (next : ∀ j ∈ S, Double.Supplies (Q j) (R.hub j) {i | R.ofAxis i = j} π σ
      (l (R.hub j).val) ((d j).map Z.atNode) Z.m (arrive a).1.2.2) :
    Double.Serves a Z (responseTo (onSet R S ρ pin z A Q) pin (route a).2) := by
  have out := parse data
  have nn : Book.size (arrive a) = n := congrArg (fun p => p.1.1) out
  subst n p
  obtain ⟨t,u,r,s,b⟩ := h.read
  obtain ⟨block,cost,prices,dis⟩ := h.prices
  have eq : Book.link (arrive a) = l := congrArg (fun p => p.2.2.2.2.2) out
  have bud := budgeted t b (a:=arrive a) out (h.links.tabulate (Board.cards _) t) mass lim active
  refine Double.install (R:=R) (S:=S) (ρ:=ρ) (pin:=pin) (π:=π) (σ:=σ)
    (A:=A) (Q:=Q) (v:=z) bud ?_ ?_ yes q prices dis h.small h.zero ?_ ?_
  · have R' : Ready (baseOf _ key C) (R.inputRow ρ) S :=
      ⟨t.index,t.owner,t.live,t.small,t.tip⟩
    rw [show page (arrive a) = _ from out]
    exact R'.shared u
  · have eq₁ := congrArg (fun y : Page F => y.2.2.2.1) out
    change sheet (arrive a) = _ at eq₁
    rw [eq₁]
    exact (baseOf _ key C).cards.typed t r s
  · intro j y
    refine ⟨h.star _ y,?_⟩
    erw [refOf_tip (Z:=Z) (d:=d) y,eq]
    have ma : initial (arrive a) = Z.m := mass
    rw [ma]
    exact next _ y
  exact congrArg (fun y : Page F => y.1.2.1) out

end NR53.Packing

