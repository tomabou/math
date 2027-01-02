import NR53.BookPromote

/-! A proof local to a branch does not mention the callers. Convert it to the precise record addresses used by the recovery code. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {u : U} {T : Finset U} {w : Directory F J} {z : Region} {ref : ℕ → Option z.H}

theorem Access.handles (p : Realizes π σ (forget (Q (R.tag u)))
      (stars F (R.hub (R.tag u)) (group R (R.tag u))))
    (t : Access (Q (R.tag u)) (R.hub (R.tag u)) (group R (R.tag u)) π σ
      (link a (R.hub (R.tag u)).val) ((ref (R.tip u).val).map z.atNode) (initial a) a.1.2.2) :
    Handles (atlas F) a z ref R π σ Q u := by
  unfold Handles
  generalize ref (R.tip u).val = j at *
  cases j
  · obtain ⟨m,i,l,r,y⟩ := t
    have e := r (R.tip u) rfl (R.diff u)
    subst i
    exact ⟨m,l,r,y,p⟩
  exact descent p (fun _ q => t _ _ _ q)

theorem at_top (h : ∀ i, σ i % 2 = 1)
    (n : ∀ k ∈ S, Realizes π σ (forget (Q k)) (stars F (R.hub k) (group R k)))
    (t : ∀ u, R.tag u ∈ S → Access (Q (R.tag u)) (R.hub (R.tag u)) (group R (R.tag u)) π σ
      (link a (R.hub (R.tag u)).val) ((ref (R.tip u).val).map z.atNode) (initial a) a.1.2.2) :
    Edges (atlas F) a z ref R S π σ Q := by
  exact ⟨h,fun u e => Access.handles (n _ e) (t _ e)⟩

end

/-! A child chosen in a successful minor will only be queried in the orientation of the chosen tip. -/
section
open Skew Skew.Hubs Wedge Wedge.Recover
variable {N p m : ℕ} {M : Set (Fin N)} {j i : Fin N}
  {A : Tagged F (Fin N) (Fin p)} {π σ : Fin N → ℤ}
  {x : Pointer} {Y : Option Region} {B : Book F} {z : Region}

def AtSign (A : Tagged F (Fin N) (Fin p)) (j : Fin N) (M : Set (Fin N))
    (π σ : Fin N → ℤ) (x : Pointer) (Y : Option Region) (m : ℕ) (B : Book F) (b : ℤ) :=
  match Y with
  | none => ∃ (r : Fin p) (i : Fin N),
    x = (false,r.val,i.val) ∧ (∀ k ∈ M, k ≠ j → k = i) ∧ Direct A r M
  | some z => ∀ (v : Mem F) c, Query π σ j M c b (atN N v) →
    Serves (((m,p),x,B),v) z (responseTo A j v)

theorem Access.at_sign (h : Access A j M π σ x Y m B) (b : ℤ) :
    AtSign A j M π σ x Y m B b := by
  cases Y
  · exact h
  exact fun _ _ q => h _ _ _ q

open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {u : U} {T : Finset U} {w : Directory F J} {z : Region} {ref : ℕ → Option z.H}

theorem AtSign.handles (p : Realizes π σ (forget (Q (R.tag u)))
      (stars F (R.hub (R.tag u)) (group R (R.tag u))))
    (t : AtSign (Q (R.tag u)) (R.hub (R.tag u)) (group R (R.tag u)) π σ
      (link a (R.hub (R.tag u)).val) ((ref (R.tip u).val).map z.atNode) (initial a) a.1.2.2 (σ (R.tip u))) :
    Handles (atlas F) a z ref R π σ Q u := by
  unfold Handles
  generalize ref (R.tip u).val = j at *
  cases j
  · obtain ⟨m,i,l,r,y⟩ := t
    have e := r (R.tip u) rfl (R.diff u)
    subst i
    exact ⟨m,l,r,y,p⟩
  exact descent p (fun _ q => t _ _ q)

end

end Book

end NR53.Recovery
