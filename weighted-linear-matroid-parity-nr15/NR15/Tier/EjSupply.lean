import NR15.Tier.EhVisit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {T : Finset U} {ref : ℕ → Option z.H}


def Supplies {n p : ℕ} (Q : Tagged F (Fin n) (Fin p)) (j : Fin n) (L : Set (Fin n))
    (π σ : Fin n → ℤ) (r : Pointer) (Y : Option Region) (m : ℕ) (B : Book F) :=
  ∀ (v : Mem F) c b, Query π σ j L c b (atN n v) →
    let a : Argument F := (((m,p),r,B),v)
    match Y with
    | none => branch a = false ∧ responseTo Q j v (tip a)
    | some z => Serves a z (responseTo Q j v)

theorem supplies_tip {n m : ℕ} {Q : Tagged F (Fin n) (Fin n)} {i : Fin n}
    {L : Set (Fin n)} {ρ τ : Fin n → ℤ} {B : Book F} (t : Starred Q i L) :
    Supplies Q i L ρ τ (false,i.val,0) none m B := by
  intro v c b q
  exact ⟨rfl,terminal_shot rfl rfl t q⟩

def Children (a : Argument F) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (S : Set H) (π σ : Fin (size a) → ℤ)
    (Q : H → Tagged F (Fin (size a)) (Fin (count a))) (z : Region) (ref : ℕ → Option z.H) :=
  ∀ u, R.tag u ∈ S →
    Realizes π σ (forget (Q (R.tag u))) (stars F (R.hub (R.tag u)) (group R (R.tag u))) ∧
    Supplies (Q (R.tag u)) (R.hub (R.tag u)) (group R (R.tag u)) π σ
      (link a (R.hub (R.tag u)).val) ((ref (R.tip u).val).map z.atNode) (initial a) a.1.2.2

theorem connected {r : Visit F} {L : Set (Visit F)}
    {D : Skew.Family F (Fin (size (arrive r.arg))) U} {R : Hubs D H}
    {π σ : Fin (size (arrive r.arg)) → ℤ}
    {Q : H → Tagged F (Fin (size (arrive r.arg))) (Fin (count (arrive r.arg)))}
    (s : registry F ⊆ L) (v : r ∈ L)
    (h : Children (arrive r.arg) R S π σ Q r.region r.links)
    (t : Wedge.confined R S T) :
    Coupled (directory L) ⟨r,v⟩ (targets R T π σ Q) (tips R T) := by
  intro k b q
  obtain ⟨u,h⟩ := h k.val (t _ k.property)
  have e := h b _ _ q
  dsimp only [directory,tips]
  dsimp only at e
  cases m : r.links (R.tip k.val).val with
  | none =>
    rw [m] at e
    exact ⟨e.1,Pins.from_shot q e.2 u (fun _ => rfl)⟩
  | some j =>
    rw [m] at e
    obtain ⟨i,c,g,l⟩ := Serves.found e s
    exact ⟨i,c,g,fun y d => Pins.from_shot q (l y d) u (fun _ => rfl)⟩

end NR53.Recovery.Book.Double

