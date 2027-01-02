import NR53.GroupSites
import NR53.RecoverShot

/-! Regularity of the selected two-terminal minor is enough for all substitution invariants. Unselected tips remain present at their physical addresses. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Hubs Wedge Wedge.Recover Substitute.Pool
namespace Groups
variable {F H U : Type} [Field F] {N p : ℕ} {x : Deck}
  {D : Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {P s : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
open Pins
variable {z d : Fin N → F} {m : Grid F} [Fintype U] {G : R.Resolution} {k : H}
  {C : Labels.Return F → Prop} {pin : Fin N}

section

omit [Fintype U] in
theorem Typed.two (a : Typed x R S P s) (b : x.1 = N+2) (t : Wedge.confined R S T)
    (u : (R.inputRow d).success z T)
    (v : ∀ i, x.used (idAt i) = true ↔ i ∈ Force.actual (Set.range (R.port T)))
    (f : RegionFit x R S (Force.build D.B d z) m) :
    Two x (targets R T P s Q) (tips R T) m D.B d z := by
  obtain ⟨l,e⟩ := Force.success.mp u
  have n : Function.Injective (R.port T) := l
  have g := a.real t v
  refine ⟨a.sites t n (fun i y _ => (v (.inr i)).mp y),b,?_,?_,?_,inj n,?_,D.form,
    fun i j h r => f.zero i (g i h) j (g j r),fun i j h r => f.grid i (g i h) j (g j r)⟩
  · rw [← Bool.not_eq_true]
    intro e; have := a.gate _ (by omega) e; omega
  · rw [← Bool.not_eq_true]
    intro e; have := a.gate _ (by omega) e; omega
  · rw [range]; exact v
  · rw [range]; exact e

theorem available {w b : ℤ} (h : G.full k) (f : G.row k pin ≠ 0)
    (q : Query P s pin {i | G.together k (R.ofAxis i)} w b z) :
    ∃ T, Wedge.confined (R.inputRow (G.row k)) {j | G.together k j} T ∧
      (R.inputRow (G.row k)).success z T := by
  classical
  let Y := univ.filter (fun i => G.together k (R.tag i))
  have v (i) : i ∈ Y ↔ G.together k (R.tag i) := by simp [Y]
  obtain ⟨T,t,r⟩ := virtual h f q Y v
  exact ⟨T,fun i a => (v i).mp (t a),r⟩

end

/-! A successful sparse test and an original price table yield an exact internal recovery job for the named child families. -/
section
variable [DecidableEq F] {A : Form F (Fin N → F)} {b : Fin N → F}

def claim (G : R.Resolution) (k : H) (pin : Fin N) (b : Fin N → F)
    (A : Form F (Fin N → F)) (Q : H → Tagged F (Fin N) (Fin p)) (z : Fin N → F)
    (v : Labels.Return F) :=
  Shot (mount G k pin b A Q (chosen p v.2.2)) pin z v.1 (atN N v.2.1)

theorem Typed.job (a : Typed x R {j | G.together k j} P s) (l : x.1 = N+2)
    (t : Wedge.confined R {j | G.together k j} T)
    (u : (R.inputRow (G.row k)).success z T)
    (v : ∀ i, x.used (idAt i) = true ↔ i ∈ Force.actual (Set.range (R.port T)))
    (f : RegionFit x R {j | G.together k j} (Force.build D.B (G.row k) z) m)
    (zero : z pin = 0)
    (blank : ∀ j, G.together k j → Q j ∅ 0 0 1 1) :
    Pins.Job x (targets R T P s Q) (tips R T) m p pin.val (claim G k pin b A Q z) := by
  classical
  have h := a.two (Q:=Q) l t u v f
  have g : Function.Injective (R.port T) := u.inj
  refine h.job (tag:=fun i : ↥T => R.tag i) (Q:=Q) (A:=A) (b:=b) ?_
    (distinct_tag g) (fun i => t i i.property) zero (fun _ _ => rfl) (fun _ => id)
  intro i
  have e : chosen p Substitute.Pool.noneChosen = ∅ := by ext; simp [Substitute.Pool.noneChosen]
  change Q _ (chosen p Substitute.Pool.noneChosen) 0 0 1 1
  rw [e]
  exact blank _ (t _ i.property)

end

end Groups

end NR53.Recovery
