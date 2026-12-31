import NR53.PetrelReadyLoad
import NR53.PetrelTopSelection

/-! Only the masks change. Preserve every recorded cell and assign the singleton order to the actual removed subset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
open NR53.Branched.Rescan.Period
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
variable {J : Finset (Fin x.width)} {δ : ℝ}
open Rescan.Period.Mark Ordinary Recovery.Extract Substitute.Pool
variable {I : Type*} {T : I → ℝ} {m n : ℕ} {d : Addr} {l : Answer}
  {v : Recovery.Extract.Readout F} {e : ↥(chosen n l.2) → Fin x.width}

theorem Ready.fill (a : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (j : ∀ i, d.2.2 i.val.val = (e i).val)
    (h : ∀ i, e i ∉ c.zone)
    (u : chosenAxes (atoms m x.width (route m x.width d x.owner))
      (chosen (m+x.width) v.1.2.2.2) ⊆ c.zone) :
    Ready (attach x m n d l v) r c root ρ π p s P₀ A₀ A
      (chosenAxes (atoms m x.width (route m x.width d x.owner))
        (chosen (m+x.width) v.1.2.2.2)) (Rescan.Period.singles (removed e (chosen n v.2.2))) := by
  refine ⟨a.tape,a.length,a.uniform,a.direct,a.openAt,a.values,a.fees,a.names,a.virtual,
    fun i => Mark.axes (m:=m) (route m x.width d x.owner) v.1.2.2.2 i,unit_spec j _,singles_nodup _,?_,u,a.fixed,a.labels,a.leaves,a.lasting⟩
  intro i t
  obtain ⟨y,_,w⟩ := removed_iff.mp (singles_mem.mp t)
  exact w ▸ h y

/-! A residual from the charged lower search is a valid input to the exposed principal pivot. The witnesses refer to the actual masks. -/
section
open Wedge.Recover
variable {U G : Type} {D : Skew.Family F (Fin x.width) U} {R : Hubs D G} {S : Set G}
  {t₁ : Rescan.Period.Palette x.width m} {k : ℕ} {task : NR53.Interval.Request F}
  {Q : G → Tagged F (Fin x.width) (Fin (m+x.width))} {σ : Fin x.width → ℤ}

def chosenSet (x : Wave F) (m : ℕ) (d : Addr) (v : Recovery.Extract.Readout F) :=
  chosenAxes (atoms m x.width (route m x.width d x.owner))
    (chosen (m+x.width) v.1.2.2.2)

structure Requesting (x : Wave F) (r : Bool) (c : Upper (Fin x.width))
    (root ρ : Fin x.width → Fin x.width) (π p : Fin x.width → ℤ) (s : Fin x.width → Bool)
    (P₀ : FamilyOut F (Fin x.width))
    (A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F))
    (A : Form F (Fin x.width → F)) (Δ : Set (Fin x.width)) (J : Finset (Fin x.width)) : Prop where
  ready : Ready x r c root ρ π p s P₀ A₀ A Δ (Rescan.Period.singles J)
  scope : ∀ i ∉ c.zone, root i = i
  chosen : Picked P₀ p A J Δ c.zone A₀

theorem Ready.feed [Fintype U] (a : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (away : ∀ i ∉ c.zone, root i = i)
    (j : ∀ i, d.2.2 i.val.val = (e i).val)
    (h : ∀ i, e i ∉ c.zone)
    (u : Residual k task (m+x.width) n l R S e p σ A Q t₁.keys.fee v)
    (z : Parallel P₀ (Join (fun k => forget (Q k)) S))
    (w : Explains (atoms m x.width (route m x.width d x.owner)) c.zone A₀ (Use Q S)) :
    Requesting (attach x m n d l v) r c root ρ π p s P₀ A₀ A
      (chosenSet x m d v) (removed e (chosen n v.2.2)) := by
  obtain ⟨sub,pick⟩ := Stock.selection u z w
  exact ⟨a.fill j h sub,away,pick⟩

end

end NR53.Branched.UpperFile.Wave
