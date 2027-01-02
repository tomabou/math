import NR53.LeadCell
import NR53.RestitchPass
import NR53.CableOutput
import NR53.CableStored

/-! For consecutive projected records, the stored heads of all axes in the lower support point to the same lower pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}

section
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}
open Spin

theorem FollowsAt.from_below (u : FollowsAt x n (o+1))
    (r : (x.flags o).1 = k.val) (t : (x.flags (o+1)).1 = j.val)
    (h : Selected x n o k) (w : IndexStack.wide k {i | Selected x n o i})
    (v : ∀ i, Selected x n o i → Selected x n (o+1) i)
    (g : ∀ i, Selected x n (o+1) i → rowBits n x.rows i = true → Selected x n o i) :
    Bands.linked (rowBits n x.rows) k j := by
  refine u _ _ t _ h w v ?_ g
  intro i e
  have s : (x.flags o).2.2.2.2 i.val = true := e
  change (x.write i.val o _).1 = k.val
  simp [File.write,s,r]

end

/-! A projected scan gives the directed relation between consecutive pins in the original coordinates. Auxiliary axes can be removed before this comparison. -/
section
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
variable {Z W : List (Fin n)} {cut len : ℕ → ℕ} {cnt : ℕ} {b : Bool}
  {A : Form F (Fin n → F)} {Y : Postorder.Job F} {u : Fin n ≃ Fin Y.width}
  {lag : Grid ℤ}

def sideAt (Z : List (Fin n)) (s : Fin n → ℤ) := onSide {i | i ∈ Z} s

structure Traced (σ : Session F (Fin n)) (s : Fin n → ℤ) (Z : List (Fin n))
    (x : Refill.File F) (e : Fin m ↪ Fin n) (L : Set (Fin n)) : Prop where
  room : L ⊆ Set.range e
  count : x.count = σ.arg.1.1
  paint : ∀ i, e i ∈ L → tones m x.rows i = sideAt Z s (e i)
  step : ∀ o < σ.arg.1.1, ∃ a, Pass x σ e L o a
  follows : ∀ o < x.count, FollowsAt x m o

def Directed (c : Fin n → ℤ) (i j : Fin n) := i = j ∨ c i = 1 ∧ c j = -1

theorem Directed.trans {c : Fin n → ℤ} {u : Fin n}
    (x : Directed c i j) (y : Directed c j u) : Directed c i u := by
  rcases x with rfl|⟨d,f⟩
  · exact y
  rcases y with rfl|⟨p,_⟩
  · exact .inr ⟨d,f⟩
  omega

theorem Traced.edge (t : Traced σ s Z x e L) (w : o+1 < σ.arg.1.1)
    (v : Replace.Adaptive.many σ.arg.1.2.1 (σ.arg.1.2.2.1 o) = true)
    (sub : ∀ i, σ.group o i → σ.group (o+1) i)
    (r : ∀ i, σ.group (o+1) i → sideAt Z s i = 1 → σ.group o i)
    (a : σ.address o = (σ.axes i).val)
    (b : σ.address (o+1) = (σ.axes j).val) : Directed (sideAt Z s) i j := by
  obtain ⟨k,f⟩ := t.step o (by omega)
  obtain ⟨l,g⟩ := t.step (o+1) w
  have p := σ.axes.injective (Fin.ext (a.symm.trans f.old))
  have q := σ.axes.injective (Fin.ext (b.symm.trans g.old))
  subst i j
  have h := t.follows _ (w.trans_eq t.count.symm)
  have c := h.from_below f.pin g.pin f.held ((f.count t.room).mp v)
    (fun i y => (g.area _).mpr (sub _ ((f.area i).mp y))) (fun i y b =>
      (f.area i).mpr (r _ ((g.area _).mp y) (by
        rw [← t.paint _ (g.inner _ ((g.area _).mp y)),tones,signs,ite_eq_left b])))
  rcases c with d|⟨d,z⟩
  · exact .inl (congrArg e d)
  right
  rw [← t.paint _ (f.inner _ ((f.area _).mp f.held)),
    ← t.paint _ (g.inner _ ((g.area _).mp g.held))]
  simp [tones,signs,d,z]

end

end NR53.Branched.Restitch
