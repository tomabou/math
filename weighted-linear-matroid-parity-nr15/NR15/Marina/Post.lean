import NR15.Marina.Import
import NR15.Flag.GaugeSides
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marina

open NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

open NR53.Front NR53.Branched.Reduce NR53.Branched.Reduce.Peel
variable [DecidableEq F] {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {w : Fin p → ℤ} {L : Prices r h}
  {α : Spin.Structure (Fin n)} {m₀ : Bool} {t : Replace.Packet F}
  {D₀ : Marks F} {q₀ : Fin n → ℤ} {E : Chart.Change F p}
  {t₀ : Reduce.Peel.State F}



open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew
variable {τ : Reprice.Task (Ordinary.Name p S) n} {z₀ : Cabinet F}
  {c : Fin p → ℤ} {o k : ℕ} {I : Type*}

open NR53.Branched.Restart NR53.Substitute.Pool
variable [NeZero n] {x₁ : Tableau F} {newer : Mem Bool} {π : Fin n → ℤ}
abbrev finish (p n : ℕ) (v : Addr) (l : Ordinary.Answer) (z : Cabinet F) (x : Tableau F) (M : Chart.Marks F) :=
  Chart.update p n v l.1 (slips z) x.2 M

theorem final_marks (b : Receipt τ A (markedCost c (chosen p newer)) L J l v d k z₀ x₁)
    (a₁ : Branched.Filed τ C π z)
    (r₁ : Restart.Colors τ x) (e : readColors n x = rowBits n d)
    (h : Recorded A J (Branched.layout τ) x₁ D₀)
    (i : Oriented J v x) :
    let y := Branched.sheet r p z v l l x
    let y' := Feed.result y (pressed n z₀ x₁)
    Tracks A J S y'.1 (finish p n v l z₀ x₁ D₀) ∧ Sides J y'.1 := by
  intro y y'
  let t := batch n d p 0 v newer newer z₀ x₁
  have w := b.finished (newer:=newer)
  have u := recorded (Bar.received b w.2.2) h b.holds
  have g := b.tint.trans e.symm
  have s : Feed.Position y t (Branched.layout τ) :=
    Feed.position a₁ b.holds.names b.holds.mask r₁ (fun i => congrFun g i)
  obtain ⟨f,j,_⟩ := s.seat
  let R := Feed.receive y (pressed n z₀ x₁)
  constructor
  · apply Feed.tracks_result
    exact u.locate (X:=R) w.1.holds j
  apply Feed.sides_result
  apply Locates.side (X:=R) j
  intro i₀
  change x₁.1.2.1 (v.1 i₀.val) = true ↔ _
  have h₀ := i i₀
  rw [b.holds.names.tip] at h₀ ⊢
  exact (congrArg (fun a : Bool => a = true) (congrFun g ((Branched.layout τ).leg (i₀,false)))).to_iff.trans h₀

end NR15.Marina
