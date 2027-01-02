import NR53.RedstartOutput
import NR53.GateFamily

/-! Issue the directory on the untrimmed cabinet and run the command on zero-slack contacts. The two hub structures have definitionally identical names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}

variable {M : ℕ}
open Packing
open Ordinary NR53.Interval
variable {b : Answer} {opt : ℕ × ℕ × Bool} {f : Mem ℕ}
  {g : Fin n → Prop} {u₀ : Fin n → Fin n} {k₀ : ℕ}
  {machine : Recovery.Extract.Machine F k₀ δ}
variable [Fintype U] {e : ↥(chosen r b.2) → Fin n}
open Recovery.Extract

theorem Present.lit (j : c.Present x R γ D m N) :
    c.Present x (startHubs R x.1.1) γ D m N :=
  ⟨j.size,j.tags,j.depth,j.room,j.tags_fit,j.width,j.side,j.depth_valid,j.thin⟩

theorem Multiple.lit (w : Multiple δ p₀ H N D c x t₁ γ R S Q₀) :
    Multiple δ p₀ H N D c x t₁ γ (startHubs R x.1.1) S Q₀ :=
  ⟨w.odd,w.data,w.answer⟩

set_option maxHeartbeats 500000 in
theorem tight (v : Entrance (startHubs R x.1.1) x g u₀ r b e f opt)
    (j : c.Present x R (columns n x) D m N) (y : Stacked R x pieces)
    (d : D+1 ≤ c.bound) (q : c.ReadyOn x t₁ (columns n x) R (others R g) H D)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (z : Engine F k₀ δ) :
    let l := start c x D r b f opt
    let t := z.code.run l
    ∃ Q, Multiple δ z.machine.small H N D c x t₁ (columns n x) R (others R g) Q ∧
      Residual k₀ (Packing.dispatch (order l)) (m+n) r b (startHubs R x.1.1) (others R g) e
        (axisPrice n x) (Front.paint n x.1.1) (matrixForm D₀.form) Q t₁.keys.fee t.1 ∧
      z.paid (smallFee δ H N) (rowCount (columns n x)) N D (13*n) l := by
  obtain ⟨Q,w⟩ := issue_all j y q
    (show Service δ z.machine.small z.machine.smallC (Front.paint n x.1.1) (columns n x)
      from ⟨de,sub,z.machine.handles,color _ _,oddColor _ _⟩)
  have w' : Multiple δ z.machine.small H N D c x t₁ (columns n x)
      (startHubs R x.1.1) (others (startHubs R x.1.1) g) Q := w.lit
  obtain ⟨s,t⟩ := w'.dispatch (machine:=z.machine) v j.lit d y.root.priced kp de
  obtain ⟨o,h⟩ := z.use (l:=start c x D r b f opt)
    (j.loaded (r:=r) (b:=b) (f:=f) (opt:=opt) y).1
  refine ⟨Q,w,?_,_,?_,h⟩
  · rw [o];exact s
  · rw [o];exact t

end NR53.Branched.Rescan.Period.Stock
