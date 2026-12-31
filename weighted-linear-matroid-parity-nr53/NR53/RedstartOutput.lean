import NR53.RedstartSurface
import NR53.KiteRate

/-! Certificate for the recovery and ordinary machine on the newly built directory. All tag families may depend on the physical instance but the code is fixed. -/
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

theorem Multiple.dispatch (l : Multiple δ machine.small H N D c x t₁
      (columns n x) R (others R g) Q₀)
    (v : Entrance R x g u₀ r b e f opt)
    (j : c.Present x R (columns n x) D m N) (d : D+1 ≤ c.bound)
    (a : Wedge.Compatible (axisPrice n x) (Front.paint n x.1.1) Ω (matrixForm D₀.form))
    (kp : 0 < k₀) (de : 0 < δ) :
    let l := order (start c x D r b f opt)
    let z := machine.code.run l
    Extract.Residual k₀ (Packing.dispatch l) (m+n) r b R (others R g) e
      (axisPrice n x) (Front.paint n x.1.1) Ω Q₀ t₁.keys.fee z.1 ∧
    issuedCost machine (smallFee δ H N) (rowCount (columns n x)) N D (13*n) l z := by
  have u := rowCount_le (columns n x)
  have t := l.supplied de j (rowCount_pos v.pos v.sides)
    (u.trans j.runtime.range.2.1) d (u.trans j.room) le_rfl (marks n x)
  have w := v.legal j
  rw [start_order j] at w ⊢
  exact Supplied.ordered (p₀:=machine) (Y:=x.1.1) (s:=b)
    v.display v.thin v.tips v.gates v.cover v.sides v.saved (l.charges a) t kp w

/-! Choose all programs before the physical input. The complete operation includes building and paying for its directory exactly once. -/
section
open Recovery.Extract

structure Engine (F : Type) [Field F] [DecidableEq F] (k : ℕ) (δ : ℝ) where
  machine : Extract.Machine F k δ
  loader : Code F (Launch F) (Command F)
  factor : ℕ
  load_ok : Assembly loader factor

theorem engine (F : Type) [Field F] [DecidableEq F] (k : ℕ) (de : 0 < δ) :
    Nonempty (Engine F k δ) := by
  obtain ⟨p⟩ := Extract.Machine.exists_of_pos F k de
  obtain ⟨q,C,e⟩ := assembly F
  exact ⟨⟨p,q,C,e⟩⟩

def Engine.code (p : Engine F k δ) := p.loader.seq p.machine.code

theorem Engine.use (p : Engine F k δ) {l : Launch F} (v : Valid l.1) :
    (p.code.run l).1 = (p.machine.code.run (order l)).1 ∧
    ((p.code.run l).2:ℝ) ≤ p.factor*prelim l + (p.machine.code.run (order l)).2 := by
  obtain ⟨a,b⟩ := p.load_ok l v
  rw [code,Code.run,a]
  simp only [Nat.cast_add]
  exact ⟨trivial,add_le_add b le_rfl⟩

theorem Present.loaded (v : c.Present x R γ D m N) (y : Stacked R x pieces) :
    Valid ((c,x),D) ∧ prelim (start c x D r b f opt) =
      cost D n (rowCount γ)+aspect x.1.1.1.1 := by
  have a := v.issuing y
  refine ⟨fun j _ => a.all.later a.names j,?_⟩
  exact congrArg (fun z => ((D:ℝ)+1)*z+aspect x.1.1.1.1) a.names.assess

/-! Use the same physical machine on all valid cabinet displays and retain the provenance of every output bit. -/
def Engine.paid (z : Engine F k₀ δ) (β : ℝ) (M N D n : ℕ) (v : Launch F) :=
  let t := z.code.run v
  ∃ u, issuedCost z.machine β M N D n (order v) (t.1,u) ∧
    (t.2:ℝ) ≤ z.factor*prelim v+u

end

end NR53.Branched.Rescan.Period.Stock
