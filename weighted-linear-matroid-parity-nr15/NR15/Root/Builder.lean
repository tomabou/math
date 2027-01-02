import NR15.Root.Rate

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


abbrev Blocks := ℕ × Mem (ℕ × Stack)
def blank : Blocks := (0,fun _ => (0,Stack.zero))
def push (b : Blocks) (u : ℕ × Stack) : Blocks := (b.1+1,store b.2 b.1 u)
def entry (z : Deal) := (z.2.1,z.2.2.1)

inductive Made (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool) :
    Finset I → Blocks → Prop
| start : Made K h e χ univ blank
| next {T S : Finset I} {b : Blocks} {u : ℕ × Stack} :
    Made K h e χ T b → Slice K h χ e T S u → Made K h e χ (T \ S) (push b u)

abbrev Cursor (F : Type) := Plan F × Blocks
def active (v : Cursor F) := decide (0 < (listAll v.1.1.1).1)
def finish (v : Cursor F) (z : Deal) (q : Tables F) : Cursor F :=
  (((renew v.1.1.1 q z.2.2.2,v.1.1.2),z.1),push v.2 (entry z))
def Go : Row (Cursor F) (Cursor F) := fun v w t =>
  active v = true ∧ 1 ≤ t ∧ ∃ z b, Decide v.1 z b ∧ b ≤ t ∧
    ∃ q c, Shorten (v.1.1.1,z.2.2.1) q c ∧ c ≤ t ∧ w = finish v z q

theorem pay_go : Bill F (Go (F:=F)) := by
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).2.1
  choose z B y u q c f v e using fun i => (g i).2.2
  have l := (Paid.input (a:=a)).fst.seq ((pay_decide.paid (b:=z) y).mono u)
  have j := ((Paid.input.fst.fst.fst.pair l.snd.snd.fst).seq
    ((pay_shorten.paid (b:=q) f).mono v))
  let r := fun z : Cursor F × Deal × Tables F => finish z.1 z.2.1 z.2.2
  exact ((Paid.input.pair (l.pair j)).thenFixed (show Fixed F r by unfold r; circuit) t).congr
    fun i => (e i).symm

def beginBuild (v : Plan F) : Cursor F × ℕ := ((v,blank),(listAll v.1.1).1)
def Build : Row (Plan F) Blocks := fun v z t =>
  1 ≤ t ∧ ∃ w, Stopped Go active (beginBuild v) w t ∧ z = w.2

theorem pay_build : Bill F (Build (F:=F)) := by
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).1
  choose w p e using fun i => (g i).2
  have u := pay_go.stop (test:=active) (F:=F) (by circuit) fun h => ⟨h.1,h.2.1⟩
  exact (((show Fixed F (beginBuild (F:=F)) by circuit).paid a t).seq (u.paid (b:=w) p)).snd.congr
    fun i => (e i).symm

end NR15.Root.DNS.Spine

