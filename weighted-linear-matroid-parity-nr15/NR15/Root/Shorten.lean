import NR15.Root.Allocate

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


abbrev Tables (F : Type) := Many.Sides (Chunk F)
abbrev JobAt (F : Type) := Surface F × Stack
abbrev Work (F : Type) := (JobAt F × ℕ) × Tables F
def selected (z : Work F) := z.1.1.2.2 z.1.2
def colorToEdit (z : Work F) := !(Chain.col z.1.1.1 (selected z))
def work (z : Work F) : Item F :=
  (Chain.grid z.1.1.1,Many.side z.2 (colorToEdit z),selected z)
def result (z : Work F) (q : Chunk F) := Many.put z.2 (colorToEdit z) q
def CutOne : Row (Work F) (Tables F) := fun z y t =>
  1 ≤ t ∧ ∃ q, Drop (work z) q t ∧ y = result z q
def Shorten : Row (JobAt F) (Tables F) :=
  Pass (fun v => v.2.1) (fun v => chunks v.1) CutOne

theorem pay_shorten : Bill F (Shorten (F:=F)) := by
  refine pay_pass (by circuit) (by circuit) ?_
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).1
  choose q m e using fun i => (g i).2
  have v := ((show Fixed F (work (F:=F)) by circuit).paid a t).seq (pay_drop.paid (b:=q) m)
  exact ((Paid.input.pair v).thenFixed
    (show Fixed F (fun z : Work F × Chunk F => result z.1 z.2) by circuit) t).congr
      fun i => (e i).symm

def target (x : Surface F) (A : Finset ℕ) (c : Bool) :=
  A.filter fun i => Chain.col x i ≠ c
def Edit (x : Surface F) (U : Bool → Finset ℕ) (k : Bool → ℕ) (d : Many.Sides Bank)
    (r : Bool → Index) (A : Finset ℕ) (q : Tables F) :=
  ∀ c, Good (Chain.grid x) (U c) (target x A c) (Chain.cap x) (k c) (Many.side q c) ∧
    cache (Chain.grid x) (U c) (Many.side q c) (Many.side d c) (r c)
def fee (x : Surface F) (U : Bool → Finset ℕ) (i : ℕ) :=
  charge (Chain.cap x) (U (!(Chain.col x i))).card

variable {A B : Finset ℕ} {q : Tables F} {l : Stack}

theorem Edit.one (p : Edit x U k d r A q) (u : l.2 n ∈ A) :
    ∃ q', Edit x U k d r (A.erase (l.2 n)) q' ∧
      CutOne (((x,l),n),q) q' (fee x U (l.2 n)) := by
  let i := l.2 n
  let b := !(Chain.col x i)
  have m : i ∈ target x A b := mem_filter.mpr ⟨u,by simp [b]⟩
  let v := Chain.remove (Chain.grid x) (Many.side q b) i
  refine ⟨Many.put q b v,?_,charge_pos ..,v,(p b).1.drop m,rfl⟩
  intro c
  by_cases w : c = b
  · subst c
    rw [show Many.side (Many.put q b v) b = v by cases b <;> rfl,
      show target x (A.erase i) b = (target x A b).erase i by ext; simp [target,and_assoc]]
    exact ⟨(p b).1.remove m,(p b).2.remove i⟩
  have y : c = Chain.col x i := by
    unfold b at w; cases c <;> cases g : Chain.col x i <;> simp_all
  rw [show Many.side (Many.put q b v) c = Many.side q c by
        generalize b = a at w ⊢; cases c <;> cases a <;> simp_all [Many.side,Many.put],
      show target x (A.erase i) c = target x A c by
        ext; simp [target]; grind]
  exact p c

end NR15.Root.DNS.Spine

