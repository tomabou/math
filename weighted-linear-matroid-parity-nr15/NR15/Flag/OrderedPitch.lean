import NR15.Flag.OrderedTop

/-! Endpoint of the rooted history. The graded port answers the
original capped problem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)


namespace Row
variable (d : Pillar R f → Ledger F n (Fin p))

abbrev Keys (d : Pillar R f → Ledger F n (Fin p)) :=
  Root.Board.Plain (Fin n) (Slot d)
def ink (z : Depot F) : Keys d → Bool
  | .inl (.inl j) => Tags.tint z j
  | .inl (.inr i) => Tags.tint z (base R f i)
  | .inr ⟨_,none⟩ => false
  | .inr ⟨i,some j⟩ => decide ((d i).tint j = 1)

def value : Keys d → Fin n → F :=
  Root.Board.vectors (fun i => axis F (base R f i)) (column d)
def contact (z : Depot F) := Tags.table (R:=R) (f:=f) z (column d)

variable {d} (t : Registered q c Q) (h₀ : Valid d Q z)

include h₀ in
theorem monochrome : ∀ i, MonoRow (tint z) (ink d z i) (value d i) := by
  have atom (j : Fin n) : MonoRow (tint z) (tint z j) (axis F j) := by
    intro i h
    exact congrArg (tint z) (by_contradiction fun n => h (by simp [axis,n]))
  rintro ((i|i)|⟨i,_|j⟩)
  · exact atom _
  · exact atom _
  · exact fun _ h => (h rfl).elim
  intro a n
  change decide (Front.paint _ _ a = 1) = decide ((d i).tint j = 1)
  rw [(h₀ i).hues j a n]

include h₀ c in
theorem graded : Graded (contact d z) (ink d z) Bool.not := by
  intro i j e
  have h := monochrome h₀
  have u := (h j).through (D:=trimmed D z.1.1.2) (tint_grade c) (fun q => Bool.not_not q)
  have a := (h i).cross u e
  simp [a]

variable {id : Keys d → ℕ} {G : ℕ} {y : Port.Answer}

include t unique h₀ in
theorem solve (ok : Feasible A w L J S)
    (out : Port.Correct (contact d z) m g (blank d) (order d) id G y) :
    ∃ T u, Capped A w L J S (Slots.answer J (Tags.position q c) (group d) u) T G y.1 ∧
      Port.Returns id (blank d) u (axes m g ∅) (Units.pending m g T) y.1 y := by
  obtain ⟨T,u,steps,cap,stop,v⟩ := out
  obtain ⟨raw,a,b⟩ := dictionary q c unique t h₀
  exact ⟨T,u,Tags.consumed a b unique ok steps cap stop,v⟩

end Row
end NR15.Flag.Ordered
