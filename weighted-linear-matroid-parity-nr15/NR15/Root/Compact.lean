import NR15.Root.Machine

/-! Numerical and mathematical interfaces of the top candidate table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}


variable [DecidableEq H] [Fintype (Pillar R f)]
  {Y : Pillar R f → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o u : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {label : ∀ i, Y i → Selection p} {v : ∀ i, Y i → Fin n → F}
  {owner : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}

def letters (o : ∀ i,Y i) (v : ∀ i, Y i → Fin n → F) (i : Pillar R f) (y : Y i) :=
  if o i = y then 1 else basisElt F (base R f i) * gen F (v i y)

def table (z : Depot F) (v : ∀ i, Y i → Fin n → F) :=
  (matrixForm (trimmed D z.1.1.2).form).table
    (Board.vectors (fun i => axis F (base R f i)) v)

structure Candidates (owner : Fin p → Pillar R f)
    (raw : Pillar R f → Selection p → Channel F (Fin n))
    (o : ∀ i,Y i) (v : ∀ i, Y i → Fin n → F)
    (label : ∀ i, Y i → Selection p) (rank : ∀ i,Y i → ℕ) : Prop where
  dictionary : Slots.Dictionary F owner raw (letters o v) label rank
  first : Slots.First rank o
  real : ∀ i y, label i y = ∅ → y = o i

theorem modeled :
    Board.Models (table z v) m g o (letters o v) (fun T => contract (scalar D z m g T)) := by
  intro T ts a
  simp only [scalar,ts,↓reduceIte,table]
  apply Board.evaluate
  · intro j e
    simp [Slots.evaluate,letters,e]
  intro j e
  simp [Slots.evaluate,letters,e,basisElt]

section
variable {q : Source A w J S τ C s z} {c : Branched.Chart A w J S L z R P f m g}
  (a : Deployed q c raw) (b : Candidates (position q c) raw o v label rank)
  (unique : NoNeutral A w L J S) (ok : Feasible A w L J S)
  {t G : ℕ}
include a b unique ok
theorem initial :
    Slots.Maximal (contract (scalar D z m g S)) (letters o v) rank o :=
  Slots.blank b.dictionary a.evaluation ok.basis unique b.first
    (fun i => by simp [letters,a.pure.blank]) b.real

theorem consumed (run : Board.Machine (table z v) m g rank o T u t)
    (cap : t ≤ G)
    (stop : t < G → Board.Halted (table z v) rank o u (axes m g T) (Units.pending m g T)) :
    Capped A w L J S (Slots.answer J (position q c) label u) T G t := by
  have h := initial a b unique ok
  have steps := run.steps modeled b.first c.pins h
  exact steps.capped cap (fun e => run.failed modeled b.first c.pins h (stop e))
    ok b.dictionary a.evaluation

end

end NR15.Root.Tags
