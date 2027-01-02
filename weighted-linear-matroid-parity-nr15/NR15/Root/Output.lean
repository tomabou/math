import NR15.Digit.Frame
import NR15.Root.Two
import NR53.FixedLogic

/-! External interface of one capped call. Numerical output consists
of the number of successful comparisons, the *change* mask on real
pairs, and the mask of remaining singletons, in original order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root
open NR53 NR53.Branched Phase Substitute.Pool Finset NR15.Digit
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p e G g : ℕ}
  {t : Stage F} {s : Frame F}

abbrev Output := ℕ × Ordinary.Answer

def toggle (p : ℕ) (u v : Mem Bool) : Mem Bool := tab false p fun i => u i ^^ v i

def applyAnswer (p : ℕ) (u : Mem Bool) (y : Output) : Ordinary.Answer :=
  (toggle p u y.2.1,y.2.2)

theorem toggle_eq (p : ℕ) (u v : Mem Bool) :
    chosen p (toggle p u v) = chosen p u ∆ chosen p v := by
  ext i
  rw [chosen_iff,toggle,tab_in _ _ i.isLt,Finset.mem_symmDiff,chosen_iff,chosen_iff]
  cases h : u i.val <;> cases k : v i.val <;> simp

def Correct (t : Stage F) (s : Frame F) (G : ℕ) (y : Output) :=
  let x := t.read s
  Capped t.array.matrix (markedCost t.charge x.marks) x.dual x.chosen x.live
    (x.chosen ∆ chosen t.pairs y.2.1) (chosen t.rows y.2.2) G y.1

namespace Correct
variable {y : Output} (v : Correct t s G y)
include v

theorem actual :
    let x := t.read s
    let z := applyAnswer t.pairs s.1.1.1 y
    Capped t.array.matrix (markedCost t.charge x.marks) x.dual x.chosen x.live
      (chosen t.pairs z.1) (chosen t.rows z.2) G y.1 := by
  simp only [applyAnswer,toggle_eq]
  exact v

theorem count (hs : Opened t.array.matrix t.charge (t.read s) s) :
    (chosen t.rows y.2.2).card + 2*y.1 = (t.read s).live.card ∧
      2*y.1 ≤ t.rows ∧ y.1 ≤ G := by
  have h := v.actual.gain hs.prepared.valid
  exact ⟨h.2.1,h.2.2,v.actual.bounded⟩

theorem spent :
    (t.read s).chosen ∆ chosen t.pairs (applyAnswer t.pairs s.1.1.1 y).1 =
      chosen t.pairs y.2.1 := by
  simp only [applyAnswer,toggle_eq,Stage.read,Digit.view]
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

theorem capped (hs : Opened t.array.matrix t.charge (t.read s) s) :
    let x := t.read s
    let z := applyAnswer t.pairs s.1.1.1 y
    y.1 = G ∨ Closed t.array.matrix (markedCost t.charge x.marks) x.dual
      x.chosen x.live (chosen t.pairs z.1) (chosen t.rows z.2) := by
  rcases v.actual.bounded.eq_or_lt with q|q
  · exact .inl q
  exact .inr (v.actual.stop q)

end Correct

def gather (p : ℕ) (owner : Mem ℕ) (ls : Mem (Mem Bool)) :=
  tab false p fun i => ls (owner i) i

def pack (p g : ℕ) (owner : Mem ℕ) (ls : Mem (Mem Bool)) (live : Mem Bool) : Output :=
  (g,gather p owner ls,live)

section
variable {J M : Type} [AddCommGroup M] [Module F M] [Fintype J] [DecidableEq J]
  {Y : J → Type} {a : ∀ i, Y i} {u : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ}
  {owner : Fin t.pairs → J} {L : ∀ i, Y i → Selection t.pairs}
  {raw : J → Selection t.pairs → M} {U : Selection t.rows}
  {T : Selection t.rows → (J → M) → F}
  {ids : Mem ℕ} {ls : Mem (Mem Bool)} {live : Mem Bool}

theorem from_steps
    (hs : Opened t.array.matrix t.charge (t.read s) s)
    (run : Slots.Steps T u rank (t.read s).live U a g) (cap : g ≤ G)
    (stop : g < G → Slots.Failed T u rank U a)
    (dict : Slots.Dictionary F owner raw u L rank)
    (eval : Slots.Evaluation owner raw T t.array.matrix
      (markedCost t.charge (t.read s).marks) (t.read s).dual (t.read s).chosen (t.read s).live)
    (selected : ∀ i : Fin t.pairs, ls (ids i.val) i.val = true ↔
      i ∈ L (owner i) (a (owner i))) (units : chosen t.rows live = U) :
    Correct t s G (pack t.pairs g ids ls live) := by
  have eq : chosen t.pairs (gather t.pairs ids ls) = Slots.join owner L a := by
    ext i
    rw [chosen_iff,gather,tab_in _ _ i.isLt,Slots.mem_join]
    exact selected i
  simp only [Correct,pack,eq,units]
  exact run.capped cap stop hs.prepared.valid dict eval

end

section
variable {I : Type*} {X : Type} {input : I → X} {p g : I → ℕ}
  {ids : I → Mem ℕ} {ls : I → Mem (Mem Bool)} {live u : I → Mem Bool}
  {y : I → Output} {T : I → ℝ}

theorem paid_pack (b : Budget T) (size : ∀ i, (p i:ℝ) ≤ T i)
    (hp : Paid F input p T) (hg : Paid F input g T) (hi : Paid F input ids T)
    (hl : Paid F input ls T) (hs : Paid F input live T) :
    Paid F input (fun i => pack (p i) (g i) (ids i) (ls i) (live i)) T := by
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Mem (Mem Bool)) × ℕ)
  have a := Fixed.payTab Fixed.left (.bit false)
    ((v.fst.snd.snd.get (v.fst.snd.fst.get v.snd)).get v.snd)
    (fun i => (p i,ids i,ls i)) b size
  exact hg.pair ((((hp.pair (hi.pair hl)).seq a)).pair hs)

theorem paid_apply (b : Budget T) (size : ∀ i, (p i:ℝ) ≤ T i)
    (hp : Paid F input p T) (hu : Paid F input u T) (hy : Paid F input y T) :
    Paid F input (fun i => applyAnswer (p i) (u i) (y i)) T := by
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem Bool × Mem Bool) × ℕ)
  have a := Fixed.payTab Fixed.left (.bit false)
    ((v.fst.snd.fst.get v.snd).xor (v.fst.snd.snd.get v.snd))
    (fun i => (p i,u i,(y i).2.1)) b size
  exact ((hp.pair (hu.pair hy.snd.fst)).seq a).pair hy.snd.snd

end
end NR15.Root
