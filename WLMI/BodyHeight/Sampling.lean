import WLMI.BodyHeight.Rate

/-!
# Supplying the forest algorithm with the observed rate

All inputs to the selector may be arbitrary. The rate in the designated
cell of a supply is the only input available to the engine certificate.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q J : ℕ} {x y : V} {L : List Event}
  {K : Type} [Field K] [DecidableEq K]

def EngineSafe (w : Fin n → ℚ) (u d : ℕ) (P : Ball.Engine K m q J) : Prop :=
  ∀ (L : List Event) (x : V), Segment w u d L → Args (Level w u L d) x.snd.snd →
    Segment w u d (L ++ ev (tree P.code.program) x)

def FlagsSafe (w : Fin n → ℚ) (u d : ℕ) (B : Ball.Flags K q J) : Prop :=
  ∀ k, Tame w u d (tree (Ball.seenCode B k).program)

local macro "plain_code" : tactic =>
  `(tactic| (apply Tame.of_atoms; repeat' first | constructor | exact fun _ _ => trivial))

def dataTree : Twin.Tree :=
  .pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.seq (.atom .fst) (.atom .snd)) (.atom .fst)) (.atom .snd))

def incidentTree : Twin.Tree :=
  .seq (.seq (.atom .fst) (.atom .snd)) (.atom .snd)

theorem supplied (m b J : ℕ) (hd : 6 ≤ d) (hs : Segment w u d L)
    (h : Lengths w u L q x.snd) :
    let a := tree (Ball.supplyCode (K:=K) (m:=m) (n:=q) b J).program
    Segment w u d (L ++ ev a x) ∧ Args (Level w u (L ++ ev a x) d) (out a x).snd.snd := by
  let r := tree (Ball.rateCode (K:=K) (n:=q) b J).program
  let a : Twin.Tree := .pair dataTree (.pair incidentTree (.seq (.atom .snd) r))
  let z := ev dataTree x ++ ev incidentTree x ++ ev (.atom .snd) x
  have g : Made w u 6 (L ++ z) r x.snd := rate b J (h.extend _)
  have hg : Segment w u d (L ++ z) := by
    unfold z
    rw [←List.append_assoc,←List.append_assoc]
    have hf : Tame w u d dataTree := by plain_code
    have hi : Tame w u d incidentTree := by plain_code
    have ht : Tame w u d (.atom .snd) := by plain_code
    exact ht.after (hi.after (hf.after hs _) _) _
  change Segment w u d (L ++ ev a x) ∧ Args (Level w u (L ++ ev a x) d) (out a x).snd.snd
  have he : L ++ ev a x = L ++ z ++ ev r x.snd := by
    unfold a z
    simp only [ev_pair,ev_seq,out_atom,Instruction.apply,List.append_assoc]
  rw [he]
  refine ⟨g.safe hd hg,?_⟩
  unfold a
  rw [out_pair,out_pair,out_seq,out_atom]
  exact (g.mono hd).result

theorem select_tame (i : Fin q) :
    Tame w u d (tree (Ball.selectCode (K:=K) (m:=m) i).program) := by
  plain_code

theorem outcome_tame (B : Ball.Flags K q J) (hB : FlagsSafe w u d B) :
    Tame w u d (tree (Ball.outcomeCode (m:=m) B).program) := by
  apply Tame.pair
  · plain_code
  · apply Tame.seq
    · plain_code
    · exact hB _

variable {P : Ball.Engine K m q J} {B : Ball.Flags K q J}

theorem sample (i : Fin q) (b : ℕ) (hd : 6 ≤ d)
    (hp : EngineSafe w u d P) (hb : FlagsSafe w u d B)
    (hs : Segment w u d L) (h : Lengths w u L q x.snd) :
    Segment w u d (L ++ ev (tree (Ball.sampleCode P B i b).program) x) := by
  apply Segment.seq
  apply (outcome_tame B hb).after
  apply Segment.seq
  apply (select_tame (K:=K) (m:=m) i).after
  apply Segment.pair
  apply Segment.pair
  have hf : Tame w u d dataTree := by plain_code
  have hh := hf.after hs x
  obtain ⟨hg,hr⟩ := supplied (K:=K) m b J hd hh (h.extend _)
  have he := hp _ _ hg hr
  have hz := Segment.seq he
  exact ((Tame.of_atoms (c:=.atom .snd) (fun _ _ => trivial)).mono
    (le_rfl : d ≤ d)).seq ((forest_radius (K:=K) q b).mono (by omega)) |>.after hz x

end WLMI.BodyHeight
