import GMP.Flat.Order

/-! # Comparing keys and marking an array -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {F E X S : Type} [Field F] [DecidableEq F]

def FlagCode (F : Type) [Field F] [DecidableEq F] (p : E → Flag) :=
  Formula F (fun w : E × ℕ => p w.1 w.2)

def FlagCode.focus {p : E → Flag} {g : X → E}
    (h : FlagCode F p) (v : Borrow F g) : FlagCode F (fun x => p (g x)) :=
  Formula.input (.pair (.comp (.fst .arg) v) (.snd .arg)) h

def saveBranch {b : X → Run Bool} {e : X → E} {y z : X → Run S}
    (hb : Formula F b) (hy : Plan F (fun x => keep (e x) (y x)))
    (hz : Plan F (fun x => keep (e x) (z x))) :
    Plan F (fun x => keep (e x) (branch (b x) (fun _ => y x) (fun _ => z x))) := by
  have eq : (fun x => keep (e x) (branch (b x) (fun _ => y x) (fun _ => z x))) =
      fun x => branch (b x) (fun _ => keep (e x) (y x)) (fun _ => keep (e x) (z x)) := by
    funext x
    unfold branch
    cases (b x).1 <;> rfl
  rw [eq]
  exact .branch hb hy hz

variable {flag : E → Flag} {addr : E → Digit}

def planSetWhen (hf : FlagCode F flag) (ha : DigitCode F addr) :
    Plan F (fun z : ℕ × E × Array ℕ => keep z.2.1
      (setWhen (flag z.2.1) (addr z.2.1) z.1 z.2.2)) := by
  unfold setWhen
  apply saveBranch
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  · apply saveBind
    · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) ha
    exact saveEdit (.comp .fst .snd) (.snd .arg) (.lit .index 1)
  · exact .value .snd

def planMark {n m : E → ℕ} (hn : Borrow F n) (hm : Borrow F m)
    (hf : FlagCode F flag) (ha : DigitCode F addr) :
    Plan F (fun x => keep x (mark (n x) (m x) (flag x) (addr x))) := by
  have run := planLoop (body := fun i e => setWhen (flag e) (addr e) i) hm
    (planSetWhen hf ha)
  exact Plan.pipe (Plan.extend .index hn (.lit .index 0)) run

end

section

variable {F : Type} [Field F] [DecidableEq F]

def getSameEdge : Formula F (fun z : Pair => sameEdge z.1 z.2) := by
  unfold sameEdge
  apply bindExpr
  · exact .idx .eq (.fst (.fst .arg)) (.fst (.snd .arg))
  apply bindExpr
  · exact .idx .eq (.snd (.fst (.fst .arg))) (.snd (.snd (.fst .arg)))
  exact .conj (.snd (.fst .arg)) (.snd .arg)

def getSamePair : Formula F (fun z : Pair × Pair => samePair z.1 z.2) := by
  unfold samePair
  apply bindExpr
  · exact .input (.pair (.fst (.fst .arg)) (.fst (.snd .arg))) getSameEdge
  apply bindExpr
  · exact .input (.pair (.snd (.fst (.fst .arg))) (.snd (.snd (.fst .arg)))) getSameEdge
  exact .conj (.snd (.fst .arg)) (.snd .arg)

def getUsable : Formula F usable := by
  unfold usable
  apply bindExpr
  · exact .idx .eq (.fst (.fst .arg)) (.snd (.fst .arg))
  apply bindExpr
  · exact .idx .eq (.fst (.snd (.fst .arg))) (.snd (.snd (.fst .arg)))
  apply bindExpr
  · exact .input (.fst (.fst .arg)) getSameEdge
  apply bindExpr
  · exact .disj (.snd (.fst (.fst .arg))) (.snd (.fst .arg))
  apply bindExpr
  · exact .disj (.snd .arg) (.snd (.fst .arg))
  exact .neg (.snd .arg)

def getFirst : Formula F (fun z : ℕ × Pair × Pair => first z.1 z.2.1 z.2.2) := by
  unfold first
  apply bindExpr
  · exact .input (.snd .arg) getSamePair
  apply bindExpr
  · exact .neg (.snd .arg)
  apply bindExpr
  · exact .idx .eq (.fst (.fst (.fst .arg))) (.lit .index 0)
  exact .disj (.snd .arg) (.snd (.fst .arg))

def getLookup : Formula F (fun z : Cells × ℕ => lookup z.1.1 z.1.2 z.2) := by
  unfold lookup
  apply bindExpr
  · exact .read .index (.snd (.fst .arg)) (.snd .arg) (.lit .index 0)
  exact .input (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) getKey

def getSurvivor :
    FlagCode F (fun z : Cells => survivor z.1 z.2) := by
  unfold FlagCode survivor
  apply bindExpr
  · exact getLookup
  apply bindExpr
  · exact .idx .sub (.snd (.fst .arg)) (.lit .index 1)
  apply bindExpr
  · exact .input (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) getLookup
  apply bindExpr
  · exact .input (.pair (.snd (.fst (.fst (.fst .arg))))
      (.pair (.snd .arg) (.snd (.fst (.fst .arg))))) getFirst
  apply bindExpr
  · exact .input (.snd (.fst (.fst (.fst .arg)))) getUsable
  exact .conj (.snd .arg) (.snd (.fst .arg))

end

end GMP.Flat
