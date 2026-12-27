import WLMI.ThreadBits.FitQueue
import WLMI.ThreadBits.FitRate

/-! # Local invariants for the stored rate and the count on the queue -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {Q : Twin.Tree}

def Width (b : ℕ) (y : V) := RealAt 1 b y.snd.fst.snd.weight
def Step (b : ℕ) (y : V) := ∀ z, y.out = Sum.inl z → Width b z
def Rate (k : ℕ) (x : V) := Priced k x.fst.snd.snd

theorem Width.more (h : Width b y) (hb : b ≤ k) : Width k y := enlarge h hb

structure Provides (C : Machine K) (k : ℕ) (A : Twin.Tree) (x : V) (P : V → Prop) : Prop where
  check : C.safe k A x
  result : P (C.out A x)

variable {P : V → Prop}

theorem Provides.seq (hb : Provides C k B (C.out A x) P) (ha : C.safe k A x) :
    Provides C k (.seq A B) x P :=
  ⟨C.seq ha hb.check,by rw [C.out_seq]; exact hb.result⟩

theorem Provides.branch (hc : C.safe k Q x) (ha : Provides C k A x P) (hb : Provides C k B x P) :
    Provides C k (.branch Q A B) x P :=
  ⟨C.branch hc ha.check hb.check,by rw [C.out_branch]; split; exact ha.result; exact hb.result⟩


theorem Provides.option (L : Laws C) (R : FitLaws C) (hc : C.safe k Q x)
    (ha : Provides C k A x P) (hb : ∀ y, Provides C k B (.prod x y) P) :
    Provides C k (.option Q A B) x P := by
  refine ⟨L.option hc (fun _ => ha.check) (fun y _ => (hb y).check),?_⟩
  rw [R.option]
  cases (C.out Q x).maybe with
  | none => exact ha.result
  | some y => exact (hb y).result

theorem Provides.left (h : Provides C k A x (Width b)) :
    Provides C k (.seq A (.atom .left)) x (Step b) := by
  refine ⟨C.seq h.check (C.free rfl),?_⟩
  rw [C.out_seq,C.out_atom (o:=.left) rfl]
  intro z hz
  exact (Sum.inl.inj hz) ▸ h.result

theorem right (C : Machine K) (ha : plain A) :
    Provides C k (.seq A (.atom .right)) x (Step b) := by
  refine ⟨C.seq (C.free ha) (C.free rfl),?_⟩
  rw [C.out_seq,C.out_atom (o:=.right) rfl]
  intro z hz
  cases hz

theorem amount (C : Machine K) (p : Twin.Tree) (x : V) :
    RealAt 1 b (C.out (.branch p (.atom .one) (.atom .zero)) x).weight := by
  rw [C.out_branch]
  split
  · rw [C.out_atom (o:=.one) rfl]; exact RealAt.one Nat.one_le_two_pow
  · rw [C.out_atom (o:=.zero) rfl]; exact RealAt.zero _ _

end WLMI.ThreadBits.Fitting
