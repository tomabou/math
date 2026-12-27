import WLMI.ColorHeight.RankSources
import WLMI.ThreadBits.Visits
import WLMI.Height.Instances

/-! # Dimension bounds at every possible exit, also after the last permitted iteration -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

variable {X D : Type}

def Ranked (j : ℕ) (p : Jet K X (Memo n)) : Prop :=
  ∀ x v, Ranks j (out p x v).2.1

def RightRank (j : ℕ) : D ⊕ Memo n → Prop
  | .inl _ => True
  | .inr d => Ranks j d.2.1

structure SolvedWide (C : Machine K) (O : Origin K l r) (j i : ℕ) (p : Skin.Call K n r l) : Prop where
  check : Wide C O j p
  output : Ranked i p

structure SolvedDense (C : Machine K) (O : Origin K l r) (j i : ℕ) (p : Flag.Call K n l) : Prop where
  check : Dense C O j p
  output : Ranked i p

section

variable {f : X → Memo n} {p : Jet K X ((X × D) ⊕ Memo n)} {h : D × Memo n → Memo n}

theorem ranked_nest (A : Build K f a) (q : Jet K (D × Memo n) (Memo n))
    (hp : ∀ x v, RightRank j (out p x v)) (hq : Ranked j q)
    (x : X) (hx : Ranks j (f x).2.1) (m : ℕ) (v : (Jet.nest p q A m).Space) :
    Ranks j (out (Jet.nest p q A m) x v).2.1 := by
  cases m with
  | zero =>
    change Ranks j (out (Jet.plain A) x v).2.1
    erw [Flow.plain]
    exact hx
  | succ m =>
    change Ranks j (out (p.link (Jet.back (Jet.nest p q A m) q)) x v).2.1
    erw [Flow.link]
    have hz := hp x v.1
    cases he : out p x v.1 with
    | inr y =>
      rw [he] at hz
      exact hz
    | inl z =>
      have hb := congrArg Prod.fst (Jet.back_run (x:=z.1) (Jet.nest p q A m) q z.2 v.2.1 v.2.2)
      exact (congrArg (fun y : Memo n => Ranks j y.2.1) hb).mpr (hq _ _)

theorem ranked_many (A : Build K f a) (B : Build K h b)
    (hp : ∀ x v, RightRank j (out p x v)) (hq : ∀ z, Ranks j (h z).2.1)
    (x : X) (hx : Ranks j (f x).2.1) (m : ℕ) (v : (Jet.many p B A m).Space) :
    Ranks j (out (Jet.many p B A m) x v).2.1 := by
  cases m with
  | zero =>
    change Ranks j (out (Jet.plain A) x v).2.1
    erw [Flow.plain]
    exact hx
  | succ m =>
    change Ranks j (out (p.link (Jet.after (Jet.many p B A m) B)) x v).2.1
    erw [Flow.link]
    have hz := hp x v.1
    cases he : out p x v.1 with
    | inr y =>
      rw [he] at hz
      exact hz
    | inl z =>
      have hb := (congrArg Prod.fst (Jet.after_recur (x:=z.1) (Jet.many p B A m) B z.2 v.2)).trans
        (B.spec _).1
      exact (congrArg (fun y : Memo n => Ranks j y.2.1) hb).mpr (hq _)

end

end WLMI.ThreadBits
