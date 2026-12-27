import WLMI.Height.Generated
import WLMI.Height.Flow
import WLMI.Recursion.SkinLoop

/-! # The actual sorted and adaptive cuts preserve compiled dictionary paths -/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
open WLMI.Height.Flow

/-- A fixed input for the entire hierarchy of calls. -/
structure Origin (K : Type) (l R : ℕ) where
  N : ℕ
  r : ℕ
  U : Mat K r N
  V : Mat K r N
  s : Alphabet K l

namespace Origin

variable {K : Type} [Field K] [DecidableEq K] {n m l R t a b c u J j : ℕ}
  (O : Origin K l R)

def dense (D : Family K n) := ProgramPath O.U O.V R O.s O.s (.dense D)
def wide (A : Pack K n R) := ProgramPath O.U O.V R O.s O.s (.pack A)
def dIn (x : Flag.Message K n l) := x.1 = O.s ∧ O.dense x.2.1
def wIn (x : Skin.Message K n R l) := x.1 = O.s ∧ O.wide x.2.1
def dOut (x : Flag.Reply K n) := O.dense x.1
def wOut (x : Skin.Cut K n R) := O.wide x.1
def dCut (p : Flag.Return K n l) := Maps p O.dIn O.dOut
def wCut (p : Skin.Return K n R l) := Maps p O.wIn O.wOut

theorem start (T : Kit K O.N O.r t) (hr : O.r ≤ R) (w : Wt O.N) (v : Vec (Word l) O.N) :
    let z := out (randomize (Skin.Final.startCode T R)) (O.s,O.U,O.V,w) v
    z.1 = O.s ∧ O.wide z.2.1 := by
  let z := out (randomize (Skin.Final.startCode T R)) (O.s,O.U,O.V,w) v
  have hz : z.1 = O.s := congrArg Prod.fst ((Skin.Final.startCode T R).spec ((O.s,O.U,O.V,w),v)).1
  have hp := ProgramPath.start (U:=O.U) (V:=O.V) (s:=O.s) T hr w v (y:=z) rfl
  rw [hz] at hp
  exact ⟨hz,hp⟩

theorem dChild (T : Glass K (n+m) t) {x : Flag.Message K (n+m) l} (hx : O.dIn x)
    (v : Vec (Word l) (n+m)) :
    O.dIn (out (randomize (Flag.offerCode T)) x v : Flag.Message K n l) := by
  let y : Flag.Message K n l := out (randomize (Flag.offerCode T)) x v
  have hy : y.1 = x.1 := congrArg Prod.fst ((Flag.offerCode T).spec (x,v)).1
  have he := hy.trans hx.1
  have hp := ProgramPath.project (x:=x) (U:=O.U) (V:=O.V) (R:=R) (s:=O.s)
    (hx.1.symm ▸ hx.2) T v (y:=y) rfl
  rw [he] at hp
  exact ⟨he,hp⟩

theorem wChild (T : Kit K (n+m) R t) {x : Skin.Message K (n+m) R l} (hx : O.wIn x)
    (v : Vec (Word l) (n+m)) {y : Skin.Message K n R l}
    (he : out (randomize (Test.sendWCode T)) x v = some y) : O.wIn y := by
  have hz : y.1 = x.1 := by
    have hh := ((Test.sendWCode T).spec (x,v)).1.symm.trans he
    unfold Test.sendW at hh
    rw [Test.checked_iff] at hh
    rw [← hh.2]
    rfl
  have hh := hz.trans hx.1
  have hp := ProgramPath.down (x:=x) (U:=O.U) (V:=O.V) (R:=R) (s:=O.s)
    (hx.1.symm ▸ hx.2) T v he
  rw [hh] at hp
  exact ⟨hh,hp⟩

theorem dSort (hn : 0 < n) {p : Flag.Return K n l} (hp : O.dCut p) :
    O.dCut (Flag.sorted hn p) := by
  intro x hx v
  unfold Flag.sorted at v ⊢
  erw [post,carry,input]
  let f := desc K hn x.2.2.1
  have hi : O.dIn (Flag.onAsk f x) := ⟨hx.1,ProgramPath.relabel hx.2 f⟩
  exact ProgramPath.relabel (hp _ hi v) f.symm

theorem wSort (hn : 0 < n) {p : Skin.Return K n R l} (hp : O.wCut p) :
    O.wCut (Split.sorted hn p) := by
  intro x hx v
  unfold Split.sorted at v ⊢
  erw [post,carry,input]
  let f := desc K hn x.2.2.1
  have hi : O.wIn (Split.onAsk f x) := ⟨hx.1,ProgramPath.permute hx.2 f⟩
  exact ProgramPath.permute (hp _ hi v) f.symm

theorem dLift (T : Glass K (n+m) t) (p : Flag.Call K n l) (q e : ℕ) :
    O.dCut (Local.denseCall T p q e) := by
  intro x hx v
  have h := ProgramPath.lift (x:=x) (U:=O.U) (V:=O.V) (R:=R) (s:=O.s)
    (hx.1.symm ▸ hx.2) T p q e v
  rw [hx.1] at h
  exact h

theorem wLift (T : Kit K (n+m) R t) (hl : Selects T.lens) (i : Fin (n+m))
    (U : Lookup K n m u) (p : Skin.Call K n R l) (q e : ℕ) :
    O.wCut (Local.wideCall T i U p q e) := by
  intro x hx v
  have h := ProgramPath.up (x:=x) (U:=O.U) (V:=O.V) (R:=R) (s:=O.s)
    (hx.1.symm ▸ hx.2) T hl i U p q e v
  rw [hx.1] at h
  exact h

theorem dChoose {p q : Flag.Return K n l} (j : ℕ) (hp : O.dCut p) (hq : O.dCut q) :
    O.dCut (Jet.branch (Flag.testCode j) p q) :=
  Maps.branch (Flag.testCode j) hp hq

theorem wChoose {p q : Skin.Return K n R l} (j : ℕ) (hp : O.wCut p) (hq : O.wCut q) :
    O.wCut (Jet.branch (Split.testCode j) p q) :=
  Maps.branch (Split.testCode j) hp hq

section
variable {P Q : Policy} {q s r g : ℕ} {W : Flag.Range}
    {o : Twin.World} (A : Origin o.El l R)

/-- The compiled selectors at arbitrary sizes. Both cases of every
support-count branch are covered independently of the test's answer. -/
theorem dAdaptive (hn : 0 < n) (hJ : n ≤ 2^J)
    (hc : ∀ s, 0 < s → s ≤ n → Flag.CutBound n l P (some g) s (t+s*r) b c)
    (hh : ∀ s hp hs, A.dCut ((hc s hp hs).program o)) :
    A.dCut ((Flag.adaptive hn hJ hc).program o) := by
  suffices hr : ∀ j, A.dCut ((Flag.selector_aux hn hc j).program o) from hr J
  intro j
  induction j with
  | zero => exact hh 1 (by decide) hn
  | succ j ih => exact A.dChoose j ih (hh (min n (2^(j+1))) (by positivity) (min_le_left ..))

theorem wAdaptive (hn : 0 < n) (hJ : n ≤ 2^J)
    (hc : ∀ s, 0 < s → s ≤ n → Split.CutBound n R l P (some g) s (t+s*r) b c)
    (hh : ∀ s hp hs, A.wCut ((hc s hp hs).program o)) :
    A.wCut ((Split.adaptive hn hJ hc).program o) := by
  suffices hr : ∀ j, A.wCut ((Split.selector_aux hn hc j).program o) from hr J
  intro j
  induction j with
  | zero => exact hh 1 (by decide) hn
  | succ j ih => exact A.wChoose j ih (hh (min n (2^(j+1))) (by positivity) (min_le_left ..))

theorem dCompiled (hp : Flag.CallBound s l Q W t b c)
    (T : ∀ o : Twin.World, Glass o.El n a) (hT : coherent% T)
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (hs : s ≤ n) :
    A.dCut ((hp.lift T hT hn hl h hs).program o) := by
  suffices hh : ∀ (m : ℕ) (he : s+m=n), A.dCut ((hp.liftAt T hT hn hl h m he).program o)
    from hh (n-s) (Nat.add_sub_of_le hs)
  intro m he
  subst n
  exact A.dSort hn (A.dLift (T o) (hp.program o) q Q.error)

theorem wCompiled (hp : Split.CallBound s R l Q W t b c)
    (T : ∀ o : Twin.World, Kit o.El n R a) (hT : coherent% T)
    (U : ∀ o : Twin.World, Split.Lookups o.El n u)
    (eU : ∀ {s m : ℕ} (he : s+m=n), coherent% (fun o : Twin.World => U o he))
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (hs : s ≤ n)
    (hL : Selects (T o).lens) :
    A.wCut ((hp.lift T hT U eU hn hl h hs).program o) := by
  suffices hh : ∀ (m : ℕ) (he : s+m=n), A.wCut ((hp.liftAt T hT U eU hn hl h m he).program o)
    from hh (n-s) (Nat.add_sub_of_le hs)
  intro m he
  subst n
  exact A.wSort hn (A.wLift (T o) hL ⟨0,hn⟩ (U o rfl) (hp.program o) q Q.error)

end
end Origin
end WLMI.Height
end
