import FastLDMI.Audit.Dual.Sign
import FastLDMI.Audit.Dual.Carry
import FastLDMI.Global.Concrete.NoPacking

/-!
# Proof annotations on the two scaling callbacks

The rest of the scaling script is unchanged. Each annotation decomposes
the actual callback duration into the cost of the issued entry and the
original numerical and read clocks. No maximum or range check is run.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}

abbrev Instance (i : ℕ) (K : Type) := Entry.Code.First.M i K
abbrev Result (m i : ℕ) (X : Type) := Answer i (ChartNode m i X)

variable [Field K] {A : Instance i K} {W : ℕ}

def annotated (h : 0 < m) (E : ChartEngine m i K X) (C : StorageOps m i K X)
    (A : Instance i K) (W : ℕ) : Routines (Instance i K) (Result m i X) i where
  first arg out t := ∃ b, arg = incoming A (Driver.reset E.n) b ∧
    (∀ j, b j = -1 ∨ b j = 0) ∧
    ∃ x a k, C.FirstRun h arg x a ∧ Post (signLimits E.n) E C x out k ∧ t = a+k+1
  next arg out t := ∃ c, arg.1 = incoming A (Driver.reset E.n) c ∧
    rangeBound c ≤ Driver.Shield.width E.n W ∧
    ∃ x a k P j, C.CarryRun arg x a ∧ C.forest arg.2.2.raw P j ∧
      Post (carryLimits E.n c P) E C x out k ∧ t = a+k+1

theorem Post.run {l : Limits} (p : Post l E C x out t) (h : 0 < m) :
    ((C.entries h).finish E) x out t := by
  obtain ⟨a,q,d,read,rfl⟩ := p
  refine ⟨out.2,a.total,_,⟨a,d.run,rfl⟩,?_,rfl⟩
  exact ⟨(out.2,out.1),_,4,⟨out.1,_,StorageOps.ReadRun.run read,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem raw_first {arg : Arg (Instance i K) i}
    (p : (annotated h E C A W).first arg out t) :
    ((C.entries h).program E).first arg out t := by
  obtain ⟨_,_,_,x,a,k,entry,post,clock⟩ := p
  exact ⟨x,a,k,entry,post.run h,clock⟩

theorem raw_next {arg : Arg (Instance i K) i × Result m i X}
    (p : (annotated h E C A W).next arg out t) :
    ((C.entries h).program E).next arg out t := by
  obtain ⟨_,_,_,x,a,k,_,_,entry,_,post,clock⟩ := p
  exact ⟨x,a,k,entry,post.run h,clock⟩

end FastLDMI.Audit.Dual
