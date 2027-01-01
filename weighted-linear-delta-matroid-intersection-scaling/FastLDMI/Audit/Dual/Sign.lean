import FastLDMI.Audit.Dual.Storage

/-!
# The sign routine has no incoming price hypothesis

The exact sign initialization has no edge length and no dual larger in
magnitude than twice the reset mark plus two, even at padded positions.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}

def signLimits (n : ℕ) : Limits := ⟨n,1,2*(1+base (quota n)),0⟩

variable [Field K] (s : C.Licensed E cache u α build extract query)

include s

theorem sign_start {A : Entry.Code.First.M i K} (alt : Alt A)
    (isolated : First.isolated A) (ok : ∃ d, Complete A d)
    (sgn : ∀ j, b j = -1 ∨ b j = 0)
    (work : C.FirstRun h (incoming A (Driver.reset E.n) b) x t) :
    Box (E.snap x).dual (signLimits E.n).dual ∧ x.tree.lengthSum = 0 := by
  let arg := incoming A (Driver.reset E.n) b
  have size : Fintype.card (Fin (2*i)) ≤ E.n := by
    rw [Fintype.card_fin]
    have f := s.dimensions.terms
    unfold width at f
    omega
  have cert : (Entry.Code.First.result h arg).Cert (Complete A)
      (marked b (fun _ => Driver.reset E.n)) (Engine.firstFloor E.n) :=
    (Sign.cert alt isolated (⟨0,h⟩ : Fin m) sgn size).rename (forSign m i)
  cases work with
  | run mount =>
    have eq := installed s cert ok mount
    constructor
    · rw [eq]
      intro j
      change |-(Sign.assign (T:=Fin (2*i)) (V:=Fin m) (Driver.reset E.n)
        arg.2.2 (inl (forSign m i j)))| ≤ _
      rw [abs_neg]
      cases (forSign m i j) <;>
        simp only [Sign.assign,signLimits,Driver.reset,Nat.cast_mul,Nat.cast_ofNat,
          Nat.cast_add,Nat.cast_one] <;> exact abs_le.mpr (by constructor <;> omega)
    · exact sum_empty

theorem sign_pass {A : Entry.Code.First.M i K} (alt : Alt A)
    (isolated : First.isolated A) (ok : ∃ d, Complete A d)
    (sgn : ∀ j, b j = -1 ∨ b j = 0)
    (run : ((C.entries h).program E).first (incoming A (Driver.reset E.n) b) out t) :
    ∃ x a k, C.FirstRun h (incoming A (Driver.reset E.n) b) x a ∧
      Post (signLimits E.n) E C x out k ∧ t = a+k+1 := by
  obtain ⟨x,a,k,go,solve,clock⟩ := run
  obtain ⟨B,y,⟨j,h₀,_⟩,p,lo⟩ := s.sign h A alt isolated ok b sgn
  obtain ⟨rfl,rfl⟩ := (s.det.functional s.engine h).first go h₀
  have cmp := p.reset.initial p.good sgn lo
  obtain ⟨cell,length⟩ := sign_start s alt isolated ok sgn (h:=h) go
  refine ⟨x,a,k,go,post s p cmp rfl ?_ cell length.le solve,clock⟩
  intro i
  rcases sgn i with e|e <;> simp [e,signLimits]

end FastLDMI.Audit.Dual
