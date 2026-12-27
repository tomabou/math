import WLMI.ThreadBits.SurveyBoard

/-! # Exact setup and height for the factors computed by the repair routine -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Model WLMI.Model.Build WLMI.Skin WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}

def factorInput (hn : 0 < n) : Build K (fun z : Pack K n r × Colors n =>
    (z.1,z.2,(0 : Vec K n),Normalize.pack ⟨0,hn⟩ r id z.2)) (5000*(n+1)*(r+1)) := by
  apply Build.limit
  · exact pair (atom .fst) (pair (atom .snd) (pair Half.zeros
      ((pair (table (f:=fun _ => id) (atom .snd)) (atom .snd)).seq
        (Normalize.packCode ⟨0,hn⟩))))
  · ring_nf; omega

end WLMI.ThreadBits.Scanning
end

mirror_code WLMI.ThreadBits.Scanning.factorInput

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}


variable {T : Kit K n r t} {F : MM.Family a a a (a+a+d)}

theorem factorPlain (hn : 0 < n) :
    plain (tree (factorInput (K:=K) (r:=r) hn).program) := by
  apply fork rfl
  apply fork rfl
  exact fork rfl (cat rfl (Wide.slots _))

abbrev factorShape (C : Machine K) (n r : ℕ) := Twin.pair (Shape.pack C n r) (Shape.colors n)

def boardAt (C : Machine K) (n r b i : ℕ) :=
  boardFee C (max b (Wide.panel C n r b i)) i

theorem factorStart (ht : Wide.Ready C F T) (A : Pack K n r) (p : Colors n)
    (hn : 0 < n) (ha : PackOK C.g i b A) :
    Runs C (Wide.buildFee C F n r b i)
      (.seq (tree (factorInput (K:=K) (r:=r) hn).program) (tree (setupCode T).program))
      ((factorShape C n r).repr (A,p))
      ((Wide.board C n r).repr (setup A p 0 (Normalize.pack ⟨0,hn⟩ r id p))) ∧
    Wide.Held C n r (max b (Wide.panel C n r b i)) i
      (setup A p 0 (Normalize.pack ⟨0,hn⟩ r id p)) := by
  have hz : Letters C.g (0 : Vec K n) i := by
    refine ⟨1,one_ne_zero,C.g.mono (Nat.zero_le _) C.g.one,fun x => ?_⟩
    simp only [Pi.zero_apply,mul_zero]
    exact C.g.zero _
  refine ⟨?_,(Wide.setupWhole A p 0 _ ha hz).held⟩
  apply Runs.seq _ (Wide.setup ht A p 0 _ ha hz)
  exact ⟨C.free (factorPlain hn),C.repr (p:=factorInput hn)
    (Twin.Proofs.WLMI.ThreadBits.Scanning.factorInput C.link hn) (A,p)⟩

theorem factors (L : Laws C) (R : RunsPair C) (ht : Wide.Ready C F T)
    (A : Pack K n r) (p : Colors n) (hn : 0 < n) (ha : PackOK C.g i b A)
    (hs : Wide.buildFee C F n r b i ≤ j) (hb : boardAt C n r b i+1 ≤ j) :
    C.safe j (tree (Recover.factorsCode T hn).program) ((factorShape C n r).repr (A,p)) ∧
    Sized C (square C (boardAt C n r b i))
      ((factorsLink C n r).repr (Recover.factors hn A p)) := by
  obtain ⟨u,h⟩ := factorStart ht A p hn ha
  obtain ⟨v,g⟩ := fromBoard L R _ h
  exact ⟨Runs.use _ (u.mono hs) (C.mono v hb),g⟩

end WLMI.ThreadBits.Scanning
