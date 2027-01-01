import WLMI.ThreadBits.Equipment

/-! # Dense solver openings, including the branch with no child -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open Twin (world)
open Model.Build

structure DenseOpening (C : Machine K) (O : Origin K l r) (j : ℕ) (p : Flag.Begin K n l) : Prop where
  maps : O.dOpen p
  check : ∀ x, O.dRound x → JTrace C j p ((Shape.dRound C n l).repr x)

structure DenseClosing (C : Machine K) (O : Origin K l r) (j i : ℕ)
    (q : Jet K (Flag.New K n l) (Flag.Ending K n l)) : Prop where
  maps : O.dClose q
  check : ∀ x, O.dNew x → JTrace C j q ((Shape.dNew C n l).repr x)
  output : ∀ x v, RightRank i (out q x v)

def FitsCode (C : Machine K) (j : ℕ) (F : Fitter K n k J) :=
  ∀ x, C.safe j (tree F.code.program) x

def PlansCode (C : Machine K) (j : ℕ) (F : Families K n J) (D k : ℕ) :=
  ∀ x, C.safe j (tree (Flag.planCode D F J (k+1)).program) x

theorem dBase (F : ∀ o : Twin.World, Fitter o.El n 0 J) (eF : coherent% F)
    (hf : FitsCode C j (F (world K))) :
    DenseOpening C O j ((Flag.base_opening (l:=l) (P:=P) F eF).program (world K)) := by
  refine ⟨O.dBase (o:=world K) F eF,?_⟩
  intro x hx
  apply JTrace.plain
  exact C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (hf _))) (C.free rfl)

theorem dOpen (F : ∀ o : Twin.World, Fitter o.El n k J) (eF : coherent% F)
    (p : Flag.CutBound n l P none (min n (k*Ball.quota J)) t b c)
    (hf : FitsCode C j (F (world K))) (ap : O.dCut (p.program (world K)))
    (hp : SendDense C O j (p.program (world K))) :
    DenseOpening C O j ((Flag.opening_ok F eF p).program (world K)) := by
  refine ⟨O.dOpening (o:=world K) F eF p ap,?_⟩
  intro x hx
  let f := F (world K)
  let z := Flag.ask x.2 x.1 (f.fit x.2 x.1.2.2.1)
  have ef := Twin.Proofs.WLMI.Flag.prepCode (l:=l) C.link f f (eF (world K) (world K) C.link)
  apply JTrace.input (Flag.prepCode f) x ef
  · exact C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (hf _))) (C.free rfl)
  apply JTrace.exit Flag.afterCode _ rfl
  apply JTrace.carry
  apply JTrace.inputValue _ _ (hp z.2.2 hx)
  apply Runs.plain
  · rfl
  · threadOut C; rfl

end WLMI.ThreadBits
