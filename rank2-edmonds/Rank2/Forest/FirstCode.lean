import Rank2.Forest.RepairCode

/-!
# Costed first step of a column basis update

The singular branch explicitly searches for a removable real column
and the replacing unit column. Both searches have a nonempty success
set by the held-column argument. The unreachable branches return the
unmodified labels.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A B : Wire} {x : A K} {g : Gauge K} {h t w b : ℕ}
    {M : Matrix I J K} {m : Bank A I J} {F : Data I J K} {R : Input A I J}
    {W : Matrix I Unit K} {V : Matrix Unit I K} {U : Matrix Unit J K}
    {a : Bank A I Unit} {v : Bank A Unit I} {u : Bank A Unit J}
    {k : Tail A B I J} {P : B K → Prop}

def rowNZ (i c : I) : Code (Context A I J) Flag :=
  Branch.nz ((Input.read .snd).left i c)

def replaceCode (m : Bank A I J) (k : Tail A B I J) (L : Labels I J) (i : I) :
    Code (Context A I J) B :=
  Branch.sorted (rowNZ i) fun
    | none => k L
    | some c =>
      .seq (.pair .fst (exchangeCode (Bank.pull .fst m) (Input.read .snd) L i (.inr c)))
        (k (Function.update L i (.inr c)))

def replaceW (n j : ℕ) := n*8 + stepW n j
omit [Online.Address J] in
theorem replace_runs {i : I} (hm : Delivers g m x M 4 h)
    (hf : Bounded g h F) (hh : 2 ≤ h)
    (hi : ∃ c, F.left i c ≠ 0)
    (hk : ∀ c, F.left i c ≠ 0 →
      Bounded g (exchangeH (Fintype.card I) h) (exchange M F i (.inr c)) →
      Runs g (k (Function.update F.labels i (.inr c))) (x,state (exchange M F i (.inr c))) P w b) :
    Runs g (replaceCode m k F.labels i) (x,state F) P
      (replaceW (Fintype.card I) (Fintype.card J) + w)
      (max (exchangeH (Fintype.card I) h) b) := by
  have ht (c : I) : Meets ((rowNZ (J := J) i c).run (height g) (x,state F))
      (decide (F.left i c ≠ 0)) 7 h :=
    Branch.nz_meets ((saved hf x).left i c)
  unfold replaceCode
  refine (Branch.sorted_runs ht
    (v := stepW (Fintype.card I) (Fintype.card J) + w)
    (b := max (exchangeH (Fintype.card I) h) b) ?_).weaken ?_ ?_
  · rintro (_|c) he
    · obtain ⟨c,hc⟩ := hi
      exact (of_decide_eq_false (he c) hc).elim
    · have hc : F.left i c ≠ 0 := of_decide_eq_true he
      obtain ⟨ht,hg⟩ := exchange_meets (saved hf x)
        ((hm.before (state F)).weaken (by decide) le_rfl) hh i (.inr c)
      obtain ⟨z,hz,hp⟩ := hk c hc hg
      have ha : Meets ((Code.fst (A := A) (B := State I J)).run (height g) (x,state F))
          x 0 0 := by simp [run,Meets,Run.pure]
      exact ⟨z,(seq_meets (pair_meets ha ht) hz).weaken (by omega) (by omega),hp⟩
  · unfold replaceW
    omega
  · have := exchangeH_ge (Fintype.card I) h
    omega

def pick (R : Input A I J) (a : Bank A I Unit) (v : Bank A Unit I) (i : I) :=
  Branch.nz (.mul (v () i) (Bank.fixed R.left a i ()))

def solidCode (R : Input A I J) (L : Labels I J) (a : Bank A I Unit)
    (u : Bank A Unit J) :=
  stepCode R a (inducedCode L u) u

def singularCode (m : Bank A I J) (R : Input A I J) (L : Labels I J)
    (a : Bank A I Unit) (u : Bank A Unit J) (k : Tail A B I J) : Code A B :=
  let v := inducedCode L u
  Branch.sorted (pick R a v) fun
  | none => .keep (.pair (matrix R.left) (matrix R.rows)) (k L)
  | some i => .keep (stepCode R a (avoidCode v i) u) (replaceCode m k L i)

def firstCode (m : Bank A I J) (R : Input A I J) (L : Labels I J)
    (a : Bank A I Unit) (u : Bank A Unit J) (k : Tail A B I J) : Code A B :=
  .cond (.isZero (divisorCode (Bank.fixed R.left a) (inducedCode L u)))
    (singularCode m R L a u k)
    (.keep (solidCode R L a u) (k L))
def chooseH (n h : ℕ) := h + n*(2*h+5)+4
def holdH (n h : ℕ) := stepH n (2*h+7)
def fallH (n h : ℕ) := exchangeH n (holdH n h)
def testH (n h : ℕ) := n*(2*(h+prodH n h)+5)+7
def firstH (n h : ℕ) := testH n h + chooseH n h + fallH n h + stepH n h

def firstW (n j : ℕ) := 20000*(n+1)*(n+j+2)
def fallW (n j : ℕ) := n*(10*n+10) + stepW n j + replaceW n j

omit [Online.Address J] [DecidableEq I] [Fintype J] in
theorem pick_meets (hr : Ready g R x F 4 h)
    (ha : Delivers g a x W 4 h) (hv : Delivers g v x V 4 h) (i : I) :
    Meets ((pick R a v i).run (height g) x)
      (decide (V () i * (F.left*W) i () ≠ 0))
      (10 * Fintype.card I + 9) (chooseH (Fintype.card I) h) := by
  have he := Branch.nz_meets ((hv () i).mul ((hr.left.fixed ha) i ()))
  rw [show h+h+2+3 = 2*h+5 by omega] at he
  exact he.weaken (by omega) (by unfold chooseH; omega)

theorem holdH_ge (n h : ℕ) : h ≤ holdH n h :=
  (show h ≤ 3*(2*h+7)+5 by omega).trans (stepH_ge n _)

end Rank2.Forest.Frame.Program
