import Rank2.Large.Order
import Rank2.Large.Step

/-! Trying one root. A failed search only marks dead vertices. A
success also changes the occupied slots and updates the basis table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n a s N c d t H : ℕ}
  {A : Matrix I E K} {X : Matrix (Slot n I) E K}
  {S D : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}
  {g : Gauge K} {m : Engine n I E s} {T : Buffer n I E K s} {o : Owner n I E}

abbrev Task (n : ℕ) (I E : Type) (s : ℕ) :=
  Flow (Book n I E s) (Book n I E s) (State n I E)

def attempt (m : Engine n I E s) (S : Finset E) (l : E → ℕ) (d : ℕ)
    (p : Slot n I → ℕ) (x : E) (D : Finset E) (o : Owner n I E) (c : ℕ) : Task n I E s :=
  (screen S D o x).bind fun
    | false => ret (D,o,c)
    | true =>
      (dfs l p o (entry s) (Fintype.card E + d + 1) x D).bind fun
        | (D',none) => ret (D',o,c)
        | (D',some r) =>
          (exchange o r).bind fun o' =>
            exec (walk m c r) (D',o',c+r.length)

def Quiet (S D : Finset E) (o : Owner n I E) (x : E) :=
  x ∈ S → x ∈ D ∨ Held o x

def Free (l : E → ℕ) (S : Finset E) (o : Owner n I E) :=
  ∀ x ∈ S, ¬Held o x → l x = 0

def invoiceW (n : ℕ) (I : Type) [Fintype I] (s N t u : ℕ) (D D' : Finset E) (c c' : ℕ) :=
  invoice s (footprint n I E) N t u D D' c c'

theorem attempt_spec (hb : Bounds m g A N a t H) (hv : Loaded T g N a c X)
    (hp : Phase A S l d p D o X) (hl : ∀ z, l z ≤ d) (hf : Free l S o) (x : E) :
    ∃ D' o' c' X' T', Advance l p d D o c D' o' c' ∧
      Loaded T' g N a c' X' ∧ Phase A S l d p D' o' X' ∧ Quiet S D' o' x ∧
      Holds (attempt m S l d p x D o c) (height g) T.tape T'.tape (D',o',c')
        (invoiceW n I s N t 1 D D' c c') (turnH N H (storeH N a)) := by
  obtain ⟨f,he,hw⟩ := screen_spec (height g) T.tape S D o x hb.stack hb.labels
  unfold attempt
  cases f with
  | false =>
    refine ⟨D,o,c,X,T,Advance.nil (fun _ h => h),hv,hp,?_,?_⟩
    · intro hs
      by_cases hd : x ∈ D
      · exact Or.inl hd
      · exact Or.inr (by by_contra hu; cases he.mpr ⟨hs,hd,hu⟩)
    · refine Holds.weaken (Holds.bind hw (ret_spec _ _ _)) ?_ (Nat.zero_le _)
      unfold invoiceW invoice rootCost
      rw [one_mul]; omega
  | true =>
    obtain ⟨hs,hd,hu⟩ := he.mp rfl
    obtain ⟨D',r,ha,hr⟩ := dfs_spec (hb.probes hv) hl (Fintype.card E + d + 1)
      hp hd (by omega)
    cases r with
    | none =>
      refine ⟨D',o,c,X,T,Advance.nil ha.more,hv,ha.final,fun _ => Or.inl ha.answer,?_⟩
      refine Holds.weaken (Holds.bind hw (Holds.bind hr (ret_spec _ _ _))) ?_ ?_
      · simp only [Nat.add_zero,invoiceW]
        exact invoice_none ha.more s (footprint n I E) N t c n I
      · omega
    | some r =>
      have ht : Trail l p D' o X x r := ha.answer
      have hg := ht.gains ha.final hs hu
      obtain ⟨T',hv',hm⟩ := walk_spec hb hv ha.final hs hu ht
      refine ⟨D',place o r,c+r.length,revise X r,T',
        gain_step ha.final (hf x hs hu) hu ht hg ha.more c,hv',hg.phase,
        fun _ => Or.inr ((hg.held _).mpr (Or.inl rfl)),?_⟩
      have hq := roster_spec (height g) T.tape o r hb.stack hb.labels
      refine Holds.weaken (Holds.bind hw (Holds.bind hr
        (Holds.bind hq (exec_spec hm _)))) ?_ ?_
      · exact invoice_some ha.more s (footprint n I E) N t c r
      · omega

end Rank2.Large.Paint
