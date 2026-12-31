import Rank2.Large.Order
import Rank2.Large.Attempt

/-! One sweep of all roots and the transition to the next label level. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n a s N c d t H : ℕ}
  {A : Matrix I E K} {X : Matrix (Slot n I) E K}
  {S D : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}
  {g : Gauge K} {m : Engine n I E s} {T : Buffer n I E K s} {o : Owner n I E}

def sweep (m : Engine n I E s) (S : Finset E) (l : E → ℕ) (d : ℕ)
    (p : Slot n I → ℕ) : List E → Finset E → Owner n I E → ℕ → Task n I E s
  | [],D,o,c => ret (D,o,c)
  | x::r,D,o,c => (attempt m S l d p x D o c).bind fun (D',o',c') =>
      sweep m S l d p r D' o' c'

theorem sweep_spec (hb : Bounds m g A N a t H) (hl : ∀ z, l z ≤ d)
    (hv : Loaded T g N a c X) (hp : Phase A S l d p D o X) (hf : Free l S o) (u : List E) :
    ∃ D' o' c' X' T', Advance l p d D o c D' o' c' ∧
      Loaded T' g N a c' X' ∧ Phase A S l d p D' o' X' ∧
      (∀ x ∈ u, Quiet S D' o' x) ∧
      Holds (sweep m S l d p u D o c) (height g) T.tape T'.tape (D',o',c')
        (invoiceW n I s N t u.length D D' c c') (turnH N H (storeH N a)) := by
  induction u generalizing D o X T c with
  | nil =>
    refine ⟨D,o,c,X,T,Advance.nil (fun _ h => h),hv,hp,by simp,?_⟩
    rw [sweep]
    exact Holds.weaken (ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons x r ih =>
    obtain ⟨D₁,o₁,c₁,X₁,T₁,ha,hv₁,hp₁,hq₁,hw₁⟩ := attempt_spec hb hv hp hl hf x
    have hf₁ : Free l S o₁ := fun z hz hu => hf z hz (fun hh => hu (ha.held _ hh))
    obtain ⟨D₂,o₂,c₂,X₂,T₂,hb',hv₂,hp₂,hq₂,hw₂⟩ := ih hv₁ hp₁ hf₁
    refine ⟨D₂,o₂,c₂,X₂,T₂,ha.trans hb',hv₂,hp₂,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · intro hs
        exact (hq₁ hs).imp (fun hd => hb'.more hd) (hb'.held z)
      · exact hq₂ z hz
    · rw [sweep,List.length_cons,Nat.add_comm,invoiceW,← ha.invoice_add hb']
      exact Holds.weaken (Holds.bind hw₁ hw₂) le_rfl (by omega)

def readPrices (o : Owner n I E) (d : ℕ) :
    Code (Table E Index) (Table (Slot n I) Index) :=
  .tab fun j => match o j with
    | none => .number d
    | some y => .atIdx .arg y

def prices {W : Wire} (o : Owner n I E) (l : E → ℕ) (d : ℕ) :
    Flow W W (Slot n I → ℕ) :=
  (readLabels _ (d+1)).runOn (.seq (.tab (fun y => .number (l y))) (readPrices o d))

def relabel {W : Wire} (l : E → ℕ) (D : Finset E) (d : ℕ) : Flow W W (E → ℕ) :=
  (readLabels _ (d+1)).runOn (.seq (PutMask.buildSet D)
    (.tab fun x => .cond (.atIdx .arg x) (.number (l x)) (.plus (.number (l x)) (.number 1))))

def labelCost (N d : ℕ) := N*((d+1)*3+17)

omit [DecidableEq E] [Online.Address E] [Online.Numbered E] in
theorem prices_spec {W : Wire} (h : K → ℕ) (u : W K) (o : Owner n I E)
    (l : E → ℕ) (d : ℕ) (hj : Fintype.card (Slot n I) ≤ N) (he : Fintype.card E ≤ N)
    (hl : ∀ x, l x ≤ d) :
    Holds (prices o l d) h u u (price o l d) (labelCost N d) 0 := by
  have hm : Meets ((Code.tab (fun y => .number (l y)) : Code W _).run h u) l
      (Fintype.card E * (1+2)) 0 := Code.tab_meets (fun _ => number_spec h u _)
  have ht : Meets ((readPrices o d).run h l) (price o l d)
      (Fintype.card (Slot n I)*(2+2)) 0 := by
    apply Code.tab_meets
    intro j
    unfold price
    cases o j with
    | none => exact ⟨rfl,show 1 ≤ 2 by decide,le_rfl⟩
    | some x => exact ⟨rfl,le_rfl,le_rfl⟩
  have hb : ∀ j, price o l d j < 2^(d+1) := by
    intro j
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    unfold price
    cases o j with
    | none => exact Nat.le_succ _
    | some x => exact (hl x).trans (Nat.le_succ _)
  have hw := (readLabels_ok h hb hj).runOn (Code.seq_meets hm ht)
  exact hw.weaken (by unfold labelCost; simp only [Nat.mul_add]; omega) le_rfl

omit [Online.Numbered E] in
theorem relabel_spec {W : Wire} (h : K → ℕ) (u : W K) (l : E → ℕ)
    (D : Finset E) (d : ℕ) (he : Fintype.card E ≤ N) (hl : ∀ x, l x ≤ d) :
    Holds (relabel l D d) h u u (raise l D) (labelCost N d) 0 := by
  have ht : Meets ((Code.tab (fun x => .cond (.atIdx .arg x) (.number (l x))
      (.plus (.number (l x)) (.number 1))) : Code (PutMask.Map E) _).run h (PutMask.bits D))
      (raise l D) (Fintype.card E*(6+2)) 0 := by
    apply Code.tab_meets
    intro x
    by_cases hx : x ∈ D
    · simp [hx,raise,PutMask.bits,Code.atIdx,Code.run,Meets,Run.bind,Run.step,Run.pure]
    · simp [hx,raise,PutMask.bits,Code.atIdx,Code.run,Meets,Run.bind,Run.step,Run.pure]
  have hb : ∀ x, raise l D x < 2^(d+1) := by
    intro x
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    have := hl x
    unfold raise
    split <;> omega
  have hw := (readLabels_ok h hb he).runOn (Code.seq_meets (PutMask.buildSet_ok D h u) ht)
  exact hw.weaken (by unfold labelCost; simp only [Nat.mul_add]; omega) le_rfl

end Rank2.Large.Paint
