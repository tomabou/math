import Rank2.Large.Order
import Rank2.Large.Direct

/-! Maintaining a selected row and column basis of a growing family.
Membership of the basis is determined by the residual scan, and the
pair of addresses is returned whenever a pivot succeeds. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Cache Finset
variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I]
  [DecidableEq E] [DecidableEq I] {s b N t H : ℕ} {g : Gauge K}
  {A : Matrix E I K} {S D : Finset I} {J : Finset E}
  {P : Matrix E E K} {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

structure Live (g : Gauge K) (N b : ℕ) (A : Matrix E I K) (P : Matrix E E K)
    (J : Finset E) (D S : Finset I) (T : Cache.Data E I K s) : Prop where
  memory : Holds g N b A P J (space A S) T
  sub : D ⊆ S
  span : space A D = space A S
  count : D.card = J.card

omit [DecidableEq K] [Fintype I] [Online.Address E] [Online.Address I] in
theorem Live.good (h : Live g N b A P J D S T) :
    (cols A).Good D := by
  change Module.finrank K (space A D) = D.card
  rw [h.span,h.memory.chart.dim,h.count]

omit [DecidableEq K] [Fintype I] [DecidableEq I] [DecidableEq E] [Online.Address E] [Online.Address I] in
theorem Live.chart (h : Live g N b A P J D S T) :
    Chart P J (space A D) := by rw [h.span]; exact h.memory.chart

omit [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem live_init (hl : Limits m g A N b t H) :
    ∃ T : Cache.Data E I K s, Live g N b A 1 ∅ ∅ ∅ T ∧
      Meets ((Cache.init s).run (height g) A) T.tape (26*(N*N)) (peak N H b) := by
  obtain ⟨T,ht,hm⟩ := init_spec hl
  exact ⟨T,⟨by simpa [space] using ht,empty_subset _,rfl,rfl⟩,hm⟩

abbrev Frame (E I : Type) := Finset E × Finset I

def advance (J : Finset E) (D : Finset I) (x : I) : Option E → Frame E I
  | none => (J,D)
  | some j => (insert j J,insert x D)

omit [DecidableEq K] [Fintype I] [Online.Address E] [Online.Address I] in
theorem Live.advance (h : Live g N b A P J D S T) {x : I} {r : Option E}
    {T' : Cache.Data E I K s}
    (ht : Holds g N b A (action P (A.col x) r) (gain J r) (space A S ⊔ K ∙ A.col x) T')
    (hr : r = none ↔ A.col x ∈ space A S)
    (hj : ∀ j, r = some j → j ∈ univ ∧ j ∉ J) :
    Live g N b A (action P (A.col x) r) (gain J r) (advance J D x r).2 (insert x S) T' := by
  rw [← space_insert] at ht
  cases r with
  | none =>
    refine ⟨ht,h.sub.trans (subset_insert ..),?_,h.count⟩
    rw [space_insert]
    have he : K ∙ A.col x ≤ space A S := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hr.mp rfl
    rw [sup_eq_left.mpr he]
    exact h.span
  | some j =>
    have hn : x ∉ D := fun hx => by cases hr.mpr (col_in_space _ (h.sub hx))
    refine ⟨ht,insert_subset_insert _ h.sub,?_,?_⟩
    · simp only [Residual.advance,space_insert,h.span]
    · simp only [Residual.advance,gain,card_insert_of_notMem hn,
        card_insert_of_notMem (hj j rfl).2,h.count]

def step (m : MM.Product E I (Fin s)) (x : I) (J : Finset E) (D : Finset I) :
    Flow (Tape E I s) (Tape E I s) (Frame E I) :=
  (add m J univ x).bind fun r =>
    .note (.pair (.addr x) (.addr r)) (advance J D x r)

def stepCost (N s : ℕ) := directCost N s + 2

omit [Online.Address I] in
theorem step_spec (hl : Limits m g A N b t H) (hf : Live g N b A P J D S T)
    (x : I) :
    ∃ P' J' D' T', Live g N b A P' J' D' (insert x S) T' ∧ J ⊆ J' ∧ D ⊆ D' ∧
      Flow.Holds (step m x J D) (height g) T.tape T'.tape (J',D')
        (stepCost N s + bill s N t J.card J'.card) (peak N H b) := by
  obtain ⟨r,T',ht,hr,hj,hm⟩ := add_spec hl hf.memory x (seen_all _)
  have hu := hf.advance ht hr hj
  have hp : Meets ((Code.pair (.addr x) (.addr r) : Code (Tape E I s) _).run
      (height g) T'.tape) (x,r) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,_,_,T',hu,gain_mono _ _,?_,?_⟩
  · cases r <;> simp [advance]
  · have he : (gain J r,(advance J D x r).2) = advance J D x r := by cases r <;> rfl
    rw [he]
    exact Flow.Holds.weaken (Flow.Holds.bind hm (Flow.note_spec hp _))
      (by unfold stepCost; omega) (by omega)

def batch (m : MM.Product E I (Fin s)) :
    List I → Finset E → Finset I → Flow (Tape E I s) (Tape E I s) (Frame E I)
  | [],J,D => .ret (J,D)
  | x::l,J,D => (step m x J D).bind fun (J',D') => batch m l J' D'

omit [Online.Address I] in
theorem batch_spec (hl : Limits m g A N b t H) (hf : Live g N b A P J D S T)
    (l : List I) :
    ∃ P' J' D' T', Live g N b A P' J' D' (S ∪ l.toFinset) T' ∧ J ⊆ J' ∧ D ⊆ D' ∧
      Flow.Holds (batch m l J D) (height g) T.tape T'.tape (J',D')
        (l.length*stepCost N s + bill s N t J.card J'.card) (peak N H b) := by
  induction l generalizing P J D S T with
  | nil =>
    refine ⟨P,J,D,T,by simpa using hf,fun _ h => h,fun _ h => h,?_⟩
    rw [batch]
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons x l ih =>
    obtain ⟨P₁,J₁,D₁,T₁,h₁,hJ₁,hD₁,hw₁⟩ := step_spec hl hf x
    obtain ⟨P₂,J₂,D₂,T₂,h₂,hJ₂,hD₂,hw₂⟩ := ih h₁
    have he : S ∪ (x::l).toFinset = insert x S ∪ l.toFinset := by ext; simp
    rw [he,batch]
    refine ⟨P₂,J₂,D₂,T₂,h₂,hJ₁.trans hJ₂,hD₁.trans hD₂,
      Flow.Holds.weaken (Flow.Holds.bind hw₁ hw₂) ?_ (by omega)⟩
    have := bill_join (card_le_card hJ₁) (card_le_card hJ₂) s N t
    rw [List.length_cons,Nat.succ_mul]
    omega

end Rank2.Large.Residual
