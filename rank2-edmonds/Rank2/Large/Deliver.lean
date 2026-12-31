import Rank2.Large.Order
import Rank2.Large.Side
import Rank2.Large.Sparse
import Rank2.Large.SparseDeck

/-! Feeding a second dictionary with actual sparse rows. The output
set of pivots is extended by precisely the independent arrivals. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Code Cache Finset

variable {E I U K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U]
  [DecidableEq E] [DecidableEq U]
  {s b N t H a v : ℕ} {g : Gauge K} {A : Matrix E I K} {J : Finset E} {δ : E → I}
  {V : Submodule K (E → K)} {P : Matrix E E K}
  {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}
  {W : Wire} {x : W K} {D : Deck W E U} {Z : Matrix E U K}

def spread (δ : E → I) (D : Deck W E U) (u : U) : D.slots u → I :=
  fun i => δ i.val

def copy (D : Deck W E U) (u : U) : Code W (Table (D.slots u) Scalar) :=
  .tab fun i => D.probe i.val u

def arrival (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck W E U)
    (u : U) (J : Finset E) :
    Flow (Both (Tape E I s) W) (Both (Tape E I s) W) (Finset E) :=
  ((addSparse m J univ (spread δ D u)).withData
    (.pair .fst (.seq .snd (copy D u))) (fun _ => .pair .snd (.seq .fst .snd))).map (gain J)

def arriveCost (N s a v : ℕ) := a*(v+2)+sparseW N s a + cost N s

def arriveH (N H b : ℕ) := b + sparseH N b + peak N H b

omit [DecidableEq U] [Fintype U] [Fintype I] [Online.Address E] [Online.Address I] [Online.Address U] in
theorem combination_unit (h : D.Good g b a v x Z)
    (hδ : ∀ i, A.col (δ i) = (1 : Matrix E E K).col i) (u : U) :
    combination A (spread δ D u) (fun i => Z i.val u) = Z.col u := by
  have he : A.submatrix id (spread δ D u) = pick (1 : Matrix E E K) (D.slots u) := by
    ext i j
    exact congrFun (hδ j.val) i
  rw [combination,he]
  ext i
  have hv := h.supported_sum (1 : Matrix E E K) i u
  rw [Matrix.one_mul] at hv
  exact hv.symm

omit [DecidableEq U] [Fintype U] [Online.Address I] [Online.Address U] in
theorem arrival_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hδ : ∀ i, A.col (δ i) = (1 : Matrix E E K).col i)
    (hd : D.Good g b a v x Z) (ha : a ≤ N) (hb : 2 ≤ b) (u : U) :
    ∃ P' J' T', J ⊆ J' ∧ Holds g N b A P' J' (V ⊔ K ∙ Z.col u) T' ∧
      Flow.Holds (arrival m δ D u J) (height g) (T.tape,x) (T'.tape,x) J'
        (arriveCost N s a v + bill s N t J.card J'.card) (arriveH N H b) := by
  have hh : ∀ i : D.slots u, height g (Z i.val u) ≤ b :=
    fun i => (hd.read _ _ i.2).small
  have hx : ∀ i : E, height g (combination A (spread δ D u) (fun i => Z i.val u) i) ≤ b := by
    rw [combination_unit hd hδ]
    intro i
    change height g (Z i u) ≤ b
    by_cases hi : i ∈ D.slots u
    · exact (hd.read _ _ hi).small
    · rw [hd.outside i u hi]; exact (height_zero g).trans hb
  have hw : Fintype.card (D.slots u) ≤ a := (Fintype.card_coe _).le.trans (hd.width _)
  obtain ⟨r,T',ht,_,_,hr⟩ := addSparse_spec hl hf (hw.trans ha)
    (spread δ D u) hh hx (seen_all _)
  rw [combination_unit hd hδ] at ht
  have h₁ : Meets ((Code.fst : Code (Both (Tape E I s) W) _).run (height g)
      (T.tape,x)) T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (Both (Tape E I s) W) _).run (height g)
      (T.tape,x)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((copy D u).run (height g) x) (fun i => Z i.val u)
      (a*(v+2)) b :=
    (Code.tab_meets (fun i : D.slots u => (hd.read _ _ i.2).meets)).weaken
      (Nat.mul_le_mul_right _ hw) le_rfl
  have h₄ := hr.withData (g := fun _ => .pair .snd (.seq .fst .snd)) (k := 0) (c := 0)
    (z := (T'.tape,x)) (pair_meets h₁ (seq_meets h₂ h₃)) ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,_,T',gain_mono _ _,ht,Flow.Holds.weaken (h₄.map (gain J)) ?_ ?_⟩
  · have hq := Nat.mul_le_mul_left N
      (Nat.add_le_add_right (Nat.mul_le_mul_left (readCost s+4) hw) 3)
    unfold arriveCost sparseW
    omega
  · unfold arriveH; omega

def deliver (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck W E U) :
    List U → Finset E → Flow (Both (Tape E I s) W) (Both (Tape E I s) W) (Finset E)
  | [],J => .ret J
  | u::l,J => (arrival m δ D u J).bind fun J' => deliver m δ D l J'

omit [Fintype U] [Online.Address I] [Online.Address U] in
theorem deliver_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hδ : ∀ i, A.col (δ i) = (1 : Matrix E E K).col i)
    (hd : D.Good g b a v x Z) (ha : a ≤ N) (hb : 2 ≤ b) (l : List U) :
    ∃ P' J' T', J ⊆ J' ∧ Holds g N b A P' J' (V ⊔ space Z l.toFinset) T' ∧
      Flow.Holds (deliver m δ D l J) (height g) (T.tape,x) (T'.tape,x) J'
        (l.length*arriveCost N s a v + bill s N t J.card J'.card) (arriveH N H b) := by
  induction l generalizing P J V T with
  | nil =>
    refine ⟨P,J,T,fun _ h => h,by simpa [space] using hf,?_⟩
    rw [deliver]
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons u l ih =>
    obtain ⟨P₁,J₁,T₁,hJ₁,h₁,hw₁⟩ := arrival_spec hl hf hδ hd ha hb u
    obtain ⟨P₂,J₂,T₂,hJ₂,h₂,hw₂⟩ := ih h₁
    rw [deliver,List.toFinset_cons,space_insert,sup_comm _ (K ∙ _),← sup_assoc]
    refine ⟨P₂,J₂,T₂,hJ₁.trans hJ₂,h₂,Flow.Holds.weaken
      (Flow.Holds.bind hw₁ hw₂) ?_ (by omega)⟩
    have hq := bill_join (card_le_card hJ₁) (card_le_card hJ₂) s N t
    rw [List.length_cons,Nat.succ_mul]
    omega

end Rank2.Large.Residual
