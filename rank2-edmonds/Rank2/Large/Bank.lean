import Rank2.Large.Order
import Rank2.Large.Fees

/-! A bank of delayed residual dictionaries. The original columns
offered to different copies may differ, but each new constraint
tested independent locally is sent to every copy. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Bank
open Matrix Finset Module Cache Residual Code Run
variable {B E I K U : Type} [Fintype B] [Online.Address B] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U]
  [DecidableEq E] [DecidableEq I] [DecidableEq B] [DecidableEq U]
  [Field K] [DecidableEq K]
  {s N t H b a v : ℕ} {A : Matrix E I K} {g : Gauge K}
  {m : MM.Product E I (Fin s)} {J : B → Finset E} {S S' : B → Finset I}
  {V : Submodule K (E → K)} {T : B → Cache.Data E I K s}

abbrev Sheet (B E I : Type) (s : ℕ) := Table B (Tape E I s)

def sheet (T : B → Cache.Data E I K s) : Sheet B E I s K := fun i => (T i).tape

def Ready (g : Gauge K) (N b : ℕ) (A : Matrix E I K) (V : Submodule K (E → K))
    (S : B → Finset I) (J : B → Finset E) (T : B → Cache.Data E I K s) :=
  ∀ i, ∃ P, Holds g N b A P (J i) (V ⊔ space A (S i)) (T i)

def start (B : Type) [Fintype B] (s : ℕ) : Code (Mat E I) (Sheet B E I s) :=
  .seq (Cache.init s) (.tab fun _ => .arg)

omit [DecidableEq B] [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem start_ok (hl : Limits m g A N b t H) (B : Type) [Fintype B] :
    ∃ T : B → Cache.Data E I K s, Ready g N b A ⊥ (fun _ => ∅) (fun _ => ∅) T ∧
      Meets ((start B s).run (height g) A) (sheet T)
        (26*(N*N) + Fintype.card B*2) (peak N H b) := by
  obtain ⟨T,hT,hr⟩ := init_spec hl
  have hh (_ : B) : Meets ((Code.arg : Code (Tape E I s) _).run (height g) T.tape)
      T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨fun _ => T,fun _ => ⟨1,by simpa [space] using hT⟩,
    (seq_meets hr (tab_meets hh)).weaken le_rfl (by omega)⟩

def roll (m : MM.Product E I (Fin s)) (S S' : B → Finset I) (J : B → Finset E) :
    Flow (Sheet B E I s) (Sheet B E I s) (B → Finset E) :=
  (Flow.many (fun i => (augment m (S i) (S' i) (J i)).left (Sheet B E I s)) J).pre
    (.pair .arg .arg) |>.post fun _ => .fst

theorem roll_ok (hl : Limits m g A N b t H)
    (h : Ready g N b A V S J T) (hs : ∀ i, S i ⊆ S' i) (a v : ℕ) :
    ∃ J' T', (∀ i, J i ⊆ J' i) ∧ Ready g N b A V S' J' T' ∧
      Flow.Holds (roll m S S' J) (height g) (sheet T) (sheet T') J'
        (Fintype.card B*(22*N+4)+fee N s t a v (finrank K V) (finrank K V) S S' J J')
        (peak N H b) := by
  choose P hp using h
  choose P' J' T' hj hp' hr using fun i => augment_spec hl (hp i) (hs i)
  have hw := Flow.many_ok J (x := sheet T) (y := sheet T') (z := J')
    (fun i => (hr i).left (sheet T))
  rw [fee_roll N s t a v (finrank K V)] at hw
  have hf : Meets ((Code.pair .arg .arg :
      Code (Sheet B E I s) (Both (Sheet B E I s) (Sheet B E I s))).run (height g)
      (sheet T)) (sheet T,sheet T) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨J',T',hj,fun i => ⟨_,hp' i⟩,
    ((hw.pre hf).post (f := fun _ => .fst) (z := sheet T') (t := 0) (b := 0)
      ⟨rfl,le_rfl,le_rfl⟩).weaken (by omega) (by omega)⟩

variable {W : Wire} {x : W K} {D : Deck W E U} {Z : Matrix E U K}
  {δ : E → I} {F : Finset U}

def install (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck W E U)
    (F : Finset U) (J : B → Finset E) :
    Flow (Both (Sheet B E I s) W) (Both (Sheet B E I s) W) (B → Finset E) :=
  Flow.many (fun i => deliver m δ D (Online.ordered F) (J i)) J

omit [DecidableEq I] [Online.Address I] in
theorem install_ok (hl : Limits m g A N b t H)
    (h : Ready g N b A V S J T) (hδ : ∀ i, A.col (δ i) = (1 : Matrix E E K).col i)
    (hd : D.Good g b a v x Z) (ha : a ≤ N) (hb : 2 ≤ b)
    (hf : V ⊔ space Z F = V ⊔ Z.mulVecLin.range)
    (hc : finrank K V + F.card = finrank K (V ⊔ Z.mulVecLin.range : Submodule K (E → K))) :
    ∃ J' T', (∀ i, J i ⊆ J' i) ∧ Ready g N b A (V ⊔ Z.mulVecLin.range) S J' T' ∧
      Flow.Holds (install m δ D F J) (height g) (sheet T,x) (sheet T',x) J'
        (Fintype.card B*4 + fee N s t a v (finrank K V)
          (finrank K (V ⊔ Z.mulVecLin.range : Submodule K (E → K))) S S J J')
        (arriveH N H b) := by
  choose P hp using h
  choose P' J' T' hj hp' hr using fun i => deliver_spec hl (hp i) hδ hd ha hb (Online.ordered F)
  have hw := Flow.many_ok J (x := sheet T) (y := sheet T') (z := J') hr
  rw [Online.length_ordered,fee_extend N s t a v (finrank K V) F.card S,hc] at hw
  refine ⟨J',T',hj,fun i => ⟨P' i,?_⟩,hw⟩
  have hh := hp' i
  rwa [Online.ordered_toFinset,sup_right_comm,hf] at hh

end Rank2.Large.Bank
