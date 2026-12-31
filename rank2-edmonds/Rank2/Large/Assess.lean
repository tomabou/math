import Rank2.Large.Review

/-! Semantic postconditions of one local test. The running equation
space remains included in the preceding one. Any actual failure
exhibits a row from which to start the backward traversal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer

variable {m a b : ℕ} {K J I T : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {G : Finset (Fin m)} {C Z : Matrix (Line m) (Line m) K}
  {L : Matrix I (Line m) K} {i : Fin m}
  {X : Matrix (Line G.card) (Line G.card) K}
  {A : Matrix (Line G.card) T K} {r : T → Option (Fin m)}
  {V W : Submodule K (Line m → K)}

structure Survey (a : ℕ) (p : Zones (Fin m)) (e : Epoch m J K)
    (C Z : Matrix (Line m) (Line m) K) (L : Matrix I (Line m) K) : Prop where
  valid : p.Valid a
  separate : Separate p L
  prior : Prior p C e.rhs Z
  changes : Rows (C-e.base) e.changes
  same : p.active = e.active
  inputs : ann Z = e.input

structure Recorded (e : Epoch m J K) (V : Submodule K (Line m → K)) : Prop where
  ledger : Ledger e V
  sub : V ≤ e.input

omit [Fintype J] in
theorem Recorded.empty (e : Epoch m J K) : Recorded e ⊥ := ⟨Ledger.empty e,bot_le⟩

omit [Fintype J] in
theorem Recorded.add (h : Recorded e V) (h' : Recorded e W) : Recorded e (V ⊔ W) :=
  ⟨h.ledger.add h'.ledger,sup_le h.sub h'.sub⟩

theorem Recorded.later {f : Epoch m J K} (h : Recorded e V) (hf : e.Continues f) :
    Recorded f V := ⟨h.ledger.later hf,h.sub.trans hf.tests⟩

def Fails (p : Zones (Fin m)) (i : Fin m) (k : I)
    (e : Epoch m J K) (C Z : Matrix (Line m) (Line m) K) (L : Matrix I (Line m) K) :=
  i ∈ p.active ∧ invokes (p.group i) C e.rhs Z
    (Review.oneRow (L*(axis K (p.group i))ᵀ) k)

def Outcome (g : Gauge K) (b : ℕ) (p : Zones (Fin m)) (i : Fin m)
    (e : Epoch m J K) (C Z : Matrix (Line m) (Line m) K) (L : Matrix I (Line m) K)
    (G : Finset (Fin m)) (X : Matrix (Line G.card) (Line G.card) K) : Option I → Prop
  | none => Small g b X ∧ Recorded e (pushSpace G X) ∧ Credit p C e.rhs Z L (pushSpace G X) i
  | some k => Fails p i k e C Z L

theorem Survey.assess (h : Survey a p e C Z L) (hg : G = p.group i) (hi : i ∈ p.active)
    (hs : Sourced p G C e.rhs Z A r) {o : Option I}
    (hr : Review.OutputOK g b (L*(axis K G)ᵀ) (localM G C) A X o) :
    Outcome g b p i e C Z L G X o := by
  subst G
  cases o with
  | none =>
    obtain ⟨hx,Y,he,ht,hl⟩ := hr
    have hf := hs.test ht
    have hp := pass_test hf he
    have hm := (h.prior.active hi).constraints le_rfl hp
    exact ⟨hx,⟨Ledger.pass h.changes h.inputs hp,hm.trans h.inputs.le⟩,
      Credit.pass rfl hi hf he hl⟩
  | some k =>
    refine ⟨hi,fun hn => hr ?_⟩
    rw [← passive_all] at hn ⊢
    exact hn.restrict hs.spans.le

omit [Fintype J] in
theorem Survey.skip (h : Survey a p e C Z L) (hg : G = p.group i) (hi : i ∉ p.active)
    (hb : 2 ≤ b) (g : Gauge K) :
    Outcome g b p i e C Z L G 1 none := by
  subst G
  have hd : Disjoint (p.group i) e.active := by
    rw [← h.same,disjoint_left]
    exact fun _ hj ht => hi ((h.valid.shared hj).mp ht)
  have hm := h.prior.gone hi
  rw [h.inputs] at hm
  exact ⟨(small_identity _ _).mono hb,⟨Ledger.gone _ hd,by rwa [push_id]⟩,
    Credit.skip hi C e.rhs Z L⟩

end Rank2.Large
