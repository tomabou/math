import WLMI.PivotBits.TraceBase

/-! # Lifting an invariant to every instruction of a bounded loop -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model
variable {k r n : ℕ} {x : V} {a b : Twin.Tree}

abbrev edges (r n : ℕ) : Link (Prev r n) (Prev r n) :=
  vec (Fin r) (Twin.opt (Twin.pair same same))
abbrev tableOf (r n : ℕ) : Link (Tab ℚ r n) (Tab ℚ r n) :=
  vec (Fin r) (vec (Fin n) (base (@Eq ℚ)))
abbrev lab (r n : ℕ) : Link (Lab r n) (Lab r n) :=
  vec (Fin r) (Twin.opt same)
abbrev tables (r n : ℕ) : Link (Pair ℚ r n) (Pair ℚ r n) :=
  let t := Twin.pair (tableOf r n) (lab r n)
  Twin.pair t t
abbrev weight (n : ℕ) : Link (Wt n) (Wt n) := vec (Fin n) same
abbrev costs (r : ℕ) : Link (Prices r) (Prices r) := Twin.pair (weight r) (weight r)
abbrev path (r n : ℕ) : Link (Plan r n) (Plan r n) :=
  Twin.pair same (Twin.pair (edges r n) (costs r))
abbrev current (r n : ℕ) : Link (State ℚ r n) (State ℚ r n) :=
  Twin.pair (tables r n) (costs r)
abbrev best (r n : ℕ) : Link (Collect ℚ r n) (Collect ℚ r n) :=
  Twin.pair (current r n) (lab r n)
abbrev node (r n : ℕ) : Link (Pair ℚ r n × Fin r) (Pair ℚ r n × Fin r) :=
  Twin.pair (tables r n) same

theorem typed {X Y : Type} (q : X → V) (w : Y → V) (f : X → X ⊕ Y)
    (P : X → Prop) {u : X} (hu : P u)
    (hp : ∀ x y, P x → f x = .inl y → P y)
    (ha : OK k a x) (hi : out a x = q u)
    (hb : ∀ y, P y → OK k b (.prod x (q y)))
    (hs : ∀ y, (out b (.prod x (q y))).out = (f y).map q w) :
    OK k (.repeatUntil n a b) x := by
  apply bounded (fun v => ∃ t, P t ∧ v = q t) ha ⟨u,hu,hi⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hb t ht
  · rintro _ ⟨t,ht,rfl⟩ z he
    rw [hs] at he
    cases hg : f t with
    | inl y =>
      rw [hg] at he
      cases he
      exact ⟨y,hp t y ht hg,rfl⟩
    | inr y =>
      rw [hg] at he
      contradiction

end WLMI.PivotBits.TraceCheck
