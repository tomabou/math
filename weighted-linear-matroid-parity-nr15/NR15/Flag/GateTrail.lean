import NR15.Flag.GateRetire

/-! One retirement may cross different plates, with different sets of
variables, dimensions and side choices. Only the significance of
"strictly older" is carried between adjacent steps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I} {j : J} {e : E} {n : ℕ}
  {s : Setting o stem v u E J} {A : Wedge.Form F (N → F)}


variable {L k : ℕ} {hit earlier after : Prop}

/-- A stage which does not use a heavy child needs no change of
significance. An active one is evaluated with its own physical data. -/
inductive Trail (L : ℕ) : ℕ → Prop → Prop → Prop → Prop where
  | skip {k : ℕ} {a b : Prop} (f : a → b) : Trail L k False a b
  | step {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
      {o : C → H} {stem : H → N} {v : C → N → F}
      {u : I → Probe F (N → F)} {s : Setting o stem v u E J}
      {A : Wedge.Form F (N → F)} (r : s.Retirement A)
      (g : s.NeutralFree A) {hit earlier after : Prop}
      (here : earlier → r.prior) (leave : r.early → after)
      (live : hit → r.live) (cut : hit → Nonempty (r.Bracket L)) :
      Trail L r.price hit earlier after

namespace Trail

theorem keep (t : Trail L k hit earlier after) : earlier → after := by
  cases t with
  | skip f => exact f
  | step r _ here leave => exact fun a => leave (r.keep (here a))

theorem cheap (t : Trail L k hit earlier after) (a : hit) (b : k < L) : after := by
  cases t with
  | skip => exact a.elim
  | step r g here leave live cut =>
    obtain ⟨w⟩ := cut a
    exact leave (w.cheap g b)

theorem large (t : Trail L k hit earlier after) (a : hit) (b : k < L) : ¬ earlier := by
  cases t with
  | skip => exact a.elim
  | step r g here leave live cut =>
    obtain ⟨w⟩ := cut a
    exact fun h => w.large g b (live a) (here h)

theorem passage {used : ℕ → ℕ} {hit earlier : ℕ → Prop}
    (t : ∀ i < n, Trail L (used i) (hit i) (earlier i) (earlier (i+1))) :
    Passage (range n) used hit earlier L := by
  refine ⟨?_,fun i hi => (t i (mem_range.mp hi)).cheap,
    fun i hi => (t i (mem_range.mp hi)).large⟩
  intro i hi j hj h prior
  have m := mem_range.mp hj
  clear hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · rwa [← eq]
    exact (t _ (by omega)).keep (ih lt (by omega))

end Trail

theorem Retirement.follow {r : s.Retirement A} {X : Type*} (index : Finset X)
    (old : Set X) (w : X → F)
    (copy : ∀ i ∈ index, i ∉ old → ∃ e ∈ r.tests, w i = s.row e r.output)
    (a : r.early) : ∀ i ∈ index, i ∉ old → w i = 0 := by
  intro i b c
  obtain ⟨e,z,h⟩ := copy i b c
  exact h.trans (a e z)

end NR15.Flag.Pf.Tag.Setting
