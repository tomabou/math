import NR15.Flag.GlassPay
import NR53.PageBound
import NR53.ReplaceNode

/-! For one black axis its slots form a chain. All claims use the
original numbering including the sentinel after the last slot. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

def has (κ : Replace.Packet F) (i t : ℕ) := (κ.2.1.2 t).2.2.2.2 i

def Ordered (n : ℕ) (κ : Replace.Packet F) : Prop :=
  ∀ i < n, ∀ j < n, ∀ a b, a ≤ b → b < κ.1 → has κ i a → has κ i b →
    has κ j a → has κ j b

def Shade (n d : ℕ) (κ : Replace.Packet F) : Prop :=
  d ≤ n ∧ ∀ t < κ.1, ∃ i < d, has κ i t

structure Path (κ : Replace.Packet F) (i : ℕ) (u : Ids) : Prop where
  data : Lists (has κ i) κ.1 u
  strict : ∀ {a b}, a < b → b < u.1 → u.2 a < u.2 b

def list (κ : Replace.Packet F) (i : ℕ) :=
  enumerate (has κ i) κ.1

theorem listed : Path κ i (list κ i) :=
  ⟨enumerate_spec _ _,Postorder.Split.Pages.enum_lt _ _⟩

theorem Path.mono (v : Path κ i u) (a : k ≤ t) (b : t < u.1) : u.2 k ≤ u.2 t := by
  rcases a.eq_or_lt with rfl|h
  · exact le_rfl
  exact (v.strict h b).le

theorem Path.bound (v : Path κ i u) : u.1 ≤ κ.1 := by
  have g (k) (h : k < u.1) : k ≤ u.2 k := by
    induction k with
    | zero => omega
    | succ k ih => exact (ih (by omega)).trans_lt (v.strict (Nat.lt_succ_self _) h)
  by_contra h
  have w : κ.1 < u.1 := not_le.mp h
  exact ((g _ w).not_gt (v.data.valid _ w).1)

def reaches (κ : Replace.Packet F) (u : Ids) (j b : ℕ) :=
  if decide (b < u.1) then has κ j (u.2 b) else true

def first (κ : Replace.Packet F) (u : Ids) (j : ℕ) :=
  Bisect.boundary (reaches κ u j) u.1

def endpoint (κ : Replace.Packet F) (u : Ids) (k : ℕ) :=
  if k < u.1 then u.2 k else κ.1

def meet (κ : Replace.Packet F) (u : Ids) (j : ℕ) :=
  endpoint κ u (first κ u j)

theorem found (κ : Replace.Packet F) (u : Ids) (j : ℕ) :
    first κ u j ≤ u.1 ∧
    (first κ u j < u.1 → has κ j (u.2 (first κ u j))) ∧
    (0 < first κ u j → has κ j (u.2 (first κ u j-1)) = false) := by
  have z : reaches κ u j u.1 = true := by simp [reaches]
  obtain ⟨p,v,m⟩ := Bisect.spec z
  change first κ u j ≤ u.1 at p
  refine ⟨p,?_,?_⟩
  · intro h
    change reaches κ u j (first κ u j) = true at v
    simpa [reaches,h] using v
  intro h
  have a : first κ u j - 1 < u.1 := by omega
  have e : reaches κ u j (first κ u j-1) = false := m h
  simpa [reaches,a] using e

variable (z : Ordered n κ) (v : Path κ i u) (p : i < n) (e : j < n)
include z v p e

theorem Path.reached (s : k < u.1) :
    first κ u j ≤ k ↔ has κ j (u.2 k) := by
  have f := found κ u j
  have r := v.data.valid k s
  constructor
  · intro h
    have a := h.trans_lt s
    exact z i p j e _ _ (v.mono h s) r.1 (v.data.valid _ a).2 r.2 (f.2.1 a)
  intro h
  by_contra g
  have a : first κ u j - 1 < u.1 := by omega
  have b := v.data.valid _ a
  have m := z i p j e _ _ (v.mono (show k ≤ first κ u j-1 by omega) a) b.1 r.2 b.2 h
  rw [f.2.2 (by omega)] at m
  cases m

theorem Path.seen (b : t ≤ κ.1) :
    t ≤ meet κ u j ↔ ∀ a < t, ¬(has κ i a ∧ has κ j a) := by
  constructor
  · rintro g a h ⟨x,y⟩
    obtain ⟨k,d,rfl⟩ := v.data.all _ (h.trans_le b) x
    have h₀ := (Path.reached z v p e d).mpr y
    rw [meet,endpoint,ite_eq_left (h₀.trans_lt d)] at g
    exact (v.mono h₀ d).not_gt (h.trans_le g)
  intro g
  rw [meet,endpoint]
  split
  next h =>
    exact le_of_not_gt fun q => g _ q ⟨(v.data.valid _ h).2,(found _ _ _).2.1 h⟩
  exact b

end NR15.Flag.Glass
