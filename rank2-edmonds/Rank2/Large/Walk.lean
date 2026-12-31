import Rank2.Large.Order
import Rank2.Large.StorePivot

/-! Applying a successful route, accumulating the cost of full cache
materializations across route boundaries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Matrix Run Code Cache
variable {I E K : Type} [Field K] [DecidableEq I] [Fintype I] [Online.Address I] [Fintype E] [Online.Address E]
  {n a s N c t H : ℕ} {g : Gauge K} {A : Matrix I E K}
  {T : Cache.Data (Slot n I) E K s} {o : Owner n I E}
  {X : Matrix (Slot n I) E K}

abbrev Engine (n : ℕ) (I E : Type) (s : ℕ) := MM.Product (Slot n I) E (Fin s)
abbrev Buffer (n : ℕ) (I E K : Type) (s : ℕ) := Cache.Data (Slot n I) E K s

structure Bounds (m : Engine n I E s) (g : Gauge K) (A : Matrix I E K)
    (N a t H : ℕ) : Prop where
  valid : MM.Valid m t H
  small : Small g a A
  rows : Fintype.card I ≤ N
  stack : Fintype.card (Slot n I) ≤ N
  labels : Fintype.card E ≤ N
  positive : 0 < s
  chunk : s ≤ N

structure Loaded (T : Buffer n I E K s) (g : Gauge K) (N a c : ℕ)
    (X : Matrix (Slot n I) E K) : Prop where
  eq : T.total = X
  good : T.Good g (storeH N a) (c%s)

def turn (m : Engine n I E s) (c : ℕ) (j : Slot n I) (x : E) :
    Code (Book n I E s) (Book n I E s) :=
  .keep (factors s j x) (Cache.append m c)

def walk (m : Engine n I E s) : ℕ → Route n I E → Code (Book n I E s) (Book n I E s)
  | _,[] => .arg
  | c,(x,j)::r => .seq (turn m c j x) (walk m (c+1) r)

variable [DecidableEq K] {m : Engine n I E s}

omit [DecidableEq I] [Online.Address I] [Online.Address E] in
theorem Bounds.probes (hb : Bounds m g A N a t H) (hv : Loaded T g N a c X) :
    Probes (entry s) (height g) T.tape X (readCost s) (turnH N H (storeH N a)) := by
  rw [← hv.eq]
  exact fun j x => (entry_meets hv.good hb.stack hb.labels hb.chunk j x).weaken
    le_rfl (by unfold turnH; omega)

omit [Online.Address E] in
theorem turn_spec (hb : Bounds m g A N a t H) (hv : Loaded T g N a c X)
    (hx : Coordinates A o X) {j : Slot n I} {x : E} (hn : X j x ≠ 0) :
    ∃ T' : Buffer n I E K s, Loaded T' g N a (c+1) (pivot X j x) ∧
      Meets ((turn m c j x).run (height g) T.tape) T'.tape
        (turnCost s N + bill s N t c (c+1)) (turnH N H (storeH N a)) := by
  obtain ⟨rfl,ht⟩ := hv
  have hu := hx.small hb.small hb.rows hb.labels
  have hy := (hx.pivot hn).small hb.small hb.rows hb.labels
  have hw : baseH N a ≤ storeH N a := by unfold storeH; omega
  have hq := factors_meets (H := H) ht hu hb.stack hb.labels hb.chunk j x
  obtain ⟨T',he,hg,hr⟩ := append_meets hb.valid ht (hb.positive.trans_le hb.chunk)
    (by unfold storeH; omega) hb.stack hb.labels hb.positive hb.chunk
    (column_height hu j x) (v := T.total.row j) (fun y => (hu j y).trans hw) (hy.mono hw)
  exact ⟨T',⟨he,hg⟩,(keep_meets hq hr).weaken (by unfold turnCost; omega)
    (by unfold turnH; omega)⟩

omit [Online.Address E] in
theorem walk_spec (hb : Bounds m g A N a t H) (hv : Loaded T g N a c X)
    {S D : Finset E} {d : ℕ} {l : E → ℕ} {p : Slot n I → ℕ}
    {r : Route n I E} {x : E} (h : Phase A S l d p D o X)
    (hs : x ∈ S) (hu : ¬Held o x) (hr : Trail l p D o X x r) :
    ∃ T' : Buffer n I E K s, Loaded T' g N a (c+r.length) (revise X r) ∧
      Meets ((walk m c r).run (height g) T.tape) T'.tape
        (r.length * turnCost s N + bill s N t c (c+r.length)) (turnH N H (storeH N a)) := by
  induction r generalizing x o X c T with
  | nil => cases hr
  | cons y r ih =>
    cases hr with
    | last e he =>
      obtain ⟨T',hl,hm⟩ := turn_spec hb hv h.coords e.nz
      refine ⟨T',hl,?_⟩
      rw [walk,walk,List.length_singleton,one_mul]
      exact (seq_meets hm (show Meets ((Code.arg : Code (Book n I E s) _).run
        (height g) T'.tape) T'.tape 0 0 from ⟨rfl,le_rfl,le_rfl⟩)).weaken (by omega) (by omega)
    | step e he tail =>
      obtain ⟨T₁,hl₁,hm₁⟩ := turn_spec hb hv h.coords e.nz
      have ht := tail.above h e.tight (e.dest.real he).1.ge
      obtain ⟨T₂,hl₂,hm₂⟩ := ih hl₁ (h.install hs hu e) (h.valid.sub he)
        (h.valid.shed hu he) ht
      rw [walk,List.length_cons,show c+(r.length+1) = c+1+r.length by omega]
      refine ⟨T₂,hl₂,(seq_meets hm₁ hm₂).weaken ?_ (by omega)⟩
      rw [Nat.succ_mul]
      have := bill_join (Nat.le_add_right c 1) (Nat.le_add_right (c+1) r.length) s N t
      omega

end Rank2.Large.Paint
