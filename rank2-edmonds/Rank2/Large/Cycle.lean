import Rank2.Large.Order
import Rank2.Large.Sweep

/-! A certified transition between root configurations. The cut
certificate is available after any sufficiently long prefix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n a s N c d t H : ℕ}
  {A : Matrix I E K} {X : Matrix (Slot n I) E K}
  {S : Finset E} {l : E → ℕ}
  {g : Gauge K} {m : Engine n I E s} {T : Buffer n I E K s} {o : Owner n I E}

abbrev Log (n : ℕ) (I E : Type) := (E → ℕ) × Owner n I E × ℕ
abbrev Process (n : ℕ) (I E : Type) (s : ℕ) :=
  Flow (Book n I E s) (Book n I E s) (Log n I E)

def cycle (m : Engine n I E s) (S : Finset E) (d : ℕ)
    (l : E → ℕ) (o : Owner n I E) (c : ℕ) : Process n I E s :=
  (prices o l d).bind fun p =>
    (sweep m S l d p (Online.ordered univ) ∅ o c).bind fun (D',o',c') =>
      (relabel l D' d).map (fun l' => (l',o',c'))

def cycleCost (s N d : ℕ) :=
  2*labelCost N d + N*rootCost N + 3*N * pathCost s N N

theorem cycleCost_mono {a d : ℕ} (h : a ≤ d) (s N : ℕ) :
    cycleCost s N a ≤ cycleCost s N d := by
  unfold cycleCost labelCost
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _) _

structure Current (m : Engine n I E s) (g : Gauge K) (A : Matrix I E K)
    (S : Finset E) (N a d c : ℕ) (T : Buffer n I E K s)
    (o : Owner n I E) (l : E → ℕ) : Prop where
  loaded : Loaded T g N a c T.total
  roots : Roots A S o T.total l d
  labels : ∀ z, l z ≤ d

theorem cycle_spec (hb : Bounds m g A N a t H) (h : Current m g A S N a d c T o l) :
    ∃ T' o' l' c', Current m g A S N a (d+1) c' T' o' l' ∧
      size o ≤ size o' ∧ c ≤ c' ∧ c' + d*size o = c + d*size o' ∧
      Holds (cycle m S d l o c) (height g) T.tape T'.tape (l',o',c')
        (cycleCost s N d + bill s N t c c') (turnH N H (storeH N a)) := by
  have hq := prices_spec (height g) T.tape o l d hb.stack hb.labels h.labels
  obtain ⟨D',o',c',X',T',ha,hv,hp,hu,hm⟩ := sweep_spec hb h.labels h.loaded h.roots.phase
    h.roots.free (Online.ordered univ)
  obtain ⟨rfl,hg⟩ := hv
  have hr : Roots A S o' T'.total (raise l D') (d+1) := by
    apply hp.advance
    intro x hx hn
    exact ⟨h.roots.free x hx (fun hy => hn (ha.held _ hy)),
      Or.resolve_right (hu x (by simp) hx) hn⟩
  refine ⟨T',o',raise l D',c',⟨⟨rfl,hg⟩,hr,?_⟩,ha.grow,ha.inc,ha.steps,?_⟩
  · intro z; unfold raise; have := h.labels z; split <;> omega
  · have hz := relabel_spec (height g) T'.tape l D' d hb.labels h.labels
    have hs := hz.map (fun l' => (l',o',c'))
    unfold cycle
    refine Holds.weaken (Holds.bind hq (Holds.bind hm hs)) ?_ ?_
    · rw [invoiceW,Online.length_ordered,Finset.card_univ]
      have hle := ha.invoice_le s N t (Fintype.card E) hb.labels hb.stack
      have := Nat.mul_le_mul_right (rootCost N) hb.labels
      unfold cycleCost
      omega
    · omega

end Rank2.Large.Paint
