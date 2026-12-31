import NR53.SpeedRunExecute
import NR53.RelayBatchCost
import NR53.FlowPickScan

/-! Construct one interval instruction, including the canonical unused entry. Two scalar comparisons determine an activation or deactivation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Select
open Finset SparseKeys
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {a : I → X} {T : I → ℝ} {n k j m : ℕ} {S : Finset ℕ} {e : Series}
  {b : ℕ → Bool} {f : ℕ → ℕ} {N M : X → ℕ} {g : X × ℕ → Bool} {u : X × ℕ → ℕ}
  {W : I → Finset ℕ} {E : I → Series}
open Alarm Alarm.Segments
variable {σ : X → Bool} {p q : X → Mem ℤ} {j₁ k₁ : X → ℕ} {f₀ g₀ f₁ g₁ : Mem ℤ}
  {b₀ : Bool} {u₁ : X → Series} {o : X → ℤ × ℤ}

theorem order_fixed (r : Fixed F σ) (s : Fixed F p) (t : Fixed F q)
    (v : Fixed F j₁) (w : Fixed F k₁) :
    Fixed F (fun x => Segments.order (σ x) (p x) (q x) (j₁ x) (k₁ x)) := by
  have y := s.get v
  have z := t.get v
  have b := Relay.point_fixed r v y z
  exact (b.fst.fst.pair (r.pair (v.pair (Fixed.by_test (y.sameInt z) v w)))).pair b.snd

def sentinel (n : ℕ) (b : Bool) := Segments.order b (fun _ => 0) (fun _ => 0) n n

def readEdge (n : ℕ) (e : Series) (j : ℕ) := if j < e.1 then e.2 j else n

theorem read_edge (n : ℕ) (f g : Mem ℤ) (j : ℕ) :
    readEdge n (addresses (cuts n f g)) j = Segments.edge n f g j := by
  simp only [readEdge,addresses,Segments.edge,pointAt]
  split <;> simp_all

theorem read_fixed (r : Fixed F N) (p : Fixed F u₁) (v : Fixed F j₁) :
    Fixed F (fun x => readEdge (N x) (u₁ x) (j₁ x)) :=
  Fixed.by_test (v.lt p.fst) (p.snd.get v) r

def orders (n : ℕ) (b : Bool) (f g : Mem ℤ) (e : Series) :=
  tab (sentinel n b) e.1 fun j => Segments.order b f g (readEdge n e j) (readEdge n e (j+1))

theorem orders_eq (n : ℕ) (b : Bool) (f g : Mem ℤ) :
    orders n b f g (addresses (cuts n f g)) = Segments.command n b f g := by
  funext j
  rw [orders]
  by_cases t : j < (cuts n f g).card
  · rw [tab_in _ _ (show j < (addresses (cuts n f g)).1 from t),command_live b t,
      read_edge,read_edge]
  rw [tab_out _ _ (show (addresses (cuts n f g)).1 ≤ j from le_of_not_gt t)]
  have e : Segments.edge n f g j = n := by rw [Segments.edge,pointAt,dite_eq_right t]
  have a : Segments.edge n f g (j+1) = n := by rw [Segments.edge,pointAt,dite_eq_right (by omega)]
  simp only [Segments.command,e,a,sentinel,Segments.order,tab_out _ _ le_rfl]

/-! The generated array is the exact clock stream, including its padding. Work after selecting breakpoints is linear in their number. -/
def commands (n : ℕ) (b : Bool) (f g : Mem ℤ) : Segments.Stream :=
  ((cuts n f g).card,command n b f g)

/-! Streams depend only on the original range of each profile. The inaccessible tail of the unbounded mathematical function is not evaluated. -/
theorem zero_extend (h : ∀ i < n, f₀ i = g₀ i) : tab 0 n f₀ = tab 0 n g₀ := by
  funext i
  by_cases t : i < n
  · rw [tab_in _ _ t,tab_in _ _ t,h _ t]
  rw [tab_out _ _ (le_of_not_gt t),tab_out _ _ (le_of_not_gt t)]

theorem commands_congr (b : Bool) (r : ∀ i < n, f₀ i = f₁ i) (s : ∀ i < n, g₀ i = g₁ i) :
    commands n b f₀ g₀ = commands n b f₁ g₁ := by
  classical
  have t : cuts n f₀ g₀ = cuts n f₁ g₁ := by
    apply filter_congr
    intro i e
    have l := mem_range.mp e
    have y : i-1 < n := by omega
    simp only [Segments.change,r _ l,s _ l,r _ y,s _ y]
  refine Prod.ext (congrArg Finset.card t) (funext fun j => ?_)
  simp only [commands,Segments.command,Segments.edge,t,zero_extend r,zero_extend s]

end NR53.Phys.Uncut.Timeline.Track.Select
