import NR15.Flag.MenuOffers
import NR15.Flag.StationAsk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {U : Set ℕ} {row : Ids}

theorem given (f : Guard uid n A D U) (h : t < n)
    (a : Ready s (A t))
    (y : Beam.Lists uid s false (A (t+1)).chart.dom row)
    (b : (D t).demand ≤ l)
    (w : Offers s uid (A t) (D t) P) :
    Given s uid (A t) (D t) (A (t+1)) l row (first P) := by
  have pin := f.pins t h
  have link : ∀ a, ¬ (D t).links (named (D t)) a :=
    fun a e => (Nat.lt_succ_self _).ne (f.only _ h _ _ e _ h rfl).1
  have side : ∀ i, i ∉ U → (∀ a, ¬ (D t).links i a) → i ∉ Tile.names (first P).1 := by
    intro i q z y
    rcases w.origin false false true i y with ⟨a,k,_⟩ | ⟨_,_,item,a,b,l,r,k⟩
    · exact z a k
    exact q (f.base _ h _ _ _ _ _ _ k).1
  have phys : ∀ i ∈ U, i ∉ Tile.names row := by
    intro i v r
    obtain ⟨p,rfl⟩ := y.named i r
    exact f.physical p v
  refine ⟨y,b,?_,fun i p => phys i (f.old _ h.le p),
    fun i p => phys i (f.old _ h p),⟨fun p => pin (f.writable _ h _ p),side _ pin link⟩,
    ?_,?_,fun _ _ _ _ _ _ => w.pairs true _ _ _ _ _ _⟩
  · intro i v
    have r := f.old _ h.le v
    refine ⟨fun u => ?_,fun q => pin (q ▸ r)⟩
    rcases w.origin false false true _ u with ⟨c,k,_⟩ | ⟨_,_,item,c,d,l,r₁,k⟩
    · exact f.links _ h _ _ k r
    exact (a.low i v).not_ge (f.base _ h _ _ _ _ _ _ k).2
  · intro i v p
    obtain ⟨q,d,z⟩ := f.side _ h _ _ _ p
    exact ⟨fun k => q (f.writable _ h _ k), side i q (z _ h),d _ h⟩
  intro i a p
  exact ⟨fun k => f.links _ h _ _ p (f.writable _ h _ k),
    w.links false false true i a p (.inl rfl) (.inl rfl)⟩

end NR15.Flag.Aux.Station.Menu

