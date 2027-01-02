import NR15.Flag.MenuBlack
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


variable {I : Type} [Fintype I] [DecidableEq I]
    {L₀ : Type} [DecidableEq L₀] {d : I → Ledger F N L₀}
    {w : I → ℤ} {v : I → ℕ} {addr : Deck.Cells d → ℕ} {q : Black}
    {axis : I → Fin N} {u : I}
    (h₁ : Deck.Source d (s ∘ axis) w v addr q.1)
    (chosen : q.2.1 = v u)
    (routes : ∀ l, q.2.2 (addr ⟨l,none⟩) = uid (axis l))
    (loc : ∀ l, axis l ∈ B.chart.dom ↔ l=u)
    (hub : ∀ i a, e.links i a ↔ ∃ l, addr ⟨l,none⟩ = i ∧ axis l = a)
    (empty : ∀ i item a b l r, ¬ e.pair i item a b l r)

include h₁ chosen routes loc hub empty in
theorem offered : Offers s uid B e (black F q) := by
  have listed : Tile.names q.1.1 = NR15.Root.DNS.names v := h₁.list.1
  constructor
  · intro b c f i a v₁ g z
    obtain ⟨l,rfl,rfl⟩ := (hub _ _).mp v₁
    have m : v l ∈ Tile.names q.1.1 := listed.symm ▸ NR15.Root.DNS.named v l
    refine ⟨black_mem.mpr ⟨v l,m,?_,?_,h₁.hub l⟩,?_⟩
    · rw [h₁.color,decide_eq_true_eq]
      exact g
    · rw [chosen,h₁.first.ne_iff]
      exact z.imp_right (mt (loc l).mpr)
    have r := black_item (F:=F) m
    rw [h₁.hub,routes] at r
    exact r
  · exact fun _ _ _ _ _ _ _ m => (empty _ _ _ _ _ _ m).elim
  intro b c f i m
  obtain ⟨k,o,_,g,r₀⟩ := black_mem.mp m
  rw [listed] at o
  obtain ⟨l,_,rfl⟩ := mem_image.mp o
  refine .inl ⟨axis l,(hub _ _).mpr ⟨l,(h₁.hub l).symm.trans r₀,rfl⟩,?_⟩
  rw [chosen,h₁.first.ne_iff] at g
  exact g.imp_right (mt (loc l).mp)

end NR15.Flag.Aux.Station.Menu

