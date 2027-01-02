import NR15.Root.Packets

/-! An exact terminal failure deletes an arm forever from a monotone
sequence of choices. No color restriction is imposed on prescribed
pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Binary
open NR53 NR53.Skew Finset
variable {F I E U : Type} [Field F] [Fintype I] [DecidableEq I]
  [DecidableEq E] [DecidableEq U]
  {K : Matrix I I F} {χ : I → Bool}
  {pairs : E → Bool → I} {unit : U → I} {X X' : Finset E} {Y Y' : Finset U}

theorem membership (h : Function.Injective (axisOf pairs unit X Y))
    (x : X' ⊆ X) (y : Y' ⊆ Y) (e : E) (he : e ∈ X) (b : Bool)
    (m : pairs e b ∈ packet pairs unit X' Y') : e ∈ X' := by
  let i : Labels X Y := .inl (⟨e,he⟩,b)
  rcases mem_packet.mp m with ⟨v,hv,d,u⟩ | ⟨v,hv,u⟩
  · have z := h (a₁ := Sum.inl (⟨v,x hv⟩,d)) (a₂ := i) u
    have a : v = e := congrArg (fun l => l.1.val) (Sum.inl.inj z)
    exact a ▸ hv
  have z := h (a₁ := Sum.inr ⟨v,y hv⟩) (a₂ := i) u
  dsimp only [i] at z; cases z

theorem project_pair (alt : Alt K) (side : Graded K χ Bool.not)
    (g : Function.Injective (axisOf pairs unit X Y))
    (p : Schur.Nonsingular K (packet pairs unit X Y))
    (no : ∀ H ⊆ X, Schur.Nonsingular K (packet pairs unit H ∅) → H = ∅)
    {e : E} (he : e ∈ X) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, Y'.card = 2 ∧ e ∈ X' ∧
      Schur.Nonsingular K (packet pairs unit X' Y') := by
  obtain ⟨x,hx,y,hy,c,h,t⟩ := portion alt side g p (pairs e false)
    (mem_packet.mpr (Or.inl ⟨e,he,false,rfl⟩))
  have w := membership g hx hy e he false h
  refine ⟨x,hx,y,hy,c.resolve_left ?_,w,t⟩
  intro z
  rw [card_eq_zero.mp z] at t
  exact (notMem_empty e) ((no x hx t) ▸ w)

theorem project_single (alt : Alt K) (side : Graded K χ Bool.not)
    (g : Function.Injective (axisOf pairs unit X Y))
    (p : Schur.Nonsingular K (packet pairs unit X Y))
    {i : U} (hi : i ∈ Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, Y'.card = 2 ∧ i ∈ Y' ∧
      Schur.Nonsingular K (packet pairs unit X' Y') := by
  obtain ⟨x,hx,y,hy,c,h,t⟩ := portion alt side g p (unit i)
    (mem_packet.mpr (Or.inr ⟨i,hi,rfl⟩))
  have v : i ∈ y := by
    rcases mem_packet.mp h with ⟨e,m,b,eq⟩|⟨u,m,eq⟩
    · have z := g (a₁ := Sum.inl (⟨e,hx m⟩,b)) (a₂ := Sum.inr ⟨i,hi⟩) eq
      cases z
    have z := g (a₁ := Sum.inr ⟨u,hy m⟩) (a₂ := Sum.inr ⟨i,hi⟩) eq
    have e : u = i := congrArg Subtype.val (Sum.inr.inj z)
    exact e ▸ m
  exact ⟨x,hx,y,hy,c.resolve_left (card_pos.mpr ⟨i,v⟩).ne',v,t⟩

end NR15.Root.Binary
