import NR53.Stacked
import NR53.ClockInvariant
import NR53.OldGates
import NR53.PortAlgebra

/-! Each gate fee is even. The proof follows the raw family down every suspended shelf and uses only the parity of its prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {L : Set (Fin n)} {S : Set H} {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {Q : FamilyOut F (Fin n)} {w : ℤ} {y : Ext F (Fin n → F)}
  {g : Fin n → Prop} {m : Fin n → Fin n}

def WholePairs (Q : FamilyOut F (Fin n)) := ∀ w y, Wedge.Raw Q w y → w % 2 = 0

theorem join_even (e : ∀ k ∈ S, WholePairs (P k)) : WholePairs (Join P S) := by
  rintro w y ⟨a,z,t⟩
  induction t with
  | empty => rfl
  | take k p _ ih =>
    have v := e _ k _ _ ⟨_,_,p⟩
    have q := ih (fun i h => e _ h.1)
    omega

theorem Shelf.whole (u : Shelf s p h j L Q)
    (same : ∀ i ∈ L, ∀ k ∈ L, p i % 2 = p k % 2) : WholePairs Q := by
  induction u with
  | flat a _ _ v =>
    rw [v]
    rintro w y ⟨b,z,⟨rfl,_⟩|⟨i,c,_,rfl,_⟩⟩
    · rfl
    have t := same _ c _ a
    omega
  | high _ _ _ _ eq _ a _ _ _ ih =>
    intro w y q
    obtain ⟨z,hz,_⟩ := (a.raw _ _).mp q
    refine join_even (fun k e => ih k e ?_) _ _ hz
    intro i b j c
    have y := a.subset _ e b
    have z := a.subset _ e c
    have u := same _ y _ z
    rw [eq _ y,eq _ z,stretch,stretch] at u
    split at u <;> split at u <;> omega

theorem Stacked.whole (u : Stacked R x P) (S : Set H) :
    WholePairs (Join P S) := by
  refine join_even fun k _ => (u.saved k).whole ?_
  intro i a j b
  change R.ofAxis i = k at a
  change R.ofAxis j = k at b
  have d := congrArg Fin.val ((u.root.same i).symm.trans
    ((congrArg (fun k => tint (x.1.1.1.2 (R.hub k).val)) (a.trans b.symm)).trans (u.root.same j)))
  simp only [tint] at d
  unfold evalAt
  omega

theorem Stacked.fee_even (u : Stacked R x P) (f : fees R P (axis F i) w) :
    w % 2 = 0 := by
  obtain ⟨b,y,z,e,_⟩ := f
  exact u.whole Set.univ _ _ ⟨b,z,e⟩

/-! The same exposure supplies a nonnegative fee before moving. Excluding equality gives a gap of two. -/
theorem Stacked.fee_floor (u : Stacked R x P) (gate : x.1.1.2.1 + x.1.1.1.2 i.val = 0)
    (f : fees R P (axis F i) w) : -2*x.1.1.2.1 ≤ w := by
  have b : quote x.1.1 (axis F i) (-2*x.1.1.2.1) := by
    constructor
    · intro j z
      have r : j = i := Classical.byContradiction fun h => z (Pi.single_eq_of_ne h _)
      subst j
      unfold evalAt
      omega
    exact ⟨i,by simp [axis],by unfold evalAt; omega⟩
  obtain ⟨d,z,t,v,f⟩ := f
  exact (u.root.tariff.test b (v.bound (fun i _ => (u.saved.shape paint_odd).real i)).1).1 f

theorem Stacked.fee_rise (u : Stacked R x P)
    (gate : x.1.1.2.1 + x.1.1.1.2 i.val = 0)
    (stop : ¬fees R P (axis F i) (-2*x.1.1.2.1)) :
    ∀ w, fees R P (axis F i) w → 2-2*x.1.1.2.1 ≤ w := by
  intro w f
  have a := u.fee_floor gate f
  have b := u.fee_even f
  have c : w ≠ -2*x.1.1.2.1 := fun v => stop (v ▸ f)
  omega

/-! At either endpoint a suspended gate with zero top length has precisely the raw output of a two-axis leaf. -/
theorem Portals.aux_of_flat (a : Portals R x P g m)
    (flat : ∀ i, g i → (piles n x i).1 = 0) :
    Auxiliary R P g m (evalAt n x.1.1.1.2) (paint n x.1.1) := by
  refine ⟨a.stack.saved.shape paint_odd,paint_odd,a.gates,a.head,a.single,?_⟩
  intro i b
  have u : (piles n x (R.hub (R.ofAxis i))).1 = 0 := by rw [a.head _ b,flat _ b]
  have h₀ := a.stack.saved (R.ofAxis i)
  have v : ∀ k ∈ {j | R.ofAxis j = R.ofAxis i}, (piles n x k).1 = 0 :=
    fun k h => (h₀.size k h).trans u
  exact shelf_leaf h₀ v
where
  shelf_leaf {P : FamilyOut F (Fin n)} {s p : Fin n → ℤ} {h : Fin n → Pile F}
      {i : Fin n} {L : Set (Fin n)} (u : Shelf s p h i L P)
      (z : ∀ k ∈ L, (h k).1 = 0) : P = leaf F p s i L := by
    cases u with
    | flat _ _ _ y => exact y
    | high a _ t y =>
      exact (t.ne' ((y _ a).symm.trans (z _ a))).elim

theorem Stacked.first_portals (a : Stacked R x P)
    (gates : AllGates D g)
    (head : ∀ i, g i → R.hub (R.ofAxis i) = i)
    (single : ∀ i, g i → SingleGate R (R.ofAxis i) (m i))
    (free : ∀ i, g i → x.1.1.2.1 + x.1.1.1.2 i.val = 0)
    (done : x.1.1.2.2.1 = 0) : Portals R x P g m := by
  refine ⟨a,gates,head,single,free,?_⟩
  intro i k w v
  have z := a.fee_floor (free _ k) v
  rw [targetPrice,done]
  omega

end NR53.Front
