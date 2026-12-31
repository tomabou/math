import NR53.BookTypes

/-! Each selection bit is read at its own shared or ordinary index. Both legs of a direct pair use the same bit. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins

section
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}

def selected (a : Argument F) (r : Panel.Reply)
    (d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h))
    (f : Fin (input a).p × Bool → Fin (size a)) :=
  support d f (Panel.mask (input a).p r.2.1) (Panel.mask (input a).count r.2.2)

structure Bits (a : Argument F) {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H) (S : Set H)
    (d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h))
    (f : Fin (input a).p × Bool → Fin (size a)) : Prop where
  both : ∀ b, (selector a (idAt (.inl b : Bool ⊕ Fin (size a)))).1 = 0 ∧
    (sheet a).used (idAt (.inl b : Bool ⊕ Fin (size a))) = true
  pure : ∀ j, selector a (f j).val = (1,j.1.val)
  shared : ∀ j, selector a (d.pos j).val = (2,j.val)
  absent : ∀ i, R.ofAxis i ∉ S → (selector a i.val).1 = 0 ∧ (sheet a).used i.val = false

omit [DecidableEq F]

theorem Bits.axis (v : Bits a R S d f) (h : Scope R d f ι S) (i : Fin (size a)) :
    chosen a r i.val = true ↔ i ∈ selected a r d f := by
  constructor
  · intro t
    by_cases e : R.ofAxis i ∈ S
    · rcases (h.full i).mp e with ⟨j,rfl⟩|⟨j,rfl⟩
      · refine .inr ⟨j,?_,rfl⟩
        change r.2.2 j.val = true
        simpa [chosen,v.shared] using t
      · refine .inl ⟨j,?_,rfl⟩
        change r.2.1 j.1.val = true
        simpa [chosen,v.pure] using t
    obtain ⟨q,w⟩ := v.absent i e
    simp [chosen,q,w] at t
  · rintro (⟨j,t,rfl⟩|⟨j,t,rfl⟩)
    · simpa [chosen,v.pure] using (show r.2.1 j.1.val = true from t)
    · simpa [chosen,v.shared] using (show r.2.2 j.val = true from t)

theorem Bits.slots (v : Bits a R S d f) (h : Scope R d f ι S)
    (e : (sheet a).1 = size a+2) (i : Bool ⊕ Fin (size a)) :
    (refresh a r b).used (idAt i) = true ↔ i ∈ actual (selected a r d f) := by
  have t : idAt i < (sheet a).1 := by
    rw [e]
    rcases i with (_|_)|i <;> simp [idAt]; omega
  rw [used t]
  rcases i with i|i
  · have y : chosen a r (idAt (.inl i : Bool ⊕ Fin (size a))) = true := by
      simp [chosen,(v.both i).1,(v.both i).2]
    exact iff_of_true y trivial
  · exact v.axis h i

end

/-! Static selector positions, source and two strips. The incoming probe and selected mask are absent from these conditions. -/
section
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}
variable {i j : Axis a}
open Heavy

structure Parts (a : Argument F) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (S : Set H)
    (d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h))
    (f : Fin (input a).p × Bool → Fin (size a))
    (ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)) : Prop
    extends Fields a R S, Bits a R S d f, Scope R d f ι S where
  pure_inj : Function.Injective f
  separatePos : ∀ j k, d.pos j ≠ f k
  side : ∀ j, direction a (.inr (d.pos j)) = d.row j
  recs : ∀ j : Fin (input a).count, (input a).base.shared j.val =
    (slot a (.inr (d.pos j)),d.row j,2*(d.side j).1.val+leg (d.side j).2)
  directSlot : ∀ i b, direction a (.inr (f (i,b))) = false ∧
    (input a).base.ordinary (2*i.val+leg b) = slot a (.inr (f (i,b)))
  fixed : (input a).base.gates 0 = (direction a (source a),slot a (source a))
  low : (input a).Low (direction a (source a)) (slot a (source a))
  singles : ∀ j, slot a (.inr (f j)) < (input a).d
  small : ∀ j : Fin (input a).count, j.val < (input a).q →
    (input a).Low (d.row j) (slot a (.inr (d.pos j)))
  rows : ∀ i, d.row ((input a).lft i) = true ∧
    slot a (.inr (d.pos ((input a).lft i))) = (input a).c+i.val
  cols : ∀ i, d.row ((input a).rgt i) = false ∧
    slot a (.inr (d.pos ((input a).rgt i))) = (input a).d+i.val
  ltag : ∀ i j, d.side ((input a).lft i) = d.side ((input a).lft j)
  rtag : ∀ i j, d.side ((input a).rgt i) = d.side ((input a).rgt j)
  void : ∀ i < (input a).a, ∀ j < (input a).b,
    (input a).data ((input a).c+i) ((input a).d+j) = 0

end

end Book

end NR53.Recovery
