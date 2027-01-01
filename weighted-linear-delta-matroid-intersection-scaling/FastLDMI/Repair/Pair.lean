import FastLDMI.Repair.Stamp

/-! # Rebuilding a two-axis leaf, without presuming its new contact bound -/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar
noncomputable section
variable {V K U : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {h : V} {e : U → V} {q r : V → ℤ}
  {L M R J S A : Matrix V V K} {D : Finset V}

structure LeafChange (Q : Input V K) (C : V → Prop) (D : Finset V)
    (q r : V → ℤ) (L M S A : Matrix V V K) : Prop where
  price : ∀ i, C i → r i = flipPrice q D i
  read : ∀ i j, C i → C j → M i j = S i j
  dual : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → M.submatrix e e = switch (partOf e D) (L.submatrix e e)
  contact : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → A.submatrix e e = Table.inBasis (M.submatrix e e) (-(Q.mat.submatrix e e))

namespace LeafChange
variable (a : Switch P Q D) (p : Pair P C h q L R J) (t : LeafChange Q C D q r L M S A)
include t

theorem parity (i : V) (b : C i) : r i % 2 = q i % 2 := by
  rw [t.price i b,flipPrice]; split <;> omega

theorem local_price (s : Span C e) : r ∘ e = flipPrice (q ∘ e) (partOf e D) := by
  rw [← partOf_flip]; exact funext fun i => t.price _ (s.mem i)

include p

theorem unit (s : Span C e) : IsUnit (M.submatrix e e).det := by
  rw [t.dual s]; exact switch_unit (p.unit s) _

include a

omit t in
theorem choices (s : Span C e) : partOf e D = ∅ ∨ partOf e D = univ := by
  obtain ⟨k,x⟩ := s.fill _ p.hub
  obtain ⟨d,b⟩ := s.fill _ p.partner
  apply (p.legal s x b _).mp
  intro i u
  obtain ⟨j,g⟩ := s.fill _ (p.mate (s.mem i))
  exact ⟨j,partOf_mem.mpr (g.symm ▸ ((a.paired _).mpr (partOf_mem.mp u))),
    g,fun w => p.no_fixed (s.mem i) (g.symm.trans (congrArg e w.symm))⟩

theorem amount : r h + r (P.mate h) = Q.pay h + Q.pay (P.mate h) := by
  rw [t.price _ p.hub,t.price _ p.partner,a.pay _ (p.no_fixed p.hub),
    a.pay _ (p.no_fixed p.partner)]
  simp only [flipPrice,a.paired]; split <;> have := p.amount <;> omega

theorem law (s : Span C e) :
    (Q.tile e r M).SameLaw (Table.pair (r ∘ e) (M.submatrix e e) (A.submatrix e e)) := by
  obtain ⟨k,x⟩ := s.fill _ p.hub
  obtain ⟨d,b⟩ := s.fill _ p.partner
  have l (Z) : Q.paired e Z ↔ Z = ∅ ∨ Z = univ := by
    rw [← p.legal s x b,Input.paired,Input.paired,a.mate]
  refine ⟨l,fun Z u => ?_,rfl,?_⟩
  · change cost _ _ = cost _ _
    rcases (l _).mp u with rfl|rfl
    · simp [cost]
    rw [← p.all s x b,cost,cost,sum_pair (p.separate x b),sum_pair (p.separate x b)]
    simp only [Function.comp_apply,x,b,t.amount a p]
  rw [t.contact s]; exact (Table.pair_map (t.unit p s) _ _).symm

theorem paired (w : ∀ i j, C i → C j → A i j ≠ 0 → -r i ≤ r j) :
    Pair Q C h r M S A := by
  refine ⟨by rw [a.mate]; exact p.two,by rw [a.mate]; exact p.ne,
    by rw [a.mate]; exact p.returnTo,?_,by rw [a.mate]; exact t.amount a p,t.read,
    t.unit p,t.contact,w⟩
  rw [a.mate,t.parity _ p.hub,t.parity _ p.partner,p.parity]

theorem stamp : Stamp P Q C D q r L M (Real Q C h r M (.pair S A)) := by
  refine ⟨t.parity,t.unit p,?_⟩
  intro U _ _ e s _
  obtain ⟨k,x⟩ := s.fill _ p.hub
  obtain ⟨d,b⟩ := s.fill _ p.partner
  have y := Table.pair_up (p.unit s) (A:=J.submatrix e e) (B:=A.submatrix e e)
    (q:=q ∘ e) (by rw [t.contact s]; exact Table.inBasis_alt (alt_neg (skew_sub a.new _)) _)
    (by rw [p.contact s]; exact Table.inBasis_alt (alt_neg (skew_sub a.old _)) _)
    (fun {i j} n => p.price _ _ (s.mem i) (s.mem j) n) (choices a p s)
  rw [← t.local_price s,← t.dual s] at y
  rw [Input.reserve_eq s (fun _ => p.no_fixed),
    Input.reserve_eq (P:=Q) s (by rw [a.mate]; exact fun _ => p.no_fixed)]
  refine ⟨_,(y.law (p.law s x b) (t.law a p s)).map fun g => .pair (t.paired a p ?_)⟩
  intro i j v w z
  obtain ⟨i,rfl⟩ := s.fill _ v
  obtain ⟨j,rfl⟩ := s.fill _ w
  exact @g i j z

end LeafChange
end
end FastLDMI.Arbor
