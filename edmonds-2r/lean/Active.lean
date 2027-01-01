import Laws

/-! # The small-support alternative and the query bound for active transfers

A scalar nonidentity has a numerical witness over an infinite field.
The theorem below concerns the search using small support and strict
growth in the number of nonzero directed interactions. It does not
assume access to any particular determinant identity oracle.
-/
open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net
variable {I F : Type*} [Field F] [DecidableEq I] [Fintype I] [Infinite F]

theorem alternative {A : List I} (nd : A.Nodup) {p : Net I F}
    (ha : p.Active) (n : p.N (support A)) :
    RankTwo.Interaction.Small A p.N ∨
      ∃ W i j, Exposure p.E A W i j ∧ W.length ≤ 3 :=
  localAlternative (rules ha) nd n

abbrev State (I F : Type*) [Field F] [DecidableEq I] :=
  { p : Net I F // p.Active }

def Shift (A : List I) (p q : State I F) : Prop :=
  Increase A p.val.E q.val.E ∧
  ∃ (W : List I) (z : I → F), W.Nodup ∧ W ⊆ A ∧ W.length ≤ 3 ∧
    On (support W) z ∧ p.val.OK z ∧ p.val.h z = 0 ∧ q.val = p.val.move z

variable {A W : List I} {i j : I} {p q : State I F}

omit [DecidableEq I] [Fintype I] [Infinite F] in
theorem small_suffices {r : Net I F}
    (h : RankTwo.Interaction.Small A r.N) : r.N (support A) := by
  obtain ⟨_,_,sub,_,n⟩ := h
  exact r.N_mono n sub

theorem advance
    (stuck : ¬ RankTwo.Interaction.Small A p.val.N)
    (exp : Exposure p.val.E A W i j) (short : W.length ≤ 3) :
    ∃ q : State I F, Shift A p q ∧ Increase A p.val.E q.val.E ∧
      (p.val.N (support A) ↔ q.val.N (support A)) := by
  have nd := exp.nd
  have sub : W ⊆ A := fun _ h => exp.inside (by simp [h])
  have nw := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have zero : ¬ p.val.N (support W) := fun n => stuck ⟨W,nw,sub,short.trans (by decide),n⟩
  obtain ⟨z,on,good,scalar,edges⟩ := p.val.generic_move p.property (support W)
  let q : State I F := ⟨p.val.move z,good.2⟩
  have inc : Increase A p.val.E q.val.E := by
    constructor
    · intro a _ b _ _ h
      exact (edges _ a b).mpr (p.val.E_mono h (fun _ => Or.inl))
    · have neq : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      exact ⟨i,exp.inside (by simp),j,exp.inside (by simp),neq,exp.absent,
        (edges _ i j).mpr (p.val.E_mono exp.found (fun _ => Or.inr))⟩
  refine ⟨q,⟨inc,W,z,nw,sub,short,on,good.1,p.val.vanishes zero on good.1,rfl⟩,inc,?_⟩
  have e : (fun i => support A i ∨ support W i) = support A :=
    funext fun _ => propext ⟨fun h => h.elim id (fun w => sub w),Or.inl⟩
  have h := scalar (support A) zero
  rw [e] at h
  exact h.symm

omit [Fintype I] [Infinite F] in
/-- Any permitted change of centre with vanishing scalar at the new
centre preserves the global nonvanishing question. -/
theorem shift_correct (step : Shift A p q) :
    p.val.N (support A) ↔ q.val.N (support A) := by
  obtain ⟨_,W,z,_,sub,_,on,ok,hz,e⟩ := step
  rw [e]
  have sz : On (support A) z := on.mono sub
  constructor
  · rintro ⟨x,sx,ox,hn⟩
    have m : z + (x-z) = x := by abel
    have o := (OK_move ok (x-z)).mpr (m.symm ▸ ox)
    refine ⟨_,sx.sub sz,o,?_⟩
    have r := h_move ok o
    rw [m,hz,zero_add] at r
    rwa [← r]
  · rintro ⟨x,sx,ox,hn⟩
    refine ⟨_,sz.add sx,(OK_move ok x).mp ox,?_⟩
    rwa [h_move ok ox,hz,zero_add]

omit [Fintype I] [Infinite F] in
theorem walk_bound (nd : A.Nodup) {n : Nat} (steps : Walk (Shift A) p q n) :
    n ≤ A.length * (A.length - 1) :=
  progressBound (G := fun p : State I F => p.val.E) nd (fun _ _ s => s.1) steps

omit [Fintype I] [Infinite F] in
theorem walk_correct {n : Nat} (steps : Walk (Shift A) p q n) :
    p.val.N (support A) ↔ q.val.N (support A) := by
  induction steps with
  | refl => rfl
  | cons s _ ih => exact (shift_correct s).trans ih

/-- If the scalar transfer is nonzero on A then after at most m(m-1)
regular moves, each on at most three coordinates and each strictly
increasing the interaction graph, there is a regular witness on at most
five coordinates. The equivalence also covers a zero transfer. -/
theorem active_search (nd : A.Nodup) (p : State I F) :
    ∃ q n, Walk (Shift A) p q n ∧ n ≤ A.length * (A.length - 1) ∧
      (p.val.N (support A) ↔ RankTwo.Interaction.Small A q.val.N) :=
  boundedSearch (G := fun p : State I F => p.val.E)
    (M := fun p => p.val.N) nd (fun _ => small_suffices)
    (fun x => rules x.property) (fun _ s _ _ _ => advance s) p

/-- A stopping state with no scalar or edge witness certifies identity. -/
theorem certify {n : Nat} (nd : A.Nodup) (steps : Walk (Shift A) p q n)
    (scalar : ¬ RankTwo.Interaction.Small A q.val.N)
    (edges : ¬ ∃ W i j, Exposure q.val.E A W i j ∧ W.length ≤ 3) :
    ¬ p.val.N (support A) := by
  intro nz
  exact edges ((alternative nd q.property ((walk_correct steps).mp nz)).resolve_left scalar)

end SymbolicRank.Net

#print axioms SymbolicRank.Net.alternative
#print axioms SymbolicRank.Net.active_search
#print axioms SymbolicRank.Net.walk_bound
#print axioms SymbolicRank.Net.certify

