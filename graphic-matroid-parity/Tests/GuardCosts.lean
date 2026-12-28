import GMP.Strict.Solver

/-!
# Operation counts before and after inserting checks

Compare the charge for one fixed record in the original instruction
with the actual scalar charges after adding guards and replacing
initialization by repeated appends. Then pass to both scalar runs.
A rejected wide read can get cheaper, so comparing their two scalar
counts requires a constant that can depend on the original program.
-/

namespace GMP.Execution.Floor

open ScalarTrace

variable {X Y F : Type}

/-- The second evaluation yields the same value and charges at least
    as many events. It can perform other operations instead of attempting
    an invalid read. The relation makes no claim about the event kinds. -/
def Covers (p q : Log X) : Prop := q.1 = p.1 ∧ p.2.length ≤ q.2.length

theorem Covers.refl (p : Log X) : Covers p p := ⟨rfl,le_rfl⟩

theorem Covers.map {p q : Log X} (h : Covers p q) (f : X → Y) :
    Covers (post p f) (post q f) := ⟨congrArg f h.1,h.2⟩

theorem Covers.join {p q : Log X} {u v : X → Log Y} (h : Covers p q)
    (k : ∀ y, Covers (u y) (v y)) :
    Covers (Execution.join p u) (Execution.join q v) := by
  rcases h with ⟨a,b⟩
  simp only [Covers,Execution.join,a,List.length_append,List.length_cons]
  exact ⟨(k _).1,by have := (k p.1).2; omega⟩

theorem Covers.choose {p q : Log Bool} {u v s t : Unit → Log X}
    (h : Covers p q) (yes : Covers (u ()) (s ())) (no : Covers (v ()) (t ())) :
    Covers (Execution.choose p u v) (Execution.choose q s t) := by
  rcases h with ⟨a,b⟩
  unfold Execution.choose
  rw [a]
  split
  · simp only [Covers,List.length_append,List.length_cons]
    exact ⟨yes.1,by have := yes.2; omega⟩
  simp only [Covers,List.length_append,List.length_cons]
  exact ⟨no.1,by have := no.2; omega⟩

theorem rounds {p q : ℕ × X → Log X} (body : ∀ u, Covers (p u) (q u))
    (n i : ℕ) (x : X) : Covers (repeatFrom p n i x) (repeatFrom q n i x) := by
  induction n generalizing i x with
  | zero => exact Covers.refl _
  | succ n ih =>
    obtain ⟨same,cost⟩ := body (i,x)
    obtain ⟨res,price⟩ := ih (i+1) (p (i,x)).1
    simp only [repeatFrom,same,Covers,List.length_cons,List.length_append]
    exact ⟨res,by omega⟩

theorem stop {p q : ℕ × X → Log (X × Bool)} (body : ∀ u, Covers (p u) (q u))
    (n i : ℕ) (x : X) : Covers (stopFrom p n i x) (stopFrom q n i x) := by
  induction n generalizing i x with
  | zero => exact Covers.refl _
  | succ n ih =>
    obtain ⟨same,cost⟩ := body (i,x)
    simp only [stopFrom,same]
    by_cases flag : (p (i,x)).1.2 = true
    · simp only [flag,↓reduceIte,Covers,List.length_append,List.length_cons]
      exact ⟨trivial,by omega⟩
    obtain ⟨res,price⟩ := ih (i+1) (p (i,x)).1.1
    simp only [flag,Bool.false_eq_true,↓reduceIte,Covers,List.length_append,List.length_cons]
    exact ⟨res,by omega⟩

section Terms

variable [Field F] [DecidableEq F]

open ScalarTerm

theorem indexPrice (f : Index Y) (a b : ReadView F X ℕ) (x : X) :
    Covers ((idx f a b).base.eval x) ((guardIndex f a b).eval x) := by
  refine ⟨(guardIndex_spec f a b x).2.1,?_⟩
  cases f <;> simp [guardIndex,ScalarTerm.eval,ScalarTerm.base,Term.eval,
    Index.run,op,choose]

theorem fieldPrice (f : Arithmetic) (a b : ReadView F X F) (x : X) :
    Covers ((field f a b).base.eval x) ((guardField f a b).eval x) := by
  refine ⟨(guardField_spec f a b x).2.1,?_⟩
  cases f <;> simp [guardField,ScalarTerm.eval,ScalarTerm.base,Term.eval,
    Arithmetic.run,op,choose]

theorem readPrice (d : Format F false Y) (a : ReadView F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    Covers ((read d a i v).base.eval x) ((guardRead d a i v).eval x) := by
  obtain ⟨_,_,h⟩ := (ScalarTerm.read d a i v).same
  refine ⟨(guardRead_spec d a i v x).2.1.trans (h x).result,?_⟩
  simp only [guardRead,ScalarTerm.eval,ScalarTerm.base,Term.eval,
    Execution.join,op,List.length_append,List.length_cons,List.length_nil]
  omega

theorem term (t : ScalarTerm F X Y) (x : X) :
    Covers (t.base.eval x) (t.protect.eval x) := by
  induction t with
  | value | zero | neg | conj | disj | sparse | size => exact Covers.refl _
  | idx f a b => exact indexPrice f a b x
  | field f a b => exact fieldPrice f a b x
  | read d a i v => exact readPrice d a i v x
  | input v _ ih => exact ih (v.run x)
  | branch b p q test yes no =>
    exact Covers.choose (test x) (yes x) (no x)
  | bind p q ih ik => exact Covers.join (ih x) (fun _ => ik _)

end Terms

variable [Field F] [DecidableEq F]

theorem direct (p : Code F X Y) (x : X) : Covers (p.base.eval x) (p.eval x) := by
  obtain ⟨_,_,h⟩ := p.same
  exact ⟨(h x).result,(p.operation_order x).1.length_le⟩

open Code

theorem rows (d : Format F false Y) (n : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    Covers ((Code.extend d n v).base.eval x) ((buildRows d n v).eval x) := by
  obtain ⟨out,cost⟩ := direct (Code.extend d n v) x
  refine ⟨(buildRows_spec d n v x).2.1.trans out,cost.trans ?_⟩
  obtain ⟨_,_,h⟩ := buildRows_exact d n v x
  simp only [Code.eval,post,h,(fill_exact d (n.run x) (v.run x)).2,Nat.mul_add]
  omega

theorem storePrice (d : Format F false Y) (a : Transfer F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    Covers ((Code.store d a i v).base.eval x) ((guardStore d a i v).eval x) := by
  refine ⟨(guardStore_spec d a i v x).2.1.trans (direct (.store d a i v) x).1,?_⟩
  simp only [Code.base,Procedure.eval,guardStore,Code.eval,Execution.join,
    op,List.length_append,List.length_cons,List.length_nil]
  omega

theorem updatePrice {W : Type} (d : Format F false Y) (a : Transfer F X (W × Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    Covers ((Code.update d a i v).base.eval x) ((guardUpdate d a i v).eval x) := by
  refine ⟨(guardUpdate_spec d a i v x).2.1.trans (direct (.update d a i v) x).1,?_⟩
  simp only [Code.base,Procedure.eval,guardUpdate,Code.eval,Execution.join,
    op,List.length_append,List.length_cons,List.length_nil]
  omega

/-- Bounds checks and incremental initialization cannot suppress an
    operation charge in the fixed-record notation. -/
theorem explicitPrice (p : Code F X Y) (x : X) :
    Covers (p.base.eval x) (p.explicit.eval x) := by
  induction p with
  | value | reserve | sparseWrite | fresh => exact Covers.refl _
  | append d => exact direct (.append d) x
  | exchange d => exact direct (.exchange d) x
  | alloc d n v => exact Covers.map (rows d n v x) Prod.snd
  | extend d n v => exact rows d n v x
  | observe t => exact term t x
  | input v _ ih => exact ih (v.run x)
  | output _ v ih => exact Covers.map (ih x) v.run
  | frame _ ih => exact Covers.map (ih x.2) (Prod.mk x.1)
  | branch t _ _ l r => exact Covers.choose (term t x) (l x) (r x)
  | bind t _ ih => exact Covers.join (term t x) (fun _ => ih _)
  | invoke _ v _ _ l r => exact Covers.join (l (v.run x)) (fun _ => r _)
  | pipe _ _ l r => exact Covers.join (l x) (fun _ => r _)
  | update d a i v => exact updatePrice d a i v x
  | store d a i v => exact storePrice d a i v x
  | loop n p ih => exact rounds ih (n.run x) 0 x
  | untilFlag n p ih => exact stop ih (n.run x) 0 x

/-- The price of the strict library implementation is within a fixed
    factor of the original price, uniformly on all inputs. The factor
    in this direction allows for defaulted reads of wide records. -/
theorem lower (p : Code F X Y) :
    ∃ K : ℕ, 0 < K ∧ ∀ x z, p.explicit.Safe x z →
      (p.eval x).2.length ≤ K * z.2.length := by
  obtain ⟨k,pos,run⟩ := p.scalar_spec
  refine ⟨k*12,by omega,?_⟩
  intro x z ok
  have a := (explicitPrice p x).2
  have b := (Code.safe_result ok).2.lengths.2
  rw [Nat.mul_assoc]
  exact (run x).2.2.trans (Nat.mul_le_mul_left k (a.trans b))

/-- For each program a common constant works for all input values.
    The safe run exists uniquely. Its two estimates concern this same run. -/
theorem stable (p : Code F X Y) :
    ∃ K : ℕ, 0 < K ∧ ∀ x, ∃! z, p.explicit.Safe x z ∧
      z.1 = (p.eval x).1 ∧ (p.eval x).2.length ≤ K * z.2.length ∧
      2 * z.2.length ≤ 15 * (p.eval x).2.length := by
  obtain ⟨k,hk,pay⟩ := lower p
  refine ⟨k,hk,?_⟩
  intro x
  obtain ⟨z,run,only⟩ := p.explicit.safe_unique x
  refine ⟨z,⟨run,Strict.result run,pay x z run,?_⟩,fun y h => only y h.1⟩
  have a := (p.explicit_spec x).2.2
  have b := (Code.safe_result run).2.lengths.1
  omega

#print axioms lower
#print axioms stable

end GMP.Execution.Floor

