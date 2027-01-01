import PfaffianRecognition.Extract

/-!
# Solving the implicit binary system

The current columns define a linear map that fixes every solution.
A violated row gives a rank-one correction. It preserves zero columns and
kills the selected nonzero column, so the loop needs at most m+2 passes.
No linear equation over an extension field is solved in this step.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank
open scoped Classical

abbrev Family (m : ℕ) := Ix m → Bits m

variable {n m g L : ℕ} {F : Type} [Field F] {G : Graph n m} {u v : Bits m}
  {σ : Perm n} {C : Family m} {x y : Point m F} {grid : Fin g → F} {i : Ix m}

def blank (m : ℕ) : Bits m := fun _ => false

def start (m : ℕ) : Family m := fun i j => decide (i = j)

def combine (C : Family m) (u : Bits m) (i : Ix m) : Bit :=
  ∑ j, unpack u j * unpack (C j) i

def Keeps (G : Graph n m) (C : Family m) : Prop :=
  ∀ u, Solves G u → ∀ i, combine C u i = unpack u i

structure Projection (G : Graph n m) (C : Family m) : Prop where
  fixes : Keeps G C
  solves (i : Ix m) : Solves G (C i)

lemma solves_blank (G : Graph n m) : Solves G (blank m) := by
  intro σ _
  simp [blank,residual,dot,unpack]

lemma keeps_start (G : Graph n m) : Keeps G (start m) := by
  intro u _ i
  simp [combine,start,unpack,digit,mul_ite]

lemma combine_row (G : Graph n m) (σ : Perm n) (C : Family m) (u : Bits m) :
    ∑ j, unpack u j * residual G σ (C j) = dot (constraint G σ) (combine C u) := by
  simp only [residual,dot,combine,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Projection.iff_fixed (h : Projection G C) (u : Bits m) :
    Solves G u ↔ combine C u = unpack u := by
  refine ⟨fun a => funext (h.fixes u a),?_⟩
  intro a σ p
  rw [residual,← a,← combine_row]
  exact Finset.sum_eq_zero fun j _ => by rw [h.solves j σ p,mul_zero]

def correct (b : Bool) (v w : Bits m) : Bits m :=
  if b then fun i => w i ^^ v i else w

lemma correct_eq (b : Bool) (v w : Bits m) (i : Ix m) :
    unpack (correct b v w) i = unpack w i + digit b * unpack v i := by
  cases b <;> simp [correct,unpack,digit_xor]

def eliminate (G : Graph n m) (r : Point m F) (v : Bits m) (C : Family m) : Family m :=
  fun j => correct (test G (C j) r) v (C j)

def active (C : Family m) : Finset (Ix m) :=
  Finset.univ.filter fun i => C i ≠ blank m

@[simp] lemma mem_active : i ∈ active C ↔ C i ≠ blank m := by simp [active]

def violation (L : ℕ) (grid : Fin g → F) (G : Graph n m) (x : Point m F)
    (C : Family m) : Option (Ix m × Point m F) :=
  Index.scan fun j => (search L grid G x (C j)).elim none fun y => some (j,y)

def pass (L : ℕ) (grid : Fin g → F) (G : Graph n m) (x : Point m F)
    (C : Family m) : Family m :=
  (violation L grid G x C).elim C fun p =>
    eliminate G (isolate G (C p.1) (x+p.2)) (C p.1) C

def reduce (L : ℕ) (grid : Fin g → F) (G : Graph n m) (x : Point m F) : Family m :=
  (pass L grid G x)^[m+2] (start m)

lemma violation_none (a : Complete L grid G x) :
    violation L grid G x C = none ↔ ∀ j, Solves G (C j) := by
  rw [violation,Index.scan,List.findSome?_eq_none_iff]
  constructor
  · intro h j
    specialize h j (Index.mem_enum j)
    rw [← a]
    cases q : search L grid G x (C j) <;> simp [q] at *
  · intro h j _
    rw [(a _).mpr (h j)]
    rfl

lemma violation_some (b : violation L grid G x C = some (i,y)) : bad G (C i) (x+y) ≠ 0 := by
  unfold violation Index.scan at b
  obtain ⟨j,_,t⟩ := List.exists_of_findSome?_eq_some b
  cases q : search L grid G x (C j) with
  | none => rw [q] at t; contradiction
  | some w =>
    rw [q,Option.elim_some] at t
    cases t
    exact (search_some q).2

variable [CharP F 2]

lemma test_mask (h : Simple G) (p : Perfect G σ) (w : Bits m) :
    digit (test G w (mask G σ : Point m F)) = residual G σ w := by
  simp only [digit,test_iff,bad_mask h p,map_ne_zero_iff _ (embed F).injective]
  rcases binary (residual G σ w) with t|t <;> simp [t]

lemma keeps_eliminate (h : Simple G) (p : Perfect G σ) (a : Keeps G C) (v : Bits m) :
    Keeps G (eliminate G (mask G σ : Point m F) v C) := by
  intro u s i
  simp only [combine,eliminate,correct_eq,test_mask h p,mul_add,Finset.sum_add_distrib]
  rw [show ∑ j, unpack u j * unpack (C j) i = _ from a u s i]
  simp only [← mul_assoc,← Finset.sum_mul,combine_row,funext (a u s)]
  rw [show dot (constraint G σ) (unpack u) = 0 from s σ p,zero_mul,add_zero]

lemma active_eliminate (h : Simple G) (t : bad G (C i) x ≠ 0) :
    (active (eliminate G x (C i) C)).card < (active C).card := by
  apply Finset.card_lt_card
  constructor
  · intro j a
    refine mem_active.mpr fun b => mem_active.mp a ?_
    have z : test G (C j) x ≠ true :=
      mt (test_iff _ _ _).mp (not_not.mpr (bad_zero h (b.symm ▸ solves_blank G) _))
    rw [eliminate,correct,if_neg z,b]
  · intro a
    have e : C i ≠ blank m := fun eq => t (bad_zero h (eq.symm ▸ solves_blank G) _)
    apply mem_active.mp (a (mem_active.mpr e))
    funext j
    simp [eliminate,correct,(test_iff _ _ _).mpr t,blank]

theorem pass_progress (h : Simple G) (a : Keeps G C)
    (b : violation L grid G x C = some (i,y)) :
    Keeps G (pass L grid G x C) ∧ (active (pass L grid G x C)).card < (active C).card := by
  obtain ⟨σ,p,ne,eq⟩ := isolate_ok h (violation_some b)
  rw [pass,b,Option.elim_some]
  dsimp only
  rw [eq]
  refine ⟨keeps_eliminate h p a _,active_eliminate h ?_⟩
  rw [bad_mask h p]
  exact (map_ne_zero_iff _ (embed F).injective).mpr ne

lemma pass_iterate (h : Simple G) (a : Complete L grid G x) (k : ℕ)
    (q : Keeps G C) (room : (active C).card ≤ k) :
    Projection G ((pass L grid G x)^[k] C) := by
  induction k generalizing C with
  | zero =>
    refine ⟨q,?_⟩
    change ∀ i, Solves G (C i)
    intro j
    have z := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    have eq : C j = blank m := by
      by_contra e
      have mem := mem_active.mpr e
      simp [z] at mem
    rw [eq]
    exact solves_blank G
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases b : violation L grid G x C with
    | some p =>
      obtain ⟨i,y⟩ := p
      obtain ⟨c,d⟩ := pass_progress h q b
      exact ih c (by omega)
    | none =>
      have fix : pass L grid G x C = C := by rw [pass,b,Option.elim_none]
      rw [fix,Function.iterate_fixed fix]
      exact ⟨q,(violation_none a).mp b⟩

theorem reduce_ok (h : Simple G) (a : Complete L grid G x) :
    Projection G (reduce L grid G x) := by
  apply pass_iterate h a _ (keeps_start G)
  simpa [Ix,Nat.add_assoc] using (active (start m)).card_le_univ

end Pfaffian
