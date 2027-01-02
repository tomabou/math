import NR15.Tier.DecodeFilter
/-! Duplicate-free enumeration of the accepted sets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

open SignedTerminal (Output)
variable {o₀ : Output} {T : Set (Selection p)} {V : Set (Selection (p+h))}

def item (p : ℕ) (o : Output) (j : ℕ) := Sparse.touched p (o.2 j)
structure Lists (p : ℕ) (T : Set (Selection p)) (o : Output) : Prop where
  size : ∀ i < o.1, (o.2 i).1 = (item p o i).card
  inj : ∀ i < o.1, ∀ j < o.1, item p o i = item p o j → i = j
  mem : ∀ J, J ∈ T ↔ ∃ i < o.1, item p o i = J

def blank : Output := (1,fun _ => Stack.zero)
def push (o : Output) (a : Stack) : Output :=
  (o.1+1,store o.2 o.1 a)

theorem blank_ok (p : ℕ) : Lists p {∅} blank := by
  have u (i) : item p blank i = ∅ := by ext; simp [item,blank,Sparse.mem_touch,Stack.zero]
  refine ⟨by simp [u,blank,item,Sparse.touched,Stack.zero],?_,?_⟩
  · intro i l j m _
    change i < 1 at l
    change j < 1 at m
    omega
  intro J
  simp only [Set.mem_singleton_iff,u]
  exact ⟨fun v => ⟨0,by decide,v.symm⟩,fun ⟨_,_,v⟩ => v.symm⟩

theorem push_old (o : Output) (a : Stack) (j : ℕ) (u : j < o.1) :
    item p (push o a) j = item p o j := by simp [item,push,store_other _ _ u.ne]
theorem push_last (o : Output) (a : Stack) :
    item p (push o a) o.1 = Sparse.touched p a := by simp [item,push]

theorem Lists.push (m : Lists p T o₀)
    (v : a.1 = (Sparse.touched p a).card) (u : Sparse.touched p a ∉ T) :
    Lists p (insert (Sparse.touched p a) T) (Decode.push o₀ a) := by
  have k (i) (h : i < o₀.1) : item p o₀ i ≠ Sparse.touched p a :=
    fun e => u ((m.mem _).mpr ⟨i,h,e⟩)
  constructor
  · intro i l
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
    · rw [push_old _ _ _ h,Decode.push]
      simpa only [store_other _ _ h.ne] using m.size i h
    rw [push_last,Decode.push]
    simpa only [store_same] using v
  · intro i l j r q
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with hi|rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp r with hj|rfl
    · rw [push_old _ _ _ hi,push_old _ _ _ hj] at q
      exact m.inj _ hi _ hj q
    · rw [push_old _ _ _ hi,push_last] at q
      exact (k _ hi q).elim
    · rw [push_last,push_old _ _ _ hj] at q
      exact (k _ hj q.symm).elim
    rfl
  intro J
  constructor
  · rintro (rfl|v)
    · exact ⟨o₀.1,Nat.lt_succ_self _,push_last ..⟩
    obtain ⟨i,h,q⟩ := (m.mem _).mp v
    exact ⟨i,Nat.lt_succ_of_lt h,(push_old _ _ _ h).trans q⟩
  rintro ⟨i,w,rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp w with hi|rfl
  · exact .inr ((m.mem _).mpr ⟨i,hi,(push_old _ _ _ hi).symm⟩)
  exact .inl (push_last ..)

end NR15.Tier.Study.Decode
