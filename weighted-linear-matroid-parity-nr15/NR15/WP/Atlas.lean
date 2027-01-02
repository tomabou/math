import NR15.WP.Solve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


/-- Global certificate of all failures already returned. The numeric
algorithm only stores the partition. The cuts also give semantics to
temporary columns with no transit row of their own. -/
structure Atlas (R V : Finset ℕ) (A : Columns F) where
  key : ℕ → ℕ
  group : ℕ → Cut V R A
  part : ∀ i, (group i).part = DP.cell V key i
  same : ∀ {i j}, key i = key j → group i = group j

namespace Atlas
variable {p q o : Atlas R V A}

def Agrees (p : Atlas R V A) (i : ℕ) (a : Col F) := (p.group i).Tag a

def Next (p q : Atlas R V A) :=
  (∀ i j, p.key i = p.key j → q.key i = q.key j) ∧
  ∀ i, (p.group i).Below (q.group i)

def Fresh (p : Atlas R V A) (i : ℕ) :=
  (∀ j, p.key j = p.key i → j = i) ∧ (p.group i).part = ∅ ∧ (p.group i).out = 0

theorem cuts (p : Atlas R V A) : Cuts R V A p.key := fun i _ => ⟨_,p.part i⟩
theorem mem_iff : j ∈ (p.group i).part ↔ j ∈ V ∧ p.key j = p.key i := by
  rw [p.part,mem_cell]

theorem agrees (p : Atlas R V A) (h : i ∈ V) : p.Agrees i (A i) :=
  (p.group i).member (mem_iff.mpr ⟨h,rfl⟩)

theorem Agrees.as (v : p.Agrees i a) (k : p.key i = p.key j) : p.Agrees j a :=
  by unfold Agrees at *; rwa [← p.same k]

theorem Agrees.miss (v : p.Agrees i a) (w : p.Agrees i b) :
    Miss R V A a b := ⟨_,v,w⟩

theorem Next.refl (p : Atlas R V A) : p.Next p :=
  ⟨fun _ _ u => u,fun _ => ⟨Subset.refl _,Cut.output _⟩⟩

@[trans] theorem Next.trans (v : p.Next q) (w : q.Next o) : p.Next o :=
  ⟨fun i j e => w.1 _ _ (v.1 i j e),fun i => (v.2 i).trans (w.2 i)⟩

theorem Next.link (v : p.Next q) (h : p.key i = p.key j) : q.key i = q.key j :=
  v.1 _ _ h

theorem Next.grows (v : p.Next q) (i : ℕ) :
    (p.group i).part ⊆ (q.group i).part := (v.2 i).1

theorem Agrees.later (v : p.Agrees i a) (w : p.Next q) : q.Agrees i a :=
  Cut.Tag.up v (w.2 i)

theorem Fresh.empty (v : p.Fresh i) (a : Col F) :
    ∃ q, p.Next q ∧ q.key = p.key ∧ q.Agrees i a ∧
      ∀ j, j ≠ i → q.group j = p.group j := by
  let z := Cut.single V R A a
  let g := Function.update p.group i z
  have t (j : ℕ) : (g j).part = DP.cell V p.key j := by
    rw [← p.part];by_cases e : j = i
    · rw [e,show g i = z from Function.update_self ..,v.2.1]
      rfl
    rw [show g j = _ from Function.update_of_ne e z p.group]
  have m {j k} (e : p.key j = p.key k) : g j = g k := by
    by_cases h : j = i
    · rw [h,v.1 k (e.symm.trans (congrArg p.key h))]
    have r : k ≠ i := fun f => h (v.1 _ (e.trans (f ▸ rfl)))
    rw [show g j = _ from Function.update_of_ne h z p.group,
      show g k = _ from Function.update_of_ne r z p.group,p.same e]
  refine ⟨⟨p.key,g,t,@m⟩,⟨fun _ _ e => e,?_⟩,rfl,?_,fun j h => Function.update_of_ne h z p.group⟩
  · intro j
    change (p.group j).Below (g j)
    by_cases e : j = i
    · rw [e,show g i = z from Function.update_self ..]
      exact ⟨v.2.1.subset.trans (empty_subset _),.vanish
        (fun _ _ _ => by rw [v.2.2];rfl)⟩
    rw [show g j = _ from Function.update_of_ne e z p.group]
    exact (Next.refl _).2 j
  change (g i).Tag a
  rw [show g i = z from Function.update_self ..]
  exact Cut.single_tag ..
end Atlas

end NR15.WP
