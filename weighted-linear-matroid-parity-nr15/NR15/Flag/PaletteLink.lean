import NR53.ScanIds
import NR15.Root.Trim
import NR15.Flag.Scatter

/-! Canonical positions via a pair of filtered scans. The witness
for equal color dimensions is not consulted by the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Palette
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {X : Type}
  {x y : Ids} {S V : Finset ℕ} {a b : Mem Bool} {p q : ℕ}


def link (x y : Ids) := scatter x.1 x.2 y.2 (fun _ => 0)
def mask (a : Mem Bool) (u : Bool) (j : ℕ) := decide (a j = u)
def take (x : Ids) (a : Mem Bool) (u : Bool) := Stack.takeIf (mask a u) x x.1
def group (S : Finset ℕ) (a : Mem Bool) (u : Bool) := S.filter (fun i => mask a u i = true)

theorem listed (w : Stack.Lists x S) (u : Bool) :
    Stack.Lists (take x a u) (group S a u) := Chain.take_lists w _

theorem inside : p ∈ group S a (a p) ↔ p ∈ S := by simp [group,mask]

theorem linked (h : Stack.Lists x S) (v : Stack.Lists y V) (w : #S = #V) :
    Set.BijOn (link x y) S V := by
  have e := h.2.trans (w.trans v.2.symm)
  have r (p : ℕ) (m : p < x.1) : link x y (x.2 p) = y.2 p :=
    scatter_on m (fun j l u => congrArg y.2 (h.inj (mem_range.mpr m) (mem_range.mpr l) u).symm)
  refine ⟨?_,?_,?_⟩
  · intro i b
    obtain ⟨p,m,rfl⟩ := h.exists b
    rw [r p m]
    exact v.get (m.trans_eq e)
  · intro i u j t c
    obtain ⟨p,m,rfl⟩ := h.exists u
    obtain ⟨q,n,rfl⟩ := h.exists t
    rw [r p m,r q n] at c
    exact congrArg x.2 (v.inj (mem_range.mpr (m.trans_eq e)) (mem_range.mpr (n.trans_eq e)) c)
  intro i t
  obtain ⟨p,m,rfl⟩ := v.exists t
  have b := m.trans_eq e.symm
  exact ⟨_,h.get b,r _ b⟩

def join (x y : Ids) (a b : Mem Bool) (p : ℕ) :=
  let u := a p
  link (take x a u) (take y b u) p

structure Coupled (S V : Finset ℕ) (a b : Mem Bool) (f : ℕ → ℕ) : Prop where
  all : Set.BijOn f S V
  color : ∀ i ∈ S, b (f i) = a i

theorem Coupled.carded {f : ℕ → ℕ} (e : Coupled S V a b f) (u : Bool) :
    #(group S a u) = #(group V b u) := by
  have h : (group S a u).image f = group V b u := by
    ext i
    simp only [group,mem_image,mem_filter,mask,decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨g,t⟩,rfl⟩
      exact ⟨e.all.mapsTo g,(e.color i g).trans t⟩
    rintro ⟨h,q⟩
    obtain ⟨j,l,rfl⟩ := e.all.surjOn h
    exact ⟨j,⟨l,(e.color j l).symm.trans q⟩,rfl⟩
  rw [← h,card_image_iff.mpr (e.all.injOn.mono (show (group S a u : Set ℕ) ⊆ S
    from fun _ h => (mem_filter.mp h).1))]

end NR15.Flag.Ordered.Palette

