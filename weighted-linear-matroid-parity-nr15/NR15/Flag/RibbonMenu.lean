import NR15.Flag.Ribbon

/-! The restricted traversal touches exactly the specified colour. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {P : Menu} {x : Input F}
    (g : Set.InjOn (name P.1) (range (Bundle.count P.1)))
    (below : ∀ i < Bundle.count P.1, name P.1 i < n)


theorem valid (r : i < (ord P).1) :
    located P.1 P.2 (address (view P) i) ((ord P).2 i) := by
  obtain ⟨t,m⟩ := (enumerate_spec (want P) (Bundle.count P.1)).valid i r
  exact ⟨t,by simpa [ord,want,wanted] using m,rfl⟩

theorem all (h : located P.1 P.2 i j) :
    ∃ p < (ord P).1, (ord P).2 p = j ∧ address (view P) p = i := by
  obtain ⟨p,t,e⟩ := (enumerate_spec (want P) (Bundle.count P.1)).all _ h.1
    (by simpa [want,wanted] using h.2.1)
  exact ⟨p,t,e,(congrArg (name P.1) e).trans h.2.2⟩

theorem sorted (h : i < j) (v : j < (ord P).1) : (ord P).2 i < (ord P).2 j :=
  Postorder.Split.Pages.enum_lt _ _ h v

theorem short (P : Menu) : (ord P).1 ≤ Bundle.count P.1 := by
  have le (i : ℕ) (u : i < (ord P).1) : i ≤ (ord P).2 i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (sorted (by omega) u))
  by_contra! y
  exact (valid y).1.not_ge (le _ y)

include g
theorem key_eq (a : located P.1 P.2 i j) (b : located P.1 P.2 i k) : j = k :=
  g (mem_range.mpr a.1) (mem_range.mpr b.1) (a.2.2.trans b.2.2.symm)

theorem single (a : i < (ord P).1) (b : j < (ord P).1)
    (e : address (view P) i = address (view P) j) : i = j := by
  have t := key_eq g (valid a) (e.symm ▸ valid b)
  rcases lt_trichotomy i j with q|q|q
  · exact ((sorted q b).ne t).elim
  · exact q
  exact ((sorted q a).ne t.symm).elim

theorem reads (h : located P.1 P.2 i j) :
    keys (view P) i = j ∧ Wires.unit (table P.1 (links F (view P))) i = j := by
  obtain ⟨k,p,r,t⟩ := all h
  rw [← t,← r]
  refine ⟨scatter_on (dest:=address (view P)) (f:=(ord P).2) p
    (fun _ m e => by rw [single g p m e]),?_⟩
  have q : links F (view P) (address (view P) k) = (false,(ord P).2 k,0,0) :=
    scatter_on (dest:=address (view P)) (f:=fun i => (false,(ord P).2 i,0,(0:F))) p
      (fun _ m e => by rw [single g p m e])
  exact congrArg (fun v : Wires.Principal F => v.2.1) q

end NR15.Flag.Ribbon

