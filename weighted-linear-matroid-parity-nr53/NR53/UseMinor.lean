import NR53.UsePayment

/-! At the leaves each pair label names its actual two ports. Reconstruct the ordered word and its exact finite set directly from the tagged product. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
open Skew.Hubs
variable {G : Family F I U} {R : Hubs G H} {f : D → U} {Z : Finset I}

def Initial (R : Hubs G H) (S : Set H) (p s : I → ℤ) (f : D → U) (Q : H → Tagged F I D) :=
  ∀ k ∈ S, ∃ j, R.tag (f j) = k ∧
    (∀ i, R.ofAxis i = k → i ≠ R.hub k → i = R.tip (f j)) ∧
    Q k = ordinary F p s (R.hub k) {i | R.ofAxis i = k} j

theorem Use.word [DecidableEq U] (v : Use Q S J w b x y) (q : Initial R S p s f Q) :
    ∃ l : List U, l.Nodup ∧ (∀ i ∈ l, R.tag i ∈ S) ∧
      x = bundle R l ∧ l.toFinset = J.image f := by
  induction v with
  | empty => exact ⟨[],List.nodup_nil,by simp,rfl,by simp⟩
  | @take S k w b u d x y z t J K a e _ ih =>
    obtain ⟨l,n,h,rfl,r⟩ := ih (fun i v => q i v.1)
    obtain ⟨j,g,m,e'⟩ := q k a
    rw [e'] at e
    rcases e with ⟨rfl,_,_,rfl,_⟩|⟨rfl,i,v,t,_,_,rfl,_⟩
    · rw [one_mul,empty_union]
      exact ⟨l,n,fun j p => (h j p).1,rfl,r⟩
    rw [m i v t,← g]
    have b : f j ∉ l := by
      intro s
      exact (h _ s).2 g
    refine ⟨f j::l,List.nodup_cons.mpr ⟨b,n⟩,?_,rfl,?_⟩
    · intro i t
      rcases List.mem_cons.mp t with rfl|p
      · rwa [g]
      · exact (h i p).1
    · simp [r]

/-! Nonvanishing with prescribed singletons gives regularity on the exact image of the returned ID mask. -/
theorem Pays.regular [DecidableEq U] (q : Initial R S p s f Q)
    (h : Pays Q S J (matrixForm G.form) Z w) :
    invertible R Z (J.image f) := by
  obtain ⟨x,⟨_,_,t⟩,c⟩ := h
  obtain ⟨l,n,_,rfl,u⟩ := t.word q
  rw [← u]
  exact (with_units n (fun _ => List.mem_toFinset.symm)).mp c

end NR53.Wedge.Recover
