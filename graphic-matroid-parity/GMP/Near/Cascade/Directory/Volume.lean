import GMP.Near.Cascade.Directory.Progress

/-!
# Linear volume of the augmented catalogs

The left and right child references are jointly injective after
omitting empty slots. Every catalog entry is therefore sampled at
most once. Summing the local bounds gives at most twice the total
number of unaugmented entries.
-/

namespace GMP.Near.Cascade.Directory

open Finset

def sizeAt (a : Spans) (r : ℕ) := (span a r).2

def children (z : Context) (a : Spans) (r : ℕ) :=
  sizeAt a (child z r false) + sizeAt a (child z r true)

variable {z : Context} {R K r s i j : ℕ} {w : State}

theorem Progress.child_total (b : Progress z K i w) (a : Ready z R K) :
    ∑ r ∈ range z.M, children z w.2 r ≤ Directory.volume z.M w.2 := by
  classical
  let V := range z.M
  let T : Finset Bool := {false,true}
  let g := fun x : ℕ × Bool => Directory.child z x.1 x.2
  let A := (V ×ˢ T).filter fun x => live z (g x)
  have pairs : ∑ r ∈ range z.M, children z w.2 r =
      ∑ x ∈ V ×ˢ T, sizeAt w.2 (g x) := by
    rw [sum_product]
    apply sum_congr rfl
    intro r _
    simp [T,g,children]
  have keep (x) (_ : x ∈ V ×ˢ T) (ne : sizeAt w.2 (g x) ≠ 0) : live z (g x) := by
    by_contra no
    have empty := b.idle (g x) (fun p => no p.1)
    exact ne (congrArg Prod.snd empty)
  have inj : Set.InjOn g A := by
    intro x hx y _ eq
    obtain ⟨host,side⟩ := a.unique (mem_filter.mp hx).2 eq
    exact Prod.ext host side
  have within : A.image g ⊆ V := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (mem_filter.mp hx).2.bound
  rw [pairs,← sum_filter_of_ne keep]
  have eq : (∑ x ∈ A, sizeAt w.2 (g x)) = ∑ r ∈ A.image g, sizeAt w.2 r :=
    (sum_image inj).symm
  exact eq.trans_le (sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => Nat.zero_le _))

theorem Progress.local_size (b : Progress z K i w) (r : ℕ) :
    2*sizeAt w.2 r ≤ 2*length z.e r + children z w.2 r := by
  by_cases yes : Before z i r
  · have eq := (b.complete r yes).1.2.1
    simp only [sizeAt,children,eq,Merge.count,Merge.sizes,Merge.total,plan]
    omega
  rw [sizeAt,b.idle r yes]
  exact Nat.zero_le _

theorem Progress.linear (b : Progress z K i w) (a : Ready z R K) :
    w.1.size ≤ 4*z.y.a.size := by
  have sum := sum_le_sum (s := range z.M) (fun r _ => b.local_size r)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at sum
  have own := a.second.total
  have later := b.child_total a
  rw [b.volume]
  unfold Directory.volume at later ⊢
  unfold sizeAt at sum
  omega

end GMP.Near.Cascade.Directory
