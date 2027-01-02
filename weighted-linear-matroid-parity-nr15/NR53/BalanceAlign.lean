import NR53.BalanceTrack
import NR53.BalancePoint

/-! Advance by duration on participating directions only. Old coefficients are recovered without an upper bound on their prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

section
open Front.Pile

def spent (i : Fin n) (x : Slip F (Fin n)) : ℤ := if i ∈ x.domain then x.width else 0

def Fits (i : Fin n) (f : ℤ → F) : ℤ → List (Slip F (Fin n)) → Prop
  | _, [] => True
  | s, x::xs =>
    (i ∈ x.domain → f (s+x.width) - f s = delta x i) ∧ Fits i f (s + spent i x) xs

theorem next (h : Pile F) (q : ℕ) : sliceAt h (q+1) = Pile.pop (sliceAt h q) := by
  rw [slice_agrees,slice_agrees,Function.iterate_succ_apply']

theorem fit_at {g : Pile F} (a : Sums i.val h) (d : 0 < h.2.1 → TrueDepth h)
    (c : Traced i g xs) (q : ℕ) (l : q ≤ h.2.1) (v : g = sliceAt h q) :
    Fits i (probe h) (age h q) xs := by
  induction c generalizing q with
  | nil => trivial
  | out r _ ih =>
    rw [Fits,spent,ite_eq_right r,add_zero]
    exact ⟨fun m => (r m).elim,ih q l v⟩
  | @hit g x xs r b p w u _ ih =>
    have m : q+1 ≤ h.2.1 := by rw [v,slice_height] at b; omega
    have y := d (by omega)
    have e := a.slice q
    rw [← v] at e
    have t : age h q + x.width = age h (q+1) := by
      rw [age,age,next,← v,w,e.total_pop b]
      push_cast
      ring
    rw [Fits,spent,ite_eq_left r,t]
    refine ⟨fun _ => ?_,ih (q+1) m (by rw [next,← v])⟩
    rw [point a y m,point a y l,next,← v,u,e.factor_pop b]
    ring

theorem aligned (g : Rapid.Good n z) (c : Traced i (z.2.2 i.val) xs) :
    Fits i (probe (z.2.2 i.val)) 0 xs := by
  have y : 0 < (z.2.2 i.val).2.1 → TrueDepth (z.2.2 i.val) := by
    intro b
    obtain ⟨A,p,h,S,T,s,π,r,_,u⟩ := g.shelves
    have t : A i ∈ S := by by_contra m;exact b.ne' (r.off i m)
    have w := r.old i t
    refine ⟨by rw [w.len,w.height];exact (u _ t i rfl).1.head,?_⟩
    intro k m
    rw [w.cells k m]
    exact (u _ t i rfl).1.below k (by rwa [← w.height])
  simpa only [age_zero] using fit_at (g.sums i) y c 0 (Nat.zero_le _) (slice_zero _).symm

end

/-! Removing a two-axis record never changes the clock of any surviving descendant. The order is the reverse of the execution order. -/
section
open Bands
variable {γ : Fin n → Bool} {L : Set (Fin n)}

theorem included {M : Set (Fin n)} (v : Tiny L) (d : i ∈ M) (s : M ⊆ L) : Tiny M := by
  obtain ⟨a,b,rfl⟩ := v
  by_cases u : a ∈ M
  · by_cases w : b ∈ M
    · exact ⟨a,b,Set.Subset.antisymm s (by simp [Set.insert_subset_iff,u,w])⟩
    refine ⟨a,a,?_⟩
    ext k
    have f : k ∈ M → k = a ∨ k = b := by simpa using @s k
    simp only [Set.insert_eq_of_mem (Set.mem_singleton a),Set.mem_singleton_iff]
    exact ⟨fun p => (f p).resolve_right (fun q => w (q ▸ p)),fun p => p.symm ▸ u⟩
  have y (k) (p : k ∈ M) : k = b := (Set.mem_insert_iff.mp (s p)).resolve_left
    (fun q => u (q ▸ p))
  have h : b ∈ M := y _ d ▸ d
  exact ⟨b,b,by ext k;simpa using (show k ∈ M ↔ k = b from ⟨y k,fun p => p.symm ▸ h⟩)⟩

theorem subfold (xs : List (Slip F (Fin n))) :
    ((Fold.fold xs).map stamp).Sublist (xs.map stamp) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [Fold.fold]
    cases h : Fold.fold xs with
    | nil =>
      rw [h] at ih
      exact .cons_cons _ ih
    | cons y ys =>
      rw [h] at ih
      rw [Fold.insert]
      split
      · exact .cons _ ih
      exact .cons_cons _ ih

theorem shifted (c : Fits i f s xs) (a : ∀ x ∈ xs, i ∉ x.domain) (p : ℤ) :
    Fits i f p xs := by
  induction xs generalizing s p with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forall_mem_cons] at a
    rw [Fits] at c ⊢
    exact ⟨fun m => (a.1 m).elim,ih c.2 a.2 _⟩

theorem pruned (u : Ribbon γ L (xs.map stamp)) (c : Fits i f s xs) : Fits i f s (broad xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih =>
    rw [Fits] at c
    have y := ih (u.sub (List.sublist_cons_of_sublist _ (.refl _))) c.2
    by_cases v : Tiny x.domain
    · rw [show broad (x::xs) = broad xs by simp [broad,tiny,v]]
      by_cases w : i ∈ x.domain
      · apply shifted y
        intro b r q
        have l := List.mem_filter.mp r
        have g : [stamp x,stamp b].Sublist ((x::xs).map stamp) :=
          .cons_cons _ (List.singleton_sublist.mpr (List.mem_map_of_mem l.1))
        have m := included v q (u.pair g w q).1
        simpa [tiny,m] using l.2
      simpa only [spent,w,ite_false,add_zero] using y
    rw [show broad (x::xs) = x::broad xs by simp [broad,tiny,v],Fits]
    exact ⟨c.1,y⟩

end

end NR53.Phys.Reader.Collect.Balance
