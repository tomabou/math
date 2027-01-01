import FastLDMI.Window.Charge.Try

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree DTree.Match Arms.Dag MM Blocking.Emit
noncomputable section

namespace Bill
variable {T V P Q K : Type} [Field K] [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {A : LDMI.Mat (Axes T V) K}
  {f : Access T V K} {m n κ : ℕ} {γ : Fin m → T} {δ : Fin n → V}
  {u : List T} {l w : List V} {r : ℕ}

private theorem group_aux {n h t j : ℕ} (a : h ≤ n+1) (b : t ≤ 2)
    (c : j ≤ (κ+1)*(701000000*(t+(h+n)+1)^2)) : 3+8*h+j+8 ≤ (κ+1)*(11500000000*(n+1)^2) := by
  have r : t+(h+n)+1 ≤ 4*(n+1) := by omega
  have p : 3+8*h+8 + 701000000*(t+(h+n)+1)^2 ≤ 11500000000*(n+1)^2 := by
    clear c; nlinarith [Nat.pow_le_pow_left r 2]
  have y := enlarge p c
  omega

theorem slice_ok [DecidableEq K] (a : u.Nodup) (b : u.length ≤ 2)
    (c : (w++l).Nodup) (d : w.length ≤ l.length+1)
    (e : Reads f A κ) (t : Alt A) :
    Correct A u.toFinset (w.toFinset ∪ l.toFinset) (group u l f w).value ∧
    (group u l f w).cost ≤ (κ+1)*(11500000000*(l.length+1)^2) := by
  obtain ⟨h,k⟩ := call_ok a c e t
  rw [List.toFinset_append] at h
  rw [List.length_append] at k
  unfold group
  rw [Seq.join_eq]
  exact ⟨h,group_aux d b k⟩

private theorem last_group {b n c z : ℕ}
    (a : c ≤ 6+14*(b+1)) (q : z ≤ (κ+1)*(11500000000*(b+1)^2)) :
    c+z+14 ≤ (κ+1)*limit b n := by
  have p : c+14+11500000000*(b+1)^2 ≤ limit b n := by
    clear q; unfold limit; nlinarith [Nat.zero_le (b*n)]
  have w := enlarge p q
  omega

private theorem more {b n c z y : ℕ}
    (a : c ≤ 6+14*(b+1)) (q : z ≤ (κ+1)*(11500000000*(b+1)^2))
    (h : b+1 ≤ n) (e : y ≤ (κ+1)*limit b (n-(b+1))) :
    c+z+y+30 ≤ (κ+1)*limit b n := by
  have p : c+30+(11500000000*(b+1)^2+limit b (n-(b+1))) ≤ limit b n := by
    clear q e; unfold limit; rw [Nat.sub_add_cancel h]; nlinarith
  have w := enlarge (κ := κ) (x := z+y) p (by rw [mul_add]; exact Nat.add_le_add q e)
  omega

theorem blocks [DecidableEq K] (a : u.Nodup) (b : u.length ≤ 2)
    (c : (w++l).Nodup) (d : w.length < r) (m : Exclusive A w.toFinset)
    (e : Reads f A κ) (t : Alt A) :
    Correct A u.toFinset (w.toFinset ∪ l.toFinset) (chunks u l f (l.length+1) r w).value ∧
    (chunks u l f (l.length+1) r w).cost ≤ (κ+1)*limit l.length w.length := by
  induction r generalizing w with
  | zero => omega
  | succ r ih =>
    let n := l.length+1
    obtain ⟨x,v⟩ := cutAt_ok n w
    obtain ⟨g,h⟩ := slice_ok a b (leave c (List.take_sublist n w))
      (List.length_take_le n w) e t
    have k : (w.take n).toFinset ∪ (w.drop n).toFinset = w.toFinset := by
      rw [← List.toFinset_append,List.take_append_drop]
    have s : Exclusive A ((w.take n).toFinset ∪ (w.drop n).toFinset) := k.symm ▸ m
    rw [chunks]
    rw [show (cutAt (l.length+1) w).value = _ from x]
    dsimp only
    split
    next i =>
      have a₁ := List.isEmpty_iff.mp i
      have a₂ : (w.take n).toFinset = w.toFinset := by simpa [a₁] using k
      refine ⟨?_,last_group v h⟩
      rwa [a₂] at g
    next i =>
      have y := List.ne_nil_iff_length_pos.mp (mt List.isEmpty_iff.mpr i)
      rw [List.length_drop] at y
      have l₀ : (w.drop n).length < r := by rw [List.length_drop]; omega
      obtain ⟨z,q⟩ := ih (leave c (List.drop_sublist n w)) l₀
        (s.mono (subset_union_right ..))
      rw [List.length_drop] at q
      refine ⟨?_,more v h (by unfold n at *; omega) q⟩
      have p := prefer_ok s g z
      rw [k] at p
      exact p

end Bill

end
end FastLDMI.Gliding
