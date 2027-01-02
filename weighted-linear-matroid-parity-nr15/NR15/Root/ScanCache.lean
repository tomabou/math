import NR15.Root.ScanBranch

/-! Cache amortization at a parent. Either a newly confirmed relation
pays for opening the interval or at least one discrepancy pays once
at this depth. The debit is independent of how many entries agree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {D : Slices} {s u z : Work} {x : Job F}
  {i j k v B h : ℕ} {r q b : Index}

theorem Ready.parent (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : s.2.2.1 < limit x)
    (p : replay x s r v ≠ true) (w : v < span x)
    (l : Answer x A U D (memo x s r v) r (2*v) h u q i)
    (t : Answer x A U D u q (2*v+1) h z b j) :
    ∃ z b k, Answer x A U D s r v (h+1) z b k := by
  have n := (mem_Ico.mp m).1
  have e := both_emit d m w l t
  have y := both_walk d g m a p w l t
  have c := both_cost l t
  have q₀ := l.leaves.trans t.leaves (by omega)
  have r₀ : Lower v s r z b := (Lower.save s r v (r v (src x)) (r v (dst x))).trans q₀ (by omega)
  by_cases f : s.2.2.1 = z.2.2.1
  · have k : replay x z b v ≠ true := by
      simpa only [replay,(q₀ _ (by omega : v < 2*v)).2.1] using p
    obtain ⟨c₁,d₁⟩ := d.close t.bank m k (e.nothing a f.symm)
    rw [returned,ite_eq_left f] at y
    refine ⟨_,_,_,c₁,r₀.trans (Lower.join _ _ _ _ _) le_rfl,e,y,?_⟩
    simp only [join,← f,Nat.sub_self,mul_zero,add_zero] at c ⊢
    omega
  rw [returned,ite_eq_right f] at y
  refine ⟨_,_,_,t.bank,r₀,e,y,?_⟩
  have u := e.mono
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

theorem Ready.scan (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : s.2.2.1 ≤ limit x)
    (bound : span x ≤ v * 2^h) :
    ∃ z b k, Answer x A U D s r v h z b k := by
  induction h generalizing s r v with
  | zero =>
    by_cases f : s.2.2.1 = limit x ∨ replay x s r v = true
    · exact ⟨_,_,_,d.cheap g m a f 0⟩
    have b := not_or.mp f
    exact d.bottom g m (a.lt_of_ne b.1) b.2 (by simpa using bound) 0
  | succ h ih =>
    by_cases f : s.2.2.1 = limit x ∨ replay x s r v = true
    · exact ⟨_,_,_,d.cheap g m a f (h+1)⟩
    have b := not_or.mp f
    rcases le_or_gt (span x) v with w|w
    · exact d.bottom g m (a.lt_of_ne b.1) b.2 w (h+1)
    have u : span x ≤ (2*v)*2^h := by
      rw [pow_succ] at bound
      exact bound.trans_eq (by ring)
    have q : span x ≤ (2*v+1)*2^h := by rw [Nat.add_mul]; omega
    obtain ⟨v₁,v₂⟩ := children m w
    obtain ⟨l,t,i,c⟩ := ih (s:=memo x s r v) g v₁ a u
    obtain ⟨z,b₁,j,d₀⟩ := ih c.bank v₂ c.output.cap q
    exact d.parent g m (a.lt_of_ne b.1) b.2 w c d₀

end NR15.Root.DNS.RangeCheck
