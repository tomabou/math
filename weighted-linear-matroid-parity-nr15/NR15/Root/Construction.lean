import NR15.Root.Seed

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


theorem price_bound {y z a' : ℕ} (a : y < n) (b : z < a') :
    price n y z ≤ workload n a' + 1 := by
  have q : charge n y ≤ (ticks n+2)*n := by
    unfold charge
    nlinarith [show y+1 ≤ n from a]
  have c := Nat.mul_le_mul (le_of_lt b) q
  have d := Nat.mul_le_mul_right (n*a') (show ticks n+2 ≤ 700000*(ticks n+1) by omega)
  rw [price,workload]
  nlinarith only [c,d]

theorem swap_price {y z a' : ℕ} (a : y < a') (b : z < n) :
    price n y z ≤ workload n a' + 1 := by
  have q : charge n y ≤ (ticks n+2)*a' := by
    unfold charge
    nlinarith [show y+1 ≤ a' from a]
  have c := Nat.mul_le_mul (le_of_lt b) q
  have d := Nat.mul_le_mul_right (n*a') (show ticks n+2 ≤ 700000*(ticks n+1) by omega)
  rw [price,workload]
  nlinarith only [c,d]

variable {v : Seed F} (p : Stored K h e χ v)
include p

theorem Stored.bound (c : Bool) : (laneAt v c).1 + 1 ≤ Chain.cap (cloth v) := by
  rw [p.scale.top]; exact Nat.succ_le_succ (p.length _)

theorem Stored.start (s : Promise K h χ) : Now K h e χ (stars h) (seen v) (level v)
    (cloth v) (up v) univ emptyBank emptyIndex := by
  refine ⟨⟨p.inj,s.idem,s.skew,s.white,p.input,p.color,p.owns,p.index,?_,?_,?_,?_,
    stars_links s.idem,stars_symm h,fun i => (arrows_ok p.all p.inj p.index i).1,?_,s.split⟩,
    fun _ _ _ _ => mem_univ _,p.all,?_⟩
  · intro c
    rw [← (p.lists c).2]
    exact (Nat.le_succ _).trans (p.bound c)
  · exact p.len.symm.trans_le (Nat.le_succ _)
  · intro c
    cases c <;> exact Nat.succ_pos _
  · rw [base,p.scale.pair]
    exact Nat.succ_le_succ (card_le_univ _)
  · intro T y
    exact arrows_sparse p.all p.inj p.index s.idem y
  intro c
  rw [p.opposite]
  have b := Chain.initial (matrix v) (p.lists c) (p.lists (!c)) (p.bound (!c))
  cases c
  · exact ⟨b,Certified.fresh ..⟩
  exact ⟨b,Certified.fresh ..⟩

theorem Stored.prepare :
    Prepare v ((cloth v,up v),emptyBank) (wages (N I) (R χ)) := by
  have z : (laneAt v true).1 < R χ := Nat.lt_succ_of_le (p.black.le)
  have y : (laneAt v false).1 < N I := Nat.lt_succ_of_le (p.length _)
  have a : (source v).1 ≤ workload (N I) (R χ)+1 := by
    rw [p.len]
    have := Nat.le_mul_of_pos_left (N I * R χ) (show 0 < 700000*(ticks (N I)+1) by positivity)
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (this.trans (Nat.le_succ _)))
  have b := setup (matrix v) (laneAt v true) y
  have c := setup (matrix v) (laneAt v false)
    (show (laneAt v true).1+1 ≤ N I from Nat.succ_le_succ (p.length _))
  exact ⟨Engine.time_pos _ (Nat.succ_pos _),Engine.time_ge _ a,_,_,_,_,
    b,Engine.time_ge _ (swap_price z y),c,Engine.time_ge _ (price_bound y z),rfl⟩

theorem Stored.decompose (s : Promise K h χ) :
    ∃ z, Decompose v z (wages (N I) (R χ)) ∧ Made K h e χ ∅ z := by
  obtain ⟨z,b,m⟩ := full p.scale (p.start s)
  exact ⟨z,⟨_,p.prepare,b⟩,m⟩

end NR15.Root.DNS.Spine

