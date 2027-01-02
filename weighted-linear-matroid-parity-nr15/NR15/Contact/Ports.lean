import NR15.Contact.Fit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

set_option maxHeartbeats 2000000 in
theorem ports (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (a : Still z x) (c : Masks u K T) (e : Tight A w L J S K T) :
    ∃ (a : Layout p S z.1.1.1.1.1), ∃ B e, Names a v ∧
      Port (sheet r p z v l u x) a J K T B e := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t ⊢
  obtain ⟨α,a₁,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,h.filed.length]
    exact a₁.peeled g tw
  obtain ⟨B,e',t'⟩ := fit h.filed m g b.1 a c e
  exact ⟨_,B,e',g.names,t'⟩

theorem leg_size (a : Layout p S n) (J : Selection p) (l : List (Fin p)) :
    (Spin.legs a.leg J l).length = 2 * (l.filter (· ∈ J)).length := by
  induction l with
  | nil => simp [Spin.legs]
  | cons i l ih =>
    by_cases h : i ∈ J <;> simp [Spin.legs,h,ih];omega

theorem used_size (a : Layout p S n) (J : Selection p) (T : Selection r) :
    (a.used J T).reverse.length = 2*#J + #(S \ T) := by
  rw [List.length_reverse,Layout.used,List.length_append,a.cuts_length,Layout.order,leg_size]
  have q : (univ.toList.filter (· ∈ J)).Nodup := univ.nodup_toList.filter _
  rw [← List.toFinset_card_of_nodup q]
  simp

theorem used_count {y : Branched.Sheet F} {e : Fin (size (sent y)) ↪ Fin n}
    (b : Port y a J K T C e) :
    (Flip.build (feed y)).2.1.1 = 2*#(J ∆ K) + #(S \ T) := by
  have v := b.correct
  rw [← used_size a]
  have p := enum_size (Flip.planned v).chosen rfl
    (s:=fun i => decide (i ∈ (a.used (J ∆ K) T).reverse)) fun i =>
      (v.mask i).trans (decide_eq_true_iff).symm
  rw [p,count,Fintype.card_subtype,← List.toFinset_card_of_nodup v.nodup]
  congr 1
  ext i
  simp


end NR15.Contact
