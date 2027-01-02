import NR15.Root.Supply

/-! One-instruction progress. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Engine
open NR53 NR15.Run NR15.Run.Forest Finset World
variable {F I H X : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m n b c : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I} {f : Mem ℕ}
  {P : Probe X} {A : X → ℕ → Prop} {x y : X}

theorem lookup (v : Sound t a e w r) (k₀ : k ∈ names e)
    (cap : (names e).card ≤ n) :
    Lookup ((w.1.1,k),n) (r k) (time n 1) :=
  ⟨_,_,v.1.desk.forest,k₀,rfl,cap,by simp [time,ticks]⟩

theorem Supplies.progress (s : Supplies P t e n f A) (v : Sound t a e w r)
    (h : A x b) (cap : (names e).card ≤ n) (test₀ : test w = true) :
    ∃ y c w' u r', A y u ∧ step P ((n,x),w) ((n,y),w') (time n c) ∧ 0 < c ∧
      Sound t a e w' r' ∧ reserve n f e r' w' + u + c ≤ reserve n f e r w + b := by
  have t₀ := time_pos n (by decide : 0 < 1)
  by_cases d : level w = 0
  · have m : 0 < (todo w).1 := Nat.pos_of_ne_zero (by simpa [test,d] using test₀)
    obtain ⟨g,j⟩ := v.launch d m rfl n f
    refine ⟨x,1,_,b,r,h,⟨test₀,?_⟩,by decide,g,by omega⟩
    simp only [move,Fork,decide_eq_true_eq,ite_eq_left d]
    refine ⟨t₀,t₀,r (todo w).top,?_,?_⟩
    · simpa only [nextKey,ite_eq_left d] using lookup v (v.1.seed m) cap
    simp [resume,d]
  have e₁ : 0 < level w := Nat.pos_of_ne_zero d
  by_cases a₀ : (cell w).1 = false
  · obtain ⟨g,j⟩ := v.retire e₁ a₀ n f
    refine ⟨x,1,_,b,r,h,⟨test₀,?_⟩,by decide,g,by omega⟩
    simp only [move,Fork,decide_eq_true_eq,ite_eq_right d,ite_eq_left a₀]
    exact ⟨t₀,t₀,t₀,rfl⟩
  have y₀ := Bool.eq_true_of_not_eq_false a₀
  by_cases q : goal w ≠ 0
  · obtain ⟨z,c,g,u,m,d₀,b₀,w₀,p₀⟩ := s.serve v h q y₀ cap
    refine ⟨z,c,_,u,_,m,⟨test₀,?_⟩,b₀,w₀,p₀⟩
    simp only [move,Fork,decide_eq_true_eq,ite_eq_right d,ite_eq_right a₀,ite_eq_left q]
    exact ⟨d₀.1,d₀.1,d₀.1,d₀⟩
  have q₀ := not_not.mp q
  have m : 0 < (waiting w).1 := Nat.pos_of_ne_zero (by simpa [test,d,a₀,q₀] using test₀)
  obtain ⟨i,k₀⟩ := v.1.pendingTop e₁ m
  obtain ⟨g,j⟩ := v.visit e₁ y₀ m rfl q₀ cap f
  refine ⟨x,1,_,b,r,h,⟨test₀,?_⟩,by decide,g,by omega⟩
  simp only [move,Fork,decide_eq_true_eq,ite_eq_right d,ite_eq_right a₀,ite_eq_right q]
  have y := lookup v (k:=((waiting w).top)) (k₀ ▸ named e i) cap
  refine ⟨t₀,t₀,t₀,t₀,r (waiting w).top,?_,?_⟩
  · simpa only [nextKey,ite_eq_right d] using y
  simp [resume,d]

end NR15.Root.DNS.Engine
