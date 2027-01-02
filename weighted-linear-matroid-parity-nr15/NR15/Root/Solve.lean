import NR15.Root.Progress

/-! The closure engine runs to completion. The bill debits only
the initial component credits and the decrease in persistent cache
balance. The actual loop bound can be any numerical overestimate. -/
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

theorem Supplies.walk {w : World} {x : X} {b : ℕ} {r : Mem ℕ} (s : Supplies P t e n f A) (v : Sound t a e w r)
    (h : A x b) (cap : (names e).card ≤ n) :
    ∃ y c w' u r' j, A y u ∧ Walk (step P) ((n,x),w) ((n,y),w') (time n c) j ∧
      test w' = false ∧ Sound t a e w' r' ∧ j ≤ c ∧ u + c ≤ reserve n f e r w + b := by
  by_cases g : test w = true
  · obtain ⟨z,d,w₀,b₀,r₀,j,k,m,t₀,e₀⟩ := s.progress v h cap g
    obtain ⟨y,c,w₁,u,r₁,i,q,a,p,h₀,i₀,j₀⟩ := s.walk t₀ j cap
    refine ⟨y,d+c,w₁,u,r₁,i+1,q,?_,p,h₀,by omega,by omega⟩
    rw [show time n (d+c) = time n d + time n c by simp [time,Nat.mul_add]]
    exact .cons k a
  refine ⟨x,0,w,b,r,0,h,?_,Bool.eq_false_iff.mpr g,v,le_rfl,by omega⟩
  rw [show time n 0 = 0 by simp [time]]
  exact .nil _
termination_by reserve n f e r w + b
decreasing_by omega

theorem Supplies.solve (s : Supplies P t e n f A) (v : Sound t a e w r)
    (h : A x b) (cap : (names e).card ≤ n) (l : Links L a)
    (fuel : reserve n f e r w + b ≤ k) :
    ∃ y c w' u r', A y u ∧ run P (((n,x),w),k) ((n,y),w') (time n c) ∧
      Desk.Valid t a e w'.1 r' ∧ Verdict t e w' r' ∧
      0 < c ∧ u + c ≤ reserve n f e r w + b + 1 := by
  obtain ⟨y,c,w₁,u,r₁,i,q,a,p,h₀,i₀,j₀⟩ := s.walk v h cap
  refine ⟨y,c+1,w₁,u,r₁,q,⟨i,_,a,by omega,p,?_⟩,h₀.1.desk,h₀.1.verdict l p,
    Nat.succ_pos _,by omega⟩
  simp [time,Nat.mul_add,ticks]

theorem Supplies.initial (s : Supplies P t e n f A) {D : Desk} {z : Stack}
    (v : Desk.Valid t a e D r) (h : A x b) (cap : (names e).card ≤ n) (l : Links L a)
    {T : Finset I} (q : Stack.Names e z T) (g : ∀ S, t.target S → ∃ i ∈ T, i ∈ S)
    (fuel : vault n f e r D + 5*z.1 + 3 + b ≤ k) :
    ∃ y c w' u r', A y u ∧ run P (((n,x),init D z),k) ((n,y),w') (time n c) ∧
      Desk.Valid t a e w'.1 r' ∧ Verdict t e w' r' ∧
      0 < c ∧ u + c ≤ vault n f e r D + 5*z.1 + 3 + b + 1 := by
  rw [← reserve_start] at fuel ⊢
  exact s.solve ⟨World.initial v q g,init_loaded D z⟩ h cap l fuel

end NR15.Root.DNS.Engine
