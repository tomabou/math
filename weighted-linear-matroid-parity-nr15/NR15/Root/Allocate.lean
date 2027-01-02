import NR15.Root.Permit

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


def due (x : Surface F) := (listAll x).1*(each (Chain.cap x)+1)+1
def mu (x : Surface F) := 163840*(ticks (Chain.cap x)+1)

theorem allocate [Nonempty I] (p : Prepared K h e χ U k x δ) (u : Frame K h δ x)
    (w : ∀ i, o (e i) = e (h i)) (g : banks x U d r) :
    ∃ z : Deal, ∃ f b S, 0 < b ∧ Decide ((x,o),d) z (Engine.time (Chain.cap x) b)
      ∧ banks x U z.1 f ∧ Permit K h χ S z.2.1 ∧
      Parts e S z.2.2 ∧ S.Nonempty ∧
      (b+funds U k f)*area x ≤ (due x+funds U k r)*area x + mu x*cross x χ S := by
  obtain ⟨y,f,b,a,y₁,h₁,g₁,c⟩ := inspect_all p w g
  let W := info ((x,o),d) y
  obtain ⟨S,v,l⟩ := freedom (d:=d) p h₁
  have m : ∀ {z b'}, b ≤ b' → Branch W z (Engine.time (Chain.cap x) b') →
      Decide ((x,o),d) z (Engine.time (Chain.cap x) b') :=
    fun {_ b'} bb hh => ⟨Engine.time_pos _ (by omega),Engine.time_ge _ (show
      (listAll x).1 ≤ b' by omega),y,_,a,Engine.time_mono _ bb,hh⟩
  have pe : Branch W (lightDeal W) (Engine.time (Chain.cap x) b) ↔
      (if ok W then True else Heavy W (lightDeal W) (Engine.time (Chain.cap x) b)) := by
    have t := Engine.time_pos (Chain.cap x) (by omega : 0 < b)
    unfold Branch Engine.Fork
    simp [Fast,t]
  have pv := Nat.mul_le_mul_right (area x) c
  by_cases e₁ : 0 < W.1.2.1.1
  · have y₂ : lightDeal W = (y.1,0,W.1.2) := ite_eq_left e₁
    rw [show W.1.2.1.1 = S.card from v.1.2.trans (card_image_of_injective _ p.inj)] at e₁
    have h₂ : ok W = true := by
      simp only [ok,show W.1.2.1.1 = S.card from v.1.2.trans (card_image_of_injective _ p.inj)]
      simp [e₁]
    have d₁ := m (le_refl b) (pe.mpr (by simp [h₂]))
    rw [y₂] at d₁
    exact ⟨_,f,b,S,by omega,d₁,y₁,.inl ⟨rfl,l⟩,v,card_pos.mp e₁,pv.trans (Nat.le_add_right ..)⟩
  have no : ∀ i, ¬Free K χ h i := fun i q =>
    e₁ (by rw [show W.1.2.1.1 = S.card from v.1.2.trans (card_image_of_injective _ p.inj)]
           exact card_pos.mpr ⟨i,(l i).mpr q⟩)
  by_cases e₂ : W.2.1 = 0
  · have y₂ : lightDeal W = (y.1,2,listAll x,Stack.zero) := ite_eq_right e₁
    have h₂ : ok W = true := by simp [ok,e₂]
    have d₁ := m (le_refl b) (pe.mpr (by simp [h₂]))
    rw [y₂] at d₁
    refine ⟨_,f,b,univ,by omega,d₁,y₁,.inr (.inr ⟨rfl,rfl,(single_iff p w).mp e₂⟩),
      ⟨p.all,?_⟩,univ_nonempty,pv.trans (Nat.le_add_right ..)⟩
    simp [Stack.Lists,Stack.zero,support]
  have s : Splits K h δ χ x := ⟨u.skew,u.symm,u.ratio,
    u.split (fun t => e₂ ((single_iff p w).mpr t)) (fun i v => no i (.inl v)),
    fun _ => lower u.idem p.white no x⟩
  obtain ⟨z,f',A,c',h₂,d₂,q₂,v₂,t₂,c₂⟩ := p.balanced s y₁
  obtain ⟨B,b₁,b₂,b₃,b₄⟩ := short p s v₂ q₂
  let Z : Deal := (z.1,1,shorter (divide (listAll x) z.2))
  refine ⟨Z,f',b+c',B,by omega,m (by omega) ?_,h₂,
    .inr (.inl ⟨rfl,b₁,b₂,noWhite p u no b₁⟩),b₃,b₁.1,?_⟩
  · have h₂ : ok W ≠ true := by simp [ok,e₁,e₂]
    have t := Engine.time_pos (Chain.cap x) (by omega : 0 < b+c')
    unfold Branch Engine.Fork
    rw [ite_eq_right h₂]
    exact ⟨t,t,Engine.time_ge _ (show (listAll x).1 ≤ b+c' by omega),
      z,_,d₂,Engine.time_mono _ (by omega),rfl⟩
  rw [b₄,mu,due]
  rw [add_mul] at c₂ pv
  rw [add_mul,add_mul]
  omega

end NR15.Root.DNS.Spine

