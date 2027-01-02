import NR15.Root.Flow

/-! Public sparse trial: one code over numerical adjacency arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}

abbrev Command (F : Type) := Context F × Stack
def beginRun (v : Command F) (g : Result) :=
  (call v.1 blank (g.1,v.2.1,g.2.2),2*v.2.1+1)
def Solve : Row (Command F) Pick := fun v p t =>
  1 ≤ t ∧ ∃ g b, Gather (seedJob v.1.1 v.2) g b ∧ b ≤ t ∧
    ∃ z, Stopped step active (beginRun v g) z t ∧ p = result z

theorem pay_solve : Bill F (Solve (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose v c t q z r y using fun i => (h i).2
  have d : Budget T := fun i => (h i).1
  let f := fun u : Command F => seedJob u.1.1 u.2
  have u := ((show Fixed F f by unfold f; circuit).paid a d).seq
    ((pay_gather.paid t).mono q)
  let g := fun u : Command F × Result => beginRun u.1 u.2
  have p := ((Paid.input.pair u).thenFixed (show Fixed F g by unfold g; circuit) d).seq
    (pay_stop.paid r)
  exact p.snd.snd.snd.snd.congr (fun i => (y i).symm)

def price (n d : ℕ) := full n d + 1 + rate n d
theorem price_bound (n d : ℕ) : 1 ≤ price n d ∧ rate n d ≤ price n d ∧
    full n d + 1 ≤ price n d := by
  have h : 0 ≤ 4*d*rate n 0 := mul_nonneg (by positivity) (zero_le_one.trans (rate_pos ..))
  unfold price full
  constructor
  · linarith [rate_pos n d]
  constructor <;> linarith [rate_pos n d]

theorem Valid.solve (p : Valid K L δ e χ x μ A) (g : Stack.Lists u (A.image e))
    (s : A ≠ univ) (q : units x μ e A ≤ limit (cap x)) :
    ∃ z, Solve (env x e,u) z (price (cap x) (units x μ e A)) ∧
      (Found L K e z ∨ (z.1 = false ∧ ∀ S ⊆ A, ¬Proper L K S)) := by
  have y := p.gather g (fun _ => false) true
  obtain ⟨z,b,k,t,v,c,m⟩ := p.walk (p.first g) s q blank
  obtain ⟨c₁,c₂,c₃⟩ := price_bound (cap x) (units x μ e A)
  have a : active z = false ∧
      (Found L K e (result z) ∨ ((result z).1 = false ∧ ∀ S ⊆ A, ¬Proper L K S)) := by
    rcases v with ⟨h,w⟩|⟨n,hist,v,r,d,rfl,b⟩
    · exact ⟨h,.inl w⟩
    have w : hist.1 = 0 := d.1
    exact ⟨by simp [active,resume,w],.inr ⟨rfl,n⟩⟩
  have t₁ : k ≤ 2*u.1+1 := by rw [g.2,card_image_of_injective _ p.numbered]; exact c
  exact ⟨result z,⟨c₁,_,_,y,c₂,z,⟨k,b,t,t₁,a.1,(add_le_add m le_rfl).trans c₃⟩,rfl⟩,a.2⟩

end NR15.Root.DNS.Layers
