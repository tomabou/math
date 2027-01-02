import NR15.Sponsor.Rounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

def marked (g : Mem ℕ) (U : Finset ℕ) (i : ℕ) := if i ∈ U then g i else 0

structure Collected (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (n h t : ℕ)
    (p q : Mem ℕ) (b c : Pin) (k i l : ℕ) (g : Mem ℕ) : Prop where
  fit : Fit S H w e n h t q c
  mono : p ≤ q
  total : load S q ≤ load S p + load (Ico i l) g
  cost : k + paid S H w t p ≤ (stems H h b).card + 2*(l-i) + paid S H w t q
  use : ∀ {d U V}, Future S w e t q d U V →
    due S t d p + load (Ico i l) (marked g U) ≤ due S t d q

theorem load_next (l' : i < l) (g : Mem ℕ) :
    load (Ico i l) g = g i + load (Ico (i+1) l) g := by
  rw [load_sum (Ico i l) g i (mem_Ico.mpr ⟨le_rfl,l'⟩)]
  congr 2
  ext j
  rw [mem_erase,mem_Ico,mem_Ico];omega

theorem Fit.collect (D : SetUp S H w e n h t a) (g : Mem ℕ) {i : ℕ}
    (r : i ≤ l) {p : Mem ℕ} {b : Pin} (z : Fit S H w e n h t p b)
    (v : ∀ j ∈ Ico i l, 0 < g j → j ∈ S) :
    ∃ q c k, March l (step w e t a h g) (i,p,b,g i) (l,q,c,g l) k ∧
      Collected S H w e n h t p q b c k i l g := by
  rcases r.eq_or_lt with eq|l₀
  · subst i
    exact ⟨p,b,0,.nil _,z,le_rfl,by simp [load],by simp,by simp [load]⟩
  obtain ⟨q,c,j,a₀,b₀⟩ := z.donate D g l₀ (g i) (v _ (mem_Ico.mpr ⟨le_rfl,l₀⟩))
  obtain ⟨q',c',k,a₁,b₁⟩ := b₀.fit.collect D g (i:=i+1) l₀
    (fun u y => v _ (mem_Ico.mpr ⟨(Nat.le_succ _).trans (mem_Ico.mp y).1,(mem_Ico.mp y).2⟩))
  refine ⟨q',c',j+(k+1),a₀.trans (.cons l₀ a₁),b₁.fit,b₀.mono.trans b₁.mono,?_,?_,?_⟩
  · rw [load_next l₀]
    have f := b₀.total
    have h₀ := b₁.total
    omega
  · have f := b₀.cost
    have h₀ := b₁.cost
    have : light (g i) ≤ 1 := by unfold light;split <;> omega
    omega
  intro d U V f
  rw [load_next l₀]
  have h₀ := b₁.use f
  by_cases x₀ : i ∈ U
  · have := b₀.use (f.down b₁.mono) x₀
    rw [marked,ite_eq_left x₀];omega
  have : due S t d p ≤ due S t d q := due_mono b₀.mono
  rw [marked,ite_eq_right x₀];omega
termination_by l-i


end NR15.Sponsor
