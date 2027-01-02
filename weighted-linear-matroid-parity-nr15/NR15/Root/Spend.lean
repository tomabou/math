import NR15.Root.Reserve

/-! A normal DFS instruction consumes a positive amount of credit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m n : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I} {f : Mem ℕ}

def Sound (t : Trial K L) (a : I → Finset I) (e : I → ℕ) (w : World) (r : Mem ℕ) :=
  Valid t a e w r ∧ Loaded w

theorem Sound.eq (v : Sound t a e w r) (n : ℕ) (f : Mem ℕ) :
    reserve n f e r w + 2 * level w =
      vault n f e r w.1 + 2 + 5*(todo w).1 + idle w + dead w :=
  v.2.balance v.1.intact v.1.trail _ _

theorem idle_bound (w : World) : idle w ≤ 1 := by unfold idle; split <;> decide
theorem dead_bound (w : World) : dead w ≤ 4 := by unfold dead; split_ifs <;> decide

theorem Sound.launch (v : Sound t a e w r) (h : level w = 0) (m : 0 < (todo w).1)
    (g : k = r (todo w).top) (n : ℕ) (f : Mem ℕ) :
    Sound t a e (w.launch k) r ∧ reserve n f e r (w.launch k) + 1 ≤ reserve n f e r w := by
  have y : Sound t a e (w.launch k) r := ⟨v.1.launch h m g,launch_loaded h _⟩
  refine ⟨y,?_⟩
  have z := y.eq n f
  have x := v.eq n f
  have u := idle_bound (w.launch k)
  have b := dead_bound (w.launch k)
  have y₁ : (w.launch k).1 = w.1 := rfl
  have y₂ : level (w.launch k) = level w + 1 := rfl
  have y₃ : (todo (w.launch k)).1 = (todo w).1-1 := rfl
  rw [y₁,y₂,y₃] at z
  omega

theorem Sound.retire (v : Sound t a e w r) (h : 0 < level w) (d : (cell w).1 = false)
    (n : ℕ) (f : Mem ℕ) :
    Sound t a e w.retire r ∧ reserve n f e r w.retire + 1 ≤ reserve n f e r w := by
  have y : Sound t a e w.retire r := ⟨v.1.retire h d,v.2.retire⟩
  refine ⟨y,?_⟩
  have u := idle_bound w.retire
  have b : dead w.retire = 0 := by
    by_cases k : level w.retire = 0
    · simp [dead,k]
    have p : level w.retire = level w-1 := rfl
    have m : (cell w.retire).1 = true := v.1.intact (level w-1-1) (by
      change _ < level w
      omega)
    simp [dead,m]
  have j : dead w = 4 := by simp [dead,d,h.ne']
  have z := y.eq n f
  have x := v.eq n f
  have y₁ : w.retire.1 = w.1 := rfl
  have y₂ : level w.retire = level w-1 := rfl
  have y₃ : todo w.retire = todo w := rfl
  rw [y₁,y₂,y₃] at z
  omega

theorem Sound.visit (v : Sound t a e w r) (h : 0 < level w) (b : (cell w).1 = true)
    (u : 0 < (waiting w).1) (q : k = r (waiting w).top) (d : goal w = 0)
    (cap : (names e).card ≤ n) (f : Mem ℕ) :
    Sound t a e (w.visit k) r ∧ reserve n f e r (w.visit k) + 1 ≤ reserve n f e r w := by
  have y : Sound t a e (w.visit k) r := ⟨v.1.visit h b u q,v.2.visit v.1.trail k u⟩
  refine ⟨y,?_⟩
  have z := y.eq n f
  have x := v.eq n f
  have x₁ : idle w = 1 := by simp [idle,d]
  have x₂ : dead w = 0 := by simp [dead,b]
  have m : root e r (front w) := v.1.trail.top h
  have u₁ : 0 < (cell w).2.2.1 := u
  unfold World.visit at z ⊢
  by_cases r₁ : k = front w
  · rw [ite_eq_left r₁] at z ⊢
    have a := vault_edit m n f w.1 (cell w).trim
    have c := trimCredit (f:=f) u₁ ((v.1.desk.forest.bound _ m.1).trans cap)
    change _ + credit n f (size w.1.1 (front w)) (cell w) = _ at a
    have e₁ : dead (w.replace (cell w).trim) = 0 := by
      have t : (cell (w.replace (cell w).trim)).1 = true := by simpa [cell,front,replace,Desk.edit,Cell.trim] using b
      simp [dead,t]
    have z₁ : level (w.replace (cell w).trim) = level w := rfl
    have z₂ : todo (w.replace (cell w).trim) = todo w := rfl
    have z₃ : (w.replace (cell w).trim).1 = w.1.edit (front w) (cell w).trim := rfl
    have u := idle_bound (w.replace (cell w).trim)
    rw [z₁,z₂,z₃] at z
    omega
  rw [ite_eq_right r₁] at z ⊢
  by_cases r₂ : (w.1.2 k).1 = false
  · rw [ite_eq_left r₂] at z ⊢
    have a := vault_edit m n f w.1 (cell w).kill
    have c := killCredit b u₁ (size w.1.1 (front w)) n f
    change _ + credit n f (size w.1.1 (front w)) (cell w) = _ at a
    have z₁ : level (w.replace (cell w).kill) = level w := rfl
    have z₂ : todo (w.replace (cell w).kill) = todo w := rfl
    have z₃ : (w.replace (cell w).kill).1 = w.1.edit (front w) (cell w).kill := rfl
    have u := idle_bound (w.replace (cell w).kill)
    have v := dead_bound (w.replace (cell w).kill)
    rw [z₁,z₂,z₃] at z
    omega
  · have y := r₂
    rw [ite_eq_right r₂] at z ⊢
    by_cases g : w.2.1.2 k = 0
    · rw [ite_eq_left g] at z ⊢
      have s : (cell (w.extend k)).1 = true := by
        simp only [cell,front,extend,up_top]
        exact Bool.eq_true_of_not_eq_false y
      have v : dead (w.extend k) = 0 := by simp [dead,s]
      have u := idle_bound (w.extend k)
      have z₁ : level (w.extend k) = level w+1 := rfl
      have z₂ : todo (w.extend k) = todo w := rfl
      have z₃ : (w.extend k).1 = w.1 := rfl
      rw [z₁,z₂,z₃] at z
      omega
    · rw [ite_eq_right g] at z ⊢
      have v : dead (w.loop k) = 0 := by
        have j : (cell (w.loop k)).1 = true := b
        simp [dead,j]
      have u : idle (w.loop k) = 0 := by simp [idle,goal,loop,g]
      have z₁ : level (w.loop k) = level w := rfl
      have z₂ : todo (w.loop k) = todo w := rfl
      have z₃ : (w.loop k).1 = w.1 := rfl
      rw [z₁,z₂,z₃] at z
      omega

end NR15.Root.DNS.World
