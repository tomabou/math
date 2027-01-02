import NR15.Root.Meter

/-! Assembly of the compiled dense comparison oracle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {w : I → ℕ} {a n b k : ℕ} {i j : I}
  {m : Mem ℕ} {u : View F} {x : Data F} {U : Bool → Finset ℕ} {D : Bool → Slices}
  {r : Bool → Index} {v : Sides Bank} {p q : Option I} {t : Trial K L}

theorem skipped (h : cache u U D x b) (y : p = none ∨ q = none) :
    QueryOf probe t e n (cache u U D) x b p q k := by
  have s : skip (x,code e p,code e q) = true := by
    rcases y with rfl|rfl <;> simp [skip,code]
  have g : Report.Valid t e p q blank := by
    rcases y with rfl|rfl
    · exact Report.left
    exact Report.right
  have a := time_pos n (by decide : 0 < 1+0)
  exact ⟨_,_,0,blank,h,⟨a,by rw [ite_eq_left s]; exact ⟨rfl,a⟩⟩,g,by simp [blank,Stack.zero]⟩

theorem Setup.blocked (d : Setup K e χ w a n u m U D) (g : χ i ≠ χ j)
    (s : 2*a < deg K w i) (s' : 2*a < deg K w j) (t : ValidBank u U D v r) :
    QueryOf probe (denseTrial K L w a) e n (cache u U D) (u,v) (balance U u r)
      (some i) (some j) k := by
  let y := arg u v e i j
  have o : skip y ≠ true := by simp [skip,y,arg]
  have w₀ : eligible y ≠ true := by simp [eligible,Many.color,y,d.color,g]
  have a₁ := time_pos n (by decide : 0 < 1+0)
  refine ⟨(u,v),_,0,(false,Stack.zero),⟨rfl,r,t,rfl⟩,?_,
    ⟨∅,Trial.conflict (t:=denseTrial K L w a) d.white s s' g,Stack.empty _⟩,by simp [Stack.zero]⟩
  change probe y _ _
  unfold probe Fork
  rw [ite_eq_right o,ite_eq_right w₀]
  exact ⟨a₁,a₁,rfl,a₁⟩

theorem Setup.zero (d : Setup K e χ w a n u m U D) (g : χ i = χ j)
    (s : 2*a < deg K w i) (s' : 2*a < deg K w j) (t : ValidBank u U D v r)
    (h : scale (arg u v e i j) = 0) :
    QueryOf probe (denseTrial K L w a) e n (cache u U D) (u,v) (balance U u r)
      (some i) (some j) (fee m n (e j+1)) := by
  let y := arg u v e i j
  have o : skip y ≠ true := by simp [skip,y,arg]
  have w₀ : eligible y = true := by simp [eligible,Many.color,y,d.color,g]
  have z : (denseTrial K L w a).Compare i j false ∅ :=
    Trial.reject fun S c x b => (d.determine s s' (L:=L) (v:=v) S c x b).1 h
  have a₁ := time_pos n (by omega : 0 < 1+m (e j+1))
  refine ⟨(u,v),_,m (e j+1),(false,Stack.zero),⟨rfl,r,t,rfl⟩,?_,⟨∅,z,Stack.empty _⟩,?_⟩
  · change probe y _ _
    unfold probe Fork
    rw [ite_eq_right o,ite_eq_left w₀]
    refine ⟨a₁,a₁,⟨rfl,a₁,time_ge _ ((d.bound i j g).trans (by omega))⟩,a₁,?_⟩
    rw [ite_eq_left (show decide (scale y = 0) = true from decide_eq_true h)]
    exact ⟨rfl,a₁⟩
  simp only [Stack.zero,fee,ite_eq_right (Nat.succ_ne_zero _)]
  omega

theorem Setup.supplies (d : Setup K e χ w a n u m U D) :
    Supplies probe (denseTrial K L w a) e n (fee m n) (cache u U D) := by
  intro x b h p q s s'
  cases p with
  | none => exact skipped h (Or.inl rfl)
  | some i =>
    cases q with
    | none => exact skipped h (Or.inr rfl)
    | some j =>
      rcases x with ⟨x,v⟩
      rcases h with ⟨rfl,r,t,rfl⟩
      have g₁ := s i rfl
      have g₂ := s' j rfl
      by_cases g : χ i = χ j
      · by_cases l : scale (arg x v e i j) = 0
        · simpa [code] using d.zero (L:=L) g g₁ g₂ t l
        simpa [code] using d.active (L:=L) g g₁ g₂ t l
      exact d.blocked g g₁ g₂ t

end NR15.Root.DNS.Many
