import NR15.Root.FixedScale

/-! The two colors can have very different sample lengths. A call is
charged to the losing representative and to its cache balance only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {w : I → ℕ} {a n b : ℕ} {i j : I}
  {m : Mem ℕ} {u : View F} {x : Data F} {U : Bool → Finset ℕ} {D : Bool → Slices}
  {r : Bool → Index} {v : Sides Bank} {q : F} {s : Work}

def fee (m : Mem ℕ) (n k : ℕ) := if k = 0 then 0 else 1+2*m k+5*ticks n*m k

theorem Setup.service (d : Setup K e χ w a n u m U D) (g : χ i = χ j)
    (t : ValidBank u U D v r) (h : q ≠ 0) :
    let y := arg u v e i j
    ∃ z k c, RangeCheck.Scan (send y q) z (time n (1+k)) ∧
      Emits (Many.sample y).1 Stack.zero z.2.2 (score (job y q) u.1.1 (D (χ i)) 1) ∧
      cache u U D (finish y z).1 c ∧ k + c ≤ 1 + 4*ticks n*z.2.2.1 + balance U u r := by
  let y := arg u v e i j
  have l : RangeCheck.cap (job y q) = n := d.cap
  have o : Many.color y = χ i := d.color i
  have b : span (job y q) = size u (χ i) := by
    simp only [span,job,o]; rfl
  obtain ⟨z,r',k,t₀,t₁,t₂,t₃⟩ := (d.ready (v:=v) g h).run
    (d:=side v (χ i)) (r:=r (χ i)) (b.symm ▸ t _) (b.trans_le ((d.depth _).trans_eq l.symm))
  rw [b] at t₁
  rw [b,l] at t₃
  obtain ⟨c,p,q₁⟩ := update (k:=k) (h:=1+4*ticks n*z.2.2.1) t t₁ (by omega)
  change ∃ z k c, RangeCheck.Scan (send y q) z (time n (1+k)) ∧ _
  refine ⟨z,k,c,?_,t₂,?_,q₁⟩
  · unfold send
    rw [o,← l]
    exact t₀
  change cache u U D (view y,put v (Many.color y) z.1) c
  rw [o]
  exact p

theorem Setup.active (d : Setup K e χ w a n u m U D) (g : χ i = χ j)
    (p : 2*a < deg K w i) (p' : 2*a < deg K w j) (t : ValidBank u U D v r)
    (h : scale (arg u v e i j) ≠ 0) :
    QueryOf probe (denseTrial K L w a) e n (cache u U D) (u,v) (balance U u r)
      (some i) (some j) (fee m n (e j+1)) := by
  let y := arg u v e i j
  obtain ⟨z,k,c,t₁,t₂,t₃,t₄⟩ := d.service g t h
  have q := d.valid g p (d.determine p p') t₂ (L:=L)
  have l := d.bound i j g
  have l₀ : z.2.2.1 ≤ m (e j+1) := t₂.cap.trans l
  have a₁ : 1 ≤ time n (1+(k+m (e j+1))) := time_pos _ (by omega)
  refine ⟨_,c,k+m (e j+1),_,t₃,?_,q,?_⟩
  · have o : skip y ≠ true := by simp [skip,y,arg]
    have w₀ : eligible y = true := by simp [eligible,Many.color,y,d.color,g]
    change probe y (finish y z) _
    unfold probe Fork
    rw [ite_eq_right o,ite_eq_left w₀]
    refine ⟨a₁,a₁,⟨rfl,a₁,time_ge _ (l.trans (by omega))⟩,a₁,?_⟩
    rw [ite_eq_right (show decide (scale y = 0) ≠ true from fun p => h (of_decide_eq_true p))]
    exact ⟨a₁,z,_,t₁,time_mono _ (by omega),rfl⟩
  have a₂ : (finish y z).2.2.1 ≤ z.2.2.1 := by
    unfold finish
    dsimp only
    split <;> simp [Stack.zero]
  have a₃ := Nat.mul_le_mul_left (ticks n) (a₂.trans l₀)
  have a₄ := Nat.mul_le_mul_left (ticks n) l₀
  rw [fee,ite_eq_right (Nat.succ_ne_zero _),mul_assoc]
  rw [mul_assoc] at t₄
  change c+(k+m (e j+1))+(finish y z).2.2.1+(finish y z).2.2.1*ticks n ≤ _
  rw [Nat.mul_comm _ (ticks n)]
  omega

end NR15.Root.DNS.Many
