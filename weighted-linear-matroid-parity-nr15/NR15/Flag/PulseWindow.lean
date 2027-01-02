import NR15.Flag.Pulse
/-! A substring of the numerical flags or pivot bands never
requires more than the combined valuation over that substring. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Pulse
open NR53 NR15.Run NR15.Flag.Ordered Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ}

variable {d : Mem (Event F)} {q : Mem ℕ} {c : Bool} {s : Rotor.Reel F}

theorem map_reel (t : ∀ j < s.1, s.2 j = reel (d (o+j)) c) (w : Rotor.Params) :
    Debt.Map (rule d) (Debt.rule (Rotor.book s w)) o 0 s.1 := by
  rintro u v h z r k ⟨W,m⟩ i y
  refine ⟨fun j => (W j).arm i,fun j l => ?_⟩
  obtain ⟨b,n⟩ := Rotor.live.mp (y _ l)
  rw [Journal.key,Rotor.recorded b,t _ b,← k j l]
  rw [t _ b] at n
  simp only [Nat.zero_add,← add_assoc] at n ⊢
  exact (m j l).visible c i n

theorem owed (t : ∀ j < s.1, s.2 j = reel (d (o+j)) c) (w : Rotor.Params)
    (a b : ℕ) :
    Debt.owed (Rotor.book s w) a b ≤ Debt.value (rule d) a b o s.1 :=
  (map_reel t w).le a b

def prices (d : Mem (Event F)) : Mem (ℤ × ℤ) := Prod.fst ∘ d

theorem admissible (h : rule d o n q) :
    Debt.rays (prices d) o n q := by
  obtain ⟨w,e⟩ := h
  exact Debt.Climbs.rays_at (h:=fun t => (w t).pivot) (l':=fun t => (w t).price)
    ⟨fun t h => (e t h).upper,fun t h => (e t h).motion⟩

theorem map_rays (d : Mem (Event F)) (o n : ℕ) :
    Debt.Map (rule d) (Debt.rays (prices d)) o o n := by
  intro s l h z r k u
  exact admissible (copies (d:=d) (e:=d) (n:=n) (o:=o) (p:=o)
    (fun _ _ => rfl) _ _ h z r k u)

theorem shear (d : Mem (Event F)) (a b o n : ℕ) :
    ∃ u v, a*u + b*v ≤ 8*Debt.value (rule d) a b o n ∧
      ∀ r, Debt.overlap (prices d) o n r ≤ u+v :=
  ((Debt.optimal ..).map (map_rays d o n)).shear

theorem restriction (o n : ℕ) (i j : ℕ) (l : o ≤ i) (w : i+j ≤ o+n) :
    Debt.value (rule d) a b i j ≤ Debt.value (rule d) a b o n + 2*a := by
  have u := Debt.divide (rule d) a b o (i-o) (o+n-i)
  rw [show o+(i-o) = i by omega,show i-o+(o+n-i) = n by omega] at u
  have v := Debt.divide (rule d) a b i j (o+n-i-j)
  rw [show j+(o+n-i-j) = o+n-i by omega] at v
  omega

end NR15.Flag.Aux.Pulse

