import FastLDMI.Scant.Top

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Scant
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def perform (T : MM.Seed) (v : Axis V) (w : Axis W) (M n a : ℕ) (b : Bool)
    (o : Event V K) (r : List (Event V K)) (A : Matrix V W K) := do
  let q ← setting v o
  let C ← ref o.scope
  let z ← Pulse.lt a M
  test z (fun _ => plain v w C b r A)
    (fun _ => execute T v w C M a n b r q A)

def budget (M β R a z p : ℕ) := 30 + 17*M^2 + toll M β R a z p

theorem Setup.all (F : Setup T K v w M β R) (C : Finset V) :
    C.card ≤ M^2 := (card_le_univ C).trans (v.length_eq.ge.trans F.base)

theorem perform_ok (F : Setup T K v w M β R) (z : r.length ≤ R*M)
    (e : Stack o.scope r (aim o) f) (d : ∀ i, f i ≤ R+p)
    (b : Bool) (A : Matrix V W K) :
    (perform T v w M (M^2) o.scope.card b o r A).Ensures
      (fun B => Bᵀ = Aᵀ * action b r) (budget M β R o.scope.card r.length p) := by
  have k := setting_le v o
  have h := F.base
  have s : (setting v o).time + 1 + (1+1+(3+1+(2+toll M β R o.scope.card r.length p))) ≤
      budget M β R o.scope.card r.length p := by unfold budget;omega
  unfold perform Ensures
  simp only [bind_time,bind_val,setting_val,ref_time,ref_val,Pulse.lt,test_val,test_time,
    decide_eq_true_eq]
  by_cases x : o.scope.card < M
  · simp only [if_pos x]
    obtain ⟨j,u⟩ := (plain_ok v w e.ok b A).mono (plain_limit F x.le z e d)
    exact ⟨j,by omega⟩
  simp only [if_neg x]
  have m : M ≤ o.scope.card := by omega
  have y : Frame T K v w o.scope M o.scope.card (M^2) β R :=
    ⟨⟨F.side,m,F.all _,F.side.trans (m.trans (F.all _)),le_rfl⟩,
      F.base,le_rfl,F.rows,F.fuel,F.bits⟩
  obtain ⟨j,u⟩ := execute_ok y z e d b A
  have l : fee M o.scope.card (M^2) β R p r.length ≤ toll M β R o.scope.card r.length p := by
    unfold fee allowance toll
    rw [min_eq_left (F.all _),← mul_assoc]
    gcongr <;> norm_num
  exact ⟨j,by omega⟩

theorem window_ok (F : Setup T K v w M β R)
    (L : Unroll.Path P U s) (t : Short s) (g : Width s D c)
    (v₀ : J = window s i l (u.val+1)) (v₁ : i ∈ (s u).scope) (v₂ : l ≤ u.val)
    (z : J.card ≤ R*M) (marked : ∀ a ∈ J, Mark s D a)
    (b : Bool) (A : Matrix V W K) :
    (perform T v w M (M^2) (s u).scope.card b (s u) (tape s J) A).Ensures
      (fun B => Bᵀ = Aᵀ * action b (tape s J))
      (budget M β R (s u).scope.card J.card (5 * ∑ a ∈ J, c a)) := by
  subst J
  have j := v₂.trans (Nat.le_succ _)
  have d (a) (t : a ∈ window s i l (u.val+1)) : (s a).scope ⊆ (s u).scope :=
    L.laminar (Nat.le_of_lt_succ (win_prev t)) (mem_window_iff.mp t).2.2 v₁
  have e := window_stack t j u.isLt (at_head L v₁) d
  have x := perform_ok F ((tape_length (s:=s)).le.trans z) e
    (p:=5 * ∑ a ∈ window s i l (u.val+1), c a)
    (fun j₀ => (g i _ _ _ j u.isLt marked).trans (Nat.add_le_add_right F.scale _)) b A
  rwa [tape_length] at x

end
end FastLDMI.Scant
