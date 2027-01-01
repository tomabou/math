import FastLDMI.Window.Session.Strips

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Session
open Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable {t m₀ k₀ : ℕ} {z : List (List (Slot V K))}
variable {x y : Tray V K}
variable {s o : Live V K}
namespace Add
variable {R S : Finset V} {u r₀ : List V}

omit [DecidableEq V] in
theorem width (v : Axis V) (R : Finset V) : R.card ≤ v.len := by
  classical
  have p : R ⊆ v.indices.toFinset := by intro i _; simp [v.contains]
  exact (card_le_card p).trans_eq (List.toFinset_card_of_nodup v.nodup)

theorem strip_cost (n i j k a b c d e : ℕ)
    (w : i ≤ n) (h : j ≤ i) (r : k ≤ i)
    (x : a ≤ 3+(3+9)*n) (y : b ≤ 3+(3+9)*n) (z : c ≤ 3+(9+9)*n)
    (f : d ≤ 3+18*j+13*j*i) (g : e ≤ 3+18*k+13*k*j) :
    a+b+c+d+e+16 ≤ 96*(n+1)+26*i*j := by
  nlinarith [Nat.mul_le_mul_right j r]

theorem strips_ok (v : Axis V) (X : Matrix V V K) (h : S ⊆ R) (p : Rack.Frame R S Y) :
    (strips v R S X Y).value = X+Y ∧
      (strips v R S X Y).cost ≤ 96*(v.len+1)+26*R.card*S.card := by
  let f (i : V) : Result Bool := ⟨decide (i ∈ R),steps [.read,.read,.read]⟩
  let g (i : V) : Result Bool := ⟨decide (i ∈ S),steps [.read,.read,.read]⟩
  let z (i : V) : Result Bool := ⟨decide (i ∈ R ∧ i ∉ S),
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩
  obtain ⟨x,m,q,e⟩ := choose_ok v R f (n:=3) (by simp [f]) (fun _ => le_rfl)
  obtain ⟨y,r,w,u⟩ := choose_ok v S g (n:=3) (by simp [g]) (fun _ => le_rfl)
  obtain ⟨a,t,b,k⟩ := choose_ok v (R \ S) z (n:=9) (by simp [z]) (fun _ => le_rfl)
  obtain ⟨s,d⟩ := cells_ok X Y m r
  obtain ⟨v₁,c⟩ := cells_ok
    (cells X Y (choose f v.indices).value (choose g v.indices).value).value Y r t
  refine ⟨?_,?_⟩
  · ext i j
    simp only [strips]
    rw [v₁,s]
    simp only [a,x,y,add_apply,mem_sdiff]
    by_cases n : Y i j = 0
    · simp [n]
    obtain ⟨i₀,j₀,w⟩ := p n
    by_cases e : i ∈ S
    · simp [e,j₀]
    simp [e,i₀,w.resolve_left e]
  rw [q,w] at d
  rw [w,b] at c
  exact strip_cost _ _ _ _ _ _ _ _ _ (width v R) (card_le_card h)
    (card_le_card sdiff_subset) e u k d c

end Add
end Session

end
end FastLDMI.Gliding
