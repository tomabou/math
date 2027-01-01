import FastLDMI.Wipe.Sort

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Wipe
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
open Thaw
variable (j₀ : Item V K) (xs : List (Item V K)) (v₁ : Axis V) (D₀ : Finset V)
  (l₀ h₀ : ℕ) (r₁ : List (Event V K))
variable (w₁ : Axis W) (A₁ : Matrix V W K) (C₀ : Finset V) (b₀ : Bool) (q₀ : V → ℤ)
  (A₂ : Matrix V V K) (T₀ : MM.Seed) (a₀ M₀ n₀ : ℕ)
variable [DecidableEq K]

theorem moves :
    Ridge.moves v₁ b₀ (r₁.map erase) = Ridge.moves v₁ b₀ r₁ := by
  induction r₁ with
  | nil => rfl
  | cons o r ih =>
    unfold Ridge.moves at *
    rw [List.map_cons,roll,roll,ih]
    rfl

theorem scan :
    Ridge.scan v₁ (r₁.map erase) q₀ = Ridge.scan v₁ r₁ q₀ := by
  unfold Ridge.scan
  congr 1
  funext y
  exact preserve r₁ (f:=erase) (b:=Ridge.lower) (fun _ _ => rfl) y

theorem pack :
    Ridge.pack v₁ b₀ (r₁.map erase) q₀ = Ridge.pack v₁ b₀ r₁ q₀ := by
  unfold Ridge.pack
  congr 1
  · funext u
    rw [moves]
  funext u
  apply cross (reverse erase r₁)
  intro l
  rw [moves]
  congr 1; funext b
  rw [scan]

theorem plain :
    Scant.plain v₁ w₁ C₀ b₀ (r₁.map erase) A₁ = Scant.plain v₁ w₁ C₀ b₀ r₁ A₁ := by
  unfold Scant.plain
  apply cross (f:=List.map erase)
  · cases b₀
    · obtain ⟨x,y⟩ := reverse erase r₁
      exact ⟨x,by simp only [test_time,ref_time]; rw [y]⟩
    exact ⟨rfl,rfl⟩
  intro i
  exact preserve i (f:=erase) (b:=Scant.turn v₁ w₁ C₀ b₀) (fun _ _ => rfl) A₁

theorem perform (o : Event V K) :
    Scant.perform T₀ v₁ w₁ M₀ n₀ a₀ b₀ (erase o) (r₁.map erase) A₁ =
      Scant.perform T₀ v₁ w₁ M₀ n₀ a₀ b₀ o r₁ A₁ := by
  unfold Scant.perform Ridge.execute
  simp_rw [pack,plain]
  rfl

theorem chain :
    Thaw.chain T₀ v₁ a₀ C₀ (r₁.map erase) A₂ = Thaw.chain T₀ v₁ a₀ C₀ r₁ A₂ := by
  have g : Thaw.extract v₁ A₂ (r₁.map erase) = Thaw.extract v₁ A₂ r₁ := by
    unfold Thaw.extract
    apply cross (reverse erase r₁)
    intro i
    exact preserve i (f:=erase) (b:=Thaw.insertRows v₁ A₂) (fun _ _ => rfl) []
  unfold Thaw.chain
  simp_rw [g]

end
end FastLDMI.Wipe
