import NR15.Tier.TaLane
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}

theorem Lane.safe (d : Lane (i:=i) (j:=j) g p s k r₁ n)
    (w : g.point k ≠ h) (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (r : Scene R B c p α)
    (v : Protected g B c p α d₀ fire)
    (a : Core g color h) (b : g.point h = h) (l : Solid A s) :
    NR15.Solo.Safe A r₁ (time s) n d₀ ∧ (Touch A r₁ (time s) n d₀ → fire) := by
  constructor
  · by_cases x : n = 0
    · subst n
      rw [NR15.Solo.Safe,zero_mul,Int.ofNat_zero]
      rcases d.pass rfl with rfl|rfl
      · exact l.first
      exact l.last
    exact fun _ t j => sub_nonneg.mp (d.debit (Nat.pos_of_ne_zero x) w u q r v a b t j).1
  rintro ⟨x,y⟩
  obtain ⟨i,t,h,j⟩ := y.witness
  rw [total_slack] at h
  exact (d.debit x w u q r v a b t j).2 h

theorem SoloPair.legal (v : SoloPair g color h i j m)
    (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (r : Scene R B c p α)
    (a : Protected g B c p α d₀ fire)
    (b : Solid A s) (w : 0 < d₀)
    (l : expires s m → d₀ ≤ (coil s).1)
    (x : opens s m d₀ → fire) :
    Legal A s m d₀ ∧ (NR15.Solo.Event A s m d₀ → fire) := by
  obtain ⟨d,e⟩ := (v.leftLane u).safe v.keep u q r a v.held v.head b
  obtain ⟨d',e'⟩ := (v.rightLane u).safe
    (by rw [v.part.points];exact v.keep) u q r a v.held v.head b
  exact ⟨⟨w,v.size,l,d,d'⟩,fun y => y.elim x (fun p => p.elim e e')⟩

theorem Lane.signal (d : Lane (i:=i) (j:=j) g p s k r₁ n)
    {r : ℤ} (u : ∃ a < A.1, Read s i j (A.2 a) r z)
    (b : g.velocity k ≤ 0) (v : z ⬝ᵥ g.vec k ≠ 0)
    (e : r+p k+(d₀:ℤ)*(-1+g.velocity k) = 0) :
    Touch A r₁ (time s) n d₀ := by
  obtain ⟨l,t,w⟩ := u
  refine ⟨by have := d.speed;omega,l,t,value_ne.mpr ⟨?_,?_⟩⟩
  · rw [total_slack,d.charge w d.speed,e]
  change probe _ r₁.2 ≠ 0
  rw [d.aims _ _ _ w]
  exact v

theorem SoloPair.event (v : SoloPair g color h i j m)
    (u : Merge R σ color p α B c h i j A s)
    {r : ℤ} (y : ∃ a < A.1, Read s i j (A.2 a) r z)
    (j₀ : k = i ∨ k = j)
    (b : g.velocity k ≤ 0) (w : z ⬝ᵥ g.vec k ≠ 0)
    (e : r+p k+(d₀:ℤ)*(-1+g.velocity k) = 0) :
    NR15.Solo.Event A s m d₀ := by
  rcases j₀ with rfl|rfl
  · exact .inr (.inl ((v.leftLane u).signal y b w e))
  exact .inr (.inr ((v.rightLane u).signal y b w e))

end NR15.Petal
