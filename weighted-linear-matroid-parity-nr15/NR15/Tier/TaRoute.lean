import NR15.Tier.TaStep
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
variable {V L : Type} [Fintype V] {D' : Family F I V} {R' : Hubs D' L}
  {p' : I → ℤ} {α' : ℤ} {s' : State F}

structure Shifted (R : Hubs D H) (R' : Hubs D' L) (σ : Option (I × I))
    (color : I → Bool) (h : I) (p p' : I → ℤ) (M : Matrix I I F) (d : ℕ) : Prop where
  same : ∀ k, localArm R color h k ↔ localArm R' color h k
  keep : Keeps σ M
  boss : M h = axis F h
  wage : p' h = p h + d
  lower : ∀ k, localArm R color h k → p' k = p k - d
  slide : ∀ k, localArm R color h k → ∃ a : F, M k = axis F k - a • axis F h

theorem Merge.advance (q : Merge R σ color p α K c h i j A s)
    (m₀ : measure σ K c h ≠ 0)
    (e : Shifted R R' σ color h p p' M d₀) (a : Link i j M p p' s m d₀) :
    Merge R' σ color p' (α-d₀) (twist M K) (M *ᵥ c) h i j A (step s m d₀) := by
  have r (k) (l : localArm R color h k) (b : ℕ)
      (t : Read s i j (A.2 b) (p k) (offset σ K c h k)) :
      Read (step s m d₀) i j (A.2 b) (p' k)
        (offset σ (twist M K) (M *ᵥ c) h k) := by
    obtain ⟨f,v⟩ := e.slide _ l
    rw [e.lower _ l,e.keep.advance e.boss v l.2.2 m₀]
    exact t.step a
  obtain ⟨u,v⟩ := a.prices q.one q.two
  refine ⟨u,v,?_,?_,?_⟩
  · intro b y
    rcases q.full _ y with m|⟨k,l,t⟩|⟨z₁,z₂⟩
    · exact .inl (m.step a)
    · exact .inr (.inl ⟨k,(e.same _).mp l,r _ l b t⟩)
    exact .inr (.inr ⟨z₁,by rw [light,z₁,z₂,mul_zero,sub_zero]⟩)
  · obtain ⟨b,y,t⟩ := q.head
    exact ⟨b,y,t.step a⟩
  intro k l
  have w := (e.same _).mpr l
  obtain ⟨b,y,t⟩ := q.arm _ w
  exact ⟨b,y,r _ w b t⟩

theorem Handle.next (q : Handle R color h σ) (v : Panel R K B)
    (u : Scene R B c p α)
    (e : Shifted R R' σ color h p p' M d₀)
    (v' : Panel R' (twist M K) G)
    (u' : Scene R' G (M *ᵥ c) p' (α-d₀))
    (arms : ∀ i j, σ = some (i,j) → Outer R' color h i j ∧ p' i + p' j = p i + p j) :
    Handle R' color h σ := by
  have l := q.nonzero v u
  have y := (lift_measure u q.ne).1
  have z := e.keep.fixed (K:=K) (c:=c) e.boss
  cases q with
  | direct m =>
    refine .direct ?_
    rw [u'.source,e.wage,move_axis e.boss,ite_eq_left (by rw [excess] at y;omega)]
    exact l
  | through i j t b n d =>
    obtain ⟨m,w⟩ := arms i j rfl
    have l₁ : measure (some (i,j)) D'.B D'.c h ≠ 0 := by
      rw [ray u',excess,ite_eq_left (by rw [excess] at y;rw [e.wage];omega)]
      have f : G h i = twist M K h i := v' _ _ (fun e => m.other e.symm)
      have f' : G h j = twist M K h j := v' _ _ (fun e => m.other' e.symm)
      rw [measure,slope,f,f']
      exact fun r => l (z.symm.trans r)
    refine .through _ _ m b ?_ l₁
    rw [u'.source,move_axis e.boss,e.wage]
    rw [u.source] at n
    exact (if_congr (by omega) rfl rfl).trans n

end NR15.Petal
