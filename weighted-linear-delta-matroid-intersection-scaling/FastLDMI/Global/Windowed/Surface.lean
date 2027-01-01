import FastLDMI.Global.Windowed.Pool

/-! # Separating one physical forest into its immediate children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}


theorem identify (z : Within A (family C m q a j)) (p : i ∈ A.scope) :
    m i = j := (mem_part.mp (z.subset p)).2

theorem local_at (z : Member C T A) (p : i ∈ A.scope) :
    Within A (family C T.m T.q T.nodes (T.m i)) := by
  obtain ⟨j,s,v⟩ := z
  rw [identify v p]
  exact v

theorem Ready.split (w : Ready c₀ keep R₀ F₀ C T)
    (u : Forest P (inside C) T L) (s : i ∈ sons C T.m) :
    Partial c₀ keep R₀ F₀ (family C T.m T.q T.nodes i) := by
  constructor
  · intro A p g
    have y : Member C T A := ⟨i,s,p⟩
    obtain ⟨B,k,t,n,f⟩ := w.cover A y g
    have r := (y.live u).center
    have z := local_at k (n r)
    rw [identify p r] at z
    exact ⟨_,z,t,n,f⟩
  intro w₀ t f
  apply w.free _ (subarea (smaller ..) t)
  intro A p z a
  have h := local_at p a.1
  rw [(mem_part.mp t.1).2] at h
  exact f _ h z a

theorem Ready.holes (w : Ready c₀ keep R₀ F₀ C T) :
    Holes c₀.d C T.m [] F₀ := by
  intro j t p _ n
  have x : F₀ j = base c₀.d K j := by
    refine w.free _ t ?_
    rintro B ⟨i,g,z⟩ _ b
    exact n _ g (subarea z.subset b)
  rw [x,base,if_neg p.ne']

theorem assemble (s : Stock c₀.γ c₀.d) (u : Forest P (inside C) T L)
    (w : Holes c₀.d C T.m [] F₀)
    (r : ∀ j ∈ sons C T.m, Partial c₀ keep R₀ F₀ (family C T.m T.q T.nodes j)) :
    Ready c₀ keep R₀ F₀ C T := by
  constructor
  · rintro A ⟨i,t,y⟩ p
    obtain ⟨B,g,z,k,v⟩ := (r i t).cover A y p
    exact ⟨B,⟨i,t,g⟩,z,k,v⟩
  intro w₀ p m
  by_cases a : ∃ j ∈ sons C T.m, area c₀.d (part C T.m j) w₀
  · obtain ⟨j,g,y⟩ := a
    exact (r j g).free _ y fun _ b z => m _ ⟨j,g,b⟩ z
  push Not at a
  have b : 0 < c₀.d.tier w₀ := by
    by_contra! f
    exact a _ (source u.toSurface p.1) ⟨mem_part.mpr ⟨p.1,rfl⟩,f.trans (Nat.zero_le _)⟩
  rw [w _ p b (by simp) a,base,if_neg b.ne']

end
end FastLDMI.Global.Windowed
